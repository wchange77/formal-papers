#!/usr/bin/env python3
"""Incrementally sync selected core paper Lean 4 sources from google-deepmind/formal-papers-<year>.

Uses git partial clone + cone sparse-checkout per year repo so only the exact selected
paper directories are downloaded, then copies them into curated/papers/<year>/<slug>/
and updates curated/papers/SYNC_MANIFEST.json with commit SHAs and sync dates.
"""

import argparse
import datetime as dt
import json
import os
import shutil
import subprocess
import tempfile
from collections import defaultdict
from pathlib import Path


def run(cmd, cwd=None):
    res = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    if res.returncode != 0:
        raise RuntimeError(f"Command failed ({res.returncode}): {' '.join(cmd)}\n{res.stderr[:800]}")
    return res.stdout.strip()


def dir_stats(p: Path):
    files, total_bytes = 0, 0
    for f in p.rglob("*"):
        if f.is_file():
            files += 1
            total_bytes += f.stat().st_size
    return files, total_bytes


def main():
    ap = argparse.ArgumentParser(description="Sync core formalized paper sources into curated/papers/")
    ap.add_argument("--repo-root", default=str(Path(__file__).resolve().parents[2]))
    ap.add_argument("--date", required=True, help="Snapshot date YYYY-MM-DD (e.g. 2026-12-07)")
    ap.add_argument("--min-prob", type=float, default=0.0, help="Optional minimum p_core threshold")
    ap.add_argument("--max-papers", type=int, default=0, help="Optional cap on total synced papers (0 = all)")
    ap.add_argument("--tracks", default="", help="Comma-separated track filter (empty = all)")
    ap.add_argument("--temp-dir", default="/home/data_0/tmp/formal-papers-sync" if Path("/home/data_0/tmp").exists() else "")
    ap.add_argument("--force", action="store_true", help="Re-sync even if already present")
    args = ap.parse_args()

    repo_root = Path(args.repo_root)
    curated_dir = repo_root / "curated"
    core_path = curated_dir / args.date / "core_papers.jsonl"
    if not core_path.exists():
        raise SystemExit(f"Not found: {core_path}")

    papers = [json.loads(l) for l in core_path.read_text(encoding="utf-8").splitlines() if l.strip()]
    if args.tracks:
        want = {t.strip() for t in args.tracks.split(",") if t.strip()}
        papers = [p for p in papers if p["track"] in want]
    if args.min_prob > 0:
        papers = [p for p in papers if p.get("p_core", 0) >= args.min_prob]
    if args.max_papers > 0:
        papers = papers[: args.max_papers]

    dest_root = curated_dir / "papers"
    dest_root.mkdir(parents=True, exist_ok=True)
    manifest_path = dest_root / "SYNC_MANIFEST.json"
    manifest = json.loads(manifest_path.read_text(encoding="utf-8")) if manifest_path.exists() else {"papers": {}, "runs": []}

    # Group missing papers by upstream year repo
    by_repo = defaultdict(list)
    skipped = 0
    for p in papers:
        target = dest_root / str(p["year"]) / p["slug"]
        if target.exists() and not args.force:
            skipped += 1
            continue
        by_repo[p["repo_name"]].append(p)

    print(f"Selected {len(papers)} core papers | Already synced: {skipped} | To fetch: {len(papers) - skipped} across {len(by_repo)} repos", flush=True)
    if not by_repo:
        return

    tmp_base = Path(args.temp_dir) if args.temp_dir else Path(tempfile.mkdtemp(prefix="fp-sync-"))
    tmp_base.mkdir(parents=True, exist_ok=True)
    synced_now = 0
    missing_upstream = []

    for repo_name in sorted(by_repo, reverse=True):
        batch = by_repo[repo_name]
        clone_dir = tmp_base / repo_name
        url = f"https://github.com/google-deepmind/{repo_name}.git"
        subdirs = sorted({p["repo_subdir"].strip("/") for p in batch})
        print(f"\n==> [{repo_name}] fetching {len(batch)} papers ...", flush=True)
        try:
            if clone_dir.exists():
                shutil.rmtree(clone_dir)
            run(["git", "clone", "--filter=blob:none", "--no-checkout", "--depth", "1", url, str(clone_dir)])
            run(["git", "sparse-checkout", "init", "--cone"], cwd=clone_dir)
            # Pass subdirs via stdin to handle large lists cleanly
            proc = subprocess.run(
                ["git", "sparse-checkout", "set", "--stdin"],
                cwd=clone_dir,
                input="\n".join(subdirs) + "\n",
                text=True,
                capture_output=True,
            )
            if proc.returncode != 0:
                raise RuntimeError(proc.stderr[:800])
            run(["git", "checkout"], cwd=clone_dir)
            sha = run(["git", "rev-parse", "HEAD"], cwd=clone_dir)
        except Exception as e:
            print(f"ERROR syncing {repo_name}: {e}", flush=True)
            for p in batch:
                missing_upstream.append({"slug": p["slug"], "repo": repo_name, "error": str(e)[:200]})
            continue

        for p in batch:
            sub = p["repo_subdir"].strip("/")
            src = clone_dir / sub
            if not src.exists():
                missing_upstream.append({"slug": p["slug"], "repo": repo_name, "subdir": sub, "error": "missing in HEAD"})
                continue
            dst = dest_root / str(p["year"]) / p["slug"]
            if dst.exists():
                shutil.rmtree(dst)
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copytree(src, dst)
            n_files, n_bytes = dir_stats(dst)
            manifest["papers"][p["slug"]] = {
                "year": p["year"],
                "repo_name": repo_name,
                "repo_subdir": p["repo_subdir"],
                "upstream_commit": sha,
                "track": p["track"],
                "p_core": p["p_core"],
                "primary_category": p["primary_category"],
                "synced_date": args.date,
                "files": n_files,
                "bytes": n_bytes,
            }
            synced_now += 1
        # Clean up cloned year repo immediately to save space
        shutil.rmtree(clone_dir, ignore_errors=True)
        print(f"    [{repo_name}] synced OK (cumulative: {synced_now})", flush=True)

    manifest["runs"].append({
        "date": args.date,
        "at_utc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "synced_now": synced_now,
        "total_synced": len(manifest["papers"]),
        "missing_upstream": len(missing_upstream),
    })
    manifest["missing_upstream"] = missing_upstream
    manifest_path.write_text(json.dumps(manifest, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

    tot_files, tot_bytes = dir_stats(dest_root)
    print(
        f"\nDONE: synced {synced_now} new papers (total in curated/papers: {len(manifest['papers'])}, "
        f"{tot_files:,} files, {tot_bytes / (1024*1024):.1f} MiB, missing={len(missing_upstream)})",
        flush=True,
    )


if __name__ == "__main__":
    main()
