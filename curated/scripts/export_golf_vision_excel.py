#!/usr/bin/env python3
"""Zero-dependency OOXML (.xlsx) workbook generator for Golf Vision, Ballistic Physics & Edge Distillation Formal Papers.

Reuses OOXML writer primitives from export_bridge_cast_excel.py and outputs 4 formatted sheets:
  1. 总览看板 (Overview & 6-Track Summary)
  2. 核心论文_Core (Core papers: Chinese abstract summary + Golf 4K / Stage-3 engineering value + English abstract + links)
  3. 底层支撑_Support (Support papers: Chinese abstract summary + English abstract + links)
  4. PaperLib_高尔夫映射 (14 Golf-Vision / Ballistic-Physics / Edge-AI relevant PaperLib subject areas)
"""

import argparse
import json
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from export_bridge_cast_excel import AXIOM_ZH, write_xlsx  # noqa: E402
from update_golf_vision import PAPERLIB_GOLF_MAP, TRACK_META, TRACK_ORDER  # noqa: E402

TRACK_ZH = {k: v[0] for k, v in TRACK_META.items()}


def main():
    ap = argparse.ArgumentParser(description="Export Golf Vision & Ballistic Physics Formal Papers Excel workbook")
    ap.add_argument("--snapshot-dir", required=True)
    ap.add_argument("--abstracts", required=True)
    ap.add_argument("--summaries", required=True)
    ap.add_argument("--sync-manifest", default="")
    ap.add_argument("--output", required=True)
    ap.add_argument("--github-fork", default="https://github.com/wchange77/formal-papers")
    args = ap.parse_args()

    snap = Path(args.snapshot_dir)
    core = [json.loads(l) for l in (snap / "core_papers.jsonl").read_text(encoding="utf-8").splitlines() if l.strip()]
    sup = [json.loads(l) for l in (snap / "support_papers.jsonl").read_text(encoding="utf-8").splitlines() if l.strip()]
    meta = json.loads((snap / "metadata.json").read_text(encoding="utf-8"))
    abstracts = json.loads(Path(args.abstracts).read_text(encoding="utf-8"))
    summaries = json.loads(Path(args.summaries).read_text(encoding="utf-8"))
    synced = set()
    if args.sync_manifest and Path(args.sync_manifest).exists():
        synced = set(json.loads(Path(args.sync_manifest).read_text(encoding="utf-8")).get("papers", {}).keys())

    date_str = meta["snapshot_date"]
    by_trk_c = Counter(r["track"] for r in core)
    by_trk_s = Counter(r["track"] for r in sup)
    cat_c = Counter(r["primary_category"] for r in core)
    cat_s = Counter(r["primary_category"] for r in sup)

    # Sheet 1: Overview
    s1_rows = [
        [(f"高尔夫视觉 × 弹道物理 × 端侧蒸馏 形式化论文精选全景表（{date_str}）", 3), ("", 3), ("", 3), ("", 3), ("", 3), ("", 3)],
        [("筛选口径", 4), (f"上游全库 {meta['upstream_manifest']['total_catalog_papers']:,} 篇 → 预筛 {meta['candidate_pool_size']:,} 篇 → Karpo 4B 选出 Core {len(core):,} 篇 + Support {len(sup):,} 篇（合计 {len(core)+len(sup):,} 篇）", 0), ("", 0), ("", 0), ("", 0), ("", 0)],
        [("覆盖工程", 4), ("4K 极小高速球检测/去模糊反问题 · 跨球场防遗忘持续蒸馏 (SGP/LoRA) · Stage-3 抗离群几何 (GNC/IRLS) 与气动弹道 ODE · 单目 3D 测距标定 · 协变量漂移共形拒识 · iOS/CoreML 端侧量化与实时控制", 0), ("", 0), ("", 0), ("", 0), ("", 0)],
        [("仓库入口", 4), ("Fork 仓库主页", 5, args.github_fork), ("golf_vision_physics 套件", 5, f"{args.github_fork}/tree/main/curated/golf_vision_physics/{date_str}"), ("舰桥知识卡 KB", 5, f"{args.github_fork}/tree/main/curated/kb"), ("共享核心源码池", 5, f"{args.github_fork}/tree/main/curated/papers"), ("", 0)],
        [("", 0)] * 6,
        [("一、6 大高尔夫视觉/物理/端侧赛道分布", 4), ("", 4), ("", 4), ("", 4), ("", 4), ("", 4)],
        [("赛道代码", 1), ("工程赛道名称", 1), ("Core（核心）", 1), ("Support（支撑）", 1), ("合计", 1), ("已同步本仓源码", 1)],
    ]
    for trk in TRACK_ORDER:
        c_n = by_trk_c[trk]
        s_n = by_trk_s[trk]
        sync_n = sum(1 for r in core if r["track"] == trk and r["slug"] in synced)
        s1_rows.append([(trk, 9), (TRACK_ZH[trk], 0), (c_n, 7), (s_n, 7), (c_n + s_n, 7), (sync_n, 7)])
    total_sync_suite = sum(1 for r in core if r["slug"] in synced)
    s1_rows.append([("TOTAL", 4), ("总计", 4), (len(core), 7), (len(sup), 7), (len(core) + len(sup), 7), (total_sync_suite, 7)])
    s1_rows.append([("", 0)] * 6)
    s1_rows.append([("二、Top 15 arXiv 主分类分布", 4), ("", 4), ("", 4), ("", 4), ("", 4), ("", 4)])
    s1_rows.append([("排名", 1), ("arXiv 主分类", 1), ("Core", 1), ("Support", 1), ("合计", 1), ("占比", 1)])
    tot_all = Counter({k: cat_c[k] + cat_s[k] for k in set(cat_c) | set(cat_s)})
    total_sel = max(len(core) + len(sup), 1)
    for idx, (c, cnt) in enumerate(tot_all.most_common(15), 1):
        s1_rows.append([(idx, 9), (c, 9), (cat_c[c], 7), (cat_s[c], 7), (cnt, 7), (f"{cnt/total_sel*100:.1f}%", 9)])

    # Sheet 2: Core papers
    s2_headers = [
        "序号", "赛道", "Core 概率", "年份", "主分类", "ArXiv ID",
        "英文标题", "中文摘要精要（基于真实 Abstract）", "高尔夫 4K 视觉 / 弹道物理 / 端侧蒸馏落地价值",
        "公理验证状态", "定理数", "Lean 行数", "作者", "英文原文 Abstract",
        "arXiv 链接", "本仓 Lean 源码", "上游源码",
    ]
    s2_rows = [[(h, 1) for h in s2_headers]]
    for idx, r in enumerate(core, 1):
        slug = r["slug"]
        aid = r.get("arxiv_id") or slug.replace("arxiv-", "")
        sm = summaries.get(slug, {})
        zh_abs = sm.get("zh_summary", "")
        val_txt = sm.get("project_value", "")
        en_abs = abstracts.get(aid, "")
        arxiv_url = f"https://arxiv.org/abs/{aid}" if slug.startswith("arxiv-") else f"https://google-deepmind.github.io/formal-papers/#/paper/{slug}"
        up_url = f"https://github.com/google-deepmind/{r['repo_name']}/tree/main/{r['repo_subdir'].rstrip('/')}"
        local_cell = (
            ("本仓源码", 5, f"{args.github_fork}/tree/main/curated/papers/{r['year']}/{slug}")
            if slug in synced
            else ("见上游", 9)
        )
        base_s = 2 if idx % 2 == 0 else 0
        s2_rows.append([
            (idx, 9),
            (TRACK_ZH.get(r["track"], r["track"]), base_s),
            (round(r["p_core"], 3), 6),
            (r["year"], 9),
            (r["primary_category"], 9),
            (aid, 9),
            (r["title"], base_s),
            (zh_abs, 8),
            (val_txt, 8),
            (AXIOM_ZH.get(r["axiom_tier"], r["axiom_tier"]), 9),
            (r["theorem_count"], 7),
            (r["loc"], 7),
            (r.get("authors", ""), base_s),
            (en_abs, base_s),
            ("arXiv", 5, arxiv_url),
            local_cell,
            ("GitHub", 5, up_url),
        ])

    # Sheet 3: Support papers
    s3_headers = [
        "序号", "赛道", "Support 概率", "Core 概率", "年份", "主分类", "ArXiv ID",
        "英文标题", "中文摘要精要（基于真实 Abstract）",
        "公理验证状态", "定理数", "Lean 行数", "作者", "英文原文 Abstract",
        "arXiv 链接", "上游 Lean 源码",
    ]
    s3_rows = [[(h, 1) for h in s3_headers]]
    for idx, r in enumerate(sup, 1):
        slug = r["slug"]
        aid = r.get("arxiv_id") or slug.replace("arxiv-", "")
        sm = summaries.get(slug, {})
        zh_abs = sm.get("zh_summary", "")
        en_abs = abstracts.get(aid, "")
        arxiv_url = f"https://arxiv.org/abs/{aid}" if slug.startswith("arxiv-") else f"https://google-deepmind.github.io/formal-papers/#/paper/{slug}"
        up_url = f"https://github.com/google-deepmind/{r['repo_name']}/tree/main/{r['repo_subdir'].rstrip('/')}"
        base_s = 2 if idx % 2 == 0 else 0
        s3_rows.append([
            (idx, 9),
            (TRACK_ZH.get(r["track"], r["track"]), base_s),
            (round(r["p_support"], 3), 6),
            (round(r["p_core"], 3), 6),
            (r["year"], 9),
            (r["primary_category"], 9),
            (aid, 9),
            (r["title"], base_s),
            (zh_abs, 8),
            (AXIOM_ZH.get(r["axiom_tier"], r["axiom_tier"]), 9),
            (r["theorem_count"], 7),
            (r["loc"], 7),
            (r.get("authors", ""), base_s),
            (en_abs, base_s),
            ("arXiv", 5, arxiv_url),
            ("GitHub", 5, up_url),
        ])

    # Sheet 4: PaperLib
    s4_rows = [[(h, 1) for h in ["优先级", "PaperLib 目录", "中文学科名", "Lean 模块数", "高尔夫视觉 / 弹道物理 / 端侧蒸馏对应用途", "目录链接"]]]
    for area, zh, mods, prio, usage in PAPERLIB_GOLF_MAP:
        folder = f"PaperLib/{area}"
        s4_rows.append([
            (prio, 9), (folder, 0), (zh, 9), (mods, 7), (usage, 8),
            ("打开目录", 5, f"{args.github_fork}/tree/main/{folder}"),
        ])

    sheets = [
        ("总览看板", s1_rows, [22, 46, 15, 15, 14, 18], 0, False),
        ("核心论文_Core", s2_rows, [7, 28, 10, 8, 12, 14, 42, 48, 44, 16, 10, 11, 28, 60, 10, 12, 10], 1, True),
        ("底层支撑_Support", s3_rows, [7, 28, 11, 10, 8, 12, 14, 42, 50, 16, 10, 11, 28, 60, 10, 12], 1, True),
        ("PaperLib_高尔夫映射", s4_rows, [10, 26, 16, 14, 68, 12], 1, True),
    ]
    write_xlsx(args.output, sheets)
    print(f"Wrote Excel: {args.output} ({Path(args.output).stat().st_size:,} bytes) | Core={len(core)}, Support={len(sup)}")


if __name__ == "__main__":
    main()
