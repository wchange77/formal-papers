#!/usr/bin/env python3
"""AI MR/AR Glasses Curated Paper Pipeline for google-deepmind/formal-papers.

Incremental workflow:
  1. Fetch latest official catalog from google-deepmind.github.io/formal-papers/data/
     (or read a local JSONL via --catalog).
  2. Pre-filter candidates via Tier-A mandatory categories + Tier-B broad keyword recall.
  3. Incrementally score only NEW/unscored candidates using Ubuntu Karpo Decision 4B:
       - --backend http       (default): POST http://10.40.92.77:8009/v1/systemone
       - --backend local-cuda : direct in-process Karpo 4B on a dedicated CUDA GPU
       - --backend reuse-only : rebuild dated reports from existing curated/scores_all.jsonl
  4. Write dated snapshot curated/<YYYY-MM-DD>/ (README, TSV/JSONL, 8 track indexes,
     PaperLib relevance map, metadata.json) and update curated/README.md + CHANGELOG.md.
"""

import argparse
import datetime as dt
import importlib.machinery
import importlib.util
import json
import os
import re
import sys
import time
import urllib.error
import urllib.request
from collections import Counter, defaultdict
from pathlib import Path

BASE_DATA_URL = "https://google-deepmind.github.io/formal-papers/data"
DEFAULT_KARPO_URL = os.environ.get("KIT_KEV_URL", "http://10.40.92.77:8009").rstrip("/")
DEFAULT_CHECKPOINT = "/home/data_1/store/models/karpo-decision-4B"
DEFAULT_KIT_KARPO = "/home/zsyy/work/agent-kit/bin/kit-karpo"

TIER_A_CATS = {
    "cs.CV", "cs.RO", "cs.GR", "cs.HC", "cs.SD",
    "eess.IV", "eess.AS", "eess.SP", "eess.SY",
    "physics.optics",
    "cs.PF", "cs.DC", "cs.PL", "cs.SE", "cs.ET", "cs.NI", "cs.CG", "cs.NE",
    "cs.AI", "cs.CL", "cs.MA", "cs.DB", "cs.LG", "stat.ML",
}

BROAD_RX = re.compile(
    r"\b("
    r"slam|odometry|visual[- ]inertial|localization|localisation|pose estimation|camera|epipolar|bundle adjustment|"
    r"triangulation|homography|sfm|structure from motion|point cloud|lidar|depth estimation|stereo|disparity|"
    r"optical flow|3d reconstruction|registration|icp|se\(3\)|so\(3\)|special euclidean|special orthogonal|"
    r"rotation matr|quaternion|kalman|particle filter|sensor fusion|imu|inertial|uwb|ranging|trilateration|"
    r"perspective-n-point|pnp|essential matrix|fundamental matrix|calibration|"
    r"hand tracking|hand pose|gesture|finger|articulated|skeleton|kinematic|gaze|eye tracking|head[- ]mounted|"
    r"wearable|augmented reality|mixed reality|virtual reality|egocentric|haptic|human[- ]computer|motion capture|"
    r"body pose|human pose|tracking|"
    r"object detection|segmentation|recognition|scene understanding|scene graph|nerf|radiance field|"
    r"gaussian splat|ray tracing|rendering|mesh|voxel|signed distance|hologra|diffractive|waveguide|lens|"
    r"optics|optical|aberration|photometric|imaging|super[- ]resolution|denoising|deblurring|compressed sensing|"
    r"deconvolution|tomography|light field|display|binocular|"
    r"quantiz|pruning|distillation|neural network|transformer|attention|diffusion|convolutional|cnn|graph neural|"
    r"contrastive learning|representation learning|federated|continual learning|few[- ]shot|zero[- ]shot|"
    r"self[- ]supervised|on[- ]device|edge ai|edge computing|low[- ]rank|lora|sparse coding|compression|"
    r"inference|latency|accelerator|tinyml|backpropagation|gradient descent|sgd|adam|relu|mlp|autoencoder|"
    r"runtime|compiler|scheduling|real[- ]time|realtime|memory management|garbage collection|cache|"
    r"concurren|lock[- ]free|wait[- ]free|parallel|distributed|streaming|pipeline|throughput|deadlock|"
    r"buffer|queue|load balancing|resource allocation|power management|energy[- ]efficient|operating system|"
    r"virtual machine|wasm|webassembly|jit|gpu|fpga|hardware|embedded|rtos|synchronization|clock sync|"
    r"beamforming|acoustic|spatial audio|binaural|speech|keyword spotting|noise cancellation|echo cancellation|"
    r"source separation|direction of arrival|microphone|audio|signal processing|wavelet|filter bank|sampling|radar|"
    r"manifold optimization|riemannian|lie group|lie algebra|stiefel|grassmann|geodesic|"
    r"convex optimization|nonconvex|proximal|admm|interior[- ]point|semidefinite|sdp|"
    r"model predictive control|mpc|lqr|control barrier|lyapunov|bayesian filter|state estimation|observer|"
    r"consensus|optimal transport|wasserstein|bregman|matrix completion|tensor decomposition|"
    r"voronoi|delaunay|convex hull|spline|bezier|b[- ]spline|barycentric|graph matching|assignment problem|"
    r"wiener filter|least squares|nonlinear least|gauss[- ]newton|levenberg[- ]marquardt"
    r")\b",
    re.I,
)

TRACK_ORDER = [
    "slam_loc",
    "tracking_hci",
    "vision_3d",
    "optics_display",
    "edge_ai",
    "runtime_sys",
    "audio_signal",
    "math_control",
]

TRACK_META = {
    "slam_loc": ("SLAM 与 6DoF 定位/传感器融合", "VO/VIO、位姿估计、Bundle Adjustment、相机标定、点云配准、卡尔曼/贝叶斯滤波、SE(3)/SO(3)/四元数几何"),
    "tracking_hci": ("手部/眼动/人体追踪与 XR 交互", "手势与手部骨架追踪、运动学正逆解(IK/FK)、眼动/注视点估计、多目标追踪、可穿戴/第一视角人机交互"),
    "vision_3d": ("视觉识别、3D 感知与实时渲染", "目标检测/分割/识别、双目深度与光流、3D 重建、NeRF/3DGS/辐射场、网格与曲线、图像去噪/超分/压缩感知"),
    "optics_display": ("光学显示与计算成像", "波导/衍射光学、全息显示、波前与像差重建、光场与透镜建模、双目显示光学"),
    "edge_ai": ("端侧 AI 推理与模型压缩", "量化、剪枝、知识蒸馏、低秩/LoRA、稀疏编码、高效 Transformer/CNN/扩散模型与机器学习理论"),
    "runtime_sys": ("Runtime、实时调度与系统/编译器", "实时调度、低延迟流水线、嵌入式虚拟机/编译器、内存与缓存、无锁并发与同步、异构/边缘能效"),
    "audio_signal": ("空间音频、语音与信号处理", "麦克风阵列波束成形、声源定位(DOA)、降噪/回声消除、语音分离、双耳空间音频、小波/滤波器与采样理论"),
    "math_control": ("底层数学与控制理论支撑", "黎曼/流形优化、凸/非凸/ADMM/SDP/近端求解、MPC/LQR/Lyapunov/控制屏障函数、最优传输、矩阵/张量补全、计算几何"),
}

QUESTIONS = {
    "relevance": {
        "type": "choice",
        "instructions": (
            "Evaluate this paper for an AI MR/AR smart glasses team (SLAM, 6DoF localization/VIO, "
            "hand/eye/head tracking, visual recognition & 3D perception/rendering, optics/waveguides, "
            "on-device AI/compression, real-time runtime/compiler/scheduling, spatial audio). Pick the relevance tier."
        ),
        "criteria": {
            "core": (
                "Directly useful for AI MR/AR glasses algorithms or systems: SLAM, VIO/odometry, localization, "
                "6DoF pose, epipolar/bundle adjustment, calibration, point cloud registration, quaternion/SE(3)/SO(3), "
                "Kalman/particle filter & sensor fusion, hand/eye/gaze/body/object tracking, kinematics/IK, XR HCI, "
                "detection/segmentation/recognition, depth/stereo/optical flow, 3D reconstruction/NeRF/3DGS/rendering/mesh, "
                "waveguide/holographic/aberration optics, on-device AI/quantization/pruning/distillation/fast inference, "
                "real-time runtime/scheduling/concurrency/compilers/embedded/low-latency systems, spatial audio/beamforming/DOA/denoising."
            ),
            "support": (
                "Important mathematical, statistical, signal-processing, control, or ML building block supporting XR/AI glasses "
                "(Riemannian/manifold/convex/nonconvex/ADMM/SDP/proximal optimization, MPC/LQR/Lyapunov/CBF control, "
                "state estimation/observers, compressed sensing/imaging inverse problems, optimal transport/Wasserstein, "
                "matrix/tensor completion, Voronoi/Delaunay/splines, neural/transformer/diffusion optimization or theory)."
            ),
            "irrelevant": (
                "Unrelated pure math (number theory, abstract algebra, algebraic topology, combinatorics, logic/set theory), "
                "quantum/astrophysics/HEP, finance/economics, biology/medicine, social/political/grid/datacenter topics "
                "with no practical link to AI MR/AR glasses."
            ),
        },
    },
    "track": {
        "type": "choice",
        "instructions": "Pick the single closest AI MR/AR glasses domain track for this paper.",
        "criteria": {
            "slam_loc": "SLAM, localization, VIO/odometry, 6DoF pose, camera calibration, sensor fusion, Kalman/Bayesian filtering, SE(3)/SO(3)/quaternion.",
            "tracking_hci": "Hand/finger/eye/gaze/head/body tracking, articulated kinematics/IK, gesture, multi-object tracking, XR/wearable HCI.",
            "vision_3d": "Visual recognition/detection/segmentation, depth/stereo/optical flow, 3D reconstruction/NeRF/3DGS/rendering/mesh, image restoration/compression/tomography.",
            "optics_display": "Waveguides, diffractive/holographic optics, wavefront/aberration reconstruction, lenses, light fields, display optics.",
            "edge_ai": "On-device AI/ML, quantization, pruning, distillation, low-rank/LoRA, sparse coding, efficient transformers/CNNs/diffusion, ML theory.",
            "runtime_sys": "Runtime, real-time scheduling, low-latency pipelines, compilers/PL/verification, memory/cache, concurrency/lock-free, embedded/edge systems, power.",
            "audio_signal": "Spatial audio, beamforming, DOA, speech/audio, noise/echo cancellation, source separation, signal processing/wavelets/sampling.",
            "math_control": "Foundational math & control: manifold/convex/nonconvex/ADMM/SDP optimization, MPC/LQR/Lyapunov/CBF, optimal transport, matrix/tensor recovery, computational geometry.",
        },
    },
}

PAPERLIB_XR_MAP = [
    ("Optimization", "优化理论", 3446, "核心", "Bundle Adjustment、姿态图优化、凸/非凸/近端/锥优化、稀疏与鲁棒优化"),
    ("Geometry", "几何学", 5079, "核心", "欧氏/度量/黎曼/射影几何、多面体与凸几何、SO(3)/SE(3) 与空间变换"),
    ("NumericalAnalysis", "数值分析", 2218, "核心", "非线性最小二乘、稀疏矩阵求解、数值积分、插值与误差界"),
    ("LinearAlgebra", "线性代数", 1902, "核心", "SVD/QR/特征值分解、正定矩阵、张量与低秩分解（SLAM/AI 推理基础）"),
    ("Probability", "概率论", 7808, "核心", "卡尔曼/粒子滤波理论基础、高斯过程、集中不等式、马尔可夫与随机过程"),
    ("Analysis", "分析学", 18941, "核心", "傅里叶/调和分析（信号与光学）、凸分析、变分法、矩阵分析、ODE/PDE"),
    ("InformationTheory", "信息论", 1789, "高相关", "率失真理论、视觉/音频压缩、传感器融合信息界与信道编码"),
    ("Statistics", "统计学", 1227, "高相关", "鲁棒估计、外点剔除(RANSAC 理论基础)、高维统计与泛化误差界"),
    ("Dynamics", "动力系统", 2772, "高相关", "运动学/惯性轨迹稳定性、控制与状态演化、平滑流形动力学"),
    ("Computability", "可计算性理论", 1523, "支撑", "形式验证、自动机、复杂度与 Runtime/编译器语义基础"),
    ("Topology", "拓扑学", 2043, "支撑", "流形拓扑、网格与形状连续性、持久同调/形状匹配基础"),
    ("MeasureTheory", "测度论", 1173, "支撑", "最优传输(Wasserstein)、概率测度与积分严格化基础"),
    ("GroupTheory", "群论", 2278, "支撑", "李群/对称群与三维刚体变换群基础"),
    ("Data", "基础数据结构", 201, "支撑", "图/树/空间索引等形式化数据结构基础"),
]


def fetch_remote_catalog():
    req = urllib.request.Request(f"{BASE_DATA_URL}/manifest.json", headers={"User-Agent": "formal-papers-xr-updater/1.0"})
    with urllib.request.urlopen(req, timeout=60) as r:
        manifest = json.loads(r.read().decode("utf-8"))
    n_shards = int(manifest["buckets"]["catalog_shards"])
    records = []
    for i in range(n_shards):
        url = f"{BASE_DATA_URL}/catalog/c_{i}.json"
        sreq = urllib.request.Request(url, headers={"User-Agent": "formal-papers-xr-updater/1.0"})
        with urllib.request.urlopen(sreq, timeout=60) as sr:
            records.extend(json.loads(sr.read().decode("utf-8")))
    return manifest, records


def load_local_catalog(path):
    records = [json.loads(line) for line in Path(path).read_text(encoding="utf-8").splitlines() if line.strip()]
    manifest = {
        "built_at": "2026-12-06T09:29:09Z",
        "pinned_tag": "v4.36.0",
        "toolchain": "leanprover/lean4:v4.36.0",
        "paper_count": len(records),
    }
    return manifest, records


def prefilter_candidates(records):
    cands = []
    for r in records:
        in_a = r["primary_category"] in TIER_A_CATS
        in_b = bool(BROAD_RX.search(r["title"]))
        if in_a or in_b:
            cands.append((r, "A" if in_a else "B"))
    return cands


def make_http_scorer(karpo_url, timeout=90):
    opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))

    def score_one(state):
        body = json.dumps({"state": state, "questions": QUESTIONS}).encode("utf-8")
        last_err = None
        for attempt in range(2):
            try:
                req = urllib.request.Request(
                    f"{karpo_url}/v1/systemone",
                    data=body,
                    headers={"Content-Type": "application/json"},
                )
                with opener.open(req, timeout=timeout) as resp:
                    return json.loads(resp.read().decode("utf-8"))
            except (urllib.error.URLError, OSError, TimeoutError) as e:
                last_err = e
                if attempt == 0:
                    time.sleep(2)
        raise RuntimeError(f"Karpo HTTP call failed ({karpo_url}): {last_err}")

    return score_one


def make_local_cuda_scorer(checkpoint, kit_karpo_path):
    os.environ.setdefault("HF_HUB_OFFLINE", "1")
    spec = importlib.util.spec_from_loader(
        "kit_karpo",
        importlib.machinery.SourceFileLoader("kit_karpo", kit_karpo_path),
    )
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    decide_fn, info = mod.load_engine(checkpoint, device="cuda")
    print(f"Loaded local Karpo engine: {info}", flush=True)

    def score_one(state):
        return decide_fn({"state": state, "questions": QUESTIONS})

    return score_one


def paper_links(r, synced_set, papers_rel="../../papers"):
    slug = r["slug"]
    repo = r["repo_name"]
    sub = r["repo_subdir"].rstrip("/")
    gh_url = f"https://github.com/google-deepmind/{repo}/tree/main/{sub}"
    site_url = f"https://google-deepmind.github.io/formal-papers/#/paper/{slug}"
    parts = [f"[官网]({site_url})", f"[上游源码]({gh_url})"]
    if slug.startswith("arxiv-"):
        aid = r["arxiv_id"]
        parts.insert(0, f"[arXiv](https://arxiv.org/abs/{aid})")
    if slug in synced_set:
        parts.append(f"[本仓源码]({papers_rel}/{r['year']}/{slug}/)")
    return " · ".join(parts)


def escape_md(s):
    return s.replace("|", "\\|").replace("\n", " ").strip()


def write_tsv(path, rows):
    cols = [
        "slug", "tier", "track", "p_core", "p_support", "p_irrelevant", "track_prob",
        "primary_category", "year", "repo_name", "repo_subdir",
        "theorem_count", "loc", "lean_files", "axiom_tier", "title",
    ]
    with Path(path).open("w", encoding="utf-8") as f:
        f.write("\t".join(cols) + "\n")
        for r in rows:
            vals = [str(r.get(c, "")).replace("\t", " ").replace("\n", " ") for c in cols]
            f.write("\t".join(vals) + "\n")


def write_jsonl(path, rows):
    with Path(path).open("w", encoding="utf-8") as f:
        for r in rows:
            f.write(json.dumps(r, ensure_ascii=False) + "\n")


def build_outputs(repo_root, date_str, manifest, records, scores_by_slug, scorer_label, core_threshold=0.15):
    curated_dir = Path(repo_root) / "curated"
    snap_dir = curated_dir / date_str
    track_dir = snap_dir / "by_track"
    track_dir.mkdir(parents=True, exist_ok=True)

    # Detect already-synced local paper folders
    papers_root = curated_dir / "papers"
    synced_set = set()
    if papers_root.exists():
        for year_d in papers_root.iterdir():
            if year_d.is_dir():
                for p_d in year_d.iterdir():
                    if p_d.is_dir():
                        synced_set.add(p_d.name)

    # Find previous dated snapshot for delta comparison
    prev_dates = sorted(
        d.name for d in curated_dir.iterdir()
        if d.is_dir() and re.fullmatch(r"\d{4}-\d{2}-\d{2}", d.name) and d.name < date_str
    )
    prev_core_slugs, prev_sup_slugs = set(), set()
    prev_date = prev_dates[-1] if prev_dates else None
    if prev_date:
        pc = curated_dir / prev_date / "core_papers.jsonl"
        ps = curated_dir / prev_date / "support_papers.jsonl"
        if pc.exists():
            prev_core_slugs = {json.loads(l)["slug"] for l in pc.read_text(encoding="utf-8").splitlines() if l.strip()}
        if ps.exists():
            prev_sup_slugs = {json.loads(l)["slug"] for l in ps.read_text(encoding="utf-8").splitlines() if l.strip()}

    rec_by_slug = {r["slug"]: r for r in records}
    core_rows, support_rows = [], []
    irrelevant_count = 0

    for slug, sc in scores_by_slug.items():
        if slug not in rec_by_slug:
            continue
        r = rec_by_slug[slug]
        raw_tier = sc["tier"]
        eff_tier = "core" if (raw_tier == "core" or (raw_tier == "support" and sc["p_core"] >= core_threshold)) else raw_tier
        merged = {
            **r,
            "tier": eff_tier,
            "karpo_raw_tier": raw_tier,
            "track": sc["track"],
            "p_core": sc["p_core"],
            "p_support": sc["p_support"],
            "p_irrelevant": sc["p_irrelevant"],
            "rel_conf": sc.get("rel_conf", 0.0),
            "track_prob": sc.get("track_prob", 0.0),
            "scored_at": sc.get("scored_at", date_str),
        }
        if eff_tier == "core":
            core_rows.append(merged)
        elif eff_tier == "support":
            support_rows.append(merged)
        else:
            irrelevant_count += 1

    core_rows.sort(key=lambda x: (-x["p_core"], -x["year"], x["slug"]))
    support_rows.sort(key=lambda x: (-x["p_support"], -x["p_core"], -x["year"], x["slug"]))

    write_jsonl(snap_dir / "core_papers.jsonl", core_rows)
    write_tsv(snap_dir / "core_papers.tsv", core_rows)
    write_jsonl(snap_dir / "support_papers.jsonl", support_rows)
    write_tsv(snap_dir / "support_papers.tsv", support_rows)

    new_core = [r for r in core_rows if r["slug"] not in prev_core_slugs] if prev_date else core_rows
    new_sup = [r for r in support_rows if r["slug"] not in prev_sup_slugs] if prev_date else support_rows

    # Per-track breakdown
    by_track_core = defaultdict(list)
    by_track_sup = defaultdict(list)
    for r in core_rows:
        by_track_core[r["track"]].append(r)
    for r in support_rows:
        by_track_sup[r["track"]].append(r)

    for trk in TRACK_ORDER:
        zh_name, desc = TRACK_META[trk]
        c_list = by_track_core[trk]
        s_list = by_track_sup[trk]
        md = [
            f"# {zh_name}（`{trk}`）",
            "",
            f"- **快照日期**：`{date_str}`",
            f"- **覆盖范围**：{desc}",
            f"- **收录数量**：核心直接相关 **{len(c_list)} 篇** ｜ 底层数学/算法支撑 **{len(s_list)} 篇** ｜ 合计 **{len(c_list) + len(s_list)} 篇**",
            f"- **返回总览**：[本期总览 README](../README.md)",
            "",
            f"## 一、核心直接相关（Core，共 {len(c_list)} 篇）",
            "",
        ]
        if c_list:
            md.append("| # | 置信度 `p_core` | 年份 | 主分类 | 论文标题 | 定理数 / LOC | 链接 |")
            md.append("|---:|---:|---:|---|---|---:|---|")
            for i, r in enumerate(c_list, 1):
                md.append(
                    f"| {i} | {r['p_core']:.3f} | {r['year']} | `{r['primary_category']}` | "
                    f"{escape_md(r['title'])} | {r['theorem_count']:,} / {r['loc']:,} | {paper_links(r, synced_set)} |"
                )
        else:
            md.append("_本期暂无该赛道核心论文。_")
        md.append("")
        md.append(f"## 二、底层数学与算法支撑（Support，共 {len(s_list)} 篇）")
        md.append("")
        if s_list:
            md.append("| # | `p_support` / `p_core` | 年份 | 主分类 | 论文标题 | 定理数 / LOC | 链接 |")
            md.append("|---:|---:|---:|---|---|---:|---|")
            for i, r in enumerate(s_list, 1):
                md.append(
                    f"| {i} | {r['p_support']:.3f} / {r['p_core']:.3f} | {r['year']} | `{r['primary_category']}` | "
                    f"{escape_md(r['title'])} | {r['theorem_count']:,} / {r['loc']:,} | {paper_links(r, synced_set)} |"
                )
        else:
            md.append("_本期暂无该赛道支撑论文。_")
        (track_dir / f"{trk}.md").write_text("\n".join(md) + "\n", encoding="utf-8")

    # PaperLib relevance map
    pl_md = [
        f"# PaperLib 与 AI MR/AR 眼镜相关核心模块映射（{date_str}）",
        "",
        "本仓库（Fork 自 `google-deepmind/formal-papers`）根目录下的 `PaperLib/` 包含 **30 个数学/理论主题目录（84,032 个 Lean 模块）**。",
        "下表筛选出与 AI MR/AR 眼镜（SLAM、定位、手部/眼动追踪、3D 视觉、光学、端侧 AI、Runtime、空间音频）最相关的 **14 个 PaperLib 主题目录**：",
        "",
        "| 优先级 | PaperLib 目录 | 中文对应 | 模块数 | 与 AI MR/AR 眼镜的对应用途 |",
        "|---|---|---|---:|---|",
    ]
    for area, zh, mods, prio, usage in PAPERLIB_XR_MAP:
        pl_md.append(f"| {prio} | [`PaperLib/{area}`](../../PaperLib/{area}) | {zh} | {mods:,} | {usage} |")
    pl_md.extend([
        "",
        "### 快速检索命令（本仓库自带工具）",
        "```bash",
        "python3 scripts/search_paper_lib.py --topics Optimization",
        "python3 scripts/search_paper_lib.py --topics Geometry",
        "python3 scripts/search_paper_lib.py --topics NumericalAnalysis",
        "```",
    ])
    (snap_dir / "paperlib_relevant.md").write_text("\n".join(pl_md) + "\n", encoding="utf-8")

    # Category summary across selected papers
    core_cats = Counter(r["primary_category"] for r in core_rows)
    sup_cats = Counter(r["primary_category"] for r in support_rows)
    all_sel_cats = Counter({c: core_cats[c] + sup_cats[c] for c in set(core_cats) | set(sup_cats)})

    # Snapshot README.md
    snap_md = [
        f"# AI MR/AR 眼镜相关形式化论文精选快照（{date_str}）",
        "",
        f"> **筛选日期**：`{date_str}`  ",
        f"> **上游目录快照**：`{manifest.get('built_at', 'unknown')}`（`pinned_tag: {manifest.get('pinned_tag', 'unknown')}`，全库共 **{len(records):,} 篇**）  ",
        f"> **决策筛选引擎**：`{scorer_label}`（一阶段高召回预筛 **{len(scores_by_slug):,} 篇** → 二阶段 Karpo Decision 4B 逐篇概率打分；`Core` 判定口径：非无关且 `p_core >= {core_threshold:.2f}` 或 `argmax=core`，其余 `support` 归入底层支撑）  ",
        f"> **本仓已同步核心论文源码**：**{len(synced_set):,} 篇**（位于 [`curated/papers/`](../papers/)）",
        "",
        "## 一、本期收录总览",
        "",
        "| 分级 | 篇数 | 占全库比例 | 较上期新增 | 数据文件 |",
        "|---|---:|---:|---:|---|",
        f"| **核心直接相关（Core）** | **{len(core_rows):,}** | {len(core_rows)/len(records)*100:.2f}% | +{len(new_core):,} | [`core_papers.tsv`](core_papers.tsv) · [`core_papers.jsonl`](core_papers.jsonl) |",
        f"| **底层数学与算法支撑（Support）** | **{len(support_rows):,}** | {len(support_rows)/len(records)*100:.2f}% | +{len(new_sup):,} | [`support_papers.tsv`](support_papers.tsv) · [`support_papers.jsonl`](support_papers.jsonl) |",
        f"| **合计收录（Core + Support）** | **{len(core_rows)+len(support_rows):,}** | {(len(core_rows)+len(support_rows))/len(records)*100:.2f}% | +{len(new_core)+len(new_sup):,} | — |",
        f"| 候选池淘汰（Irrelevant） | {irrelevant_count:,} | {irrelevant_count/len(records)*100:.2f}% | — | 缓存于 `curated/scores_all.jsonl` |",
        "",
        "## 二、按 8 大工程赛道分布",
        "",
        "| 赛道 | 覆盖范围 | Core 篇数 | Support 篇数 | 合计 | 详细清单 |",
        "|---|---|---:|---:|---:|---|",
    ]
    for trk in TRACK_ORDER:
        zh, desc = TRACK_META[trk]
        cc, sc_n = len(by_track_core[trk]), len(by_track_sup[trk])
        snap_md.append(f"| **{zh}** (`{trk}`) | {desc} | {cc:,} | {sc_n:,} | **{cc+sc_n:,}** | [查看清单](by_track/{trk}.md) |")
    snap_md.append("")
    snap_md.append("## 三、按 arXiv 学科分布（Top 20，含数学/计算机/电子工程/物理光学/统计）")
    snap_md.append("")
    snap_md.append("| 排名 | arXiv 主分类 | Core 篇数 | Support 篇数 | 合计 |")
    snap_md.append("|---:|---|---:|---:|---:|")
    for idx, (cat, tot) in enumerate(all_sel_cats.most_common(20), 1):
        snap_md.append(f"| {idx} | `{cat}` | {core_cats[cat]:,} | {sup_cats[cat]:,} | **{tot:,}** |")
    snap_md.append("")
    snap_md.append("## 四、各赛道高分精选样例（每赛道 Top 5 Core）")
    snap_md.append("")
    for trk in TRACK_ORDER:
        zh, _ = TRACK_META[trk]
        top5 = by_track_core[trk][:5]
        if not top5:
            continue
        snap_md.append(f"### {zh}（`{trk}`）")
        for r in top5:
            snap_md.append(
                f"- **[{r['p_core']:.3f}]** `{r['primary_category']}` ({r['year']}) {escape_md(r['title'])} — {paper_links(r, synced_set, papers_rel='../papers')}"
            )
        snap_md.append("")
    snap_md.append("## 五、PaperLib 公共基础库映射")
    snap_md.append("")
    snap_md.append("详见 [paperlib_relevant.md](paperlib_relevant.md)（精选 14 个与 XR/AI 眼镜最相关的 `PaperLib/` 主题目录）。")
    (snap_dir / "README.md").write_text("\n".join(snap_md) + "\n", encoding="utf-8")

    # Metadata JSON
    meta = {
        "snapshot_date": date_str,
        "generated_at_utc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "upstream_manifest": {
            "built_at": manifest.get("built_at"),
            "pinned_tag": manifest.get("pinned_tag"),
            "toolchain": manifest.get("toolchain"),
            "total_catalog_papers": len(records),
        },
        "scorer": scorer_label,
        "core_threshold": core_threshold,
        "candidate_pool_size": len(scores_by_slug),
        "counts": {
            "core": len(core_rows),
            "support": len(support_rows),
            "total_selected": len(core_rows) + len(support_rows),
            "irrelevant_in_pool": irrelevant_count,
            "synced_core_source_dirs": len(synced_set),
            "delta_new_core": len(new_core),
            "delta_new_support": len(new_sup),
        },
        "by_track": {
            t: {"core": len(by_track_core[t]), "support": len(by_track_sup[t])}
            for t in TRACK_ORDER
        },
        "previous_snapshot": prev_date,
    }
    (snap_dir / "metadata.json").write_text(json.dumps(meta, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

    # Update curated/README.md and curated/CHANGELOG.md
    all_dates = sorted(
        (d.name for d in curated_dir.iterdir() if d.is_dir() and re.fullmatch(r"\d{4}-\d{2}-\d{2}", d.name)),
        reverse=True,
    )
    history_lines = [
        "| 快照日期 | 上游目录时间 | 全库篇数 | Core（核心） | Support（支撑） | 已同步核心源码 | 查看 |",
        "|---|---|---:|---:|---:|---:|---|",
    ]
    for d in all_dates:
        mp = curated_dir / d / "metadata.json"
        if mp.exists():
            m = json.loads(mp.read_text(encoding="utf-8"))
            c_info = m["counts"]
            u_info = m["upstream_manifest"]
            history_lines.append(
                f"| `{d}` | `{u_info.get('built_at', '-')}` | {u_info.get('total_catalog_papers', 0):,} | "
                f"**{c_info.get('core', 0):,}** | {c_info.get('support', 0):,} | {c_info.get('synced_core_source_dirs', 0):,} | "
                f"[本期报告]({d}/README.md) |"
            )

    root_md = [
        "# AI MR/AR 眼镜形式化论文精选库（Curated Formal Papers for XR & AI Glasses）",
        "",
        "本目录维护面向 **AI MR/AR 智能眼镜研发**（SLAM / 6DoF 定位 / 手部与眼动追踪 / 3D 视觉识别与渲染 / 光学显示 / 端侧 AI 压缩 / 实时 Runtime 与系统调度 / 空间音频 / 底层数学与控制理论）的 Lean 4 形式化论文精选归档，所有论文均从 Google DeepMind [formal-papers](https://github.com/google-deepmind/formal-papers) 体系中经 **Karpo Decision 4B 决策模型**逐篇打分筛选。",
        "",
        f"- **最新一期快照**：[`{date_str}`]({date_str}/README.md)（Core **{len(core_rows):,} 篇** + Support **{len(support_rows):,} 篇**，已同步 **{len(synced_set):,} 篇**核心 Lean 源码到 [`curated/papers/`](papers/)）",
        "- **PaperLib 相关基础库映射**：[`paperlib_relevant.md`](" + f"{date_str}/paperlib_relevant.md)",
        "",
        "## 版本与日期历史",
        "",
        *history_lines,
        "",
        "## 后续如何一键增量更新",
        "",
        "仓库内置完整增量更新流程，后续官方新增论文或你想按新日期刷新时，只需运行：",
        "",
        "```bash",
        "# 1. 先同步上游 PaperLib 更新（可选）",
        "git fetch upstream && git merge upstream/main",
        "",
        "# 2. 拉取最新官方目录，仅对「上次之后新增的论文」调用 Ubuntu 8009 决策模型（Karpo 4B）增量打分，并生成新日期目录",
        "python3 curated/scripts/update_curated.py --backend http --karpo-url http://10.40.92.77:8009",
        "",
        "# （若 8009 因训练避让暂停，也可在空闲 GPU 上直接本地推理，例如 GPU 0）",
        "# CUDA_VISIBLE_DEVICES=0 /home/zsyy/agent-tools/kev/.venv/bin/python3 \\",
        "#   curated/scripts/update_curated.py --backend local-cuda",
        "",
        "# 3. 将新增的 Core 核心论文 Lean 源码从各 formal-papers-YYYY 年份仓增量同步进 curated/papers/",
        "python3 curated/scripts/sync_core_papers.py --date $(date +%F)",
        "",
        "# 4. 刷新本地源码链接并推送",
        "python3 curated/scripts/update_curated.py --backend reuse-only --date $(date +%F)",
        "git add curated/ && git commit -m \"curated: update $(date +%F)\" && git push",
        "```",
        "",
        "## 目录结构",
        "",
        "```text",
        "curated/",
        "├── README.md                  # 本总览与历史索引",
        "├── scores_all.jsonl           # 累计决策打分缓存（增量更新自动跳过已评分论文）",
        "├── scripts/",
        "│   ├── update_curated.py      # 拉取最新目录 + Karpo 4B 增量打分 + 生成日期快照",
        "│   └── sync_core_papers.py    # 按年份仓 sparse-checkout 同步核心论文 Lean 源码",
        "├── papers/                    # 已同步进仓的核心论文 Lean 源码（按年份/slug 组织）",
        "│   ├── SYNC_MANIFEST.json     # 每篇同步来源、年份仓提交 SHA 与同步日期",
        "│   └── <year>/<slug>/         # 单篇独立 Lean 4 包（README.md, formalization.yaml, Papers/...）",
        f"└── {date_str}/                # 按日期归档的精选快照",
        "    ├── README.md              # 本期统计看板与精选样例",
        "    ├── metadata.json          # 本期元数据与增量变化",
        "    ├── core_papers.tsv/jsonl  # 核心直接相关完整列表",
        "    ├── support_papers.tsv/jsonl # 底层数学与算法支撑完整列表",
        "    ├── paperlib_relevant.md   # PaperLib 30 主题中的 XR/AI 眼镜相关映射",
        "    └── by_track/*.md          # 8 个细分工程赛道导航页",
        "```",
    ]
    (curated_dir / "README.md").write_text("\n".join(root_md) + "\n", encoding="utf-8")
    return meta


def main():
    ap = argparse.ArgumentParser(description="Update AI MR/AR glasses curated formal-papers snapshot")
    ap.add_argument("--repo-root", default=str(Path(__file__).resolve().parents[2]))
    ap.add_argument("--date", default=dt.date.today().strftime("%Y-%m-%d"))
    ap.add_argument("--catalog", default="", help="Local catalog JSONL (omit to fetch latest from GitHub Pages)")
    ap.add_argument("--import-scores", default="", help="Optional existing JSONL scores file to merge into curated/scores_all.jsonl")
    ap.add_argument("--backend", choices=["http", "local-cuda", "reuse-only"], default="http")
    ap.add_argument("--karpo-url", default=DEFAULT_KARPO_URL)
    ap.add_argument("--checkpoint", default=DEFAULT_CHECKPOINT)
    ap.add_argument("--kit-karpo", default=DEFAULT_KIT_KARPO)
    ap.add_argument("--core-threshold", type=float, default=0.15, help="Promote non-irrelevant papers with p_core >= threshold to Core")
    args = ap.parse_args()

    repo_root = Path(args.repo_root)
    curated_dir = repo_root / "curated"
    curated_dir.mkdir(parents=True, exist_ok=True)
    scores_cache_path = curated_dir / "scores_all.jsonl"

    if args.catalog:
        manifest, records = load_local_catalog(args.catalog)
    else:
        print("Fetching latest catalog from google-deepmind.github.io/formal-papers/data/ ...", flush=True)
        manifest, records = fetch_remote_catalog()
    print(f"Catalog loaded: {len(records):,} papers (built_at={manifest.get('built_at')})", flush=True)

    scores_by_slug = {}
    for p in [scores_cache_path, Path(args.import_scores) if args.import_scores else None]:
        if p and p.exists():
            for line in p.read_text(encoding="utf-8").splitlines():
                if line.strip():
                    obj = json.loads(line)
                    obj.setdefault("scored_at", args.date)
                    scores_by_slug[obj["slug"]] = obj

    cands = prefilter_candidates(records)
    to_score = [(r, src) for r, src in cands if r["slug"] not in scores_by_slug]
    print(f"Pre-filtered candidates: {len(cands):,} | Cached: {len(cands)-len(to_score):,} | To score: {len(to_score):,}", flush=True)

    scorer_label = "Karpo Decision 4B (ubuntu Qwen3.5-4B)"
    if to_score and args.backend != "reuse-only":
        if args.backend == "http":
            score_fn = make_http_scorer(args.karpo_url)
            scorer_label = f"Karpo Decision 4B HTTP ({args.karpo_url})"
        else:
            score_fn = make_local_cuda_scorer(args.checkpoint, args.kit_karpo)
            scorer_label = "Karpo Decision 4B local-cuda (ubuntu RTX 4090)"
        t0 = time.perf_counter()
        with scores_cache_path.open("a", encoding="utf-8") as fout:
            for idx, (r, _) in enumerate(to_score, 1):
                state = (
                    f"Paper ID: {r['slug']}\n"
                    f"Primary Category: {r['primary_category']}\n"
                    f"Year: {r['year']}\n"
                    f"Title: {r['title']}"
                )
                res = score_fn(state)
                ans = res["answers"]
                rel, trk = ans["relevance"], ans["track"]
                row = {
                    "slug": r["slug"],
                    "cat": r["primary_category"],
                    "year": r["year"],
                    "title": r["title"],
                    "tier": rel["choice"],
                    "p_core": round(rel["probabilities"]["core"], 4),
                    "p_support": round(rel["probabilities"]["support"], 4),
                    "p_irrelevant": round(rel["probabilities"]["irrelevant"], 4),
                    "rel_conf": round(rel["confidence"], 4),
                    "track": trk["choice"],
                    "track_prob": round(trk["probabilities"][trk["choice"]], 4),
                    "scored_at": args.date,
                }
                scores_by_slug[r["slug"]] = row
                fout.write(json.dumps(row, ensure_ascii=False) + "\n")
                if idx % 100 == 0:
                    fout.flush()
                    el = time.perf_counter() - t0
                    print(f"Scored {idx}/{len(to_score)} ({idx/el:.1f}/s)", flush=True)

    # Persist deduplicated cache cleanly
    with scores_cache_path.open("w", encoding="utf-8") as fout:
        for slug in sorted(scores_by_slug):
            fout.write(json.dumps(scores_by_slug[slug], ensure_ascii=False) + "\n")

    meta = build_outputs(repo_root, args.date, manifest, records, scores_by_slug, scorer_label, core_threshold=args.core_threshold)
    print("Snapshot built:", json.dumps(meta["counts"], ensure_ascii=False), flush=True)


if __name__ == "__main__":
    main()
