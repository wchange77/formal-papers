#!/usr/bin/env python3
"""Golf Vision, Ballistic Physics & Edge Distillation Curated Paper Pipeline
for google-deepmind/formal-papers.

Third curation engine alongside:
  - Engine 1: XR/AR Glasses (`curated/scripts/update_curated.py`)
  - Engine 2: Bridge / Casting / Workstation Systems (`curated/scripts/update_bridge_cast.py`)

Covers 6 core engineering tracks for next-gen 4K decoupled golf ball detection,
continual distillation, aerodynamic ballistic trajectory fitting, monocular 3D
ranging, selective abstention under course/lighting shift, and mobile/edge deployment:
  1. tiny_obj_inv         : Tiny high-speed motion-blurred object detection, inverse problems & sparse recovery
  2. continual_distill    : Continual learning, gradient conflict, orthogonal gradient projection (SGP) & anti-forgetting distillation
  3. robust_ode_ballistics: Outlier-robust geometric perception (GNC/IRLS), aerodynamic/ballistic ODE identifiability & numerical integration
  4. monocular_3d_geom    : Monocular 3D geometry, camera calibration, homography/PnP & depth/ranging
  5. conformal_selective  : Conformal prediction under covariate shift, uncertainty calibration & selective abstention/risk control
  6. edge_quant_ctrl      : Edge quantization, lightweight neural operators, Lipschitz/robustness bounds & real-time control guarantees
"""

import argparse
import datetime as dt
import importlib.machinery
import importlib.util
import json
import os
import re
import time
import urllib.error
import urllib.request
from collections import Counter, defaultdict
from pathlib import Path

BASE_DATA_URL = "https://google-deepmind.github.io/formal-papers/data"
DEFAULT_KARPO_URL = os.environ.get("KIT_KEV_URL", "http://127.0.0.1:8009").rstrip("/")
DEFAULT_CHECKPOINT = os.environ.get("KARPO_CHECKPOINT", "./models/karpo-decision-4B")
DEFAULT_KIT_KARPO = os.environ.get("KIT_KARPO_BIN", "kit-karpo")

TIER_A_CATS = {
    "cs.CV", "cs.RO", "cs.LG", "stat.ML", "stat.ME", "stat.AP", "stat.CO",
    "eess.IV", "eess.SP", "eess.SY", "physics.flu-dyn", "physics.class-ph",
    "physics.optics", "physics.comp-ph", "physics.data-an", "cs.NE", "cs.GR", "cs.AI", "cs.CG",
}

EXCLUDE_TIER_B_PREFIXES = (
    "hep-", "gr-qc", "nucl-", "astro-ph", "quant-ph", "cond-mat", "q-bio", "q-fin",
    "math.QA", "math.NT", "math.AG", "math.KT", "math.AT", "math.SG", "math.RT",
    "math.GR", "math.AC", "math.LO", "math.RA", "math.CV", "math.CT", "math.GN", "math.GT",
)

BROAD_RX = re.compile(
    r"\b(?:"
    # 1. Tiny/fast blurred object detection, inverse problems, sparse recovery
    r"small object\w*|tiny object\w*|motion blur\w*|deblur\w*|super[- ]resolution|denoising|deconvolution|inpainting|"
    r"inverse problem\w*|ill-posed|sparse recovery|compressed sensing|compressive sensing|l1 minimization|lasso|basis pursuit|"
    r"phase retrieval|blind deconvolution|background subtraction|foreground|moving target\w*|target detection|"
    r"event camera\w*|high-speed|multi-object|object detection|segmentation|heatmap\w*|keypoint\w*|optical flow|"
    r"signal recovery|sampling theorem|wavelet\w*|sparse coding|sparsity|tikhonov|total variation|proximal|admm|"
    r"subspace projection|matrix completion|tensor completion|low-rank recovery|radar|lidar|"
    # 2. Continual learning, gradient conflict, orthogonal gradient projection, distillation
    r"continual learning|continual|lifelong learning|catastrophic forgetting|forgetting|knowledge distillation|distill\w*|"
    r"gradient projection|orthogonal projection|projected gradient|gradient conflict\w*|multi-task|multitask|multi-objective|"
    r"pareto|domain adaptation|transfer learning|fine-tuning|finetuning|adapter\w*|lora|low-rank adaptation|"
    r"plasticity|replay|rehearsal|feature alignment|representation learning|meta-learning|self-distillation|teacher-student|"
    r"pseudo-label\w*|semi-supervised|incremental learning|online learning|"
    # 3. Outlier-robust geometry (GNC/IRLS), aerodynamic ballistic ODE identifiability & numerical integration
    r"outlier\w*|robust estimation|robust regression|m-estimat\w*|irls|iteratively reweighted|graduated non-convex\w*|gnc|"
    r"ransac|huber|tukey|cauchy|trimmed|breakdown point|corrupted|adversarial corruption|heavy-tailed|"
    r"ballistic\w*|projectile\w*|aerodynamic\w*|drag|magnus|trajectory|trajectories|parabol\w*|flight|free-fall|"
    r"identifiab\w*|parameter estimation|system identification|ordinary differential equation\w*|ode|odes|dae|"
    r"runge-kutta|rk4|symplectic|numerical integration|stiff|initial value problem|boundary value problem|bvp|ivp|"
    r"nonlinear least squares|gauss-newton|levenberg-marquardt|shooting method|collocation|hybrid dynamical|impact|bounce|"
    r"spline\w*|bezier|hermite|curve fitting|polynomial fitting|tracking|kalman|smoother|"
    # 4. Monocular 3D geometry, camera calibration, depth & ranging
    r"monocular|camera|homography|epipolar|projective geometry|perspective-n-point|pnp|"
    r"fundamental matrix|essential matrix|triangulation|bundle adjustment|structure from motion|sfm|depth estimation|"
    r"ranging|distance estimation|3d reconstruction|pose estimation|visual odometry|slam|stereo|disparity|vanishing point|"
    r"reprojection|pinhole|extrinsic|intrinsic|se\(3\)|so\(3\)|quaternion\w*|rotation matr\w*|point cloud|registration|icp|"
    # 5. Conformal prediction under covariate shift, uncertainty calibration, selective abstention
    r"conformal|exchangeab\w*|covariate shift|distribution shift|domain shift|calibrat\w*|ece|brier|"
    r"uncertainty quantification|predictive uncertainty|epistemic|aleatoric|selective prediction|selective classification|"
    r"selective inference|abstention|abstain|reject option|rejection|out-of-distribution|ood|anomaly detection|false alarm|fdr|"
    r"risk control|coverage guarantee|prediction set\w*|prediction interval\w*|pac-bayes|generalization bound\w*|quantile|"
    # 6. Edge quantization, lightweight neural operators, real-time control guarantees
    r"quantiz\w*|pruning|prune|model compression|lightweight|compact network|mobile|on-device|edge ai|tinyml|"
    r"fixed-point|floating-point|rounding error|low-precision|int8|bit-width|binary neural|ternary|"
    r"neural operator\w*|lipschitz|spectral norm|robustness certificate|certified robustness|verification of neural|"
    r"real-time|realtime|control barrier|lyapunov|model predictive control|mpc|lqr|extended kalman|unscented|"
    r"state estimation|observer|filtering|latency|inference|accelerator|neural network\w*|convolutional|cnn|transformer|attention|resnet"
    r")\b",
    re.I,
)

TRACK_ORDER = [
    "tiny_obj_inv",
    "continual_distill",
    "robust_ode_ballistics",
    "monocular_3d_geom",
    "conformal_selective",
    "edge_quant_ctrl",
]

TRACK_META = {
    "tiny_obj_inv": (
        "极小高速模糊目标检测、反问题与稀疏恢复",
        "4K 极小高速高尔夫球运动拖影去模糊、超分与背景分离、病态线性/非线性反问题、稀疏恢复与压缩感知、低信噪比运动目标检测",
    ),
    "continual_distill": (
        "持续学习、几何梯度冲突、正交投影与防遗忘蒸馏",
        "跨域球场持续微调防遗忘、多任务/新旧域梯度冲突、正交梯度子空间投影（SGP/OGD）、师生知识蒸馏与轻量 Adapter/LoRA 迁移",
    ),
    "robust_ode_ballistics": (
        "抗离群几何感知（GNC/IRLS）、气动弹道 ODE 与数值积分",
        "渐进非凸化（GNC）/迭代重加权最小二乘（IRLS）/M-估计抗强外点拟合、高尔夫阻力/马格努斯气动弹道 ODE 单轨迹参数可辨识性、RK4/辛积分与落点弹跳混合动力学",
    ),
    "monocular_3d_geom": (
        "单目 3D 几何、相机标定、深度与测距",
        "单目相机内外参标定、单应/PnP/对极几何、人物身高与地面约束单目测距、Bundle Adjustment、光流与 3D 姿态/轨迹重建",
    ),
    "conformal_selective": (
        "协变量漂移共形预测、不确定度校准与选择性拒识",
        "跨球场/光照/镜头协变量漂移下的加权共形预测、置信度校准（ECE/Brier）、选择性拒识与零误报（Fail-Closed）风险控制界",
    ),
    "edge_quant_ctrl": (
        "端侧量化、轻量神经算子与实时控制保证",
        "移动端 CoreML/ANE 与边缘端 INT8/定点量化误差界、剪枝与紧凑网络/神经算子、Lipschitz 稳定性证书、实时状态估计与安全控制保证",
    ),
}

QUESTIONS = {
    "relevance": {
        "type": "choice",
        "instructions": (
            "Evaluate this Lean-4 formalized paper for a computer vision, physics & edge-AI engineering team "
            "building a 4K monocular golf ball launch/trajectory tracking and distance-ranging system "
            "(App 1/2/3 on iOS/CoreML + Ubuntu cloud 4K decoupled distillation & Stage-3 ballistic physics fitting). "
            "The 6 target domains are: "
            "(1) Tiny/high-speed motion-blurred object detection, deblurring, sparse recovery, compressed sensing & imaging inverse problems; "
            "(2) Continual/lifelong learning, catastrophic forgetting prevention, gradient conflict, orthogonal/subspace gradient projection (SGP), knowledge distillation & adapter/LoRA fine-tuning; "
            "(3) Outlier-robust geometric perception & regression (GNC, IRLS, RANSAC, Huber/M-estimators, SDP relaxations), aerodynamic/ballistic/projectile ODE parameter identifiability, nonlinear least squares, Runge-Kutta/symplectic numerical integration & impact/bounce dynamics; "
            "(4) Monocular 3D geometry, camera calibration, homography/PnP/epipolar/bundle adjustment, depth estimation & monocular ranging; "
            "(5) Conformal prediction under covariate/distribution shift, uncertainty quantification, probability calibration, selective prediction/abstention & false-alarm/risk control; "
            "(6) On-device/edge quantization, pruning, fixed/floating-point error bounds, lightweight neural operators, Lipschitz/certified robustness & real-time state estimation/filtering/control. "
            "Pick the relevance tier."
        ),
        "criteria": {
            "core": (
                "Directly applicable as a core theorem, algorithm, error bound, or design foundation to at least one of the 6 golf vision/physics/edge-AI tracks: "
                "image deblurring/denoising/super-resolution/inverse problems/sparse recovery/compressed sensing/small moving target detection; "
                "continual learning/anti-forgetting/gradient projection/gradient conflict/multi-task Pareto/knowledge distillation/LoRA/domain adaptation; "
                "outlier-robust geometric perception (GNC/IRLS/M-estimation/RANSAC/heavy-tailed robust regression), ODE/trajectory parameter identifiability, ballistic/aerodynamic/drag/hybrid bounce dynamics, RK/symplectic integration, nonlinear least squares/Gauss-Newton/Hermite spline fitting; "
                "monocular 3D geometry/camera calibration/homography/PnP/bundle adjustment/triangulation/depth & ranging/SO(3)/SE(3); "
                "conformal prediction/weighted conformal under covariate shift/selective inference/abstention/rejection/classifier calibration/OOD & FDR/false-alarm risk control; "
                "neural network quantization/pruning/low-precision/fixed-point error bounds/lightweight neural operators/Lipschitz robustness/Kalman filtering/real-time observer & control stability."
            ),
            "support": (
                "Useful mathematical, statistical, optimization, signal-processing, numerical-analysis, or ML theory building block "
                "that supports one of the 6 tracks (e.g. convex/nonconvex/proximal/ADMM optimization, general SGD/generalization bounds, "
                "matrix/tensor recovery, PDE/ODE stability theory, splines/interpolation, general Bayesian/MCMC inference, general control/Lyapunov theory)."
            ),
            "irrelevant": (
                "Unrelated pure mathematics (number theory, abstract algebra, graph theory/combinatorics without vision/ML link, knot theory, logic/set theory), "
                "quantum/HEP/astrophysics/cosmology/condensed matter, biology/genomics/epidemiology, finance/economics/social choice/voting/power-grid/LLM text-only NLP "
                "with no practical link to computer vision, continual distillation, ballistic ODE physics, monocular 3D geometry, conformal/selective risk control, or edge ML/filtering."
            ),
        },
    },
    "track": {
        "type": "choice",
        "instructions": "Pick the single closest domain track among the 6 golf vision, ballistic physics & edge-AI tracks.",
        "criteria": {
            "tiny_obj_inv": "Tiny/fast moving or motion-blurred object detection, image deblurring/denoising/super-resolution/deconvolution, ill-posed inverse problems, sparse recovery, compressed sensing, phase retrieval, wavelets/TV regularization.",
            "continual_distill": "Continual/lifelong learning, catastrophic forgetting, orthogonal/subspace gradient projection, gradient conflict, multi-task/Pareto optimization, knowledge distillation, self-distillation, LoRA/adapters, domain adaptation, transfer/online/replay learning.",
            "robust_ode_ballistics": "Outlier-robust geometric perception & regression (GNC, IRLS, M-estimators, Huber, RANSAC, trimmed/heavy-tailed estimators), ODE/system parameter identifiability from trajectories, ballistic/aerodynamic/drag/projectile/hybrid impact ODEs, Runge-Kutta/symplectic numerical integration, nonlinear least squares, Hermite/spline trajectory fitting.",
            "monocular_3d_geom": "Monocular 3D vision, camera calibration, homography, PnP, epipolar/projective geometry, bundle adjustment, triangulation, depth/distance/ranging estimation, visual odometry/SLAM, point cloud registration, SO(3)/SE(3)/quaternion pose geometry.",
            "conformal_selective": "Conformal prediction, covariate/distribution shift adaptation, uncertainty quantification, confidence calibration (ECE/Brier), selective prediction/classification/abstention/reject option, OOD/anomaly detection, FDR/false-alarm & risk control, PAC-Bayes/coverage bounds.",
            "edge_quant_ctrl": "Edge/mobile quantization, pruning, low-precision/fixed-point/floating-point rounding error bounds, model compression, lightweight neural operators, Lipschitz/certified neural verification, real-time Kalman/Bayesian filtering, state observers, MPC/LQR/CBF/Lyapunov control guarantees.",
        },
    },
}

PAPERLIB_GOLF_MAP = [
    ("Optimization", "优化理论", 3446, "核心", "渐进非凸化(GNC)、IRLS/Huber 鲁棒回归、正交梯度投影(SGP)、近端/ADMM 反问题与 Bundle Adjustment 优化"),
    ("NumericalAnalysis", "数值分析", 2218, "核心", "Runge-Kutta/辛积分步长与截断误差界、非线性最小二乘(GN/LM)、Hermite 样条插值与端侧低精度浮点误差分析"),
    ("Statistics", "统计学", 1227, "核心", "协变量漂移加权共形预测、选择性拒识与误报率(FDR/FPR)控制、重尾外点鲁棒估计与全量程概率校准"),
    ("Probability", "概率论", 7808, "核心", "非可交换/漂移集中不等式、卡尔曼/贝叶斯滤波误差界、随机梯度遗忘动力学与风险控制覆盖保证"),
    ("Geometry", "几何学", 5079, "核心", "单目射影几何、PnP/单应/对极约束、SO(3)/SE(3) 姿态流形与三维弹道空间重建"),
    ("Dynamics", "动力系统", 2772, "核心", "气动阻力与马格努斯升力弹道 ODE 稳定性、单轨迹参数可辨识性、地面碰撞/首跳混合动力学"),
    ("Analysis", "分析学", 18941, "高相关", "病态反问题正则化(Tikhonov/TV)、傅里叶/小波去模糊、ODE 适定性与神经算子 Lipschitz 界"),
    ("LinearAlgebra", "线性代数", 1902, "高相关", "SVD/低秩矩阵恢复、正交子空间投影算子、稀疏恢复受限等距性(RIP)与模型量化奇异值扰动"),
    ("InformationTheory", "信息论", 1789, "高相关", "稀疏恢复/压缩感知采样下界、知识蒸馏互信息与率失真量化比特预算"),
    ("MeasureTheory", "测度论", 1173, "支撑", "协变量漂移密度比重加权、Wasserstein 域偏移度量与概率测度严格化"),
    ("GroupTheory", "群论", 2278, "支撑", "三维刚体变换李群 SO(3)/SE(3) 与等变视觉几何对称性"),
    ("Topology", "拓扑学", 2043, "支撑", "轨迹流形连续性、优化景观连通性与持久特征稳定性"),
    ("Data", "基础数据结构", 201, "支撑", "多帧候选追踪关联树/图索引与端侧低内存缓冲结构"),
    ("Computability", "可计算性理论", 1523, "支撑", "神经网络量化/ReLU 分段线性可验证性与安全门控规约"),
]


def fetch_remote_catalog():
    req = urllib.request.Request(f"{BASE_DATA_URL}/manifest.json", headers={"User-Agent": "formal-papers-golf-vision/1.0"})
    with urllib.request.urlopen(req, timeout=60) as r:
        manifest = json.loads(r.read().decode("utf-8"))
    n_shards = int(manifest["buckets"]["catalog_shards"])
    records = []
    for i in range(n_shards):
        url = f"{BASE_DATA_URL}/catalog/c_{i}.json"
        sreq = urllib.request.Request(url, headers={"User-Agent": "formal-papers-golf-vision/1.0"})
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
        pc = r["primary_category"]
        if pc in TIER_A_CATS:
            cands.append((r, "A"))
        elif not pc.startswith(EXCLUDE_TIER_B_PREFIXES) and BROAD_RX.search(r["title"]):
            cands.append((r, "B"))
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
                    time.sleep(3)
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


def paper_links(r, synced_set, papers_rel="../../../papers"):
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


def build_outputs(repo_root, date_str, manifest, records, scores_by_slug, scorer_label, core_threshold=0.28):
    curated_dir = Path(repo_root) / "curated"
    suite_dir = curated_dir / "golf_vision_physics"
    snap_dir = suite_dir / date_str
    track_dir = snap_dir / "by_track"
    track_dir.mkdir(parents=True, exist_ok=True)

    papers_root = curated_dir / "papers"
    synced_set = set()
    if papers_root.exists():
        for year_d in papers_root.iterdir():
            if year_d.is_dir():
                for p_d in year_d.iterdir():
                    if p_d.is_dir():
                        synced_set.add(p_d.name)

    prev_dates = sorted(
        d.name for d in suite_dir.iterdir()
        if d.is_dir() and re.fullmatch(r"\d{4}-\d{2}-\d{2}", d.name) and d.name < date_str
    )
    prev_core_slugs, prev_sup_slugs = set(), set()
    prev_date = prev_dates[-1] if prev_dates else None
    if prev_date:
        pc = suite_dir / prev_date / "core_papers.jsonl"
        ps = suite_dir / prev_date / "support_papers.jsonl"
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
    synced_core_in_suite = sum(1 for r in core_rows if r["slug"] in synced_set)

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
            f"- **收录数量**：核心直接相关 **{len(c_list)} 篇** ｜ 底层理论支撑 **{len(s_list)} 篇** ｜ 合计 **{len(c_list) + len(s_list)} 篇**",
            f"- **返回总览**：[本期总览 README](../README.md)",
            "",
            f"## 一、核心直接相关（Core，共 {len(c_list)} 篇）",
            "",
        ]
        if c_list:
            md.append("| # | 置信度 `p_core` | 年份 | 主分类 | 公理档位 | 论文标题 | 定理数 / LOC | 链接 |")
            md.append("|---:|---:|---:|---|---|---|---:|---|")
            for i, r in enumerate(c_list, 1):
                md.append(
                    f"| {i} | {r['p_core']:.3f} | {r['year']} | `{r['primary_category']}` | `{r['axiom_tier']}` | "
                    f"{escape_md(r['title'])} | {r['theorem_count']:,} / {r['loc']:,} | {paper_links(r, synced_set, '../../../papers')} |"
                )
        else:
            md.append("_本期暂无该赛道核心论文。_")
        md.append("")
        md.append(f"## 二、底层理论与算法支撑（Support，共 {len(s_list)} 篇）")
        md.append("")
        if s_list:
            md.append("| # | `p_support` / `p_core` | 年份 | 主分类 | 公理档位 | 论文标题 | 定理数 / LOC | 链接 |")
            md.append("|---:|---:|---:|---|---|---|---:|---|")
            for i, r in enumerate(s_list, 1):
                md.append(
                    f"| {i} | {r['p_support']:.3f} / {r['p_core']:.3f} | {r['year']} | `{r['primary_category']}` | `{r['axiom_tier']}` | "
                    f"{escape_md(r['title'])} | {r['theorem_count']:,} / {r['loc']:,} | {paper_links(r, synced_set, '../../../papers')} |"
                )
        else:
            md.append("_本期暂无该赛道支撑论文。_")
        (track_dir / f"{trk}.md").write_text("\n".join(md) + "\n", encoding="utf-8")

    # PaperLib relevance map
    pl_md = [
        f"# PaperLib 与高尔夫视觉 / 弹道物理 / 端侧蒸馏核心模块映射（{date_str}）",
        "",
        "本仓库根目录 `PaperLib/` 包含 **30 个数学与理论主题目录（84,032 个 Lean 模块）**。",
        "下表精选与 **高尔夫 4K 极小高速球追踪 / 持续蒸馏 / 气动弹道 ODE / 单目测距 / 共形拒识 / 端侧部署** 最相关的 **14 个 PaperLib 主题目录**：",
        "",
        "| 优先级 | PaperLib 目录 | 中文对应 | 模块数 | 工程对应用途 |",
        "|---|---|---|---:|---|",
    ]
    for area, zh, mods, prio, usage in PAPERLIB_GOLF_MAP:
        pl_md.append(f"| {prio} | [`PaperLib/{area}`](../../../PaperLib/{area}) | {zh} | {mods:,} | {usage} |")
    (snap_dir / "paperlib_relevant.md").write_text("\n".join(pl_md) + "\n", encoding="utf-8")

    core_cats = Counter(r["primary_category"] for r in core_rows)
    sup_cats = Counter(r["primary_category"] for r in support_rows)
    all_sel_cats = Counter({c: core_cats[c] + sup_cats[c] for c in set(core_cats) | set(sup_cats)})

    snap_md = [
        f"# 高尔夫视觉 × 弹道物理 × 端侧蒸馏 形式化论文精选快照（{date_str}）",
        "",
        f"> **筛选日期**：`{date_str}`  ",
        f"> **上游目录快照**：`{manifest.get('built_at', 'unknown')}`（`pinned_tag: {manifest.get('pinned_tag', 'unknown')}`，全库共 **{len(records):,} 篇**）  ",
        f"> **决策筛选引擎**：`{scorer_label}`（一阶段预筛 **{len(scores_by_slug):,} 篇** → 二阶段 Karpo Decision 4B 逐篇概率打分；`Core` 口径：非无关且 `p_core >= {core_threshold:.2f}` 或 `argmax=core`）  ",
        f"> **本套件已同步核心论文源码**：**{synced_core_in_suite:,} / {len(core_rows):,} 篇**（共享位于 [`curated/papers/`](../../papers/)）  ",
        f"> **舰桥 `vessel://kb` 知识卡**：[`curated/kb/`](../../kb/README.md)  ",
        f"> **Excel 摘要全表**：[`formal_papers_golf_{date_str}.xlsx`](formal_papers_golf_{date_str}.xlsx)",
        "",
        "## 一、本期收录总览",
        "",
        "| 分级 | 篇数 | 占全库比例 | 较上期新增 | 数据文件 |",
        "|---|---:|---:|---:|---|",
        f"| **核心直接相关（Core）** | **{len(core_rows):,}** | {len(core_rows)/len(records)*100:.2f}% | +{len(new_core):,} | [`core_papers.tsv`](core_papers.tsv) · [`core_papers.jsonl`](core_papers.jsonl) |",
        f"| **底层理论与算法支撑（Support）** | **{len(support_rows):,}** | {len(support_rows)/len(records)*100:.2f}% | +{len(new_sup):,} | [`support_papers.tsv`](support_papers.tsv) · [`support_papers.jsonl`](support_papers.jsonl) |",
        f"| **合计收录（Core + Support）** | **{len(core_rows)+len(support_rows):,}** | {(len(core_rows)+len(support_rows))/len(records)*100:.2f}% | +{len(new_core)+len(new_sup):,} | — |",
        f"| 候选池淘汰（Irrelevant） | {irrelevant_count:,} | {irrelevant_count/len(records)*100:.2f}% | — | 缓存于 `curated/scores_golf_vision.jsonl` |",
        "",
        "## 二、按 6 大工程赛道分布",
        "",
        "| 赛道 | 覆盖痛点与方向 | Core 篇数 | Support 篇数 | 合计 | 详细清单 |",
        "|---|---|---:|---:|---:|---|",
    ]
    for trk in TRACK_ORDER:
        zh, desc = TRACK_META[trk]
        cc, sc_n = len(by_track_core[trk]), len(by_track_sup[trk])
        snap_md.append(f"| **{zh}** (`{trk}`) | {desc} | {cc:,} | {sc_n:,} | **{cc+sc_n:,}** | [查看清单](by_track/{trk}.md) |")
    snap_md.append("")
    snap_md.append("## 三、按 arXiv 学科分布（Top 20）")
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
                f"- **[{r['p_core']:.3f}]** `{r['primary_category']}` · `{r['axiom_tier']}` ({r['year']}) "
                f"{escape_md(r['title'])} — {paper_links(r, synced_set, papers_rel='../../papers')}"
            )
        snap_md.append("")
    snap_md.append("## 五、PaperLib 公共基础库映射")
    snap_md.append("")
    snap_md.append("详见 [paperlib_relevant.md](paperlib_relevant.md)（14 个与高尔夫视觉/弹道物理/端侧蒸馏最相关的 `PaperLib/` 主题目录）。")
    (snap_dir / "README.md").write_text("\n".join(snap_md) + "\n", encoding="utf-8")

    meta = {
        "suite": "golf_vision_physics",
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
            "synced_core_source_dirs_in_suite": synced_core_in_suite,
            "total_synced_source_dirs_shared": len(synced_set),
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

    # Suite README
    all_dates = sorted(
        (d.name for d in suite_dir.iterdir() if d.is_dir() and re.fullmatch(r"\d{4}-\d{2}-\d{2}", d.name)),
        reverse=True,
    )
    history_lines = [
        "| 快照日期 | 上游目录时间 | 全库篇数 | Core（核心） | Support（支撑） | 已同步核心源码 | 查看 |",
        "|---|---|---:|---:|---:|---:|---|",
    ]
    for d in all_dates:
        mp = suite_dir / d / "metadata.json"
        if mp.exists():
            m = json.loads(mp.read_text(encoding="utf-8"))
            c_info = m["counts"]
            u_info = m["upstream_manifest"]
            history_lines.append(
                f"| `{d}` | `{u_info.get('built_at', '-')}` | {u_info.get('total_catalog_papers', 0):,} | "
                f"**{c_info.get('core', 0):,}** | {c_info.get('support', 0):,} | {c_info.get('synced_core_source_dirs_in_suite', 0):,} | "
                f"[本期报告]({d}/README.md) |"
            )

    suite_md = [
        "# 高尔夫视觉 × 弹道物理 × 端侧蒸馏 形式化论文精选库（`golf_vision_physics`）",
        "",
        "本套件从 Google DeepMind Formal Papers 筛选高尔夫单目 4K 视觉检测、跨球场防遗忘蒸馏、Stage-3 弹道 ODE 拟合与移动端（iOS/CoreML）低误报部署相关的 Lean 4 论文，按 6 个赛道组织：",
        "1. **极小高速模糊目标检测、反问题与稀疏恢复**（`tiny_obj_inv`）：4K 高速球运动拖影去模糊、点源超分与前景分离、病态反问题和压缩感知。",
        "2. **持续学习、几何梯度冲突、正交投影与防遗忘蒸馏**（`continual_distill`）：跨球场微调防遗忘、正交梯度投影（SGP/OPLoRA）、师生蒸馏与轻量 Adapter/LoRA。",
        "3. **抗离群几何感知（GNC/IRLS）、气动弹道 ODE 与数值积分**（`robust_ode_ballistics`）：高外点几何估计、阻力/马格努斯单轨迹参数可辨识性、变步长/辛积分与落点混合动力学。",
        "4. **单目 3D 几何、相机标定、深度与测距**（`monocular_3d_geom`）：单目内外参标定、单应/PnP/对极几何、人物与地面约束测距和序列 BA。",
        "5. **协变量漂移共形预测、不确定度校准与选择性拒识**（`conformal_selective`）：跨球场漂移加权共形预测、ECE 校准与 Fail-Closed 选择性拒识。",
        "6. **端侧量化、轻量神经算子与实时控制保证**（`edge_quant_ctrl`）：INT8/定点量化误差界、剪枝与紧凑算子、Lipschitz 稳定性界和卡尔曼实时滤波。",
        "",
        f"- **最新一期快照**：[`{date_str}`]({date_str}/README.md)（Core **{len(core_rows):,} 篇** + Support **{len(support_rows):,} 篇**，已同步 **{synced_core_in_suite:,} 篇**本套件核心源码到共享池 [`curated/papers/`](../papers/)）",
        "- **舰桥 `vessel://kb` 形式化知识卡目录**：[`curated/kb/`](../kb/README.md)",
        "- **三引擎总览入口**：[`curated/README.md`](../README.md)",
        "",
        "## 版本与日期历史",
        "",
        *history_lines,
        "",
        "## 增量更新命令",
        "",
        "```bash",
        "# 1. 拉取最新官方目录，仅对新增候选运行 Karpo 4B 打分（已有缓存自动跳过；本机用 127.0.0.1:8009）",
        "python3 curated/scripts/update_golf_vision.py --backend http --karpo-url http://127.0.0.1:8009",
        "# 或在空闲 GPU 本地直跑：",
        "# CUDA_VISIBLE_DEVICES=1 ${KARPO_VENV_PYTHON:-python3} \\",
        "#   curated/scripts/update_golf_vision.py --backend local-cuda",
        "",
        "# 2. 增量同步新增 Core 论文 Lean 4 源码到共享池 curated/papers/",
        "python3 curated/scripts/sync_core_papers.py --date $(date +%F) --core-jsonl curated/golf_vision_physics/$(date +%F)/core_papers.jsonl --suite golf_vision_physics",
        "",
        "# 3. 刷新本仓源码链接",
        "python3 curated/scripts/update_golf_vision.py --backend reuse-only --date $(date +%F)",
        "```",
    ]
    (suite_dir / "README.md").write_text("\n".join(suite_md) + "\n", encoding="utf-8")
    return meta


def main():
    ap = argparse.ArgumentParser(description="Update Golf Vision + Ballistic Physics + Edge Distillation curated formal-papers snapshot")
    ap.add_argument("--repo-root", default=str(Path(__file__).resolve().parents[2]))
    ap.add_argument("--date", default=dt.date.today().strftime("%Y-%m-%d"))
    ap.add_argument("--catalog", default="", help="Local catalog JSONL (omit to fetch latest from GitHub Pages)")
    ap.add_argument("--backend", choices=["http", "local-cuda", "reuse-only"], default="http")
    ap.add_argument("--karpo-url", default=DEFAULT_KARPO_URL)
    ap.add_argument("--checkpoint", default=DEFAULT_CHECKPOINT)
    ap.add_argument("--kit-karpo", default=DEFAULT_KIT_KARPO)
    ap.add_argument("--core-threshold", type=float, default=0.28)
    ap.add_argument("--smoke-slugs", default="", help="Optional comma-separated slugs for quick calibration test (no write)")
    args = ap.parse_args()

    repo_root = Path(args.repo_root)
    curated_dir = repo_root / "curated"
    curated_dir.mkdir(parents=True, exist_ok=True)
    scores_cache_path = curated_dir / "scores_golf_vision.jsonl"

    if args.catalog:
        manifest, records = load_local_catalog(args.catalog)
    else:
        print("Fetching latest catalog from google-deepmind.github.io/formal-papers/data/ ...", flush=True)
        manifest, records = fetch_remote_catalog()
    print(f"Catalog loaded: {len(records):,} papers (built_at={manifest.get('built_at')})", flush=True)

    if args.smoke_slugs:
        want = [s.strip() for s in args.smoke_slugs.split(",") if s.strip()]
        rec_map = {r["slug"]: r for r in records}
        score_fn = (
            make_http_scorer(args.karpo_url)
            if args.backend == "http"
            else make_local_cuda_scorer(args.checkpoint, args.kit_karpo)
        )
        t0 = time.perf_counter()
        for slug in want:
            r = rec_map.get(slug)
            if not r:
                print(f"MISSING {slug}")
                continue
            state = f"Paper ID: {r['slug']}\nPrimary Category: {r['primary_category']}\nYear: {r['year']}\nTitle: {r['title']}"
            res = score_fn(state)["answers"]
            rel, trk = res["relevance"], res["track"]
            print(
                f"{slug:17s} | {rel['choice']:10s} (c={rel['probabilities']['core']:.3f}, s={rel['probabilities']['support']:.3f}, i={rel['probabilities']['irrelevant']:.3f}) "
                f"| {trk['choice']:21s} ({trk['probabilities'][trk['choice']]:.2f}) | {r['title'][:65]}",
                flush=True,
            )
        el = time.perf_counter() - t0
        print(f"Smoke done: {len(want)} papers in {el:.1f}s ({len(want)/max(el,1e-6):.2f}/s)", flush=True)
        return

    scores_by_slug = {}
    if scores_cache_path.exists():
        for line in scores_cache_path.read_text(encoding="utf-8").splitlines():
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
                if idx % 100 == 0 or idx == len(to_score):
                    fout.flush()
                    el = time.perf_counter() - t0
                    print(f"Scored {idx}/{len(to_score)} ({idx/el:.1f}/s)", flush=True)

    with scores_cache_path.open("w", encoding="utf-8") as fout:
        for slug in sorted(scores_by_slug):
            fout.write(json.dumps(scores_by_slug[slug], ensure_ascii=False) + "\n")

    meta = build_outputs(repo_root, args.date, manifest, records, scores_by_slug, scorer_label, core_threshold=args.core_threshold)
    print("Snapshot built:", json.dumps(meta["counts"], ensure_ascii=False), flush=True)


if __name__ == "__main__":
    main()
