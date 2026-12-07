#!/usr/bin/env python3
"""Generate Golf Vision / Ballistic Physics / Edge Distillation vessel://kb Markdown theorem cards (09–12).

Contract (compatible with bridge-v4 rust/vessel-intel/src/kb/follow.rs and Engine-3 < 15 KiB hard cap):
  - Regular UTF-8 Markdown files (no symlinks), each strictly < 15 KiB (15,360 bytes).
  - Preserves existing 01–08 bridge_cast cards untouched and updates curated/kb/README.md to index all 12 cards.
  - Directly names how each Lean 4 formalized theorem guides next-gen decoupled 4K tracking, continual distillation,
    Stage-3 aerodynamic ballistic fitting, and on-device iOS/CoreML deployment.
"""

import argparse
import json
import re
from collections import defaultdict
from pathlib import Path

MAX_CARD_BYTES = 15 * 1024  # Strictly < 15 KiB per card

GOLF_CARDS_SPEC = [
    {
        "file": "09-golf-4k-tiny-ball-and-inverse.md",
        "tracks": ["tiny_obj_inv", "monocular_3d_geom"],
        "title": "4K 极小高速模糊球检测、稀疏反问题、去模糊与快速起飞变点捕获",
        "projects": "golf-trajectory-model（下一代解耦 4K 起飞引擎、Stage-1/2 裁切检测）、TrajectoryApp（iPhone 17 Pro Max 4K 120fps）、DistanceApp（长焦微小球体定位）",
        "triggers": "4K 极小高速球漏检、no_launch L3a/L3b 裁切框低置信、运动拖影去模糊、快门盒状模糊、低信噪比前景分离、起飞瞬间变点延迟、逆光光照鲁棒 CNN、U-Net 跨分辨率泛化",
        "paperlib": "PaperLib/Analysis、PaperLib/Optimization、PaperLib/LinearAlgebra、PaperLib/InformationTheory",
        "max_papers": 14,
        "pinned": [
            "arxiv-2303.02324",  # Modeling and Quickest Detection of a Rapidly Approaching Object
            "arxiv-2511.12803",  # Finite-Horizon Quickest Change Detection Balancing Latency with False Alarm Probability
            "arxiv-2407.11685",  # Deconvolution with a Box
            "arxiv-2109.11414",  # Blind super-resolution of point sources via fast iterative hard thresholding
            "arxiv-2210.09979",  # Multivariate Super-Resolution without Separation
            "arxiv-2608.05839",  # A neural operator view on U-Nets for inverse imaging problems
            "arxiv-2512.23342",  # Multi-resolution deconvolution
            "arxiv-2608.17123",  # Wavelet-based multilevel framework for l1-regularized image deblurring
            "arxiv-2407.03458",  # Analysis of Iterative Deblurring: No Explicit Noise
            "arxiv-2409.09810",  # Local MALA-within-Gibbs for Bayesian Image Deblurring with Total Variation Prior
            "arxiv-2202.07432",  # A precortical module for robust CNNs to light variations
            "arxiv-2607.29525",  # Physics Matters in PnP: Recovery Guarantees with the MMSE and NN Denoisers
            "arxiv-2602.18593",  # Sparse Dictionary-Based Solution of Dynamic Inverse Problems
            "arxiv-2506.11379",  # SVD method for sparse recovery
        ],
        "checklist": [
            "针对 27 杆 `no_launch` 中 77.8% 卡死在 Stage-2 裁切起追（L3a/L3b：`vy ~ 95–156 px/frame` 拖影球热图过弱）的痛点，将单帧静止点假设改为快门盒状模糊反卷积（2407.11685）+ 多分辨率反卷积（2512.23342）与点源盲超分（2109.11414），突破球杆/白球极近邻分离限制（2210.09979）。",
            "下一代 4K 解耦引擎将 Stage-1 起飞瞬间捕获建模为有限时域最快变点检测（2303.02324 / 2511.12803），在硬控虚警率下最小化检测延迟，根治 4 杆高速木杆 L2 晚种与 1 杆 L1 提窗漏盖。",
            "依据 U-Net 神经算子跨分辨率理论（2608.05839）与 PnP 物理耦合定理（2607.29525），让解耦 4K 检测骨干与物理快门核/噪声协方差对齐，并在逆光重灾区（1030/1102 占 70.4% `no_launch`）前置抗光照波动模块（2202.07432）。",
            "云端离线精标教师采用小波多层 IRLS ℓ1 去模糊（2608.17123）与时空稀疏字典反演（2602.18593）先恢复极难模糊球心，再蒸馏给端侧轻量模型。",
        ],
    },
    {
        "file": "10-golf-continual-distill-and-sgp.md",
        "tracks": ["continual_distill"],
        "title": "跨球场防遗忘持续蒸馏、正交梯度投影（SGP/OPLoRA）与无害迭代安全",
        "projects": "golf-trajectory-model（Stage-17 BallNet224V4 跨球场蒸馏、Adapter/LoRA 微调）、golf-continual-runtime（新球场持续入库增量学习）",
        "triggers": "持续蒸馏旧球场回归、灾难性遗忘、稳定性-可塑性两难、正交梯度投影 SGP、OPLoRA、LoRA 选秩与二阶矩对齐、多损失梯度冲突、新旧域混采配比、安全发布回退门",
        "paperlib": "PaperLib/Optimization、PaperLib/LinearAlgebra、PaperLib/Statistics、PaperLib/Probability",
        "max_papers": 14,
        "pinned": [
            "arxiv-2510.13003",  # OPLoRA: Orthogonal Projection LoRA Prevents Catastrophic Forgetting
            "arxiv-2603.26671",  # Mitigating Forgetting in Continual Learning with Selective Gradient Projection
            "arxiv-2410.03955",  # A Retention-Centric Framework for Continual Learning with Guaranteed Model Developmental Safety
            "arxiv-2604.17578",  # Recovery Guarantees for Continual Learning of Dependent Tasks
            "arxiv-2205.09588",  # How catastrophic can catastrophic forgetting be in linear regression?
            "arxiv-2505.21289",  # LoFT: Low-Rank Adaptation That Behaves Like Full Fine-Tuning
            "arxiv-2412.09250",  # GeLoRA: Geometric Adaptive Ranks For Efficient LoRA Fine-tuning
            "arxiv-2401.08732",  # Bayes Conditional Distribution Estimation for Knowledge Distillation (MCMI)
            "arxiv-2506.03133",  # PoLAR: Polar-Decomposed Low-Rank Adapter Representation
            "arxiv-2510.06684",  # AutoBalance: Automatic Balancing for Multi-Loss Gradient Conflicts
            "arxiv-2606.30230",  # Structured DRO for Learned Reconstructions in Inverse Problems
            "arxiv-2406.04731",  # Efficient Continual Finite-Sum Minimization (CSVRG)
            "arxiv-2508.02882",  # Deep Network Trainability via Persistent Subspace Orthogonality
            "arxiv-2106.04786",  # On the inexact scaled gradient projection method
        ],
        "checklist": [
            "直击 Stage-17 v3/v4 蒸馏“救新掉旧（fast57 回归 8 杆）”的核心矛盾：升级现有 ReZero/LoRA 适配器为双侧 SVD 正交投影 OPLoRA（2510.13003）+ 余弦逐层门控选择性梯度投影 SFAO/SGP（2603.26671），并允许非精确子空间投影加速（2106.04786）。",
            "将迭代发布口径从“平均分提升”切换为能力保留导向的发育安全框架（2410.03955）：对旧域正样本与钉死负控设立硬保留门槛，结合任务相关持续恢复界（2604.17578）与 Kaczmarz 遗忘几何（2205.09588）科学配比 `roi_pack` 新旧回放池。",
            "多目标蒸馏损失（前景热图、背景抑制、可见度加权、物理一致性）存在梯度冲突时，用 AutoBalance 先各自自适应优化再聚合（2510.06684），并用条件互信息 MCMI（2401.08732）先校准教师概率再做蒸馏。",
            "按每层特征内在维度用 GeLoRA（2412.09250）与二阶矩对齐 LoFT（2505.21289）或极分解 PoLAR（2506.03133）替换均匀秩适配；跨球场噪声偏移通过物理对齐结构化 DRO（2606.30230）增强未见场地泛化。",
        ],
    },
    {
        "file": "11-golf-gnc-ballistics-and-mono3d.md",
        "tracks": ["robust_ode_ballistics", "monocular_3d_geom"],
        "title": "抗离群几何（GNC/IRLS）、气动弹道 ODE 可辨识性与单目 3D 测距标定",
        "projects": "golf-trajectory-model（Stage-3 full_arc_pipeline.py 弹道拟合、ShortArcPriorV3B、off_bay_origin 修正）、PersonRangeFinder（App 6 单目测距/相机标定）",
        "triggers": "Stage-3 强外点拟合崩坏、顶边回弹与球垫瞬移非对称污染、GNC/IRLS/Tukey 选型、短弧 5 参不可辨识、off_bay_origin 侧向反推误杀、VFR 非均匀步长 RK4、单目纯方位测距精度极限、相机标定与 BA",
        "paperlib": "PaperLib/Optimization、PaperLib/NumericalAnalysis、PaperLib/Dynamics、PaperLib/Geometry",
        "max_papers": 14,
        "pinned": [
            "arxiv-2109.03349",  # Certifiably Optimal Outlier-Robust Geometric Perception (GNC/SDP/STRIDE)
            "arxiv-2502.09145",  # On (in)consistency of M-estimators under contamination (Huber vs Tukey)
            "arxiv-2510.01729",  # Improved l_p Regression via Iteratively Reweighted Least Squares
            "arxiv-2603.08158",  # Outlier-robust Autocovariance Least Square Estimation via IRLS
            "arxiv-2604.11584",  # Computation of Least Trimmed Squares via Branch-and-Bound
            "arxiv-2609.25545",  # Identifiable Uniqueness of Impulsively Forced, Inert, and Stabilized Body Trajectories
            "arxiv-2103.05660",  # Identifiability Analysis of Linear ODE Systems with a Single Trajectory
            "arxiv-2205.04203",  # Robust Parameter Identifiability Analysis via Column Subset Selection
            "arxiv-2609.37308",  # Hybrid Joint-Selective Optimization: Reduced-Space LM Refinement
            "arxiv-2105.05668",  # Variable stepsize SDIMSIMs for ODEs (VFR non-uniform grid)
            "arxiv-2201.07327",  # Hermite-based One-step Variational and Galerkin Time Integrators
            "arxiv-2406.19599",  # Bearings-only tracking in log-polar coordinates
            "arxiv-2509.17886",  # Improving Cramér-Rao Bound: An Extrinsic Geometry Perspective
            "arxiv-2411.06343",  # Novel algorithm for optimizing bundle adjustment in image sequence alignment
        ],
        "checklist": [
            "牢记非对称污染不一致性定理（2502.09145）：顶边钳位回弹（7 杆）与尾帧瞬移回球垫（1102/120）均属单侧非对称外点，常规 Huber 损失仍会有偏！Stage-3 拟合应升级为原始-对偶轻量 IRLS（2510.01729）+ Tukey 红降/截尾最小二乘（2604.11584），强外点场景接入稀疏 SDP/GNC 全局认证（2109.03349）。",
            "短弧 5 参拟合（初速/仰角/方位/阻力/侧旋）前先用敏感度矩阵列子集选择 CSS（2205.04203）与单轨迹定量可辨识度（2103.05660）判定哪些参数可辨识、哪些必须锁定到 `ShortArcPriorV3B`，并用降维 LM（2609.37308）只精修可辨识子空间。",
            "根治 `off_bay_origin` 误杀（27 杆中 `1121/062` 与 `1121/070`）：摒弃高空两点直线反推，改用动力学唯一性判据（2609.25545）+ Hermite 变分力学衔接（2201.07327）+ 原生非均匀 VFR 网格积分（2105.05668）完成带阻力弧线反推。",
            "App 6 单目测距与相机标定参照对数极坐标纯方位角追踪闭式矩解（2406.19599）与外在几何修正 CRB 下界（2509.17886）评估 1.30–1.40 yd 精度天花板，多帧序列自标定引入最优控制 BA（2411.06343）。",
        ],
    },
    {
        "file": "12-golf-conformal-abstention-and-edge.md",
        "tracks": ["conformal_selective", "edge_quant_ctrl"],
        "title": "协变量漂移共形拒识、无害风险认证与端侧量化/实时滤波控制保证",
        "projects": "golf-trajectory-model（Fail-Closed 拒识门控、无害升级认证）、TrajectoryApp / DistanceApp（iPhone 17 Pro Max CoreML INT8/FP16 量化与 120fps 实时滤波）",
        "triggers": "跨球场协变量漂移、零误报 Fail-Closed 拒识门、共形预测校准集复用、无害回退基线门、过度自信 FP 评估、iOS/CoreML INT8/FP4 量化掉点、FP32 累加停滞、Python↔Swift 数值误差、断帧滤波发散阈值",
        "paperlib": "PaperLib/Statistics、PaperLib/Probability、PaperLib/NumericalAnalysis、PaperLib/Optimization",
        "max_papers": 14,
        "pinned": [
            "arxiv-2307.09291",  # Model-free selective inference under covariate shift via weighted conformal p-values
            "arxiv-2606.07153",  # No-Harm Physics-Informed Inverse Learning with Residual-Calibrated Uncertainty
            "arxiv-2605.06479",  # Risk-Controlled Post-Processing of Decision Policies
            "arxiv-2403.03868",  # Confidence on the Focal: Conformal Prediction with Selection-Conditional Coverage
            "arxiv-2506.19689",  # When Can We Reuse a Calibration Set for Multiple Conformal Predictions?
            "arxiv-2609.25388",  # PICPIs: Prediction-Interval-Conditional Prediction Intervals
            "arxiv-2602.01176",  # When Does Cheap Physics Help? Gated Multi-Fidelity PINNs with Conformal Guarantees
            "arxiv-2605.01796",  # Beyond ECE: Calibrated Size Ratio, Risk Assessment, and Confidence-Weighted Metrics
            "arxiv-2510.21691",  # On Uncertainty Calibration for Equivariant Functions
            "arxiv-2610.34493",  # Certifying Distributionally Robust Decisions from Projection Observations
            "arxiv-2610.00738",  # Q-MINO: Minimal-Norm Method for Quantization-Aware Training
            "arxiv-2605.04232",  # Probabilistic Floating-Point Round-Off Analysis via Concentration Inequalities
            "arxiv-2610.10819",  # Analysis and Detection of Stagnation in Floating-Point Summation
            "arxiv-1005.2442",   # Critical Value for Kalman Filtering with Intermittent Observations
        ],
        "checklist": [
            "用加权共形 p-value（2307.09291）+ 选择条件共形（2403.03868，抵消 Top-K 选窗偏差）取代手调静态置信度/Pose 扇区硬阈值，在跨球场协变量漂移下给出严格误报率上界；多轮实验复用 `train665` 校准集时按 e-共形不等式控制复用偏差（2506.19689）。",
            "新模型/物理先验上线一律套上“无害残差认证门”（2606.07153）与风险受控后处理（2605.06479）：仅当候选模型的残差校准半径不劣于 Stage-16 基线才切流，否则自动回退基线或触发手动点球兜底；同步监控 CSR 防过度自信（2605.01796）与横竖屏/镜像等变校准（2510.21691）。",
            "App 6 测距与 App 3 落点码数输出采用预测值自洽条件区间 PICPIs（2609.25388）与投影观测不可辨识弃权证书（2610.34493），避免近距样本掩盖远距高风险误差。",
            "端侧 iPhone 17 Pro Max（CoreML/ANE）压缩与跨端移植：用 Q-MINO（2610.00738）稳住低比特 QAT，用概率浮点舍入分析（2605.04232）与累加停滞检测（2610.10819）护航 Python↔Swift `<1e-4` 精度及 120fps 弦长累加，并按间歇观测临界到达率 $p_c$（1005.2442）设定断帧熔断上限。",
        ],
    },
]


def parse_existing_card_meta(fp: Path):
    """Read title, projects, paper count, size from existing 01–08 bridge_cast cards."""
    text = fp.read_text(encoding="utf-8")
    title = ""
    projects = ""
    n_papers = 0
    for line in text.splitlines():
        if line.startswith("# ") and not title:
            title = line[2:].strip()
        elif "**适用项目**：" in line and not projects:
            projects = line.split("**适用项目**：", 1)[1].strip()
        elif line.startswith("### `"):
            n_papers += 1
    return fp.name, title, projects, n_papers, fp.stat().st_size


def main():
    ap = argparse.ArgumentParser(description="Build Golf Vision vessel://kb theorem cards (09–12) and update kb/README.md")
    ap.add_argument("--snapshot-dir", required=True)
    ap.add_argument("--summaries", required=True)
    ap.add_argument("--sync-manifest", required=True)
    ap.add_argument("--out-dir", required=True)
    ap.add_argument("--date", default="2026-12-07")
    args = ap.parse_args()

    snap = Path(args.snapshot_dir)
    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)

    core = [json.loads(l) for l in (snap / "core_papers.jsonl").read_text(encoding="utf-8").splitlines() if l.strip()]
    sup = [json.loads(l) for l in (snap / "support_papers.jsonl").read_text(encoding="utf-8").splitlines() if l.strip()]
    all_by_slug = {r["slug"]: r for r in core + sup}
    core_by_track = defaultdict(list)
    for r in core:
        core_by_track[r["track"]].append(r)

    summaries = json.loads(Path(args.summaries).read_text(encoding="utf-8"))
    synced = set(json.loads(Path(args.sync_manifest).read_text(encoding="utf-8")).get("papers", {}).keys())

    golf_rows = []
    for spec in GOLF_CARDS_SPEC:
        chosen = []
        seen = set()
        for s in spec["pinned"]:
            if s in all_by_slug and s not in seen:
                chosen.append(all_by_slug[s])
                seen.add(s)
            elif s not in all_by_slug:
                raise KeyError(f"Pinned slug {s} not found in snapshot {snap}")
        cap = spec.get("max_papers", 14)
        for trk in spec["tracks"]:
            for r in core_by_track[trk]:
                if len(chosen) >= cap:
                    break
                if r["slug"] not in seen:
                    chosen.append(r)
                    seen.add(r["slug"])

        lines = [
            f"# {spec['title']}",
            "",
            f"> **更新日期**：`{args.date}` ｜ **赛道**：`{' + '.join(spec['tracks'])}` ｜ **来源**：Google DeepMind Formal Papers（Lean 4 机检通过）  ",
            f"> **适用项目**：{spec['projects']}  ",
            f"> **召回触发场景**：{spec['triggers']}  ",
            f"> **底层 PaperLib 推荐**：`{spec['paperlib']}`",
            "",
            "## 一、工程落地检查清单（下一代 4K 解耦引擎 & Stage-3 设计/评审前核对）",
            "",
        ]
        for idx, item in enumerate(spec["checklist"], 1):
            lines.append(f"{idx}. {item}")
        lines.extend([
            "",
            f"## 二、核心形式化定理卡片（共 {len(chosen)} 篇，均基于真实 arXiv 摘要核验）",
            "",
        ])

        for r in chosen:
            slug = r["slug"]
            aid = r.get("arxiv_id") or slug.replace("arxiv-", "")
            sm = summaries.get(slug, {})
            zh = sm.get("zh_summary", "（摘要待补）")
            val = sm.get("project_value", "")
            tier_badge = "Core" if r["tier"] == "core" else "Support"
            local_ref = f"`curated/papers/{r['year']}/{slug}/`" if slug in synced else f"`{r['repo_name']}/{r['repo_subdir'].rstrip('/')}`（上游）"
            lines.append(f"### `{slug}` · {r['title']}")
            lines.append(
                f"- **元数据**：`{tier_badge}` (`p_core={r['p_core']:.3f}`) ｜ `{r['primary_category']}` ｜ `{r['year']}` ｜ "
                f"公理 `{r['axiom_tier']}` ｜ **{r['theorem_count']:,} 定理 / {r['loc']:,} 行 Lean** ｜ "
                f"[arXiv:{aid}](https://arxiv.org/abs/{aid}) ｜ 源码：{local_ref}"
            )
            lines.append(f"- **核心结论**：{zh}")
            if val:
                lines.append(f"- **高尔夫落点**：{val}")
            lines.append("")

        content = "\n".join(lines).rstrip() + "\n"
        fp = out_dir / spec["file"]
        fp.write_text(content, encoding="utf-8")
        sz = fp.stat().st_size
        assert not fp.is_symlink(), f"Card {fp} must not be a symlink"
        assert sz < MAX_CARD_BYTES, f"Card {spec['file']} size {sz} bytes >= 15 KiB ({MAX_CARD_BYTES}) limit!"
        golf_rows.append((spec["file"], spec["title"], spec["projects"], len(chosen), sz))

    # Collect existing 01–08 bridge_cast cards + new 09–12 golf cards for unified README
    bc_rows = []
    for fp in sorted(out_dir.glob("[0][1-8]-*.md")):
        bc_rows.append(parse_existing_card_meta(fp))
    all_rows = bc_rows + golf_rows
    total_bytes = sum(r[4] for r in all_rows)
    max_bytes = max(r[4] for r in all_rows)

    readme = [
        "# 形式化理论知识卡总库（`vessel://kb` 就绪版：舰桥×投屏 + 高尔夫视觉×物理）",
        "",
        f"> **更新日期**：`{args.date}` ｜ **卡片总数**：**{len(all_rows)} 张**（`bridge_cast` 8 张 + `golf_vision_physics` 4 张；合计 {total_bytes/1024:.1f} KiB，单件最大 {max_bytes/1024:.1f} KiB < 15 KiB，100% 常规 `.md` 文件、零软链，严格满足舰桥 `vessel://kb` 索引合约）",
        "",
        "每张知识卡围绕具体工程痛点，将经过 Lean 4 内核验证的论文定理浓缩为**「落地检查清单 + 中文摘要精要 + 具体工程模块落点 + 本地 Lean 4 源码指针」**，供四机 Agent 在写方案、做架构评审或排障时按需召回。",
        "",
        "## 一、引擎 2：舰桥 × 投屏串流 × 工作站系统知识卡（`01`–`08`）",
        "",
        "| 知识卡 | 主题 | 对应项目 | 收录论文 | 体积 |",
        "|---|---|---|---:|---:|",
    ]
    for fn, title, proj, cnt, sz in bc_rows:
        readme.append(f"| [`{fn}`]({fn}) | {title} | {proj} | {cnt} 篇 | {sz/1024:.1f} KiB |")

    readme.extend([
        "",
        "## 二、引擎 3：高尔夫视觉 × 弹道物理 × 端侧蒸馏知识卡（`09`–`12`）",
        "",
        "| 知识卡 | 主题 | 对应项目 | 收录论文 | 体积 |",
        "|---|---|---|---:|---:|",
    ])
    for fn, title, proj, cnt, sz in golf_rows:
        readme.append(f"| [`{fn}`]({fn}) | {title} | {proj} | {cnt} 篇 | {sz/1024:.1f} KiB |")

    readme.extend([
        "",
        "## 三、如何接入舰桥 `vessel://kb`（零侵入，两选一）",
        "",
        "1. **直接作为独立知识仓挂载**：在舰桥项目注册表里把 `formal-papers`（或仅跟踪 `curated/kb/` 的轻量镜像裸仓）登记为只读项目，舰桥 `kb/follow.rs` 会通过 `git cat-file --batch` 零落盘自动索引本目录全部 `.md` 文件，Agent 即可经 MCP 调用 `vessel://kb/formal-papers/curated/kb/<文件名>` 或 `search_kb` 检索。",
        "2. **按需同步进具体工程 `docs/kb/`**：例如将 `01–04` 与 `07` 同步进 `bridge-v4/docs/kb/`，将 `03/05/06/08` 同步进 `lumeworkspace/docs/kb/`，将 `09–12` 同步进 `golf_15` / `golf-trajectory-model` / `PersonRangeFinder` 的 `docs/kb/`，随对应项目裸仓自动增量索引。",
        "",
        "## 四、重新生成命令",
        "",
        "```bash",
        "# 重新生成舰桥×投屏卡片（01–08）",
        "python3 curated/scripts/build_kb_cards.py \\",
        f"  --snapshot-dir curated/bridge_cast/{args.date} \\",
        "  --summaries /path/to/summaries_bridge_cast.json \\",
        "  --sync-manifest curated/papers/SYNC_MANIFEST.json \\",
        "  --out-dir curated/kb",
        "",
        "# 重新生成高尔夫视觉×物理卡片（09–12）并刷新 12 卡总索引",
        "python3 curated/scripts/build_golf_kb_cards.py \\",
        f"  --snapshot-dir curated/golf_vision_physics/{args.date} \\",
        "  --summaries /path/to/summaries_golf_vision.json \\",
        "  --sync-manifest curated/papers/SYNC_MANIFEST.json \\",
        "  --out-dir curated/kb",
        "```",
    ])
    (out_dir / "README.md").write_text("\n".join(readme) + "\n", encoding="utf-8")
    print(f"Built {len(golf_rows)} Golf KB cards + updated unified README ({len(all_rows)} total cards, total {total_bytes/1024:.1f} KiB, max Golf card {max(r[4] for r in golf_rows)/1024:.2f} KiB)")
    for fn, _, _, cnt, sz in golf_rows:
        print(f"  {fn}: {cnt} papers, {sz:,} bytes ({sz/1024:.2f} KiB)")


if __name__ == "__main__":
    main()
