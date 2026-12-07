# 高尔夫视觉 × 弹道物理 × 端侧蒸馏 形式化论文精选快照（2026-12-07）

> **筛选日期**：`2026-12-07`  
> **上游目录快照**：`2026-12-06T09:29:09Z`（`pinned_tag: v4.36.0`，全库共 **24,205 篇**）  
> **决策筛选引擎**：`Karpo Decision 4B (ubuntu Qwen3.5-4B)`（一阶段预筛 **3,545 篇** → 二阶段 Karpo Decision 4B 逐篇概率打分；`Core` 口径：非无关且 `p_core >= 0.28` 或 `argmax=core`）  
> **本套件已同步核心论文源码**：**232 / 234 篇**（共享位于 [`curated/papers/`](../../papers/)）  
> **舰桥 `vessel://kb` 知识卡**：[`curated/kb/`](../../kb/README.md)  
> **Excel 摘要全表**：[`formal_papers_golf_2026-12-07.xlsx`](formal_papers_golf_2026-12-07.xlsx)

## 一、本期收录总览

| 分级 | 篇数 | 占全库比例 | 较上期新增 | 数据文件 |
|---|---:|---:|---:|---|
| **核心直接相关（Core）** | **234** | 0.97% | +234 | [`core_papers.tsv`](core_papers.tsv) · [`core_papers.jsonl`](core_papers.jsonl) |
| **底层理论与算法支撑（Support）** | **1,348** | 5.57% | +1,348 | [`support_papers.tsv`](support_papers.tsv) · [`support_papers.jsonl`](support_papers.jsonl) |
| **合计收录（Core + Support）** | **1,582** | 6.54% | +1,582 | — |
| 候选池淘汰（Irrelevant） | 1,963 | 8.11% | — | 缓存于 `curated/scores_golf_vision.jsonl` |

## 二、按 6 个工程赛道分布

| 赛道 | 覆盖方向 | Core 篇数 | Support 篇数 | 合计 | 详细清单 |
|---|---|---:|---:|---:|---|
| **极小高速模糊目标检测、反问题与稀疏恢复** (`tiny_obj_inv`) | 4K 高速高尔夫球运动拖影去模糊、超分与背景分离、病态线性/非线性反问题、稀疏恢复与压缩感知、低 SNR 运动目标检测 | 16 | 18 | **34** | [查看清单](by_track/tiny_obj_inv.md) |
| **持续学习、几何梯度冲突、正交投影与防遗忘蒸馏** (`continual_distill`) | 跨球场微调防遗忘、多任务/新旧域梯度冲突、正交梯度子空间投影（SGP/OGD）、师生知识蒸馏与轻量 Adapter/LoRA 迁移 | 16 | 280 | **296** | [查看清单](by_track/continual_distill.md) |
| **抗离群几何感知（GNC/IRLS）、气动弹道 ODE 与数值积分** (`robust_ode_ballistics`) | 渐进非凸化（GNC）/迭代重加权最小二乘（IRLS）/M-估计抗外点拟合、阻力/马格努斯气动弹道 ODE 单轨迹参数可辨识性、变步长/辛积分与落点混合动力学 | 99 | 708 | **807** | [查看清单](by_track/robust_ode_ballistics.md) |
| **单目 3D 几何、相机标定、深度与测距** (`monocular_3d_geom`) | 单目相机内外参标定、单应/PnP/对极几何、人物身高与地面约束单目测距、序列 Bundle Adjustment、光流与 3D 轨迹重建 | 15 | 80 | **95** | [查看清单](by_track/monocular_3d_geom.md) |
| **协变量漂移共形预测、不确定度校准与选择性拒识** (`conformal_selective`) | 跨球场/光照/镜头协变量漂移下的加权共形预测、置信度校准（ECE/Brier）、选择性拒识与 Fail-Closed 风险控制界 | 30 | 61 | **91** | [查看清单](by_track/conformal_selective.md) |
| **端侧量化、轻量神经算子与实时控制保证** (`edge_quant_ctrl`) | 移动端 CoreML/ANE 与边缘端 INT8/定点量化误差界、剪枝与紧凑神经算子、Lipschitz 稳定性界、实时状态估计与安全控制 | 58 | 201 | **259** | [查看清单](by_track/edge_quant_ctrl.md) |

## 三、按 arXiv 学科分布（Top 20）

| 排名 | arXiv 主分类 | Core 篇数 | Support 篇数 | 合计 |
|---:|---|---:|---:|---:|
| 1 | `cs.LG` | 44 | 403 | **447** |
| 2 | `math.OC` | 43 | 296 | **339** |
| 3 | `math.NA` | 42 | 141 | **183** |
| 4 | `eess.SY` | 18 | 138 | **156** |
| 5 | `stat.ML` | 15 | 86 | **101** |
| 6 | `stat.ME` | 9 | 54 | **63** |
| 7 | `math.ST` | 14 | 42 | **56** |
| 8 | `eess.SP` | 5 | 24 | **29** |
| 9 | `cs.IT` | 10 | 16 | **26** |
| 10 | `cs.CV` | 6 | 19 | **25** |
| 11 | `math.DS` | 5 | 18 | **23** |
| 12 | `cs.RO` | 2 | 17 | **19** |
| 13 | `stat.CO` | 0 | 14 | **14** |
| 14 | `cs.AI` | 2 | 10 | **12** |
| 15 | `math.CA` | 2 | 10 | **12** |
| 16 | `math.FA` | 0 | 8 | **8** |
| 17 | `cs.CG` | 1 | 7 | **8** |
| 18 | `eess.IV` | 3 | 3 | **6** |
| 19 | `math.PR` | 2 | 3 | **5** |
| 20 | `cs.DS` | 1 | 4 | **5** |

## 四、各赛道 Top 5 Core 论文

### 极小高速模糊目标检测、反问题与稀疏恢复（`tiny_obj_inv`）
- **[0.557]** `math.NA` · `disproof` (2021) Graph Laplacian for image deblurring — [arXiv](https://arxiv.org/abs/2102.10327) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2102.10327) · [上游源码](https://github.com/google-deepmind/formal-papers-2021/tree/main/arxiv/2102.10327) · [本仓源码](../../papers/2021/arxiv-2102.10327/)
- **[0.510]** `math.SP` · `disproof` (2025) Multi-resolution deconvolution — [arXiv](https://arxiv.org/abs/2512.23342) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2512.23342) · [上游源码](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2512.23342) · [本仓源码](../../papers/2025/arxiv-2512.23342/)
- **[0.509]** `math.NA` · `disproof` (2024) Analysis of Iterative Deblurring: No Explicit Noise — [arXiv](https://arxiv.org/abs/2407.03458) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2407.03458) · [上游源码](https://github.com/google-deepmind/formal-papers-2024/tree/main/arxiv/2407.03458) · [本仓源码](../../papers/2024/arxiv-2407.03458/)
- **[0.487]** `math.NA` · `standard` (2026) Wavelet-based multilevel framework for $\ell_1$-regularized image deblurring — [arXiv](https://arxiv.org/abs/2608.17123) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2608.17123) · [上游源码](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2608.17123) · [本仓源码](../../papers/2026/arxiv-2608.17123/)
- **[0.445]** `math.NA` · `standard` (2024) Deconvolution with a Box — [arXiv](https://arxiv.org/abs/2407.11685) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2407.11685) · [上游源码](https://github.com/google-deepmind/formal-papers-2024/tree/main/arxiv/2407.11685) · [本仓源码](../../papers/2024/arxiv-2407.11685/)

### 持续学习、几何梯度冲突、正交投影与防遗忘蒸馏（`continual_distill`）
- **[0.593]** `cs.CL` · `disproof` (2025) OPLoRA: Orthogonal Projection LoRA Prevents Catastrophic Forgetting during Parameter-Efficient Fine-Tuning — [arXiv](https://arxiv.org/abs/2510.13003) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2510.13003) · [上游源码](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2510.13003) · [本仓源码](../../papers/2025/arxiv-2510.13003/)
- **[0.568]** `cs.LG` · `disproof` (2026) Mitigating Forgetting in Continual Learning with Selective Gradient Projection — [arXiv](https://arxiv.org/abs/2603.26671) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2603.26671) · [上游源码](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2603.26671) · [本仓源码](../../papers/2026/arxiv-2603.26671/)
- **[0.547]** `cs.LG` · `disproof` (2024) A Retention-Centric Framework for Continual Learning with Guaranteed Model Developmental Safety — [arXiv](https://arxiv.org/abs/2410.03955) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2410.03955) · [上游源码](https://github.com/google-deepmind/formal-papers-2024/tree/main/arxiv/2410.03955) · [本仓源码](../../papers/2024/arxiv-2410.03955/)
- **[0.517]** `cs.LG` · `disproof` (2025) LoFT: Low-Rank Adaptation That Behaves Like Full Fine-Tuning — [arXiv](https://arxiv.org/abs/2505.21289) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2505.21289) · [上游源码](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2505.21289) · [本仓源码](../../papers/2025/arxiv-2505.21289/)
- **[0.512]** `cs.LG` · `standard` (2024) GeLoRA: Geometric Adaptive Ranks For Efficient LoRA Fine-tuning — [arXiv](https://arxiv.org/abs/2412.09250) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2412.09250) · [上游源码](https://github.com/google-deepmind/formal-papers-2024/tree/main/arxiv/2412.09250) · [本仓源码](../../papers/2024/arxiv-2412.09250/)

### 抗离群几何感知（GNC/IRLS）、气动弹道 ODE 与数值积分（`robust_ode_ballistics`）
- **[0.659]** `math.DS` · `standard` (2026) Identifiable Uniqueness of Impulsively Forced, Inert, and Stabilized Body Trajectories — [arXiv](https://arxiv.org/abs/2609.25545) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2609.25545) · [上游源码](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2609.25545) · [本仓源码](../../papers/2026/arxiv-2609.25545/)
- **[0.613]** `math.OC` · `disproof` (2026) Outlier-robust Autocovariance Least Square Estimation via Iteratively Reweighted Least Square — [arXiv](https://arxiv.org/abs/2603.08158) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2603.08158) · [上游源码](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2603.08158) · [本仓源码](../../papers/2026/arxiv-2603.08158/)
- **[0.606]** `math.OC` · `disproof` (2021) Identifiability Analysis of Linear Ordinary Differential Equation Systems with a Single Trajectory — [arXiv](https://arxiv.org/abs/2103.05660) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2103.05660) · [上游源码](https://github.com/google-deepmind/formal-papers-2021/tree/main/arxiv/2103.05660) · [本仓源码](../../papers/2021/arxiv-2103.05660/)
- **[0.582]** `math.ST` · `disproof` (2023) Error estimation and adaptive tuning for unregularized robust M-estimator — [arXiv](https://arxiv.org/abs/2312.13257) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2312.13257) · [上游源码](https://github.com/google-deepmind/formal-papers-2023/tree/main/arxiv/2312.13257) · [本仓源码](../../papers/2023/arxiv-2312.13257/)
- **[0.564]** `cs.CV` · `erratum` (2021) Certifiably Optimal Outlier-Robust Geometric Perception: Semidefinite Relaxations and Scalable Global Optimization — [arXiv](https://arxiv.org/abs/2109.03349) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2109.03349) · [上游源码](https://github.com/google-deepmind/formal-papers-2021/tree/main/arxiv/2109.03349) · [本仓源码](../../papers/2021/arxiv-2109.03349/)

### 单目 3D 几何、相机标定、深度与测距（`monocular_3d_geom`）
- **[0.572]** `math.OC` · `disproof` (2024) A novel algorithm for optimizing bundle adjustment in image sequence alignment — [arXiv](https://arxiv.org/abs/2411.06343) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2411.06343) · [上游源码](https://github.com/google-deepmind/formal-papers-2024/tree/main/arxiv/2411.06343) · [本仓源码](../../papers/2024/arxiv-2411.06343/)
- **[0.469]** `cs.CG` · `disproof` (2024) Computing Enclosing Depth — [arXiv](https://arxiv.org/abs/2402.12371) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2402.12371) · [上游源码](https://github.com/google-deepmind/formal-papers-2024/tree/main/arxiv/2402.12371) · [本仓源码](../../papers/2024/arxiv-2402.12371/)
- **[0.436]** `math.OC` · `disproof` (2021) Interpretation of Plug-and-Play (PnP) algorithms from a different angle — [arXiv](https://arxiv.org/abs/2106.07795) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2106.07795) · [上游源码](https://github.com/google-deepmind/formal-papers-2021/tree/main/arxiv/2106.07795) · [本仓源码](../../papers/2021/arxiv-2106.07795/)
- **[0.422]** `cs.CV` · `disproof` (2025) Cycle-Sync: Robust Global Camera Pose Estimation through Enhanced Cycle-Consistent Synchronization — [arXiv](https://arxiv.org/abs/2511.02329) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2511.02329) · [上游源码](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2511.02329) · [本仓源码](../../papers/2025/arxiv-2511.02329/)
- **[0.402]** `math.OC` · `disproof` (2026) Physics Matters in PnP: Recovery Guarantees with the MMSE and NN Denoisers — [arXiv](https://arxiv.org/abs/2607.29525) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2607.29525) · [上游源码](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2607.29525) · [本仓源码](../../papers/2026/arxiv-2607.29525/)

### 协变量漂移共形预测、不确定度校准与选择性拒识（`conformal_selective`）
- **[0.699]** `stat.ML` · `disproof` (2024) Bias-Aware Conformal Prediction for Metric-Based Imaging Pipelines — [arXiv](https://arxiv.org/abs/2410.05263) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2410.05263) · [上游源码](https://github.com/google-deepmind/formal-papers-2024/tree/main/arxiv/2410.05263) · [本仓源码](../../papers/2024/arxiv-2410.05263/)
- **[0.658]** `math.ST` · `disproof` (2026) Conformal Prediction Intervals with Tail-Specific Guarantees — [arXiv](https://arxiv.org/abs/2606.18199) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2606.18199) · [上游源码](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2606.18199) · [本仓源码](../../papers/2026/arxiv-2606.18199/)
- **[0.650]** `math.ST` · `standard` (2026) Full Conformal Prediction under Stochastic Non-Conformity Measure — [arXiv](https://arxiv.org/abs/2606.28730) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2606.28730) · [上游源码](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2606.28730) · [本仓源码](../../papers/2026/arxiv-2606.28730/)
- **[0.645]** `cs.LG` · `disproof` (2022) Batch Multivalid Conformal Prediction — [arXiv](https://arxiv.org/abs/2209.15145) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2209.15145) · [上游源码](https://github.com/google-deepmind/formal-papers-2022/tree/main/arxiv/2209.15145) · [本仓源码](../../papers/2022/arxiv-2209.15145/)
- **[0.637]** `stat.ME` · `disproof` (2024) Confidence on the Focal: Conformal Prediction with Selection-Conditional Coverage — [arXiv](https://arxiv.org/abs/2403.03868) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2403.03868) · [上游源码](https://github.com/google-deepmind/formal-papers-2024/tree/main/arxiv/2403.03868) · [本仓源码](../../papers/2024/arxiv-2403.03868/)

### 端侧量化、轻量神经算子与实时控制保证（`edge_quant_ctrl`）
- **[0.634]** `cs.AI` · `disproof` (2026) OSFP4: Joint Optimization of Diagonal Smoothing and Block Scales for NVFP4 Quantization — [arXiv](https://arxiv.org/abs/2610.08231) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2610.08231) · [上游源码](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2610.08231) · [本仓源码](../../papers/2026/arxiv-2610.08231/)
- **[0.623]** `eess.SP` · `disproof` (2021) Wideband and Entropy-Aware Deep Soft Bit Quantization — [arXiv](https://arxiv.org/abs/2110.09541) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2110.09541) · [上游源码](https://github.com/google-deepmind/formal-papers-2021/tree/main/arxiv/2110.09541) · [本仓源码](../../papers/2021/arxiv-2110.09541/)
- **[0.544]** `math.OC` · `disproof` (2025) A geometric perspective of state estimation using Kalman filters — [arXiv](https://arxiv.org/abs/2506.01086) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2506.01086) · [上游源码](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2506.01086) · [本仓源码](../../papers/2025/arxiv-2506.01086/)
- **[0.528]** `cs.IT` · `disproof` (2025) Improved Bounds on Access-Redundancy Tradeoffs in Quantized Linear Computations — [arXiv](https://arxiv.org/abs/2508.00183) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2508.00183) · [上游源码](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2508.00183) · [本仓源码](../../papers/2025/arxiv-2508.00183/)
- **[0.521]** `cs.LG` · `standard` (2026) Hierarchical Reinforcement Learning for Neural Network Compression (HiReLC): Pruning and Quantization — [arXiv](https://arxiv.org/abs/2606.26002) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2606.26002) · [上游源码](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2606.26002) · [本仓源码](../../papers/2026/arxiv-2606.26002/)

## 五、PaperLib 公共基础库映射

详见 [paperlib_relevant.md](paperlib_relevant.md)（14 个与高尔夫视觉/弹道物理/端侧蒸馏最相关的 `PaperLib/` 主题目录）。
