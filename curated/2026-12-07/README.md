# AI MR/AR 眼镜相关形式化论文精选快照（2026-12-07）

> **筛选日期**：`2026-12-07`  
> **上游目录快照**：`2026-12-06T09:29:09Z`（`pinned_tag: v4.36.0`，全库共 **24,205 篇**）  
> **决策筛选引擎**：`Karpo Decision 4B (ubuntu Qwen3.5-4B)`（一阶段高召回预筛 **3,970 篇** → 二阶段 Karpo Decision 4B 逐篇概率打分；`Core` 判定口径：非无关且 `p_core >= 0.15` 或 `argmax=core`，其余 `support` 归入底层支撑）  
> **本仓已同步核心论文源码**：**212 篇**（位于 [`curated/papers/`](../papers/)）

> **Excel 逐篇摘要解读表**：[`formal_papers_xr_2026-12-07.xlsx`](formal_papers_xr_2026-12-07.xlsx)（含全部 213 篇 Core + 1,655 篇 Support 的中文简要解读、AI 眼镜价值与原文 Abstract）  

## 一、本期收录总览

| 分级 | 篇数 | 占全库比例 | 较上期新增 | 数据文件 |
|---|---:|---:|---:|---|
| **核心直接相关（Core）** | **213** | 0.88% | +213 | [`core_papers.tsv`](core_papers.tsv) · [`core_papers.jsonl`](core_papers.jsonl) |
| **底层数学与算法支撑（Support）** | **1,655** | 6.84% | +1,655 | [`support_papers.tsv`](support_papers.tsv) · [`support_papers.jsonl`](support_papers.jsonl) |
| **合计收录（Core + Support）** | **1,868** | 7.72% | +1,868 | — |
| 候选池淘汰（Irrelevant） | 2,102 | 8.68% | — | 缓存于 `curated/scores_all.jsonl` |

## 二、按 8 大工程赛道分布

| 赛道 | 覆盖范围 | Core 篇数 | Support 篇数 | 合计 | 详细清单 |
|---|---|---:|---:|---:|---|
| **SLAM 与 6DoF 定位/传感器融合** (`slam_loc`) | VO/VIO、位姿估计、Bundle Adjustment、相机标定、点云配准、卡尔曼/贝叶斯滤波、SE(3)/SO(3)/四元数几何 | 54 | 12 | **66** | [查看清单](by_track/slam_loc.md) |
| **手部/眼动/人体追踪与 XR 交互** (`tracking_hci`) | 手势与手部骨架追踪、运动学正逆解(IK/FK)、眼动/注视点估计、多目标追踪、可穿戴/第一视角人机交互 | 4 | 0 | **4** | [查看清单](by_track/tracking_hci.md) |
| **视觉识别、3D 感知与实时渲染** (`vision_3d`) | 目标检测/分割/识别、双目深度与光流、3D 重建、NeRF/3DGS/辐射场、网格与曲线、图像去噪/超分/压缩感知 | 34 | 33 | **67** | [查看清单](by_track/vision_3d.md) |
| **光学显示与计算成像** (`optics_display`) | 波导/衍射光学、全息显示、波前与像差重建、光场与透镜建模、双目显示光学 | 6 | 3 | **9** | [查看清单](by_track/optics_display.md) |
| **端侧 AI 推理与模型压缩** (`edge_ai`) | 量化、剪枝、知识蒸馏、低秩/LoRA、稀疏编码、高效 Transformer/CNN/扩散模型与机器学习理论 | 49 | 171 | **220** | [查看清单](by_track/edge_ai.md) |
| **Runtime、实时调度与系统/编译器** (`runtime_sys`) | 实时调度、低延迟流水线、嵌入式虚拟机/编译器、内存与缓存、无锁并发与同步、异构/边缘能效 | 17 | 2 | **19** | [查看清单](by_track/runtime_sys.md) |
| **空间音频、语音与信号处理** (`audio_signal`) | 麦克风阵列波束成形、声源定位(DOA)、降噪/回声消除、语音分离、双耳空间音频、小波/滤波器与采样理论 | 12 | 8 | **20** | [查看清单](by_track/audio_signal.md) |
| **底层数学与控制理论支撑** (`math_control`) | 黎曼/流形优化、凸/非凸/ADMM/SDP/近端求解、MPC/LQR/Lyapunov/控制屏障函数、最优传输、矩阵/张量补全、计算几何 | 37 | 1,426 | **1,463** | [查看清单](by_track/math_control.md) |

## 三、按 arXiv 学科分布（Top 20，含数学/计算机/电子工程/物理光学/统计）

| 排名 | arXiv 主分类 | Core 篇数 | Support 篇数 | 合计 |
|---:|---|---:|---:|---:|
| 1 | `cs.LG` | 47 | 574 | **621** |
| 2 | `math.OC` | 23 | 445 | **468** |
| 3 | `eess.SY` | 10 | 120 | **130** |
| 4 | `stat.ML` | 4 | 124 | **128** |
| 5 | `math.NA` | 8 | 110 | **118** |
| 6 | `cs.IT` | 22 | 35 | **57** |
| 7 | `eess.SP` | 10 | 31 | **41** |
| 8 | `math.ST` | 3 | 36 | **39** |
| 9 | `cs.CV` | 21 | 13 | **34** |
| 10 | `cs.CG` | 5 | 16 | **21** |
| 11 | `cs.AI` | 1 | 20 | **21** |
| 12 | `math` | 12 | 8 | **20** |
| 13 | `stat.ME` | 1 | 17 | **18** |
| 14 | `cs.RO` | 4 | 11 | **15** |
| 15 | `cs.DS` | 4 | 7 | **11** |
| 16 | `cs.DC` | 5 | 4 | **9** |
| 17 | `math.MG` | 2 | 6 | **8** |
| 18 | `eess.IV` | 4 | 4 | **8** |
| 19 | `math.PR` | 2 | 6 | **8** |
| 20 | `math.FA` | 0 | 6 | **6** |

## 四、各赛道高分精选样例（每赛道 Top 5 Core）

### SLAM 与 6DoF 定位/传感器融合（`slam_loc`）
- **[0.786]** `cs.CV` (2025) Cycle-Sync: Robust Global Camera Pose Estimation through Enhanced Cycle-Consistent Synchronization — [arXiv](https://arxiv.org/abs/2511.02329) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2511.02329) · [上游源码](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2511.02329) · [本仓源码](../papers/2025/arxiv-2511.02329/)
- **[0.675]** `cs.RO` (2021) Active SLAM over Continuous Trajectory and Control: A Covariance-Feedback Approach — [arXiv](https://arxiv.org/abs/2110.07546) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2110.07546) · [上游源码](https://github.com/google-deepmind/formal-papers-2021/tree/main/arxiv/2110.07546) · [本仓源码](../papers/2021/arxiv-2110.07546/)
- **[0.643]** `math.OC` (2025) An Efficient Algorithm for Learning-Based Visual Localization — [arXiv](https://arxiv.org/abs/2511.04232) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2511.04232) · [上游源码](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2511.04232) · [本仓源码](../papers/2025/arxiv-2511.04232/)
- **[0.619]** `math.OC` (2024) A novel algorithm for optimizing bundle adjustment in image sequence alignment — [arXiv](https://arxiv.org/abs/2411.06343) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2411.06343) · [上游源码](https://github.com/google-deepmind/formal-papers-2024/tree/main/arxiv/2411.06343) · [本仓源码](../papers/2024/arxiv-2411.06343/)
- **[0.506]** `cs.RO` (2022) A regularization-patching dual quaternion optimization method for solving the hand-eye calibration problem — [arXiv](https://arxiv.org/abs/2209.07870) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2209.07870) · [上游源码](https://github.com/google-deepmind/formal-papers-2022/tree/main/arxiv/2209.07870) · [本仓源码](../papers/2022/arxiv-2209.07870/)

### 手部/眼动/人体追踪与 XR 交互（`tracking_hci`）
- **[0.413]** `cs.IT` (2021) Randomized Multiple Model Multiple Hypothesis Tracking — [arXiv](https://arxiv.org/abs/2105.01379) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2105.01379) · [上游源码](https://github.com/google-deepmind/formal-papers-2021/tree/main/arxiv/2105.01379) · [本仓源码](../papers/2021/arxiv-2105.01379/)
- **[0.383]** `math.OC` (2020) Utility and Privacy in Object Tracking from Video Stream using Kalman Filter — [arXiv](https://arxiv.org/abs/2006.08098) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2006.08098) · [上游源码](https://github.com/google-deepmind/formal-papers-2020/tree/main/arxiv/2006.08098) · [本仓源码](../papers/2020/arxiv-2006.08098/)
- **[0.347]** `eess.SY` (2024) Predictive Linear Online Tracking for Unknown Targets — [arXiv](https://arxiv.org/abs/2402.10036) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2402.10036) · [上游源码](https://github.com/google-deepmind/formal-papers-2024/tree/main/arxiv/2402.10036) · [本仓源码](../papers/2024/arxiv-2402.10036/)
- **[0.290]** `eess.SY` (2024) Online Residual Learning from Offline Experts for Pedestrian Tracking — [arXiv](https://arxiv.org/abs/2409.04069) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2409.04069) · [上游源码](https://github.com/google-deepmind/formal-papers-2024/tree/main/arxiv/2409.04069) · [本仓源码](../papers/2024/arxiv-2409.04069/)

### 视觉识别、3D 感知与实时渲染（`vision_3d`）
- **[0.433]** `cs.CV` (2024) An Image Segmentation Model with Transformed Total Variation — [arXiv](https://arxiv.org/abs/2406.00571) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2406.00571) · [上游源码](https://github.com/google-deepmind/formal-papers-2024/tree/main/arxiv/2406.00571) · [本仓源码](../papers/2024/arxiv-2406.00571/)
- **[0.413]** `cs.CV` (2022) Feature-Adaptive Interactive Thresholding of Large 3D Volumes — [arXiv](https://arxiv.org/abs/2210.06961) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2210.06961) · [上游源码](https://github.com/google-deepmind/formal-papers-2022/tree/main/arxiv/2210.06961) · [本仓源码](../papers/2022/arxiv-2210.06961/)
- **[0.392]** `cs.CV` (2026) HOT-POT: Optimal Transport for Sparse Stereo Matching — [arXiv](https://arxiv.org/abs/2601.12423) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2601.12423) · [上游源码](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2601.12423) · [本仓源码](../papers/2026/arxiv-2601.12423/)
- **[0.385]** `cs.CG` (2024) Computing Enclosing Depth — [arXiv](https://arxiv.org/abs/2402.12371) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2402.12371) · [上游源码](https://github.com/google-deepmind/formal-papers-2024/tree/main/arxiv/2402.12371) · [本仓源码](../papers/2024/arxiv-2402.12371/)
- **[0.344]** `eess.SP` (2023) Modeling and Quickest Detection of a Rapidly Approaching Object — [arXiv](https://arxiv.org/abs/2303.02324) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2303.02324) · [上游源码](https://github.com/google-deepmind/formal-papers-2023/tree/main/arxiv/2303.02324) · [本仓源码](../papers/2023/arxiv-2303.02324/)

### 光学显示与计算成像（`optics_display`）
- **[0.684]** `math-ph` (2026) Which Waveguide Network Realizes a Prescribed Transmission Profile? An Exact Forward Construction — [arXiv](https://arxiv.org/abs/2606.23645) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2606.23645) · [上游源码](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2606.23645) · [本仓源码](../papers/2026/arxiv-2606.23645/)
- **[0.627]** `physics.optics` (2025) A Hybrid Zernike-Lyapunov Framework for Aberration-Based Statistical Wavefront Reconstruction of Chaotic Optical Surfaces — [arXiv](https://arxiv.org/abs/2506.16847) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2506.16847) · [上游源码](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2506.16847) · [本仓源码](../papers/2025/arxiv-2506.16847/)
- **[0.561]** `physics.optics` (2025) Guided modes of helical waveguides — [arXiv](https://arxiv.org/abs/2506.03276) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2506.03276) · [上游源码](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2506.03276) · [本仓源码](../papers/2025/arxiv-2506.03276/)
- **[0.470]** `cs.IT` (2026) Rate Maximization for Multi-Waveguide PASS: A Hierarchical User Scheduling and Joint Optimization Framework — [arXiv](https://arxiv.org/abs/2605.29627) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2605.29627) · [上游源码](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2605.29627) · [本仓源码](../papers/2026/arxiv-2605.29627/)
- **[0.418]** `nlin.CD` (2021) Propagation of rays in 2D and 3D waveguides: a stability analysis with Lyapunov and Reversibility fast indicators — [arXiv](https://arxiv.org/abs/2101.04589) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2101.04589) · [上游源码](https://github.com/google-deepmind/formal-papers-2021/tree/main/arxiv/2101.04589) · [本仓源码](../papers/2021/arxiv-2101.04589/)

### 端侧 AI 推理与模型压缩（`edge_ai`）
- **[0.773]** `cs.LG` (2026) PACE: Prune-And-Compress Ensemble Models — [arXiv](https://arxiv.org/abs/2605.06278) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2605.06278) · [上游源码](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2605.06278) · [本仓源码](../papers/2026/arxiv-2605.06278/)
- **[0.749]** `cs.AI` (2026) OSFP4: Joint Optimization of Diagonal Smoothing and Block Scales for NVFP4 Quantization — [arXiv](https://arxiv.org/abs/2610.08231) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2610.08231) · [上游源码](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2610.08231) · [本仓源码](../papers/2026/arxiv-2610.08231/)
- **[0.734]** `cs.LG` (2026) Hierarchical Reinforcement Learning for Neural Network Compression (HiReLC): Pruning and Quantization — [arXiv](https://arxiv.org/abs/2606.26002) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2606.26002) · [上游源码](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2606.26002) · [本仓源码](../papers/2026/arxiv-2606.26002/)
- **[0.641]** `eess.SP` (2021) Wideband and Entropy-Aware Deep Soft Bit Quantization — [arXiv](https://arxiv.org/abs/2110.09541) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2110.09541) · [上游源码](https://github.com/google-deepmind/formal-papers-2021/tree/main/arxiv/2110.09541) · [本仓源码](../papers/2021/arxiv-2110.09541/)
- **[0.605]** `cs.LG` (2022) Channel Pruning In Quantization-aware Training: An Adaptive Projection-gradient Descent-shrinkage-splitting Method — [arXiv](https://arxiv.org/abs/2204.04375) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2204.04375) · [上游源码](https://github.com/google-deepmind/formal-papers-2022/tree/main/arxiv/2204.04375) · [本仓源码](../papers/2022/arxiv-2204.04375/)

### Runtime、实时调度与系统/编译器（`runtime_sys`）
- **[0.626]** `cs.PL` (2015) Implementing a Small Parsing Virtual Machine on Embedded Systems — [arXiv](https://arxiv.org/abs/1511.03406) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-1511.03406) · [上游源码](https://github.com/google-deepmind/formal-papers-2015/tree/main/arxiv/1511.03406) · [本仓源码](../papers/2015/arxiv-1511.03406/)
- **[0.600]** `cs.DS` (2022) Streaming Algorithms for Multitasking Scheduling with Shared Processing — [arXiv](https://arxiv.org/abs/2204.01970) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2204.01970) · [上游源码](https://github.com/google-deepmind/formal-papers-2022/tree/main/arxiv/2204.01970) · [本仓源码](../papers/2022/arxiv-2204.01970/)
- **[0.563]** `cs.LG` (2025) Online Scheduling for LLM Inference with KV Cache Constraints — [arXiv](https://arxiv.org/abs/2502.07115) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2502.07115) · [上游源码](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2502.07115) · [本仓源码](../papers/2025/arxiv-2502.07115/)
- **[0.463]** `math` (2024) Fixed Order Scheduling with Deadlines — [arXiv](https://arxiv.org/abs/2412.10760) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2412.10760) · [上游源码](https://github.com/google-deepmind/formal-papers-2024/tree/main/arxiv/2412.10760) · [本仓源码](../papers/2024/arxiv-2412.10760/)
- **[0.411]** `math` (2025) Global Predecessor Indexing: Avoiding Binary Search in Weighted Job Scheduling — [arXiv](https://arxiv.org/abs/2506.22922) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2506.22922) · [上游源码](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2506.22922) · [本仓源码](../papers/2025/arxiv-2506.22922/)

### 空间音频、语音与信号处理（`audio_signal`）
- **[0.623]** `eess.AS` (2025) Direction-of-Arrival and Noise Covariance Matrix joint estimation for beamforming — [arXiv](https://arxiv.org/abs/2511.10639) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2511.10639) · [上游源码](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2511.10639) · [本仓源码](../papers/2025/arxiv-2511.10639/)
- **[0.417]** `cs.IT` (2022) Enhanced Low-Redundancy Restricted Array for Direction of Arrival Estimation — [arXiv](https://arxiv.org/abs/2208.05263) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2208.05263) · [上游源码](https://github.com/google-deepmind/formal-papers-2022/tree/main/arxiv/2208.05263) · [本仓源码](../papers/2022/arxiv-2208.05263/)
- **[0.415]** `eess.SP` (2021) Ambiguities in Direction-of-Arrival Estimation with Linear Arrays — [arXiv](https://arxiv.org/abs/2110.10756) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2110.10756) · [上游源码](https://github.com/google-deepmind/formal-papers-2021/tree/main/arxiv/2110.10756) · [本仓源码](../papers/2021/arxiv-2110.10756/)
- **[0.382]** `eess.SP` (2022) Maximum Likelihood-based Gridless DoA Estimation Using Structured Covariance Matrix Recovery and SBL with Grid Refinement — [arXiv](https://arxiv.org/abs/2210.03266) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2210.03266) · [上游源码](https://github.com/google-deepmind/formal-papers-2022/tree/main/arxiv/2210.03266) · [本仓源码](../papers/2022/arxiv-2210.03266/)
- **[0.349]** `physics.flu-dyn` (2024) A boostlet transform for wave-based acoustic signal processing in space-time — [arXiv](https://arxiv.org/abs/2403.11362) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2403.11362) · [上游源码](https://github.com/google-deepmind/formal-papers-2024/tree/main/arxiv/2403.11362) · [本仓源码](../papers/2024/arxiv-2403.11362/)

### 底层数学与控制理论支撑（`math_control`）
- **[0.382]** `math` (2025) Cheesemap: A High-Performance Point-Indexing Data Structure for Neighbor Search in LiDAR Data — [arXiv](https://arxiv.org/abs/2502.11602) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2502.11602) · [上游源码](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2502.11602) · [本仓源码](../papers/2025/arxiv-2502.11602/)
- **[0.284]** `cs.CG` (2024) Euclidean Maximum Matchings in the Plane---Local to Global — [arXiv](https://arxiv.org/abs/2405.20424) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2405.20424) · [上游源码](https://github.com/google-deepmind/formal-papers-2024/tree/main/arxiv/2405.20424) · [本仓源码](../papers/2024/arxiv-2405.20424/)
- **[0.282]** `math.OC` (2024) Nonrigid Surface Registration: Gradient Calculations — [arXiv](https://arxiv.org/abs/2401.02449) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2401.02449) · [上游源码](https://github.com/google-deepmind/formal-papers-2024/tree/main/arxiv/2401.02449) · [本仓源码](../papers/2024/arxiv-2401.02449/)
- **[0.259]** `cs.CV` (2023) Analyzing Deviations of Dyadic Lines in Fast Hough Transform — [arXiv](https://arxiv.org/abs/2311.10064) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2311.10064) · [上游源码](https://github.com/google-deepmind/formal-papers-2023/tree/main/arxiv/2311.10064) · [本仓源码](../papers/2023/arxiv-2311.10064/)
- **[0.257]** `cs.CV` (2021) Certifiably Optimal Outlier-Robust Geometric Perception: Semidefinite Relaxations and Scalable Global Optimization — [arXiv](https://arxiv.org/abs/2109.03349) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2109.03349) · [上游源码](https://github.com/google-deepmind/formal-papers-2021/tree/main/arxiv/2109.03349) · [本仓源码](../papers/2021/arxiv-2109.03349/)

## 五、PaperLib 公共基础库映射

详见 [paperlib_relevant.md](paperlib_relevant.md)（精选 14 个与 XR/AI 眼镜最相关的 `PaperLib/` 主题目录）。
