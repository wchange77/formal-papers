# PaperLib 与 AI MR/AR 眼镜相关核心模块映射（2026-12-07）

本仓库（Fork 自 `google-deepmind/formal-papers`）根目录下的 `PaperLib/` 包含 **30 个数学/理论主题目录（84,032 个 Lean 模块）**。
下表筛选出与 AI MR/AR 眼镜（SLAM、定位、手部/眼动追踪、3D 视觉、光学、端侧 AI、Runtime、空间音频）最相关的 **14 个 PaperLib 主题目录**：

| 优先级 | PaperLib 目录 | 中文对应 | 模块数 | 与 AI MR/AR 眼镜的对应用途 |
|---|---|---|---:|---|
| 核心 | [`PaperLib/Optimization`](../../PaperLib/Optimization) | 优化理论 | 3,446 | Bundle Adjustment、姿态图优化、凸/非凸/近端/锥优化、稀疏与鲁棒优化 |
| 核心 | [`PaperLib/Geometry`](../../PaperLib/Geometry) | 几何学 | 5,079 | 欧氏/度量/黎曼/射影几何、多面体与凸几何、SO(3)/SE(3) 与空间变换 |
| 核心 | [`PaperLib/NumericalAnalysis`](../../PaperLib/NumericalAnalysis) | 数值分析 | 2,218 | 非线性最小二乘、稀疏矩阵求解、数值积分、插值与误差界 |
| 核心 | [`PaperLib/LinearAlgebra`](../../PaperLib/LinearAlgebra) | 线性代数 | 1,902 | SVD/QR/特征值分解、正定矩阵、张量与低秩分解（SLAM/AI 推理基础） |
| 核心 | [`PaperLib/Probability`](../../PaperLib/Probability) | 概率论 | 7,808 | 卡尔曼/粒子滤波理论基础、高斯过程、集中不等式、马尔可夫与随机过程 |
| 核心 | [`PaperLib/Analysis`](../../PaperLib/Analysis) | 分析学 | 18,941 | 傅里叶/调和分析（信号与光学）、凸分析、变分法、矩阵分析、ODE/PDE |
| 高相关 | [`PaperLib/InformationTheory`](../../PaperLib/InformationTheory) | 信息论 | 1,789 | 率失真理论、视觉/音频压缩、传感器融合信息界与信道编码 |
| 高相关 | [`PaperLib/Statistics`](../../PaperLib/Statistics) | 统计学 | 1,227 | 鲁棒估计、外点剔除(RANSAC 理论基础)、高维统计与泛化误差界 |
| 高相关 | [`PaperLib/Dynamics`](../../PaperLib/Dynamics) | 动力系统 | 2,772 | 运动学/惯性轨迹稳定性、控制与状态演化、平滑流形动力学 |
| 支撑 | [`PaperLib/Computability`](../../PaperLib/Computability) | 可计算性理论 | 1,523 | 形式验证、自动机、复杂度与 Runtime/编译器语义基础 |
| 支撑 | [`PaperLib/Topology`](../../PaperLib/Topology) | 拓扑学 | 2,043 | 流形拓扑、网格与形状连续性、持久同调/形状匹配基础 |
| 支撑 | [`PaperLib/MeasureTheory`](../../PaperLib/MeasureTheory) | 测度论 | 1,173 | 最优传输(Wasserstein)、概率测度与积分严格化基础 |
| 支撑 | [`PaperLib/GroupTheory`](../../PaperLib/GroupTheory) | 群论 | 2,278 | 李群/对称群与三维刚体变换群基础 |
| 支撑 | [`PaperLib/Data`](../../PaperLib/Data) | 基础数据结构 | 201 | 图/树/空间索引等形式化数据结构基础 |

### 快速检索命令（本仓库自带工具）
```bash
python3 scripts/search_paper_lib.py --topics Optimization
python3 scripts/search_paper_lib.py --topics Geometry
python3 scripts/search_paper_lib.py --topics NumericalAnalysis
```
