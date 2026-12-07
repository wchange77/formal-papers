# PaperLib 与高尔夫视觉 / 弹道物理 / 端侧蒸馏核心模块映射（2026-12-07）

本仓库根目录 `PaperLib/` 包含 **30 个数学与理论主题目录（84,032 个 Lean 模块）**。
下表精选与 **高尔夫 4K 极小高速球追踪 / 持续蒸馏 / 气动弹道 ODE / 单目测距 / 共形拒识 / 端侧部署** 最相关的 **14 个 PaperLib 主题目录**：

| 优先级 | PaperLib 目录 | 中文对应 | 模块数 | 工程对应用途 |
|---|---|---|---:|---|
| 核心 | [`PaperLib/Optimization`](../../../PaperLib/Optimization) | 优化理论 | 3,446 | 渐进非凸化(GNC)、IRLS/Huber 鲁棒回归、正交梯度投影(SGP)、近端/ADMM 反问题与 Bundle Adjustment 优化 |
| 核心 | [`PaperLib/NumericalAnalysis`](../../../PaperLib/NumericalAnalysis) | 数值分析 | 2,218 | Runge-Kutta/辛积分步长与截断误差界、非线性最小二乘(GN/LM)、Hermite 样条插值与端侧低精度浮点误差分析 |
| 核心 | [`PaperLib/Statistics`](../../../PaperLib/Statistics) | 统计学 | 1,227 | 协变量漂移加权共形预测、选择性拒识与误报率(FDR/FPR)控制、重尾外点鲁棒估计与全量程概率校准 |
| 核心 | [`PaperLib/Probability`](../../../PaperLib/Probability) | 概率论 | 7,808 | 非可交换/漂移集中不等式、卡尔曼/贝叶斯滤波误差界、随机梯度遗忘动力学与风险控制覆盖保证 |
| 核心 | [`PaperLib/Geometry`](../../../PaperLib/Geometry) | 几何学 | 5,079 | 单目射影几何、PnP/单应/对极约束、SO(3)/SE(3) 姿态流形与三维弹道空间重建 |
| 核心 | [`PaperLib/Dynamics`](../../../PaperLib/Dynamics) | 动力系统 | 2,772 | 气动阻力与马格努斯升力弹道 ODE 稳定性、单轨迹参数可辨识性、地面碰撞/首跳混合动力学 |
| 高相关 | [`PaperLib/Analysis`](../../../PaperLib/Analysis) | 分析学 | 18,941 | 病态反问题正则化(Tikhonov/TV)、傅里叶/小波去模糊、ODE 适定性与神经算子 Lipschitz 界 |
| 高相关 | [`PaperLib/LinearAlgebra`](../../../PaperLib/LinearAlgebra) | 线性代数 | 1,902 | SVD/低秩矩阵恢复、正交子空间投影算子、稀疏恢复受限等距性(RIP)与模型量化奇异值扰动 |
| 高相关 | [`PaperLib/InformationTheory`](../../../PaperLib/InformationTheory) | 信息论 | 1,789 | 稀疏恢复/压缩感知采样下界、知识蒸馏互信息与率失真量化比特预算 |
| 支撑 | [`PaperLib/MeasureTheory`](../../../PaperLib/MeasureTheory) | 测度论 | 1,173 | 协变量漂移密度比重加权、Wasserstein 域偏移度量与概率测度严格化 |
| 支撑 | [`PaperLib/GroupTheory`](../../../PaperLib/GroupTheory) | 群论 | 2,278 | 三维刚体变换李群 SO(3)/SE(3) 与等变视觉几何对称性 |
| 支撑 | [`PaperLib/Topology`](../../../PaperLib/Topology) | 拓扑学 | 2,043 | 轨迹流形连续性、优化景观连通性与持久特征稳定性 |
| 支撑 | [`PaperLib/Data`](../../../PaperLib/Data) | 基础数据结构 | 201 | 多帧候选追踪关联树/图索引与端侧低内存缓冲结构 |
| 支撑 | [`PaperLib/Computability`](../../../PaperLib/Computability) | 可计算性理论 | 1,523 | 神经网络量化/ReLU 分段线性可验证性与安全门控规约 |
