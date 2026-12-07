# PaperLib 与舰桥 / 投屏串流 / 工作站系统核心模块映射（2026-12-07）

本仓库根目录 `PaperLib/` 包含 **30 个数学与理论主题目录（84,032 个 Lean 模块）**。
下表精选与 **舰桥 v4 / Agent-Kit / LumeWorkspace / Chimeta-Connect / Workstation-Net-Kit / Lume-3DoF-SDK** 最相关的 **16 个 PaperLib 主题目录**：

| 优先级 | PaperLib 目录 | 中文对应 | 模块数 | 工程对应用途 |
|---|---|---|---:|---|
| 核心 | [`PaperLib/Logic`](../../../PaperLib/Logic) | 逻辑学 | 630 | 模态/认知/时序逻辑、跨组织策略推理与规则冲突消解（guard.rs / JustAct / CPL） |
| 核心 | [`PaperLib/Computability`](../../../PaperLib/Computability) | 可计算性理论 | 1,523 | 自动机、形式语言、协议/解析器可判定性与 Runtime/编译器语义基础 |
| 核心 | [`PaperLib/Order`](../../../PaperLib/Order) | 序理论 | 858 | 偏序、格理论（Lattice）、单调性、CRDT 与 Git 祖先链/状态机收敛基础 |
| 核心 | [`PaperLib/Probability`](../../../PaperLib/Probability) | 概率论 | 7,808 | 排队论、集中不等式（校准/共形预测）、随机调度、丢包滤波与断流概率 |
| 核心 | [`PaperLib/InformationTheory`](../../../PaperLib/InformationTheory) | 信息论 | 1,789 | 率失真、熵编码（ANS/极化码/无损图传）、信息泄露上界与隐蔽信道容量 |
| 核心 | [`PaperLib/Optimization`](../../../PaperLib/Optimization) | 优化理论 | 3,446 | 容量选品（AGENTS.md）、DAG/能耗/截止期调度、凸优化滤波容限与流形优化 |
| 高相关 | [`PaperLib/Data`](../../../PaperLib/Data) | 基础数据结构 | 201 | 哈希、树、图、位图与索引结构的形式化正确性基石（files.db / vessel://kb） |
| 高相关 | [`PaperLib/CategoryTheory`](../../../PaperLib/CategoryTheory) | 范畴论 | 1,218 | 组合式系统精化、观测等价、效应系统与模块化合约抽象 |
| 高相关 | [`PaperLib/Statistics`](../../../PaperLib/Statistics) | 统计学 | 1,227 | 分类器全量程校准、共形预测复用、重尾打分与外点鲁棒估计 |
| 高相关 | [`PaperLib/Combinatorics`](../../../PaperLib/Combinatorics) | 组合数学 | 8,540 | 依赖图着色（并行 Agent 协作）、故障连通性证书、编码缓存与投票社会选择 |
| 支撑 | [`PaperLib/Geometry`](../../../PaperLib/Geometry) | 几何学 | 5,079 | SO(3)/SE(3)/四元数球面插值、空间瓦片几何与测距定位几何 |
| 支撑 | [`PaperLib/LinearAlgebra`](../../../PaperLib/LinearAlgebra) | 线性代数 | 1,902 | SVD/低秩压缩、协方差交叉融合与信号滤波矩阵算子 |
| 支撑 | [`PaperLib/Dynamics`](../../../PaperLib/Dynamics) | 动力系统 | 2,772 | AI 谄媚回声阱动力学、多智能体演化博弈与 3DoF 姿态稳定控制 |
| 支撑 | [`PaperLib/Analysis`](../../../PaperLib/Analysis) | 分析学 | 18,941 | 傅里叶/信号处理、随机微分方程与压缩/滤波误差界分析 |
| 支撑 | [`PaperLib/NumericalAnalysis`](../../../PaperLib/NumericalAnalysis) | 数值分析 | 2,218 | 浮点误差界、数值稳定迭代求解与滤波精修 |
| 支撑 | [`PaperLib/ModelTheory`](../../../PaperLib/ModelTheory) | 模型论 | 672 | 规格可满足性、约束求解与形式化语义模型基础 |
