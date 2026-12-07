# 抗离群几何（GNC/IRLS）、气动弹道 ODE 可辨识性与单目 3D 测距

> 更新日期：`2026-12-07` ｜ 赛道：`robust_ode_ballistics + monocular_3d_geom` ｜ 来源：Google DeepMind Formal Papers（Lean 4 机检通过）  
> 适用项目：golf-trajectory-model（Stage-3 full_arc_pipeline.py、ShortArcPriorV3B、off_bay_origin）、PersonRangeFinder（App 6 单目测距与相机标定）  
> 召回关键词：Stage-3 外点拟合、顶边回弹与球垫瞬移非对称污染、GNC/IRLS/Tukey、短弧 5 参可辨识性、off_bay_origin 反推误杀、VFR 非均匀步长积分、单目纯方位测距下界、序列 BA  
> 对应 PaperLib：`PaperLib/Optimization、PaperLib/NumericalAnalysis、PaperLib/Dynamics、PaperLib/Geometry`

## 一、设计核对项（Stage-3 弹道拟合与 App 6 测距评审）

1. 非对称污染下中位数与 Huber 估计器存在渐近偏置，而 Tukey 双权估计器保持一致（2502.09145）。顶边钳位回弹（7 杆）和尾帧瞬移回球垫（`1102/120`）属于单侧非对称外点，Stage-3 拟合应从纯 L2/Huber 升级为原始-对偶轻量 IRLS（2510.01729）+ Tukey 红降或截尾最小二乘 LTS（2604.11584）；强外点场景可参考稀疏 SDP/GNC 全局认证（2109.03349）。
2. 短观测弧段（4–15 帧）拟合 5 维弹道参数（初速、仰角、方位角、阻力、侧旋）前，用敏感度矩阵列子集选择 CSS（2205.04203）和单轨迹定量可辨识度（2103.05660）切分可辨识与不可辨识子空间，不可辨识参数交由 `ShortArcPriorV3B` 正则固定，再以降维 LM 只精修可辨识参数（2609.37308）。
3. `off_bay_origin` 在 `full_arc_pipeline.py:2258` 对 `1121/062`（准确近场种）与 `1121/070`（高空晚种 `y=0.24`）清空了 Stage-2 观测点并写回 `no_launch`。应将两点线性反推改为带阻力的曲线反推，并结合动力学唯一性判据（2609.25545）、Hermite 变分力学衔接（2201.07327）及原生非均匀 VFR 网格积分（2105.05668）。
4. App 6 单目测距评估 `1.30–1.40 yd` 精度边界时，对照对数极坐标纯方位追踪闭式矩解（2406.19599）与外在曲率修正 CRB 下界（2509.17886）；多帧机位自标定可采用最优控制 BA 算法（2411.06343）降低初值敏感度。

## 二、形式化定理清单（14 篇，基于 arXiv 原摘要核验）

### `arxiv-2109.03349` · Certifiably Optimal Outlier-Robust Geometric Perception: Semidefinite Relaxations and Scalable Global Optimization
- 元数据：`Core` (`p_core=0.564`) ｜ `cs.CV` ｜ `2021` ｜ 公理 `erratum` ｜ 577 定理 / 11,442 行 Lean ｜ [arXiv:2109.03349](https://arxiv.org/abs/2109.03349) ｜ 源码：`curated/papers/2021/arxiv-2109.03349/`
- 结论：构造稀疏半正定松弛框架与混合求解器 STRIDE，在高达 90% 外点比例下仍可快速求得带全局最优证书的几何感知解。
- 落点：Stage-3 高外点污染（挥杆反光、背景杂波混入观测点）的全局抗离群几何估计参考。

### `arxiv-2502.09145` · On (in)consistency of M-estimators under contamination
- 元数据：`Core` (`p_core=0.434`) ｜ `math.ST` ｜ `2025` ｜ 公理 `disproof` ｜ 215 定理 / 9,467 行 Lean ｜ [arXiv:2502.09145](https://arxiv.org/abs/2502.09145) ｜ 源码：`curated/papers/2025/arxiv-2502.09145/`
- 结论：证明在非对称污染下中位数、Huber 估计器以及常见尺度估计器 MAD/IQR 均不一致，而 Tukey 双权估计器保持一致。
- 落点：顶边回弹与球垫回跳属单侧非对称外点，Stage-3 应选 Tukey 红降损失或显式尾段剪枝，避免仅依赖 Huber 损失。

### `arxiv-2510.01729` · Improved $\ell_{p}$ Regression via Iteratively Reweighted Least Squares
- 元数据：`Core` (`p_core=0.368`) ｜ `cs.DS` ｜ `2025` ｜ 公理 `disproof` ｜ 296 定理 / 9,571 行 Lean ｜ [arXiv:2510.01729](https://arxiv.org/abs/2510.01729) ｜ 源码：`curated/papers/2025/arxiv-2510.01729/`
- 结论：基于原始-对偶框架提出最优复杂度的轻量 IRLS 算法求解 $\ell_p$ 回归，兼顾理论复杂度与数值速度。
- 落点：替换或升级 Stage-3 内部最小二乘内核，以极低端侧耗时支持 $\ell_p$ 抗外点拟合。

### `arxiv-2603.08158` · Outlier-robust Autocovariance Least Square Estimation via Iteratively Reweighted Least Square
- 元数据：`Core` (`p_core=0.613`) ｜ `math.OC` ｜ `2026` ｜ 公理 `disproof` ｜ 374 定理 / 6,074 行 Lean ｜ [arXiv:2603.08158](https://arxiv.org/abs/2603.08158) ｜ 源码：`curated/papers/2026/arxiv-2603.08158/`
- 结论：针对传统 ALS 噪声协方差估计对量测外点敏感的问题，提出两层抗离群算法 ALS-IRLS 提升强外点下卡尔曼噪声估计稳健性。
- 落点：Stage-2/3 追踪滤波量测噪声估计降权，防止单帧错检拉爆观测协方差。

### `arxiv-2604.11584` · Computation of Least Trimmed Squares: A Branch-and-Bound framework with Hyperplane Arrangement Enhancements
- 元数据：`Core` (`p_core=0.542`) ｜ `math.OC` ｜ `2026` ｜ 公理 `disproof` ｜ 322 定理 / 13,971 行 Lean ｜ [arXiv:2604.11584](https://arxiv.org/abs/2604.11584) ｜ 源码：`curated/papers/2026/arxiv-2604.11584/`
- 结论：将超平面排列结构嵌入透视重构的混合整数分支定界框架，显著收紧惩罚最小截尾二乘（LTS）松弛界。
- 落点：短弧观测（$n \le 30$）剔除整段异常尾点时的截尾最小二乘求解参考。

### `arxiv-2609.25545` · Identifiable Uniqueness of Impulsively Forced, Inert, and Stabilized Body Trajectories
- 元数据：`Core` (`p_core=0.659`) ｜ `math.DS` ｜ `2026` ｜ 公理 `standard` ｜ 533 定理 / 9,190 行 Lean ｜ [arXiv:2609.25545](https://arxiv.org/abs/2609.25545) ｜ 源码：`curated/papers/2026/arxiv-2609.25545/`
- 结论：建立惯性飞行、脉冲外力与主动受控三类参考动力学的可辨识唯一性条件，依靠扰动响应特征严格区分不同物理驱动机制。
- 落点：Stage-3 区分高尔夫球自由飞行（重力+气动阻力）与球杆挥动、人像反光等非弹道伪轨迹。

### `arxiv-2103.05660` · Identifiability Analysis of Linear Ordinary Differential Equation Systems with a Single Trajectory
- 元数据：`Core` (`p_core=0.606`) ｜ `math.OC` ｜ `2021` ｜ 公理 `disproof` ｜ 656 定理 / 14,263 行 Lean ｜ [arXiv:2103.05660](https://arxiv.org/abs/2103.05660) ｜ 源码：`curated/papers/2021/arxiv-2103.05660/`
- 结论：面向仅有一条初值轨迹的线性 ODE 参数反演，提出抗数据噪声的连续定量可辨识性度量指标。
- 落点：短弧观测拟合前定量评估参数可辨识度，决定直接求解、启用先验或拒识。

### `arxiv-2205.04203` · Robust Parameter Identifiability Analysis via Column Subset Selection
- 元数据：`Core` (`p_core=0.400`) ｜ `math.NA` ｜ `2022` ｜ 公理 `disproof` ｜ 388 定理 / 8,270 行 Lean ｜ [arXiv:2205.04203](https://arxiv.org/abs/2205.04203) ｜ 源码：`curated/papers/2022/arxiv-2205.04203/`
- 结论：直接对敏感度矩阵做列子集选择（CSS）替代 Fisher 矩阵特征值分解，以相同计算复杂度更稳健地识别可辨识与不可辨识参数子集。
- 落点：Stage-3 5 参拟合实时判定哪些参数可从观测弧段反演、哪些参数需锁定到 `ShortArcPriorV3B`。

### `arxiv-2609.37308` · Hybrid Joint-Selective Optimization: Reduced-Space Levenberg-Marquardt Refinement of Low-Dimensional Parameters of Interest
- 元数据：`Core` (`p_core=0.421`) ｜ `math.NA` ｜ `2026` ｜ 公理 `standard` ｜ 142 定理 / 2,231 行 Lean ｜ [arXiv:2609.37308](https://arxiv.org/abs/2609.37308) ｜ 源码：`curated/papers/2026/arxiv-2609.37308/`
- 结论：先做全局一阶优化，再冻结辅助变量、仅在关键低维参数子空间运行降维 LM 精修（HJSO），提升收敛速度与精度。
- 落点：对应 Stage-3 先粗网格/一阶初值搜索、再在低维可辨识弹道参数子空间跑 LM 精修的二阶段流程。

### `arxiv-2105.05668` · Variable stepsize SDIMSIMs for ordinary differential equations
- 元数据：`Core` (`p_core=0.380`) ｜ `math.NA` ｜ `2021` ｜ 公理 `disproof` ｜ 276 定理 / 7,371 行 Lean ｜ [arXiv:2105.05668](https://arxiv.org/abs/2105.05668) ｜ 源码：`curated/papers/2021/arxiv-2105.05668/`
- 结论：直接在非均匀时间网格构造四阶以内显式变步长二阶导数一般线性方法（SDIMSIMs），并验证非刚性 ODE 收敛阶。
- 落点：适配 iPhone VFR 视频原生非均匀 PTS 间隔直接做弹道积分，省去等间隔重采样误差。

### `arxiv-2201.07327` · Hermite-based, One-step, Variational and Galerkin Time Integrators for Mechanical Systems
- 元数据：`Core` (`p_core=0.344`) ｜ `math.NA` ｜ `2022` ｜ 公理 `disproof` ｜ 349 定理 / 7,989 行 Lean ｜ [arXiv:2201.07327](https://arxiv.org/abs/2201.07327) ｜ 源码：`curated/papers/2022/arxiv-2201.07327/`
- 结论：以 Hermite 多项式同步离散位形与速度，经拉格朗日-达朗贝尔变分与 Galerkin 残差法导出保位置-速度连续的单步力学积分器。
- 落点：改进 Stage-3 顶边出画/再入画段的 Hermite 样条拼接，维持两端速度与动力学一致。

### `arxiv-2406.19599` · An insightful approach to bearings-only tracking in log-polar coordinates
- 元数据：`Core` (`p_core=0.343`) ｜ `physics.data-an` ｜ `2024` ｜ 公理 `disproof` ｜ 529 定理 / 10,847 行 Lean ｜ [arXiv:2406.19599](https://arxiv.org/abs/2406.19599) ｜ 源码：`curated/papers/2024/arxiv-2406.19599/`
- 结论：在对数极坐标下导出纯方位角目标追踪的闭式一至四阶矩解，改进 UKF 免除 Sigma 点传播，并支持非高斯性监测控制测距误差。
- 落点：单目纯角度观测（缺直接深度）下的测距与 3D 位置误差上界估计。

### `arxiv-2509.17886` · Improving Cramér-Rao Bound And Its Variants: An Extrinsic Geometry Perspective
- 元数据：`Core` (`p_core=0.390`) ｜ `math.ST` ｜ `2025` ｜ 公理 `disproof` ｜ 486 定理 / 9,673 行 Lean ｜ [arXiv:2509.17886](https://arxiv.org/abs/2509.17886) ｜ 源码：`curated/papers/2025/arxiv-2509.17886/`
- 结论：利用统计流形嵌入的第二基本形式，在非渐近体制下对 Cramér-Rao 下界及其高阶变体加入外在曲率修正。
- 落点：评估 App 6 单目球体测距（当前中位误差 `1.30–1.40 yd`）及短弧 3D 反演距理论下界的剩余空间。

### `arxiv-2411.06343` · A novel algorithm for optimizing bundle adjustment in image sequence alignment
- 元数据：`Core` (`p_core=0.572`) ｜ `math.OC` ｜ `2024` ｜ 公理 `disproof` ｜ 372 定理 / 7,640 行 Lean ｜ [arXiv:2411.06343](https://arxiv.org/abs/2411.06343) ｜ 源码：`curated/papers/2024/arxiv-2411.06343/`
- 结论：基于最优控制理论提出直接优化非线性 BA 目标的 OCA 算法并加二分更新，在病态初值下较传统 LM 收敛更快且减少震荡。
- 落点：多帧序列单目外参自标定与手持拍摄晃动补偿 BA 优化。
