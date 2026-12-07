# 协变量漂移共形拒识、无害风险认证与端侧量化控制

> 更新日期：`2026-12-07` ｜ 赛道：`conformal_selective + edge_quant_ctrl` ｜ 来源：Google DeepMind Formal Papers（Lean 4 机检通过）  
> 适用项目：golf-trajectory-model（Fail-Closed 拒识门、候选模型回退认证）、TrajectoryApp / DistanceApp（iPhone 17 Pro Max CoreML 量化与 120fps 滤波）  
> 召回关键词：协变量漂移、Fail-Closed 拒识、校准集复用、无害认证回退、过度自信 FP 评估、CoreML INT8/FP4 量化、FP32 累加停滞、Python↔Swift 数值误差、断帧滤波上限  
> 对应 PaperLib：`PaperLib/Statistics、PaperLib/Probability、PaperLib/NumericalAnalysis、PaperLib/Optimization`

## 一、设计核对项（拒识门控与端侧部署评审）

1. 跨球场分布漂移下，用加权共形 p-value（2307.09291）加选择条件共形（2403.03868，修正 Top-K 选窗造成的选择偏差）替代静态手调置信度/Pose 扇区硬阈值，给出有限样本误报率上界；多轮实验反复使用 `train665` 校准集时按 e-共形不等式控制复用偏差（2506.19689）。
2. 新模型或神经物理先验上线采用残差校准的“无害认证门”（2606.07153）与风险受控后处理（2605.06479）：仅当候选模型的残差半径优于 Stage-16 基线时切流，否则回退基线或引导手动点球兜底；配合 CSR 检查过度自信误报（2605.01796），并核查横竖屏/镜像旋转下的等变校准一致（2510.21691）。
3. App 6 测距与 App 3 落点距离输出使用预测值条件自洽区间 PICPIs（2609.25388）与投影观测不可辨识弃权证书（2610.34493），防止近距低误差样本掩盖远距高风险区间。
4. iPhone 17 Pro Max 端侧压缩与跨端移植：低比特 QAT 参考 Q-MINO（2610.00738）；Python↔Swift `<1e-4` 误差核验与 120fps 弦长累加审计参考概率浮点舍入界（2605.04232）与浮点累加停滞检测（2610.10819）；Stage-2 遮挡/顶边断帧最大容忍步长按间歇观测卡尔曼临界到达率 $p_c$（1005.2442）定界。

## 二、形式化定理清单（14 篇，基于 arXiv 原摘要核验）

### `arxiv-2307.09291` · Model-free selective inference under covariate shift via weighted conformal p-values
- 元数据：`Core` (`p_core=0.531`) ｜ `stat.ME` ｜ `2023` ｜ 公理 `disproof` ｜ 553 定理 / 27,096 行 Lean ｜ [arXiv:2307.09291](https://arxiv.org/abs/2307.09291) ｜ 源码：`curated/papers/2023/arxiv-2307.09291/`
- 结论：在训练与测试存在协变量漂移时提出加权共形 p-value，无分布假设且兼容任意预测模型，严格控制正选集合误报率（FDR）。
- 落点：跨球场协变量漂移下的 Fail-Closed 拒识门控，控制 `full_arc` 误报率上界。

### `arxiv-2606.07153` · No-Harm Physics-Informed Inverse Learning with Residual-Calibrated Uncertainty
- 元数据：`Core` (`p_core=0.336`) ｜ `math.NA` ｜ `2026` ｜ 公理 `disproof` ｜ 120 定理 / 3,111 行 Lean ｜ [arXiv:2606.07153](https://arxiv.org/abs/2606.07153) ｜ 源码：`curated/papers/2026/arxiv-2606.07153/`
- 结论：综合数据、物理、边界与优化残差计算校准不确定半径，仅当学习解半径满足 $R_{\mathrm{learn}} \le R_{\mathrm{base}} + \varepsilon_{\mathrm{safe}}$ 时采纳，否则退回基线。
- 落点：给 `BallNet224V4` 或神经物理先验套上逐杆残差回退门，仅优于 Stage-5/16 基线时放行输出。

### `arxiv-2605.06479` · Risk-Controlled Post-Processing of Decision Policies
- 元数据：`Core` (`p_core=0.373`) ｜ `stat.ML` ｜ `2026` ｜ 公理 `standard` ｜ 434 定理 / 11,226 行 Lean ｜ [arXiv:2605.06479](https://arxiv.org/abs/2605.06479) ｜ 源码：`curated/papers/2026/arxiv-2605.06479/`
- 结论：在满足指定损失概率约束下最大化与既有确定性基线策略的一致性，证明最优后处理呈阈值切换至兜底策略结构。
- 落点：App 3 自动模式（Stage-16 基线）与新模型/手动兜底之间的风险阈值切换策略。

### `arxiv-2403.03868` · Confidence on the Focal: Conformal Prediction with Selection-Conditional Coverage
- 元数据：`Core` (`p_core=0.637`) ｜ `stat.ME` ｜ `2024` ｜ 公理 `disproof` ｜ 349 定理 / 10,499 行 Lean ｜ [arXiv:2403.03868](https://arxiv.org/abs/2403.03868) ｜ 源码：`curated/papers/2024/arxiv-2403.03868/`
- 结论：针对数据驱动筛选引入的覆盖偏差，构造满足选择条件精确有限样本覆盖率的共形框架，给出 Top-K 筛选等高效实现。
- 落点：修正 Stage-1/2 从 K=5 候选窗择优后造成的轨迹与置信度校准偏移。

### `arxiv-2506.19689` · When Can We Reuse a Calibration Set for Multiple Conformal Predictions?
- 元数据：`Core` (`p_core=0.503`) ｜ `cs.LG` ｜ `2025` ｜ 公理 `standard` ｜ 75 定理 / 2,205 行 Lean ｜ [arXiv:2506.19689](https://arxiv.org/abs/2506.19689) ｜ 源码：`curated/papers/2025/arxiv-2506.19689/`
- 结论：结合 e-共形预测与 Hoeffding/修正 Markov 不等式，证明单份校准集在多轮预测中安全复用的覆盖率下界。
- 落点：多轮迭代反复在同一 `train665` 校准集上调门槛时，量化复用导致的覆盖率松弛。

### `arxiv-2609.25388` · PICPIs: Prediction-Interval-Conditional Prediction Intervals
- 元数据：`Core` (`p_core=0.403`) ｜ `stat.ML` ｜ `2026` ｜ 公理 `disproof` ｜ 164 定理 / 8,014 行 Lean ｜ [arXiv:2609.25388](https://arxiv.org/abs/2609.25388) ｜ 源码：`curated/papers/2026/arxiv-2609.25388/`
- 结论：在边际覆盖与不可达的完全条件覆盖之间提出预测区间自洽条件框架 PICPIs，在决策依赖的预测值区间上维持条件覆盖。
- 落点：App 6 测距与 App 3 落点码数按距离分档输出自洽置信区间。

### `arxiv-2602.01176` · When Does Cheap Physics Help? Gated Multi-Fidelity Physics-Informed Networks with Provable Sample Savings and Conformal Guarantees
- 元数据：`Core` (`p_core=0.433`) ｜ `math.NA` ｜ `2026` ｜ 公理 `standard` ｜ 91 定理 / 3,507 行 Lean ｜ [arXiv:2602.01176](https://arxiv.org/abs/2602.01176) ｜ 源码：`curated/papers/2026/arxiv-2602.01176/`
- 结论：给出低保真物理先验减少高保真样本需求的精确样本复杂度界，并提出带残差门控与共形保障的多保真网络以防先验误导。
- 落点：Stage-16/17 物理模拟先验与 4K 实拍数据残差门控融合，模型失配时自动降权先验。

### `arxiv-2605.01796` · Beyond ECE: Calibrated Size Ratio, Risk Assessment, and Confidence-Weighted Metrics
- 元数据：`Core` (`p_core=0.403`) ｜ `cs.LG` ｜ `2026` ｜ 公理 `standard` ｜ 188 定理 / 3,838 行 Lean ｜ [arXiv:2605.01796](https://arxiv.org/abs/2605.01796) ｜ 源码：`curated/papers/2026/arxiv-2605.01796/`
- 结论：指出 ECE 会掩盖过度自信错误，提出校准尺度比（CSR）、风险概率与置信度加权指标协同评估校准度与区分度。
- 落点：评估蒸馏后 `BallNet224` 在背景杂波与钉死负控上的高置信误报风险。

### `arxiv-2510.21691` · On Uncertainty Calibration for Equivariant Functions
- 元数据：`Core` (`p_core=0.302`) ｜ `cs.LG` ｜ `2025` ｜ 公理 `disproof` ｜ 299 定理 / 11,973 行 Lean ｜ [arXiv:2510.21691](https://arxiv.org/abs/2510.21691) ｜ 源码：`curated/papers/2025/arxiv-2510.21691/`
- 结论：建立群等变性与 ECE/ENCE 校准误差上下界之间的联系，阐明对称性失配诱发分类与回归误校准的机理。
- 落点：排查左右手挥杆镜像及横竖屏 `preferredTransform` 旋转引起的置信度漂移。

### `arxiv-2610.34493` · Certifying Distributionally Robust Decisions from Projection Observations
- 元数据：`Core` (`p_core=0.284`) ｜ `stat.ML` ｜ `2026` ｜ 公理 `standard` ｜ 306 定理 / 10,812 行 Lean ｜ [arXiv:2610.34493](https://arxiv.org/abs/2610.34493) ｜ 源码：`curated/papers/2026/arxiv-2610.34493/`
- 结论：在高斯投影观测导致模型不可辨识时构建分布鲁棒决策与弃权证书，1,900 次仿真中零决策错误。
- 落点：单目 2D 投影观测无法唯一区分 3D 距离/落点时的安全弃权判据。

### `arxiv-2610.00738` · Q-MINO: A Minimal-Norm Method for Quantization-Aware Training
- 元数据：`Core` (`p_core=0.519`) ｜ `math.OC` ｜ `2026` ｜ 公理 `disproof` ｜ 74 定理 / 3,919 行 Lean ｜ [arXiv:2610.00738](https://arxiv.org/abs/2610.00738) ｜ 源码：`curated/papers/2026/arxiv-2610.00738/`
- 结论：针对超低比特 QAT 中 STE 梯度失配引发的振荡，提出时间束最小范数优化器 Q-MINO，以 Frank-Wolfe 求解带漂移正则的更新方向。
- 落点：`BallNet224` 与 `T3_r3` 压向 INT8/INT4 CoreML 权重时的 QAT 训练稳定性优化。

### `arxiv-2605.04232` · Probabilistic Floating-Point Round-Off Analysis via Concentration Inequalities
- 元数据：`Core` (`p_core=0.459`) ｜ `cs.LO` ｜ `2026` ｜ 公理 `disproof` ｜ 574 定理 / 8,944 行 Lean ｜ [arXiv:2605.04232](https://arxiv.org/abs/2605.04232) ｜ 源码：`curated/papers/2026/arxiv-2605.04232/`
- 结论：用集中不等式给出比传统最坏确定性界更紧致的概率浮点舍入误差上界。
- 落点：核验 Python↔Swift 移植 Stage-16 RK4 与 `ShortArcPriorV3B` 时 FP16/FP32 的 `<1e-4` 数值误差边界。

### `arxiv-2610.10819` · Analysis and Detection of Stagnation in Floating-Point Summation
- 元数据：`Core` (`p_core=0.312`) ｜ `math.NA` ｜ `2026` ｜ 公理 `disproof` ｜ 153 定理 / 3,834 行 Lean ｜ [arXiv:2610.10819](https://arxiv.org/abs/2610.10819) ｜ 源码：`curated/papers/2026/arxiv-2610.10819/`
- 结论：形式化定义浮点累加停滞（大数吞没小增量）并给出自动化数值检测算法。
- 落点：审计 App 3 Swift/Metal 120fps 逐帧弦长累加（`measureAscendingXHook`）与 RK4 长时间戳积分中的 FP32 精度损失。

### `arxiv-1005.2442` · Towards Finding the Critical Value for Kalman Filtering with Intermittent Observations
- 元数据：`Core` (`p_core=0.492`) ｜ `math.OC` ｜ `2010` ｜ 公理 `disproof` ｜ 491 定理 / 17,788 行 Lean ｜ [arXiv:1005.2442](https://arxiv.org/abs/1005.2442) ｜ 源码：`curated/papers/2010/arxiv-1005.2442/`
- 结论：在宽松矩阵条件下精确算出伯努利丢包信道下保证卡尔曼滤波协方差不发散的临界包到达率 $p_c$。
- 落点：依据 $p_c$ 标定 Stage-2 在顶边出画或人像遮挡期间允许的最大连续漏检帧数。
