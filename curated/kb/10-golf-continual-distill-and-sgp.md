# 跨球场防遗忘持续蒸馏、正交梯度投影（SGP/OPLoRA）与发布安全

> 更新日期：`2026-12-07` ｜ 赛道：`continual_distill` ｜ 来源：Google DeepMind Formal Papers（Lean 4 机检通过）  
> 适用项目：golf-trajectory-model（Stage-17 BallNet224V4 跨球场蒸馏、Adapter/LoRA 微调）、golf-continual-runtime（新球场持续入库增量学习）  
> 召回关键词：持续蒸馏旧域回归、灾难性遗忘、正交梯度投影 SGP、OPLoRA、LoRA 选秩与二阶矩对齐、多损失梯度冲突、新旧域混采配比、能力保留门槛  
> 对应 PaperLib：`PaperLib/Optimization、PaperLib/LinearAlgebra、PaperLib/Statistics、PaperLib/Probability`

## 一、设计核对项（Stage-17 蒸馏与持续更新评审）

1. Stage-17 v3/v4 蒸馏在 `fast57` 出现“新域救回但旧域回归 8 杆”的遗忘现象。将现有 ReZero/LoRA 适配层改为 SVD 双侧正交投影 OPLoRA（2510.13003），或叠加余弦相似度逐层门控选择性梯度投影 SFAO/SGP（2603.26671）；算力受限时可用非精确缩放梯度投影保持同阶收敛（2106.04786）。
2. 发布验收口径改用能力保留导向框架（2410.03955），对旧球场 `full_arc` 与钉死负控设硬保留底线，不单看平均分；结合任务相关持续恢复界（2604.17578）和线性遗忘的 Kaczmarz 投影关系（2205.09588），按子空间覆盖度配比 `roi_pack` 新旧回放集。
3. 热图回归、背景负样本抑制、可见度加权等多损失存在梯度冲突时，用 AutoBalance 分别自适应优化后再聚合更新（2510.06684）；教师概率质量不足时用条件互信息 MCMI 校准教师输出后再蒸馏（2401.08732）。
4. 适配器秩分配避免全层固定值：按各层隐状态内在维度采用 GeLoRA（2412.09250），并用二阶矩对齐 LoFT（2505.21289）或极分解 PoLAR（2506.03133）提速；面对未见球场噪声/逆光漂移，采用与成像过程对齐的结构化 DRO（2606.30230）。

## 二、形式化定理清单（14 篇，基于 arXiv 原摘要核验）

### `arxiv-2510.13003` · OPLoRA: Orthogonal Projection LoRA Prevents Catastrophic Forgetting during Parameter-Efficient Fine-Tuning
- 元数据：`Core` (`p_core=0.593`) ｜ `cs.CL` ｜ `2025` ｜ 公理 `disproof` ｜ 54 定理 / 918 行 Lean ｜ [arXiv:2510.13003](https://arxiv.org/abs/2510.13003) ｜ 源码：`curated/papers/2025/arxiv-2510.13003/`
- 结论：用 SVD 双侧正交投影约束 LoRA 更新，严格保持原权重前 $k$ 大奇异子空间不动，在保留预训练知识的同时维持下游精度。
- 落点：Stage-17 `BallNet224V4` 跨球场微调，锁定旧球场主特征子空间以压低旧域回归。

### `arxiv-2603.26671` · Mitigating Forgetting in Continual Learning with Selective Gradient Projection
- 元数据：`Core` (`p_core=0.568`) ｜ `cs.LG` ｜ `2026` ｜ 公理 `disproof` ｜ 136 定理 / 2,730 行 Lean ｜ [arXiv:2603.26671](https://arxiv.org/abs/2603.26671) ｜ 源码：`curated/papers/2026/arxiv-2603.26671/`
- 结论：提出基于余弦相似度与逐层门控的选择性梯度投影方法 SFAO，降低 90% 投影内存开销并在持续学习基准上缓解遗忘。
- 落点：解码器解冻微调（`v4s2_dec_polish`）时的低显存选择性梯度投影实现参考。

### `arxiv-2410.03955` · A Retention-Centric Framework for Continual Learning with Guaranteed Model Developmental Safety
- 元数据：`Core` (`p_core=0.547`) ｜ `cs.LG` ｜ `2024` ｜ 公理 `disproof` ｜ 297 定理 / 14,287 行 Lean ｜ [arXiv:2410.03955](https://arxiv.org/abs/2410.03955) ｜ 源码：`curated/papers/2024/arxiv-2410.03955/`
- 结论：在成本敏感的迭代模型开发中，以旧能力保留而非平均指标作为主约束，给出模型演化的安全性保证。
- 落点：对应 `golf-continual-runtime` 候选权重晋级门槛：旧域正样本回退与钉死负控误报必须满足硬约束。

### `arxiv-2604.17578` · Recovery Guarantees for Continual Learning of Dependent Tasks: Memory, Data-Dependent Regularization, and Data-Dependent Weights
- 元数据：`Core` (`p_core=0.512`) ｜ `math.ST` ｜ `2026` ｜ 公理 `disproof` ｜ 227 定理 / 11,275 行 Lean ｜ [arXiv:2604.17578](https://arxiv.org/abs/2604.17578) ｜ 源码：`curated/papers/2026/arxiv-2604.17578/`
- 结论：将任务相关性建模为数据的非线性变换，为经验回放、数据依赖正则与知识蒸馏建立统计恢复误差界。
- 落点：指导 `roi_pack` 中新球场蒸馏样本与室内/旧球场回放样本的采样权重设定。

### `arxiv-2205.09588` · How catastrophic can catastrophic forgetting be in linear regression?
- 元数据：`Core` (`p_core=0.282`) ｜ `cs.LG` ｜ `2022` ｜ 公理 `disproof` ｜ 337 定理 / 11,276 行 Lean ｜ [arXiv:2205.09588](https://arxiv.org/abs/2205.09588) ｜ 源码：`curated/papers/2022/arxiv-2205.09588/`
- 结论：在过参数化线性回归下给出多任务顺序训练遗忘量的精确表达与上下界，并证明其与交替投影、Kaczmarz 迭代的等价关系。
- 落点：解释顺序微调 `train_v2_new_338` 引发 `train_v1` 回归的几何机理，支持循环混采与正交子空间约束。

### `arxiv-2505.21289` · LoFT: Low-Rank Adaptation That Behaves Like Full Fine-Tuning
- 元数据：`Core` (`p_core=0.517`) ｜ `cs.LG` ｜ `2025` ｜ 公理 `disproof` ｜ 221 定理 / 5,303 行 Lean ｜ [arXiv:2505.21289](https://arxiv.org/abs/2505.21289) ｜ 源码：`curated/papers/2025/arxiv-2505.21289/`
- 结论：将 Adam 一、二阶矩同步投影以对齐全量微调更新方向，免调缩放超参 $\alpha$ 且推理期无额外开销。
- 落点：替代标准 LoRA 用于 Stage-17 跨域适配，导出 CoreML 合并权重时保持推理图不变。

### `arxiv-2412.09250` · GeLoRA: Geometric Adaptive Ranks For Efficient LoRA Fine-tuning
- 元数据：`Core` (`p_core=0.512`) ｜ `cs.LG` ｜ `2024` ｜ 公理 `standard` ｜ 161 定理 / 4,784 行 Lean ｜ [arXiv:2412.09250](https://arxiv.org/abs/2412.09250) ｜ 源码：`curated/papers/2024/arxiv-2412.09250/`
- 结论：依据各层隐状态内在维度自适应分配 LoRA 秩，并证明该维度为最优秩下界。
- 落点：给 `BallNet224` 编码器/解码器不同层按特征维度差异化配秩，减少浅层欠拟合与深层过拟合。

### `arxiv-2401.08732` · Bayes Conditional Distribution Estimation for Knowledge Distillation Based on Conditional Mutual Information
- 元数据：`Core` (`p_core=0.439`) ｜ `cs.LG` ｜ `2024` ｜ 公理 `standard` ｜ 165 定理 / 4,108 行 Lean ｜ [arXiv:2401.08732](https://arxiv.org/abs/2401.08732) ｜ 源码：`curated/papers/2024/arxiv-2401.08732/`
- 结论：通过联合优化条件互信息（MCMI）改进教师网络条件概率估计质量，在少样本与零样本蒸馏基准上提升学生准确率。
- 落点：先校准云端教师热图与置信度分布再向端侧 `BallNet224` 蒸馏。

### `arxiv-2506.03133` · PoLAR: Polar-Decomposed Low-Rank Adapter Representation
- 元数据：`Core` (`p_core=0.332`) ｜ `cs.LG` ｜ `2025` ｜ 公理 `disproof` ｜ 186 定理 / 5,774 行 Lean ｜ [arXiv:2506.03133](https://arxiv.org/abs/2506.03133) ｜ 源码：`curated/papers/2025/arxiv-2506.03133/`
- 结论：采用极分解参数化低秩适配器并配合黎曼优化，克服传统低秩微调稳定秩偏低的问题并加快收敛。
- 落点：作为 Stage-17 跨球场适配器的备选参数化形式，提升小 epoch 微调收敛速度。

### `arxiv-2510.06684` · AutoBalance: An Automatic Balancing Framework for Training Physics-Informed Neural Networks
- 元数据：`Core` (`p_core=0.295`) ｜ `cs.LG` ｜ `2025` ｜ 公理 `disproof` ｜ 226 定理 / 3,281 行 Lean ｜ [arXiv:2510.06684](https://arxiv.org/abs/2510.06684) ｜ 源码：`curated/papers/2025/arxiv-2510.06684/`
- 结论：针对多损失项梯度冲突，提出先分别自适应优化各分项再聚合更新的 AutoBalance 框架。
- 落点：平衡 Stage-17 蒸馏中的热图定位损失、负样本抑制损失与物理残差正则权重。

### `arxiv-2606.30230` · A Distributionally Robust Framework for Learned Reconstructions in Inverse Problems
- 元数据：`Core` (`p_core=0.303`) ｜ `math.OC` ｜ `2026` ｜ 公理 `standard` ｜ 247 定理 / 7,891 行 Lean ｜ [arXiv:2606.30230](https://arxiv.org/abs/2606.30230) ｜ 源码：`curated/papers/2026/arxiv-2606.30230/`
- 结论：针对反问题学习算子在测试噪声偏移下退化的问题，将分布鲁棒模糊集限制在与数据采集物理对齐的结构化扰动内，避免全分布 Wasserstein DRO 过度保守。
- 落点：构造与不同球场光照、快门拖影、压缩噪点对齐的结构化 DRO 训练增强。

### `arxiv-2406.04731` · Efficient Continual Finite-Sum Minimization
- 元数据：`Core` (`p_core=0.316`) ｜ `math.OC` ｜ `2024` ｜ 公理 `disproof` ｜ 426 定理 / 13,273 行 Lean ｜ [arXiv:2406.04731](https://arxiv.org/abs/2406.04731) ｜ 源码：`curated/papers/2024/arxiv-2406.04731/`
- 结论：在要求对每个前缀任务和均逼近最优的持续有限和问题下，提出强凸条件的一阶持续方差缩减梯度算法 CSVRG。
- 落点：`golf-continual-runtime` 随新球场批次入库做增量更新时的低回放成本优化参考。

### `arxiv-2508.02882` · Deep Network Trainability via Persistent Subspace Orthogonality
- 元数据：`Core` (`p_core=0.360`) ｜ `cs.LG` ｜ `2025` ｜ 公理 `disproof` ｜ 213 定理 / 8,603 行 Lean ｜ [arXiv:2508.02882](https://arxiv.org/abs/2508.02882) ｜ 源码：`curated/papers/2025/arxiv-2508.02882/`
- 结论：放宽逐层精确正交雅可比限制，提出持久子空间正交性约束以稳定深层网络梯度范数。
- 落点：多阶段蒸馏和残差适配器堆叠时的梯度范数稳定约束。

### `arxiv-2106.04786` · On the inexact scaled gradient projection method
- 元数据：`Core` (`p_core=0.290`) ｜ `math.OC` ｜ `2021` ｜ 公理 `disproof` ｜ 264 定理 / 8,797 行 Lean ｜ [arXiv:2106.04786](https://arxiv.org/abs/2106.04786) ｜ 源码：`curated/papers/2021/arxiv-2106.04786/`
- 结论：在凸集上允许相对误差容限的非精确投影与非单调线搜索，仍保持与精确单调缩放梯度投影同阶的收敛与复杂度界。
- 落点：工程实现 SGP 时用低秩近似子空间投影替代完整 SVD，控制训练吞吐开销。
