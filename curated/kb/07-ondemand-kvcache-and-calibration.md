# 按需冷启动排队、KV-Cache 调度、大小模型路由与概率校准

> **更新日期**：`2026-12-07` ｜ **赛道**：`sys_sched` ｜ **来源**：Google DeepMind Formal Papers（Lean 4 机检通过）  
> **适用项目**：agent-kit（kit-ondemand、kit-karpo 决策模型、kit-upstream 防投毒门槛、kit-job 双 4090 队列）、bridge-v4（多模型派单路由）、lumeworkspace（RK3566 温控/热预算调度）  
> **召回触发场景**：按需服务闲置超时设置、冷启动 setup time 权衡、KV Cache 显存 OOM 与排队稳态、Karpo 4B 概率门槛漂移、模型更新后重校准、大小模型路由、活跃时间/能耗预算调度  
> **底层 PaperLib 推荐**：`PaperLib/Probability、PaperLib/Optimization、PaperLib/Statistics`

## 一、工程落地检查清单（设计/评审前先核对）

1. 配置 kit-ondemand 闲置停机时长（如 Karpo 10s 冷启动 vs Breeze 42s 冷启动）时，结合带 setup time 与批服务的服务器排队模型（2610.04881）而非纯拍脑袋。
2. Ubuntu 4090 跑本地 LLM/推理服务时，按 KV-Cache 显存排队稳态边界（2605.04595 / 2502.07115）设并发上限，并用关系感知替换（RAC，2602.21547）降缓存换出损耗。
3. 每次更新 Karpo 4B 权重或改 `kit-upstream` 审核 Prompt 时，按全量程二分类校准（2607.05481）与可复用共形校准集（2506.19689）复核 `clean >= 0.9` 门槛是否漂移。
4. 异构推理耗时波动大的作业队列采用鲁棒 Gittins（2504.10743）与活跃时间预算加权调度（2608.29418），防短任务被长尾任务饿死。

## 二、核心形式化定理卡片（共 18 篇，均基于真实 arXiv 摘要核验）

### `arxiv-2502.07115` · Online Scheduling for LLM Inference with KV Cache Constraints
- **元数据**：`Core` (`p_core=0.718`) ｜ `cs.LG` ｜ `2025` ｜ 公理 `standard` ｜ **103 定理 / 5,543 行 Lean** ｜ [arXiv:2502.07115](https://arxiv.org/abs/2502.07115) ｜ 源码：`curated/papers/2025/arxiv-2502.07115/`
- **核心结论**：针对大模型推理受限于 KV-Cache 显存的在线调度问题，先建立离线整数规划基准并证明任意到达下无常数竞争比确定性算法，再提出多项式时间批处理调度算法逼近最优延迟。
- **项目落点**：用于 agent-kit 的 kit-ondemand（Karpo 4B）KV-Cache 排队调度，在显存受限时优化批处理推理延迟。

### `arxiv-2605.04595` · A Queueing-Theoretic Framework for Stability Analysis of LLM Inference with KV Cache Memory Constraints
- **元数据**：`Core` (`p_core=0.389`) ｜ `cs.LG` ｜ `2026` ｜ 公理 `disproof` ｜ **193 定理 / 4,572 行 Lean** ｜ [arXiv:2605.04595](https://arxiv.org/abs/2605.04595) ｜ 源码：`curated/papers/2026/arxiv-2605.04595/`
- **核心结论**：针对大模型推理受算力与显存 KV-Cache 双重约束导致排队失稳难题，建立排队论分析框架并导出稳定服务率条件，指导 GPU 容量配置且线上实测偏差低于百分之十。
- **项目落点**：适用于 agent-kit 的 kit-ondemand（Karpo 4B）KV-Cache 排队准入控制与显存稳定性保障。

### `arxiv-2601.00823` · Energy-Aware Routing to Large Reasoning Models
- **元数据**：`Core` (`p_core=0.564`) ｜ `cs.AI` ｜ `2026` ｜ 公理 `standard` ｜ **237 定理 / 5,222 行 Lean** ｜ [arXiv:2601.00823](https://arxiv.org/abs/2601.00823) ｜ 源码：`curated/papers/2026/arxiv-2601.00823/`
- **核心结论**：针对大推理模型推理步长异构导致的能耗与波动问题，构建能量供需临界点与二阶方差理论模型，结合推理缩放律提出方差感知路由策略，可在临界区稳态消除算力浪费。
- **项目落点**：用于 agent-kit 的 kit-ondemand（Karpo 4B）及多模型推理任务路由调度器，平衡延迟与能耗。

### `arxiv-2505.16037` · Causal LLM Routing: End-to-End Regret Minimization from Observational Data
- **元数据**：`Core` (`p_core=0.538`) ｜ `cs.AI` ｜ `2025` ｜ 公理 `disproof` ｜ **252 定理 / 5,580 行 Lean** ｜ [arXiv:2505.16037](https://arxiv.org/abs/2505.16037) ｜ 源码：`curated/papers/2025/arxiv-2505.16037/`
- **核心结论**：针对传统 LLM 路由依赖全模型全量反馈且两阶段误差累积的问题，提出仅基于观测日志的因果端到端遗憾最小化框架及成本区间条件化架构，收敛至最优策略并刷新公开基准 SOTA。
- **项目落点**：用于 agent-kit 任务路由与 bridge-v4 协作室按成本偏好自动选派模型（无需全量盲测）。

### `arxiv-2607.05481` · Full-range Binary Classifier Calibration for Stable Model Updates in Production
- **元数据**：`Core` (`p_core=0.544`) ｜ `cs.CR` ｜ `2026` ｜ 公理 `standard` ｜ **113 定理 / 3,011 行 Lean** ｜ [arXiv:2607.05481](https://arxiv.org/abs/2607.05481) ｜ 源码：`curated/papers/2026/arxiv-2607.05481/`
- **核心结论**：针对检测模型重训导致输出分值漂移问题，提出全量程 FPR 曲线校准法以跨版本锁定分值的假阳率契约，产物小于 200 KB 且在 0.1%–10% FPR 区间相对误差不超 2.3%。
- **项目落点**：用于 bridge-v4 的 guard.rs 风险分类器及 PoW 自动化验收阈值模块的跨版本分数稳定校准。

### `arxiv-2506.19689` · When Can We Reuse a Calibration Set for Multiple Conformal Predictions?
- **元数据**：`Core` (`p_core=0.501`) ｜ `cs.LG` ｜ `2025` ｜ 公理 `standard` ｜ **75 定理 / 2,205 行 Lean** ｜ [arXiv:2506.19689](https://arxiv.org/abs/2506.19689) ｜ 源码：`curated/papers/2025/arxiv-2506.19689/`
- **核心结论**：针对标准归纳保形预测每次都需重采校准集的问题，结合 e-保形预测与 Hoeffding/修正 Markov 不等式，实现单份校准集的安全复用，在 CIFAR-10 上验证了覆盖率可信度。
- **项目落点**：适用于 bridge-v4 按需冷启动（Karpo 4B）与 KV-Cache 排队调度，减少策略置信度重校准带来的冷启动开销。

### `arxiv-2406.04068` · Reassessing How to Compare and Improve the Calibration of Machine Learning Models
- **元数据**：`Core` (`p_core=0.398`) ｜ `cs.LG` ｜ `2024` ｜ 公理 `disproof` ｜ **242 定理 / 10,586 行 Lean** ｜ [arXiv:2406.04068](https://arxiv.org/abs/2406.04068) ｜ 源码：`curated/papers/2024/arxiv-2406.04068/`
- **核心结论**：针对单纯对比置信度校准指标易被平凡重校准误导的问题，基于布雷格曼散度分解构建联合可靠性图并证明核回归估计一致性，实现校准误差与泛化损失协同评估。
- **项目落点**：适用于 agent-kit 按需冷启动模型（Karpo 4B）路由置信度评估与 bridge-v4 三档验收打分校准。

### `arxiv-2607.09683` · Ablation, Statistical Inference, and Validation for KV-Cache Compression
- **元数据**：`Core` (`p_core=0.497`) ｜ `cs.LG` ｜ `2026` ｜ 公理 `disproof` ｜ **411 定理 / 7,358 行 Lean** ｜ [arXiv:2607.09683](https://arxiv.org/abs/2607.09683) ｜ 源码：`curated/papers/2026/arxiv-2607.09683/`
- **核心结论**：通过统计验证对比 Turbo-Quant 与 SpectralQuant 等 KV-Cache 压缩方案，剥离算法差异与实现方差；发现特征基方法在重尾分布下因协方差不稳而失效，且有效维度受限于校准预算而非真实秩。
- **项目落点**：直接指导 bridge-v4 / agent-kit 的 Karpo 4B KV-Cache 排队调度与压缩选型，在重尾长上下文场景避开协方差不稳定坑。

### `arxiv-2602.21547` · RAC: Relation-Aware Cache Replacement for Large Language Models
- **元数据**：`Core` (`p_core=0.471`) ｜ `math` ｜ `2026` ｜ 公理 `erratum` ｜ **129 定理 / 2,971 行 Lean** ｜ [arXiv:2602.21547](https://arxiv.org/abs/2602.21547) ｜ 源码：`curated/papers/2026/arxiv-2602.21547/`
- **核心结论**：针对大模型长复用距离导致 LRU/LFU 缓存失效的问题，提出结合主题流行度与主题内结构重要性的在线替换策略 RAC，在多类负载下将缓存命中率相对基线提升 20%-30%。
- **项目落点**：可用于 agent-kit 的 Karpo 4B 与 KV-Cache 排队调度模块，在显存受限时优先保留高复用前缀。

### `arxiv-2608.29418` · Scheduling to Maximize Weighted Throughput with an Active-Time Budget
- **元数据**：`Core` (`p_core=0.416`) ｜ `math` ｜ `2026` ｜ 公理 `standard` ｜ **432 定理 / 20,260 行 Lean** ｜ [arXiv:2608.29418](https://arxiv.org/abs/2608.29418) ｜ 源码：`curated/papers/2026/arxiv-2608.29418/`
- **核心结论**：解决活跃时间预算受限下最大化已完成任务加权吞吐量的调度难题。证明了一般区间问题的 NP 难与近似下界，并分别针对真区间与层状区间给出了精确调度算法。
- **项目落点**：适合用于 agent-kit 的按需冷启动（kit-ondemand）与 KV-Cache 调度模块，优化活跃窗口内的任务吞吐。

### `arxiv-2504.10743` · Robust Gittins for Stochastic Scheduling
- **元数据**：`Core` (`p_core=0.372`) ｜ `cs.DS` ｜ `2025` ｜ 公理 `disproof` ｜ **206 定理 / 9,472 行 Lean** ｜ [arXiv:2504.10743](https://arxiv.org/abs/2504.10743) ｜ 源码：`curated/papers/2025/arxiv-2504.10743/`
- **核心结论**：针对任务时长预测存在误差的随机抢占调度问题，证明经典Gittins指数策略在分布微扰下会导致完成时间无界恶化，进而提出对预测误差免疫的鲁棒改进调度策略。
- **项目落点**：可用于 agent-kit 按需冷启动(kit-ondemand)与 Karpo 4B 的 KV-Cache 排队抢占调度模块。

### `arxiv-2610.04881` · Energy-performance tradeoffs in server farms with batch services and setup times
- **元数据**：`Support` (`p_core=0.275`) ｜ `cs.PF` ｜ `2026` ｜ 公理 `disproof` ｜ **352 定理 / 6,776 行 Lean** ｜ [arXiv:2610.04881](https://arxiv.org/abs/2610.04881) ｜ 源码：`formal-papers-2026/arxiv/2610.04881`（上游）
- **核心结论**：针对数据中心关机节能与延迟权衡，构建带启动时间的批处理排队模型M/M/c/SET-BATCH及变体，利用特殊结构低复杂度求得稳态性能。

### `arxiv-2602.09127` · Epistemic Throughput: Fundamental Limits of Attention-Constrained Inference
- **元数据**：`Support` (`p_core=0.263`) ｜ `cs.LG` ｜ `2026` ｜ 公理 `disproof` ｜ **277 定理 / 11,971 行 Lean** ｜ [arXiv:2602.09127](https://arxiv.org/abs/2602.09127) ｜ 源码：`curated/papers/2026/arxiv-2602.09127/`
- **核心结论**：针对生成式AI产出大量候选而复核算力有限的瓶颈，建立注意力受限推理理论并推导出JaKoB缩放律，指出低成本初筛配合重尾打分可非线性放大稀缺复核的信息增益。

### `arxiv-2603.27414` · Multiple-Prediction-Powered Inference
- **元数据**：`Support` (`p_core=0.235`) ｜ `math.ST` ｜ `2026` ｜ 公理 `disproof` ｜ **372 定理 / 14,973 行 Lean** ｜ [arXiv:2603.27414](https://arxiv.org/abs/2603.27414) ｜ 源码：`curated/papers/2026/arxiv-2603.27414/`
- **核心结论**：针对昂贵真值与多路低成本代理预测难高效融合的问题，提出多预测驱动推断框架MultiPPI，通过学习模型成本与相关性自适应分配预算，在多组LLM评估中显著降低估计误差。

### `arxiv-2002.08908` · Asymptotically Optimal Load Balancing in Large-scale Heterogeneous Systems with Multiple Dispatchers
- **元数据**：`Support` (`p_core=0.260`) ｜ `cs.PF` ｜ `2020` ｜ 公理 `disproof` ｜ **323 定理 / 7,776 行 Lean** ｜ [arXiv:2002.08908](https://arxiv.org/abs/2002.08908) ｜ 源码：`formal-papers-2020/arxiv/2002.08908`（上游）
- **核心结论**：针对多调度器异构系统的负载均衡问题，提出仅依赖局部陈旧估计的LED调度框架，确立吞吐与重负载时延最优条件，破解延迟信息调度难题。

### `arxiv-2011.10521` · Zero Queueing for Multi-Server Jobs
- **元数据**：`Support` (`p_core=0.240`) ｜ `cs.PF` ｜ `2020` ｜ 公理 `standard` ｜ **283 定理 / 9,229 行 Lean** ｜ [arXiv:2011.10521](https://arxiv.org/abs/2011.10521) ｜ 源码：`formal-papers-2020/arxiv/2011.10521`（上游）
- **核心结论**：针对多类作业需同时占用多台服务器的云调度排队难题，研究服务器规模增长下的先到先服务模型，揭示实现零排队阻塞与极低延迟的新缩放规律。

### `arxiv-2203.14310` · Sublinear Dynamic Interval Scheduling (on one or multiple machines)
- **元数据**：`Core` (`p_core=0.372`) ｜ `math` ｜ `2022` ｜ 公理 `disproof` ｜ **865 定理 / 46,974 行 Lean** ｜ [arXiv:2203.14310](https://arxiv.org/abs/2203.14310) ｜ 源码：`curated/papers/2022/arxiv-2203.14310/`
- **核心结论**：针对动态增删区间下最大不相交调度须全量重算的瓶颈，提出单机均摊O~(n^(1/3))及m机O~(n^(1-1/m))的精确亚线性动态算法，并证明带权版存在近线性下界。
- **项目落点**：可用于 lumeworkspace 多瓦片时间片排程或 Karpo 4B 推理请求时间窗动态冲突调度模块。

### `arxiv-2403.03868` · Confidence on the Focal: Conformal Prediction with Selection-Conditional Coverage
- **元数据**：`Core` (`p_core=0.352`) ｜ `stat.ME` ｜ `2024` ｜ 公理 `disproof` ｜ **349 定理 / 10,499 行 Lean** ｜ [arXiv:2403.03868](https://arxiv.org/abs/2403.03868) ｜ 源码：`curated/papers/2024/arxiv-2403.03868/`
- **核心结论**：为消除数据驱动筛选导致的保形预测覆盖偏差，提出满足选择条件精确有限样本覆盖率的预测集框架；兼容置换不变筛选规则并推广蒙德里安保形预测，给出 Top-K 等高效实现。
- **项目落点**：适合用于 agent-kit 按需冷启动（kit-ondemand）任务置信度筛选与调度决策模块。
