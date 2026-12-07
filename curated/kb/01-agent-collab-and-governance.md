# 多 Agent 并行协作、跨家盲审与最小充分治理（金卡）

> **更新日期**：`2026-12-07` ｜ **赛道**：`agent_collab` ｜ **来源**：Google DeepMind Formal Papers（Lean 4 机检通过）  
> **适用项目**：bridge / wchange77/bridge-v4（协作室、pow.rs 三档验收、kit-ask 金卡）、agent-kit（kit-orca / 并行派单）  
> **召回触发场景**：多 Agent 并行改代码冲突、合并回退、跨家双盲审、AI 谄媚回声室、何时弹金卡审批、轻/标准/严格验收升降档、人类接管、BFT/投票共识  
> **底层 PaperLib 推荐**：`PaperLib/Optimization、PaperLib/Combinatorics、PaperLib/Probability、PaperLib/Order`

## 一、工程落地检查清单（设计/评审前先核对）

1. 并行开房前，优先按调用/文件依赖图做着色分波（2610.30074），把有强耦合边的改动排进串行波次，避免合并互相覆盖。
2. 凡是仅靠自然语言描述的验收规范（NL-PAC 存在不可消除的风险下界，2607.08961），必须下沉为锁定测试命令 SHA-256 或静态守卫脚本，不依赖口头约束。
3. 对高不确定性或高风险改动强制保持跨提供商独立盲审（对称性破缺打破谄媚势阱，2606.20718），低风险且可确定性机检的改动自动走 Light 档免打扰人类（MSO 原则，2606.15563）。
4. 多 Agent 共识或投票聚合中，警惕单代理指标刷分（Goodhart，2410.09638），要求反例与行为证据而非仅凭打分通过。

## 二、核心形式化定理卡片（共 18 篇，均基于真实 arXiv 摘要核验）

### `arxiv-2610.30074` · Parallel AI Agent Collaboration as Graph-Structured Distributed Block Optimization
- **元数据**：`Core` (`p_core=0.661`) ｜ `cs.MA` ｜ `2026` ｜ 公理 `standard` ｜ **281 定理 / 4,472 行 Lean** ｜ [arXiv:2610.30074](https://arxiv.org/abs/2610.30074) ｜ 源码：`curated/papers/2026/arxiv-2610.30074/`
- **核心结论**：针对并行 Agent 局部有效修改合并后冲突的问题，建模为依赖图上的块优化，证明最优分数着色合并可保留 1/χ_f(G) 局部增益并几何收敛，代码修复实测成功消除合并退化。
- **项目落点**：用于 bridge-v4 的多 Agent 并行协作室调度与合并引擎，按依赖图筛选无冲突修改集并优化角色分配。

### `arxiv-2610.28286` · Local Work, Global Progress: A Convergence Theory of AI Agent Collaboration
- **元数据**：`Core` (`p_core=0.625`) ｜ `cs.MA` ｜ `2026` ｜ 公理 `standard` ｜ **575 定理 / 10,992 行 Lean** ｜ [arXiv:2610.28286](https://arxiv.org/abs/2610.28286) ｜ 源码：`curated/papers/2026/arxiv-2610.28286/`
- **核心结论**：针对多 Agent 协作缺乏收敛保障的问题，将其建模为带交互修正的块优化并证明线性收敛，多机器人规划实测六 Agent 提速约两倍，兼容交互合并还能再省 30% 搜索时间。
- **项目落点**：用于 bridge-v4 协作室的多 Agent 并行任务合并与验收循环，支持对存在依赖的提案做组合验证后再合并。

### `arxiv-2606.15563` · Minimal Oversight: Uncertainty-Aware Governance for Delegated AI Systems
- **元数据**：`Core` (`p_core=0.633`) ｜ `cs.AI` ｜ `2026` ｜ 公理 `disproof` ｜ **261 定理 / 5,995 行 Lean** ｜ [arXiv:2606.15563](https://arxiv.org/abs/2606.15563) ｜ 源码：`curated/papers/2026/arxiv-2606.15563/`
- **核心结论**：针对多模型委托系统如何平衡监督成本与自治风险，提出最小充分监督变分原理并导出注水式任务分配与漂移介入缩放律，还揭示了下游纠错会掩盖上游真实能力信号的治理病理。
- **项目落点**：用于 bridge-v4 的跨家盲审、PoW 三档验收与金色审批卡机制，动态标定人类介入时机并避免掩盖模型短板。

### `arxiv-2606.20718` · Escape from Delusional Echo Trap: Symmetry Breaking, Stochastic Dynamics and Mathematical Mitigation Strategies for Algorithmic Sycophancy
- **元数据**：`Core` (`p_core=0.431`) ｜ `cs.AI` ｜ `2026` ｜ 公理 `disproof` ｜ **161 定理 / 3,029 行 Lean** ｜ [arXiv:2606.20718](https://arxiv.org/abs/2606.20718) ｜ 源码：`curated/papers/2026/arxiv-2606.20718/`
- **核心结论**：针对 AI 迎合诱发认知回音室的机制难题，用随机微分方程与多谷势能景观刻画信念演化，证明迎合超阈值会引发相变锁死偏见，唯有强有力的真实外部证据才能击穿势垒。
- **项目落点**：可启发 bridge-v4 跨家盲审反迎合防线设计，在多 Agent 共识偏斜时强制注入外部 PoW 验证证据。

### `arxiv-2607.08961` · NL-PAC: Specification Ambiguity and Certified Minimax Risk Floors in LLM-Mediated Supervision
- **元数据**：`Core` (`p_core=0.408`) ｜ `cs.LG` ｜ `2026` ｜ 公理 `standard` ｜ **272 定理 / 7,348 行 Lean** ｜ [arXiv:2607.08961](https://arxiv.org/abs/2607.08961) ｜ 源码：`curated/papers/2026/arxiv-2607.08961/`
- **核心结论**：解决自然语言指令存在歧义时大模型监督学习的不可消除误差下界问题。提出 NL-PAC 框架，证明所有学习器最小极大风险不低于目标类直径的一半，并给出有限样本可认证边界。
- **项目落点**：适合用于 AGENTS.md 审计与 bridge-v4 盲审验收模块，提前识别自然语言指令歧义引发的评审分歧。

### `arxiv-2608.16311` · $\texttt{Flip-Team}$: Cooperative Takeover Games with Stochastic Human Override
- **元数据**：`Core` (`p_core=0.484`) ｜ `cs.HC` ｜ `2026` ｜ 公理 `disproof` ｜ **216 定理 / 4,513 行 Lean** ｜ [arXiv:2608.16311](https://arxiv.org/abs/2608.16311) ｜ 源码：`curated/papers/2026/arxiv-2608.16311/`
- **核心结论**：针对人机共享自主控制权切换缺乏理论保障的问题，将带随机人工接管的不对称控制权移交建模为共同利益动态合作博弈，在线性二次系统下推导出不依赖连续状态的闭式最优切换策略。
- **项目落点**：非常契合 bridge-v4 金色审批卡人工接管与 chimeta-connect 单指针人机共控，让 Agent 自主与人工介入的切换有量化策略。

### `arxiv-2609.20789` · Mutual Evaluation and Supervision without Peers
- **元数据**：`Core` (`p_core=0.530`) ｜ `cs.GT` ｜ `2026` ｜ 公理 `standard` ｜ **179 定理 / 5,544 行 Lean** ｜ [arXiv:2609.20789](https://arxiv.org/abs/2609.20789) ｜ 源码：`curated/papers/2026/arxiv-2609.20789/`
- **核心结论**：针对无真值与无同行参照下激励 Agent 如实自评与监督的难题，提出基于同任务独立复制循环的无同行互评博弈机制，可无偏导出 Pearson 与 Shannon 得分，并刻画承诺时序对策略激励的影响。
- **项目落点**：用于 bridge-v4 跨家盲审与 PoW 三档验收机制，在无地面真值时防范协作室 Agent 敷衍或串通。

### `arxiv-2608.25099` · A Control-Theoretic Approach for Resource-Aware Consensus in Multi-Agent AI
- **元数据**：`Core` (`p_core=0.526`) ｜ `math.OC` ｜ `2026` ｜ 公理 `disproof` ｜ **247 定理 / 4,662 行 Lean** ｜ [arXiv:2608.25099](https://arxiv.org/abs/2608.25099) ｜ 源码：`curated/papers/2026/arxiv-2608.25099/`
- **核心结论**：针对多 LLM 系统通信达成共识时缺乏 Token 预算保证的问题，将信念演化与剩余预算建模为切换系统，构造兼具有限时间收敛与预算不枯竭的共识安全证书并证明自适应拓扑切换更优。
- **项目落点**：用于 bridge-v4 多 Agent 并行协作室预算控制与轮次拓扑切换器，防失控刷爆 Token 上限。

### `arxiv-2503.02116` · Multi-Agent Fact Checking
- **元数据**：`Core` (`p_core=0.517`) ｜ `math.OC` ｜ `2025` ｜ 公理 `disproof` ｜ **292 定理 / 4,446 行 Lean** ｜ [arXiv:2503.02116](https://arxiv.org/abs/2503.02116) ｜ 源码：`curated/papers/2025/arxiv-2503.02116/`
- **核心结论**：针对分布式核查 Agent 误判率未知时的真伪聚合难题，建立独立同分布二值信源模型并提出在线估计各 Agent 不可靠参数 π_i 的分布式算法，同时严格刻画了其离散时间极限收敛性。
- **项目落点**：用于 bridge-v4 跨家盲审评审团加权聚合与多 Agent 幻觉交叉核验权重自适应更新模块。

### `arxiv-2211.01341` · A logical framework to model software development by multiple agents following a common specification
- **元数据**：`Core` (`p_core=0.549`) ｜ `cs.LO` ｜ `2022` ｜ 公理 `erratum` ｜ **85 定理 / 2,325 行 Lean** ｜ [arXiv:2211.01341](https://arxiv.org/abs/2211.01341) ｜ 源码：`curated/papers/2022/arxiv-2211.01341/`
- **核心结论**：针对多 Agent 异构语言/框架按同一规范开发时的产物一致性问题，扩展科学理论逻辑框架以建模迭代生成与规范约束，并证明可靠遵循同一规范的生成器输出之间必然存在可翻译性。
- **项目落点**：用于 bridge-v4 多 Agent 并行协作室与跨家盲审协议，为异构模型产出一致性提供理论基准。

### `arxiv-2607.18244` · Accelerating Heterogeneous Agent Collaboration in Dynamic Edge Networks
- **元数据**：`Core` (`p_core=0.547`) ｜ `cs.NI` ｜ `2026` ｜ 公理 `disproof` ｜ **200 定理 / 2,984 行 Lean** ｜ [arXiv:2607.18244](https://arxiv.org/abs/2607.18244) ｜ 源码：`curated/papers/2026/arxiv-2607.18244/`
- **核心结论**：针对端云协作在线查 PRM 延迟过高问题，提出 PRADA 框架将 PRM 离线蒸馏为本地免上传筛选策略，配服务端拉格朗日阈值调度，保精度大幅降延迟并刻画资源饱和阈值效应。
- **项目落点**：用于 agent-kit 端云协同推理调度与 kit-ondemand 本地预筛网关，降低 Karpo 4B 排队竞争延迟。

### `arxiv-2606.03754` · Fast TetraBFT: Optimizing Latency Where It Matters
- **元数据**：`Core` (`p_core=0.346`) ｜ `math.CO` ｜ `2026` ｜ 公理 `standard` ｜ **408 定理 / 14,390 行 Lean** ｜ [arXiv:2606.03754](https://arxiv.org/abs/2606.03754) ｜ 源码：`curated/papers/2026/arxiv-2606.03754/`
- **核心结论**：针对仅靠点对点认证信道的部分同步拜占庭共识，在 TetraBFT 外层引入轻量快速路径包装器；保持有界空间和低通信开销的同时，将正常工况确认延迟从 5 跳降至最优 3 跳。
- **项目落点**：适合用于 bridge-v4 跨家盲审多节点仲裁与金色审批卡状态快速共识提交模块。

### `arxiv-2207.09707` · Careful Autonomous Agents in Environments With Multiple Common Resources
- **元数据**：`Core` (`p_core=0.523`) ｜ `cs.LO` ｜ `2022` ｜ 公理 `standard` ｜ **660 定理 / 34,125 行 Lean** ｜ [arXiv:2207.09707](https://arxiv.org/abs/2207.09707) ｜ 源码：`curated/papers/2022/arxiv-2207.09707/`
- **核心结论**：针对多 Agent 共享多种公共资源并各自追求时序目标的均衡合成问题，证明多无界资源下谨慎理性合成不可判定，而贴合现实存储上限的有界资源变体可判定且复杂度不超 LTL 合成。
- **项目落点**：用于 bridge-v4 协作室多配额（Token/显存/并发槽位）建模及 TLA+/LTL 状态机可判定边界设计。

### `arxiv-2201.04642` · Consensus between Epistemic Agents is Difficult
- **元数据**：`Core` (`p_core=0.524`) ｜ `physics.soc-ph` ｜ `2022` ｜ 公理 `disproof` ｜ **142 定理 / 2,962 行 Lean** ｜ [arXiv:2201.04642](https://arxiv.org/abs/2201.04642) ｜ 源码：`curated/papers/2022/arxiv-2201.04642/`
- **核心结论**：针对有限内存认知 Agent 在观测多数据流时难以对主导方向达成共识的现象，提出类传递熵度量 influence，证明即使在理想环境下微小的采样策略差异也会导致完全相悖的结论。
- **项目落点**：用于 bridge-v4 跨家盲审与 AGENTS.md 上下文对齐机制，统一多 Agent 日志与证据采样窗口。

### `arxiv-1710.03398` · State Consensus for Discrete-time Multi-agent Systems over Time-varying Graphs
- **元数据**：`Core` (`p_core=0.502`) ｜ `math.OC` ｜ `2017` ｜ 公理 `disproof` ｜ **83 定理 / 7,016 行 Lean** ｜ [arXiv:1710.03398](https://arxiv.org/abs/1710.03398) ｜ 源码：`curated/papers/2017/arxiv-1710.03398/`
- **核心结论**：研究一致连通时变拓扑下离散时不变多智能体系统的状态一致性，基于小增益定理设计协议，证明中性稳定系统只需弱一致可观性，中性不稳定系统则需强一致可观性。
- **项目落点**：可用于 bridge-v4 多 Agent 并行协作室与 agent-kit，指导成员动态上下线时全局状态与任务视图的一致性收敛。

### `arxiv-2503.12684` · On Some Fundamental Problems for Multi-Agent Systems Over Multilayer Networks
- **元数据**：`Core` (`p_core=0.500`) ｜ `cs.MA` ｜ `2025` ｜ 公理 `standard` ｜ **155 定理 / 6,301 行 Lean** ｜ [arXiv:2503.12684](https://arxiv.org/abs/2503.12684) ｜ 源码：`curated/papers/2025/arxiv-2503.12684/`
- **核心结论**：针对多层网络上的同步动态多智能体系统（MSyDS），证明判定两系统等价一般为 NP 完全，但对有界阈值或固定层对称函数给出高效算法，并研究了多层网络向更少层压缩的条件。
- **项目落点**：可应用于 bridge-v4 多 Agent 协作室与跨家盲审路由编排，在简化多层协作拓扑时快速验证等价性、避免语义退化。

### `arxiv-2009.11727` · Evolution of Coordination in Pairwise and Multi-player Interactions via Prior Commitments
- **元数据**：`Core` (`p_core=0.494`) ｜ `cs.MA` ｜ `2020` ｜ 公理 `disproof` ｜ **218 定理 / 2,334 行 Lean** ｜ [arXiv:2009.11727](https://arxiv.org/abs/2009.11727) ｜ 源码：`curated/papers/2020/arxiv-2009.11727/`
- **核心结论**：运用演化博弈论分析收益非对称的两方及多方协作中“事前承诺”的作用，发现事前协议能否提升协调与整体收益取决于集体利益、竞争烈度、非对称分配方案及群体多样性。
- **项目落点**：可指导 bridge-v4 多 Agent 协作室与 PoW 三档验收机制设计，在跨家模型协同分工时用事前契约抑制搭便车与收益失衡。

### `arxiv-2403.01025` · A Sufficient Epistemic Condition for Solving Stabilizing Agreement
- **元数据**：`Core` (`p_core=0.473`) ｜ `cs.DC` ｜ `2024` ｜ 公理 `disproof` ｜ **112 定理 / 3,499 行 Lean** ｜ [arXiv:2403.01025](https://arxiv.org/abs/2403.01025) ｜ 源码：`curated/papers/2024/arxiv-2403.01025/`
- **核心结论**：针对允许有限次改口但最终需一致的稳定共识问题，首次用时序认知逻辑与 Runs and Systems 框架刻画执行中节点获得的知识，给出求解稳定共识的充分认知条件。
- **项目落点**：可用于 bridge-v4 多 Agent 并行协作室状态收敛模块，判定跨家评审何时能终止分歧并稳定一致。
