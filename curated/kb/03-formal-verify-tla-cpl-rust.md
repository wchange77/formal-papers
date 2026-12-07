# 形式化验证跃迁：离线 TLA+ × 在线 CPL 监控 × LeanLTL × unsafe Rust

> **更新日期**：`2026-12-07` ｜ **赛道**：`formal_verify` ｜ **来源**：Google DeepMind Formal Papers（Lean 4 机检通过）  
> **适用项目**：bridge-v4（tools/tla/、rooms/cards 状态机、dispatch_gate、rust/kernel）、lumeworkspace（Hub TLA+、liblume_rtc.so Rust/JNI/C-ABI）  
> **召回触发场景**：TLA+ 状态爆炸、状态机竞态、并发锁线性一致性、分布式工作流在线监控、unsafe Rust 指针别名、Python↔Rust 重构等价性、CRDT 撤销边界  
> **底层 PaperLib 推荐**：`PaperLib/Logic、PaperLib/Computability、PaperLib/Order、PaperLib/CategoryTheory`

## 一、工程落地检查清单（设计/评审前先核对）

1. 离线 TLC 查完有限状态后，对线上异步分布式 Agent 工作流叠加因果过去逻辑（CPL，2605.20923）轻量运行时哨兵，实时捕获“先改状态后出卡 / 撤销后落盘”违例。
2. 涉及 FFI / libc / JNI 的 unsafe Rust 块须显式对照指针别名规则（2603.28326），并在并发压测中抽样跑线性一致性监控（2509.05586）。
3. 记住 CRDT 撤销定理（2006.10494）：唯一天然可无协调撤销的 CRDT 只有计数器；文件/状态撤销坚持“中枢单正本 + 显式操作日志（_dup_待删除）”。
4. 双端（Python/Rust）重构验证不仅比单步状态，涉及安全超性质时须校验强观测精化进展条件（2107.14509）。

## 二、核心形式化定理卡片（共 18 篇，均基于真实 arXiv 摘要核验）

### `arxiv-2603.28326` · Towards verifying unsafe Rust programs against Rust's pointer-aliasing restrictions
- **元数据**：`Core` (`p_core=0.882`) ｜ `cs.PL` ｜ `2026` ｜ 公理 `standard` ｜ **195 定理 / 3,907 行 Lean** ｜ [arXiv:2603.28326](https://arxiv.org/abs/2603.28326) ｜ 源码：`curated/papers/2026/arxiv-2603.28326/`
- **核心结论**：针对 Rust 中 unsafe 块脱离静态检查的问题，提出首个模块化程序逻辑在研方案，用于验证含 unsafe 代码仍严格遵守编译器优化所依赖的指针别名规则。
- **项目落点**：用于 agent-kit 的 Rust unsafe 核验工具链，为底层不安全块建立模块化指针别名合规检查。

### `arxiv-2605.20923` · Causal Past Logic for Runtime Verification of Distributed LLM Agent Workflows
- **元数据**：`Core` (`p_core=0.636`) ｜ `cs.LO` ｜ `2026` ｜ 公理 `standard` ｜ **182 定理 / 4,163 行 Lean** ｜ [arXiv:2605.20923](https://arxiv.org/abs/2605.20923) ｜ 源码：`curated/papers/2026/arxiv-2605.20923/`
- **核心结论**：针对异步分布式 LLM 工作流决策只能依赖因果可见历史的问题，为 ZipperGen 框架引入因果过去时态逻辑 CPL 守卫分支与循环，并证明本地知识向量监控器求值与指称语义完全等价。
- **项目落点**：用于 bridge-v4 多 Agent 协作室的异步运行时验证，为跨 Agent 分支守卫条件提供因果一致的本地在线监测。

### `arxiv-2509.05586` · Fixed Parameter Tractable Linearizability Monitoring
- **元数据**：`Core` (`p_core=0.657`) ｜ `cs.PL` ｜ `2025` ｜ 公理 `erratum` ｜ **255 定理 / 10,867 行 Lean** ｜ [arXiv:2509.05586](https://arxiv.org/abs/2509.05586) ｜ 源码：`curated/papers/2025/arxiv-2509.05586/`
- **核心结论**：针对并发历史线性一致性监控 NP 难的问题，将其归约为图语言可达性问题，证明对栈、队列和映射等结构，按进程数 k 可在 O(c^k·poly(n)) 时间内高效完成监控。
- **项目落点**：用于 bridge-v4 协作室与审批卡并发状态机运行时监控，在有限并行 Agent 下校验历史线性一致性。

### `arxiv-2507.01780` · LeanLTL: A unifying framework for linear temporal logics in Lean
- **元数据**：`Core` (`p_core=0.464`) ｜ `cs.LO` ｜ `2025` ｜ 公理 `standard` ｜ **153 定理 / 3,205 行 Lean** ｜ [arXiv:2507.01780](https://arxiv.org/abs/2507.01780) ｜ 源码：`curated/papers/2025/arxiv-2507.01780/`
- **核心结论**：针对 LTL 工具难与程序数值类型结合验证的痛点，在 Lean 4 中构建支持有限及无限轨迹的 LeanLTL 框架，支持嵌入任意 Lean 表达式并用策略自动化完成系统级规约证明。
- **项目落点**：可用于 bridge-v4 的 TLA+/LTL 形式化与 Rust unsafe 核验模块，对状态机与数值边界不变量做机械化证明。

### `arxiv-2509.06872` · Mechanized Metatheory of Forward Reasoning for End-to-End Linearizability Proofs
- **元数据**：`Core` (`p_core=0.616`) ｜ `math` ｜ `2025` ｜ 公理 `standard` ｜ **79 定理 / 2,827 行 Lean** ｜ [arXiv:2509.06872](https://arxiv.org/abs/2509.06872) ｜ 源码：`curated/papers/2025/arxiv-2509.06872/`
- **核心结论**：针对 TLA+ 前向推理线性一致性证明缺少元理论机检的问题，在 Rocq 中形式化证明其可靠性与完备性，缩小了可信计算基并完成了并发寄存器的端到端机检验证。
- **项目落点**：用于 bridge-v4 的 TLA+ 状态机形式化验证（房间与审批卡），补齐前向推理方法论在机检可信基上的理论依据。

### `arxiv-2107.14509` · On Strong Observational Refinement and Forward Simulation
- **元数据**：`Core` (`p_core=0.510`) ｜ `cs.DC` ｜ `2021` ｜ 公理 `standard` ｜ **147 定理 / 4,744 行 Lean** ｜ [arXiv:2107.14509](https://arxiv.org/abs/2107.14509) ｜ 源码：`curated/papers/2021/arxiv-2107.14509/`
- **核心结论**：为使精化验证在无限轨迹下仍能保住安全超性质，证明普通前向模拟会丢失超活性，并通过引入进度条件提出渐进前向模拟，严格推导出强观测精化关系。
- **项目落点**：适用于 bridge-v4 的 TLA+/LTL 形式化与运行时验证模块，在协作室无限长事件流精化中避免丢失活性约束。

### `arxiv-2006.10494` · The Only Undoable CRDTs are Counters
- **元数据**：`Core` (`p_core=0.485`) ｜ `cs.DC` ｜ `2020` ｜ 公理 `standard` ｜ **104 定理 / 3,267 行 Lean** ｜ [arXiv:2006.10494](https://arxiv.org/abs/2006.10494) ｜ 源码：`curated/papers/2020/arxiv-2006.10494/`
- **核心结论**：通过群论严格证明“所有支持可靠撤销（Undo）的 CRDT 本质上都等价于一组计数器元组”：集合类 CRDT 要么无法可靠撤销删除操作，要么必然出现负计数中间态。
- **项目落点**：可指导 bridge-v4 多 Agent 协作室共享状态与 lumeworkspace 协同瓦片操作日志设计，用计数器模型避免撤销语义冲突。

### `arxiv-2601.03768` · Agentic Proof Automation: A Case Study
- **元数据**：`Core` (`p_core=0.516`) ｜ `cs.PL` ｜ `2026` ｜ 公理 `standard` ｜ **680 定理 / 12,868 行 Lean** ｜ [arXiv:2601.03768](https://arxiv.org/abs/2601.03768) ｜ 源码：`curated/papers/2026/arxiv-2601.03768/`
- **核心结论**：针对定理证明脚本编写繁重的问题，让人把握定义与思路，用配备轻量校验工具的 LLM 智能体自动攻克 Lean 4 证明。在 1.4 万行形式化任务中完成 189 项，成功率 87%，仅 16% 需人工介入。
- **项目落点**：可用于 bridge-v4 的 TLA+/LTL 形式化与 Rust unsafe 核验模块，自动生成并迭代证明脚本。

### `arxiv-2602.15078` · Computer Science as Infrastructure: the Spine of the Lean Computer Science Library (CSLib)
- **元数据**：`Support` (`p_core=0.278`) ｜ `cs.LO` ｜ `2026` ｜ 公理 `standard` ｜ **316 定理 / 3,382 行 Lean** ｜ [arXiv:2602.15078](https://arxiv.org/abs/2602.15078) ｜ 源码：`formal-papers-2026/arxiv/2602.15078`（上游）
- **核心结论**：介绍 Lean 形式化计算机科学中心库 CSLib 的技术脊梁，贡献归约与标记迁移系统等可复用语义接口、证明自动化及与 Mathlib 兼容体系。

### `arxiv-2602.15409` · Hennessy-Milner Logic in CSLib, the Lean Computer Science Library
- **元数据**：`Core` (`p_core=0.393`) ｜ `cs.LO` ｜ `2026` ｜ 公理 `standard` ｜ **64 定理 / 1,188 行 Lean** ｜ [arXiv:2602.15409](https://arxiv.org/abs/2602.15409) ｜ 源码：`curated/papers/2026/arxiv-2602.15409/`
- **核心结论**：针对标号迁移系统（LTS）等价性机器证明缺失复用库问题，在 Lean CSLib 中形式化 Hennessy-Milner 逻辑并证明互模拟与理论等价重合定理，可直接复用任意 LTS。
- **项目落点**：适用于 bridge-v4 状态机行为等价性验证及 agent-kit 对 Rust 关键逻辑形式化证明底座扩展。

### `arxiv-2602.21730` · Lamport's Arrow of Time: The Category Mistake in Logical Clocks
- **元数据**：`Core` (`p_core=0.502`) ｜ `cs.DC` ｜ `2026` ｜ 公理 `standard` ｜ **68 定理 / 1,472 行 Lean** ｜ [arXiv:2602.21730](https://arxiv.org/abs/2602.21730) ｜ 源码：`curated/papers/2026/arxiv-2602.21730/`
- **核心结论**：指出 Lamport 逻辑时钟隐含的“全局有向无环因果时间箭头”混淆了认知排序与物理因果（波及 TLA+、FLP 与 CAP），进而提出以互信息守恒替代时序偏序作为分布式一致性原语。
- **项目落点**：可为 bridge-v4 多 Agent 并行协作室与 TLA+ 状态机建模提供理论参考，避免强依赖全局全序因果导致阻塞。

### `arxiv-2112.08826` · A case study on parametric verification of failure detectors
- **元数据**：`Core` (`p_core=0.393`) ｜ `cs.LO` ｜ `2021` ｜ 公理 `disproof` ｜ **645 定理 / 10,772 行 Lean** ｜ [arXiv:2112.08826](https://arxiv.org/abs/2112.08826) ｜ 源码：`curated/papers/2021/arxiv-2112.08826/`
- **核心结论**：针对部分同步分布式故障检测器节点数与超时参数双无限导致难验证问题，证明对称点对点算法存在规模截断性质，并在 TLA+ 等三框架中完成活性与安全性参数化验证。
- **项目落点**：适用于 bridge-v4 TLA+/LTL 形式化验证中多 Agent 心跳超时与审批卡状态机截断规模证明。

### `arxiv-2601.12361` · Complexity of Model Checking Second-Order Hyperproperties on Finite Structures
- **元数据**：`Core` (`p_core=0.400`) ｜ `math` ｜ `2026` ｜ 公理 `erratum` ｜ **615 定理 / 29,104 行 Lean** ｜ [arXiv:2601.12361](https://arxiv.org/abs/2601.12361) ｜ 源码：`curated/papers/2026/arxiv-2601.12361/`
- **核心结论**：针对二阶超性质逻辑 Hyper2LTL 一般模型检查不可判定的问题，限定有限树与无环图结构并证明其分别属于 PSPACE 与 EXPSPACE，不动点片段可降至 P/EXP 完全。
- **项目落点**：适用于 bridge-v4 TLA+/LTL 形式化与运行时监控器在有限执行轨迹上的安全超性质校验。

### `arxiv-2212.14126` · Modular termination verification with a higher-order concurrent separation logic (Intermediate report)
- **元数据**：`Core` (`p_core=0.616`) ｜ `math` ｜ `2022` ｜ 公理 `disproof` ｜ **395 定理 / 11,810 行 Lean** ｜ [arXiv:2212.14126](https://arxiv.org/abs/2212.14126) ｜ 源码：`curated/papers/2022/arxiv-2212.14126/`
- **核心结论**：针对高阶并发程序终止性难模块化证明的问题，在不改 Iris 框架的前提下通过引入调用权限与原子块将活性转为安全性验证，并成功验证了带互助机制的无锁并发栈。
- **项目落点**：用于 bridge-v4 无锁并发队列及核心 Rust 并发组件的形式化验证，为高阶并发原语提供模块化终止性证明思路。

### `arxiv-2508.07963` · Runtime Verification for LTL in Stochastic Systems
- **元数据**：`Core` (`p_core=0.557`) ｜ `cs.LO` ｜ `2025` ｜ 公理 `disproof` ｜ **279 定理 / 9,168 行 Lean** ｜ [arXiv:2508.07963](https://arxiv.org/abs/2508.07963) ｜ 源码：`curated/papers/2025/arxiv-2508.07963/`
- **核心结论**：针对传统三值 LTL 运行时验证对活性等性质在有限前缀上始终无法裁决的问题，提出带置信度的概率预测监视器，证明预测最终必然正确且随后置信度无界递增。
- **项目落点**：用于 bridge-v4 的 TLA+/LTL 运行时验证模块，对长周期协作室活性指标输出动态置信度。

### `arxiv-2205.11709` · Hardware/Software Co-Assurance using the Rust Programming Language and ACL2
- **元数据**：`Core` (`p_core=0.509`) ｜ `cs.LO` ｜ `2022` ｜ 公理 `standard` ｜ **128 定理 / 2,341 行 Lean** ｜ [arXiv:2205.11709](https://arxiv.org/abs/2205.11709) ｜ 源码：`curated/papers/2022/arxiv-2205.11709/`
- **核心结论**：为打通软硬件协同形式化验证，设计了受限算法 Rust 子集（RAR）作为高层次综合语言，转译为 RAC 后复用现有工具链，并用 ACL2 定理证明器完成核心算法正确性验证。
- **项目落点**：可启发 bridge-v4 的 Rust unsafe 核验模块，通过受限子集与转译路径降低关键状态机代码的证明门槛。

### `arxiv-2204.06079` · Acacia-Bonsai: A Modern Implementation of Downset-Based LTL Realizability
- **元数据**：`Core` (`p_core=0.589`) ｜ `math` ｜ `2022` ｜ 公理 `disproof` ｜ **174 定理 / 5,008 行 Lean** ｜ [arXiv:2204.06079](https://arxiv.org/abs/2204.06079) ｜ 源码：`curated/papers/2022/arxiv-2204.06079/`
- **核心结论**：针对 LTL 可实现性求解性能瓶颈，用 C++20 现代泛型重构下集算法 Acacia，融合编译期特化、SIMD 向量存储与 BDD 预处理，打造出具备强竞争力的 LTL 求解器。
- **项目落点**：用于 bridge-v4 的 LTL 形式化与运行时验证流水线，加速协作室或审批流规范的自动化可实现性检查。

### `arxiv-2206.05973` · A Sahlqvist-style Correspondence Theorem for Linear-time Temporal Logic
- **元数据**：`Core` (`p_core=0.517`) ｜ `math` ｜ `2022` ｜ 公理 `disproof` ｜ **165 定理 / 3,920 行 Lean** ｜ [arXiv:2206.05973](https://arxiv.org/abs/2206.05973) ｜ 源码：`curated/papers/2022/arxiv-2206.05973/`
- **核心结论**：针对含 X 与 U 算子的线性时序逻辑长期缺乏一阶框架对应定理的问题，界定出一类基于 F/G/X/U 的 LTL Sahlqvist 公式，严格证明其均存在等价的一阶框架条件。
- **项目落点**：用于 bridge-v4 的 TLA+/LTL 形式化规约编译器与状态机不变式自动化一阶化简验证模块。
