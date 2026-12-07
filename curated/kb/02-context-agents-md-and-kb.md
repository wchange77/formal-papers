# AGENTS.md 常驻上下文选品、分层记忆与高速知识库索引

> **更新日期**：`2026-12-07` ｜ **赛道**：`context_kb` ｜ **来源**：Google DeepMind Formal Papers（Lean 4 机检通过）  
> **适用项目**：bridge-v4（vessel://kb、recall、HANDOFF.md / log.tsv）、agent-kit（AGENTS-global.md、ROOM-RULES.md、files.db 千万文件检索）  
> **召回触发场景**：AGENTS.md 越写越长规则失效、上下文压缩 /compact、分层记忆设计、轨迹回放爆 Token、files.db 检索提速、哈希/位图/向量索引  
> **底层 PaperLib 推荐**：`PaperLib/Data、PaperLib/InformationTheory、PaperLib/Optimization、PaperLib/Combinatorics`

## 一、工程落地检查清单（设计/评审前先核对）

1. 将 AGENTS.md / 全局规则视为有容量上限的选品集合（2610.11007）：新增常驻条目必须挤出低频旧条目（移入 vessel://kb 按需召回），严防规则膨胀导致遵守率整体退化。
2. 分层记忆（HANDOFF → 归档 → log.tsv → vessel://kb）须同步设计粗化粒度与遍历入口（2603.21564 粗化-遍历耦合约束），避免压缩后检索不到。
3. 长协作室历史与溢写日志可引入带显式 Token 预算的动态追踪摘要结构（BDTS，2605.22879）与上下文压缩理论边界（2608.01326）。
4. 静态/准静态千万级文件与知识库键查找可借鉴 PtrHash（2 bit/key，2502.15539）、AutoCSF（2603.24882）与 Roaring Bitmaps（1402.6407）。

## 二、核心形式化定理卡片（共 18 篇，均基于真实 arXiv 摘要核验）

### `arxiv-2610.11007` · Curating Always-Loaded Context for LLM Agents: A Capacitated Assortment Model with Censored Feedback
- **元数据**：`Core` (`p_core=0.696`) ｜ `cs.AI` ｜ `2026` ｜ 公理 `disproof` ｜ **846 定理 / 18,640 行 Lean** ｜ [arXiv:2610.11007](https://arxiv.org/abs/2610.11007) ｜ 源码：`curated/papers/2026/arxiv-2610.11007/`
- **核心结论**：针对 AGENTS.md 等常驻文件随追加膨胀反而降效的问题，将其建模为带审查反馈的容量受限选品问题，证明最优文件体积上界，并指出盲目删去看似被忽略的指令可能误删有益规则。
- **项目落点**：用于 agent-kit 的 AGENTS.md 常驻上下文治理模块，控制文件体积上限并防止误删低频关键指令。

### `arxiv-2603.21564` · Toward a Theory of Hierarchical Memory for Language Agents
- **元数据**：`Core` (`p_core=0.794`) ｜ `cs.IR` ｜ `2026` ｜ 公理 `disproof` ｜ **135 定理 / 3,149 行 Lean** ｜ [arXiv:2603.21564](https://arxiv.org/abs/2603.21564) ｜ 源码：`curated/papers/2026/arxiv-2603.21564/`
- **核心结论**：针对 Agent 分层记忆缺乏统一理论的问题，提出抽取、粗化与遍历三算子形式化框架，刻画摘要自足性与检索策略的耦合规律，并成功映射十一个现有记忆系统。
- **项目落点**：用于 agent-kit 的 vessel://kb 与 files.db 分层记忆模块，指导多级摘要构建与预算内检索。

### `arxiv-2608.01326` · Context Compaction Theory
- **元数据**：`Core` (`p_core=0.611`) ｜ `math` ｜ `2026` ｜ 公理 `standard` ｜ **148 定理 / 2,628 行 Lean** ｜ [arXiv:2608.01326](https://arxiv.org/abs/2608.01326) ｜ 源码：`curated/papers/2026/arxiv-2608.01326/`
- **核心结论**：针对 Agent 上下文压缩缺乏理论刻画的问题，建立选择与生成两类博弈模型，证明生成博弈的最小压缩预算严格等价于单向通信复杂度，实现了两类压缩策略理论边界的刻画。
- **项目落点**：用于 agent-kit 的 vessel://kb 上下文压缩模块，指导选择保留与摘要生成策略的最小 token 预算下界。

### `arxiv-2605.22879` · Budgeted Dynamic Trace Structures for Token-Efficient Sequential Computation
- **元数据**：`Core` (`p_core=0.358`) ｜ `cs.DC` ｜ `2026` ｜ 公理 `standard` ｜ **162 定理 / 5,685 行 Lean** ｜ [arXiv:2605.22879](https://arxiv.org/abs/2605.22879) ｜ 源码：`curated/papers/2026/arxiv-2605.22879/`
- **核心结论**：为解决长链路执行轨迹撑爆上下文窗口的问题，提出显式预算动态轨迹结构（BDTS）与 Rust 原型，结合增量覆盖与摘要后缀压缩，毫秒级将百万级 Token 轨迹压至千余 Token。
- **项目落点**：可用于 agent-kit 分层记忆、vessel://kb 上下文压缩及 bridge-v4 协作室长历史预算裁剪模块。

### `arxiv-2502.15539` · PtrHash: Minimal Perfect Hashing at RAM Throughput
- **元数据**：`Core` (`p_core=0.521`) ｜ `math` ｜ `2025` ｜ 公理 `standard` ｜ **170 定理 / 4,051 行 Lean** ｜ [arXiv:2502.15539](https://arxiv.org/abs/2502.15539) ｜ 源码：`curated/papers/2025/arxiv-2502.15539/`
- **核心结论**：针对十亿级键最小完美哈希内存与吞吐瓶颈，提出 PtrHash，融合定宽 8 位 pilot、类布谷鸟构建与按缓存行重映射表及预取机制，仅占 2 bit/键且流式查询提速达 3.3 倍。
- **项目落点**：用于 agent-kit 增量知识库 vessel://kb 与 files.db 海量文件路径索引，实现内存级零碰撞秒查。

### `arxiv-1402.6407` · Better bitmap performance with Roaring bitmaps
- **元数据**：`Core` (`p_core=0.491`) ｜ `cs.DB` ｜ `2014` ｜ 公理 `standard` ｜ **273 定理 / 7,655 行 Lean** ｜ [arXiv:1402.6407](https://arxiv.org/abs/1402.6407) ｜ 源码：`curated/papers/2014/arxiv-1402.6407/`
- **核心结论**：针对传统游程编码（RLE）压缩位图交集慢、占内存的问题，提出基于分块紧凑数组的 Roaring 位图格式，实测压缩率提升约 2 倍且集合交集运算最高提速达 900 倍。
- **项目落点**：可直接用于 agent-kit 分层记忆与 Git 增量知识库（vessel://kb / files.db），大幅加速百万级文件倒排索引交集查询。

### `arxiv-2609.39233` · MultiTable: A Faster Hash Table at any Physical Load Factor up to and Including One
- **元数据**：`Core` (`p_core=0.400`) ｜ `cs.CR` ｜ `2026` ｜ 公理 `standard` ｜ **372 定理 / 5,981 行 Lean** ｜ [arXiv:2609.39233](https://arxiv.org/abs/2609.39233) ｜ 源码：`curated/papers/2026/arxiv-2609.39233/`
- **核心结论**：针对哈希表高负载下性能断崖及扩容重哈希开销问题，提出支持高达 1.0 负载因子且免重哈希扩容的 Rust 哈希表 MultiTable，实测平均吞吐超 hashbrown 两倍。
- **项目落点**：适用于 agent-kit 的 files.db 增量知识库内存索引及 guard.rs 敏感特征快速过滤查表。

### `arxiv-2603.24882` · AutoCSF: Provably Space-Efficient Indexing of Skewed Key-Value Workloads via Filter-Augmented Compressed Static Functions
- **元数据**：`Core` (`p_core=0.388`) ｜ `math` ｜ `2026` ｜ 公理 `standard` ｜ **73 定理 / 3,986 行 Lean** ｜ [arXiv:2603.24882](https://arxiv.org/abs/2603.24882) ｜ 源码：`curated/papers/2026/arxiv-2603.24882/`
- **核心结论**：针对海量偏斜分布键值索引依赖经验启发式压缩的问题，提出带前置过滤器的压缩静态函数 AutoCSF，给出过滤器增益严格判据与空间上界保证并实现低延迟高压缩比。
- **项目落点**：适用于 agent-kit 的 files.db 频繁元数据键值（如统一标签、状态码）极省内存静态只读索引。

### `arxiv-2606.31030` · Optimal-Time Contextual Pattern Matching in Compressed Space
- **元数据**：`Core` (`p_core=0.389`) ｜ `cs.DS` ｜ `2026` ｜ 公理 `standard` ｜ **755 定理 / 38,329 行 Lean** ｜ [arXiv:2606.31030](https://arxiv.org/abs/2606.31030) ｜ 源码：`curated/papers/2026/arxiv-2606.31030/`
- **核心结论**：针对大规模重复文本中检索模式串前后上下文位置占用线性空间过高问题，基于对称压缩有向无环图（SCDAWG）实现压缩空间内的线性最优时间检索与极低延迟结果枚举。
- **项目落点**：适用于 agent-kit 的 vessel://kb Git 增量知识库代码片段上下文高速检索与压缩索引存储。

### `arxiv-2106.04365` · RobustBF: A High Accuracy and Memory Efficient 2D Bloom Filter
- **元数据**：`Core` (`p_core=0.400`) ｜ `cs.DS` ｜ `2021` ｜ 公理 `erratum` ｜ **123 定理 / 2,875 行 Lean** ｜ [arXiv:2106.04365](https://arxiv.org/abs/2106.04365) ｜ 源码：`curated/papers/2021/arxiv-2106.04365/`
- **核心结论**：针对传统布隆过滤器误判率高与内存膨胀问题，优化 Murmur 哈希并构建二维布隆过滤器 RobustBF，在近零误判率下比标准和计数版本节省十倍及四十四倍内存。
- **项目落点**：适用于 agent-kit 分层记忆 vessel://kb 的海量文件指纹去重与 guard.rs 路径快速拦截。

### `arxiv-2508.05124` · Text Indexing and Pattern Matching with Ephemeral Edits
- **元数据**：`Core` (`p_core=0.439`) ｜ `math` ｜ `2025` ｜ 公理 `disproof` ｜ **320 定理 / 34,528 行 Lean** ｜ [arXiv:2508.05124](https://arxiv.org/abs/2508.05124) ｜ 源码：`curated/papers/2025/arxiv-2508.05124/`
- **核心结论**：针对流式试探性编辑（改完即回滚）场景下的高频检索痛点，提出瞬时编辑文本索引算法：线性预处理后支持常数长度插入、删除与替换下的对数对数级极速查询。
- **项目落点**：契合 agent-kit 的 vessel://kb 与 Git 增量草稿检索模块，免全量重建索引即可查暂存知识命中。

### `arxiv-2504.00828` · Linked Array Tree: A Constant-Time Search Structure for Big Data
- **元数据**：`Core` (`p_core=0.386`) ｜ `cs.DB` ｜ `2025` ｜ 公理 `standard` ｜ **192 定理 / 6,834 行 Lean** ｜ [arXiv:2504.00828](https://arxiv.org/abs/2504.00828) ｜ 源码：`curated/papers/2025/arxiv-2504.00828/`
- **核心结论**：针对大数据下红黑树和B+树重平衡与搬移开销高的问题，提出稀疏无搬移分层结构的链式数组树(LAT)，实现查插删常数时间复杂度与低内存占用。
- **项目落点**：可用于 agent-kit 的 files.db 与 vessel://kb 增量知识库索引模块，加速大规模检索。

### `arxiv-2403.07760` · Simplified Tight Bounds for Monotone Minimal Perfect Hashing
- **元数据**：`Core` (`p_core=0.392`) ｜ `cs.DS` ｜ `2024` ｜ 公理 `disproof` ｜ **164 定理 / 10,474 行 Lean** ｜ [arXiv:2403.07760](https://arxiv.org/abs/2403.07760) ｜ 源码：`curated/papers/2024/arxiv-2403.07760/`
- **核心结论**：针对保序最小完美哈希函数（MMPHF）在紧凑值域下的空间理论下界缺口，简化前人复杂组合证明并补全紧致空间下界定理，彻底厘清保序秩查询索引的极限压缩边界。
- **项目落点**：适用于 agent-kit 的 files.db 递增文件路径与有序文档标识的极简静态内存索引结构选型。

### `arxiv-2101.00172` · Chunk List - Concurrent Data Structures
- **元数据**：`Core` (`p_core=0.490`) ｜ `cs.DS` ｜ `2021` ｜ 公理 `disproof` ｜ **223 定理 / 3,939 行 Lean** ｜ [arXiv:2101.00172](https://arxiv.org/abs/2101.00172) ｜ 源码：`curated/papers/2021/arxiv-2101.00172/`
- **核心结论**：提出面向并发的“分块列表”数据结构，将大规模动态列表切分为可调大小的连续分块，由多线程并行检索各块，搜索与排序速度比普通动态数组提升 20 至 300 倍。
- **项目落点**：可用于 agent-kit 的 files.db 内存索引层或 lumeworkspace 瓦片元数据列表，利用分块并行提升高频检索吞吐。

### `arxiv-2605.25521` · CS-PQ: Cache-Friendly SIMD Product Quantization for Large-Scale ANNS Index Construction
- **元数据**：`Support` (`p_core=0.271`) ｜ `math` ｜ `2026` ｜ 公理 `standard` ｜ **85 定理 / 2,105 行 Lean** ｜ [arXiv:2605.25521](https://arxiv.org/abs/2605.25521) ｜ 源码：`curated/papers/2026/arxiv-2605.25521/`
- **核心结论**：针对向量检索中乘积量化（PQ）建库受限于访存带宽的问题，提出面向 CPU 的 CS-PQ 框架，按质心向量化并优化缓存局部性消除冗余计算，实测无损精度下提速最高 10.7 倍。

### `arxiv-2106.11505` · Reasoning about Emergence of Collective Memory
- **元数据**：`Core` (`p_core=0.469`) ｜ `cs.FL` ｜ `2021` ｜ 公理 `disproof` ｜ **224 定理 / 14,350 行 Lean** ｜ [arXiv:2106.11505](https://arxiv.org/abs/2106.11505) ｜ 源码：`curated/papers/2021/arxiv-2106.11505/`
- **核心结论**：针对多智能体如何自发形成集体记忆的问题，建立邻域信号投票与跨邻域影响传播的形式化模型，并提出一套专用的模态逻辑来推理局部共识如何演变为全局集体记忆。
- **项目落点**：可用于 agent-kit 分层记忆与 Git 增量知识库（vessel://kb），建模多 Agent 共识向长期记忆沉淀的逻辑。

### `arxiv-2205.07850` · Hyperdimensional Hashing: A Robust and Efficient Dynamic Hash Table
- **元数据**：`Core` (`p_core=0.445`) ｜ `cs.DS` ｜ `2022` ｜ 公理 `erratum` ｜ **163 定理 / 3,683 行 Lean** ｜ [arXiv:2205.07850](https://arxiv.org/abs/2205.07850) ｜ 源码：`curated/papers/2022/arxiv-2205.07850/`
- **核心结论**：针对一致性哈希在内存比特翻转下易错配的问题，提出基于超维计算的 HD 哈希表；在真实内存错误率下一致哈希错配超 20%，而 HD 哈希几乎不受影响且支持向量加速。
- **项目落点**：适合 agent-kit 的 files.db 增量知识索引与分片路由模块，提升长期运行下的抗损鲁棒性。

### `arxiv-1809.04339` · Concurrent Robin Hood Hashing
- **元数据**：`Core` (`p_core=0.414`) ｜ `cs.DC` ｜ `2018` ｜ 公理 `erratum` ｜ **151 定理 / 8,659 行 Lean** ｜ [arXiv:1809.04339](https://arxiv.org/abs/1809.04339) ｜ 源码：`curated/papers/2018/arxiv-1809.04339/`
- **核心结论**：解决高负载哈希表并发访问与硬件事务依赖问题。基于单字 CAS 实现无阻塞、无障碍的 K-CAS Robin Hood 哈希表，兼顾短探测长度、高负载率与缓存局部性。
- **项目落点**：适合用于 agent-kit 知识库（vessel://kb / files.db）内存索引模块，提升多 Agent 并发检索吞吐。
