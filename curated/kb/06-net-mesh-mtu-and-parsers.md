# 工作站网络：Path MTU、TCP 队列同步、Mesh 路径、故障连通性与解析器等价验证

> **更新日期**：`2026-12-07` ｜ **赛道**：`net_mesh` ｜ **来源**：Google DeepMind Formal Papers（Lean 4 机检通过）  
> **适用项目**：workstation-net-kit（wnk 局域网/SSH Mesh 诊断）、agent-kit（kit-net-verify / FFSB）、cpp-rebuild（多地域 ICE 换区）、sc-rebuild（直连→中继降级）、lumeworkspace（C 网络解析器）  
> **召回触发场景**：Path MTU 黑洞、VPN/WG 分片抖动、大流量拷贝 TCP 吞吐震荡、多机 SSH Mesh 路径分配、有线+无线多连通断流概率、单点故障连通性证书、网络/分流规则等价与冲突验证  
> **底层 PaperLib 推荐**：`PaperLib/Combinatorics、PaperLib/Probability、PaperLib/Computability、PaperLib/Optimization`

## 一、工程落地检查清单（设计/评审前先核对）

1. 跨隧道/VPN/专线排障优先跑结构化 Path MTU 探测（2011.06935），避免黑洞静默丢包导致间歇 TLS 超时。
2. 多机 SSH/Tailscale/LAN 冗余组网引入边/点故障连通性证书检查（2510.16336 / 2411.11054）与多连通断流概率量化（2104.09823）。
3. 局域网大文件同步与实时投屏共用交换机时，警惕 Drop-Tail 队列引发的 TCP 全局同步震荡（2303.10220），对后台搬迁限速错峰。
4. 借鉴 Octopus（2608.01982）的解析器等价性验证思路，为网络协议解析器（LAU1/AirPlay）和代理分流规则表引入自动等价/冲突核验，降低人工审查轮数。

## 二、核心形式化定理卡片（共 18 篇，均基于真实 arXiv 摘要核验）

### `arxiv-2011.06935` · Mathematical Analysis of Path MTU Discovery With New Generation Networks
- **元数据**：`Core` (`p_core=0.719`) ｜ `cs.NI` ｜ `2020` ｜ 公理 `disproof` ｜ **177 定理 / 3,973 行 Lean** ｜ [arXiv:2011.06935](https://arxiv.org/abs/2011.06935) ｜ 源码：`curated/papers/2020/arxiv-2011.06935/`
- **核心结论**：为量化 IPv4/IPv6 下路径 MTU 发现的传输开销，建立基于伯努利丢包模型的数学分析，得出时延处于 Ω(n) 到 Θ(n²) 之间，且路径前 2% 节点对丢包率影响最为显著。
- **项目落点**：用于 workstation-net-kit 的 MTU 诊断模块，量化中间节点 MTU 波动对时延的影响并优先排查前段链路。

### `arxiv-2411.10228` · Path Assignment in Mesh Networks at the Edge of Wireless Networks
- **元数据**：`Core` (`p_core=0.593`) ｜ `cs.NI` ｜ `2024` ｜ 公理 `standard` ｜ **199 定理 / 3,478 行 Lean** ｜ [arXiv:2411.10228](https://arxiv.org/abs/2411.10228) ｜ 源码：`curated/papers/2024/arxiv-2411.10228/`
- **核心结论**：针对无线边缘 Mesh 网络选路易受干扰的问题，提出树搜索选路算法以最大化路径信干噪比 SNIR，实测最低 SNIR 比忽略干扰方案高 3–18 dB，且比遗传算法更省算力。
- **项目落点**：用于 workstation-net-kit 的多机 Mesh 选路与无线中继调度模块，降低节点间串流与同步链路的干扰衰减。

### `arxiv-2303.10220` · Synchronisation in TCP networks with Drop-Tail Queues
- **元数据**：`Core` (`p_core=0.545`) ｜ `cs.NI` ｜ `2023` ｜ 公理 `disproof` ｜ **297 定理 / 5,413 行 Lean** ｜ [arXiv:2303.10220](https://arxiv.org/abs/2303.10220) ｜ 源码：`curated/papers/2023/arxiv-2303.10220/`
- **核心结论**：针对 Drop-Tail 下多路 TCP 流同步引发的队列振荡，建时滞耦合振子模型分析 Reno/Compound 等协议，导出流同步解析条件并证实小缓存更利于维持低延迟与队列稳定。
- **项目落点**：用于 workstation-net-kit 网络拥塞诊断及 cpp-rebuild 多路投屏与中继隧道缓冲队列调优。

### `arxiv-2510.16336` · A (Very) Nearly Optimal Sketch for $k$-Edge Connectivity Certificates
- **元数据**：`Core` (`p_core=0.530`) ｜ `cs.DS` ｜ `2025` ｜ 公理 `standard` ｜ **176 定理 / 6,635 行 Lean** ｜ [arXiv:2510.16336](https://arxiv.org/abs/2510.16336) ｜ 源码：`curated/papers/2025/arxiv-2510.16336/`
- **核心结论**：针对动态图流 k-边连通性证书空间开销问题，提出极简草图算法将空间降至 O(n log²n·max{k, log n log k}) 比特，超越 AGM'12 算法并在大范围参数下追平理论紧下界。
- **项目落点**：用于 workstation-net-kit 的 SSH Mesh 拓扑动态链路冗余度检测与多路径抗断连诊断模块。

### `arxiv-2411.11054` · Connectivity Certificate against Bounded-Degree Faults: Simpler, Better and Supporting Vertex Faults
- **元数据**：`Core` (`p_core=0.499`) ｜ `cs.DS` ｜ `2024` ｜ 公理 `erratum` ｜ **105 定理 / 4,522 行 Lean** ｜ [arXiv:2411.11054](https://arxiv.org/abs/2411.11054) ｜ 源码：`curated/papers/2024/arxiv-2411.11054/`
- **核心结论**：研究在任意受限度数 f 的边或顶点故障下仍保持连通的稀疏子图（f-EFD 连通证书），给出了紧致的最优边数上界与更简洁的构造方法，并突破性支持节点故障场景。
- **项目落点**：适用于 workstation-net-kit 的 SSH Mesh 拓扑规划与自愈诊断，用最少冗余隧道保住多链路或节点故障后的全网连通。

### `arxiv-2104.09823` · Impact of Multi-connectivity on Channel Capacity and Outage Probability in Wireless Networks
- **元数据**：`Core` (`p_core=0.469`) ｜ `cs.NI` ｜ `2021` ｜ 公理 `disproof` ｜ **222 定理 / 7,689 行 Lean** ｜ [arXiv:2104.09823](https://arxiv.org/abs/2104.09823) ｜ 源码：`curated/papers/2021/arxiv-2104.09823/`
- **核心结论**：针对无线网络全员多连接是否划算的问题，通过随机几何推导吞吐与中断概率解析式，发现多连接会降低单用户平均吞吐但显著降低中断率，证明应仅面向边缘弱连接节点按需启用。
- **项目落点**：可用于 workstation-net-kit 的 SSH Mesh 多路径冗余策略模块，仅对跨网高抖动节点开启多链路容灾。

### `arxiv-2608.01982` · Octopus: Practical Equivalence Checking of P4 Packet Parsers
- **元数据**：`Core` (`p_core=0.421`) ｜ `cs.LO` ｜ `2026` ｜ 公理 `standard` ｜ **379 定理 / 6,100 行 Lean** ｜ [arXiv:2608.01982](https://arxiv.org/abs/2608.01982) ｜ 源码：`curated/papers/2026/arxiv-2608.01982/`
- **核心结论**：解决 P4 报文解析器行为一致性校验难题。将解析器转为自动机做符号等价性检查，可给出双模拟证明或反例比特流，在普通电脑上几分钟内完成非平凡解析器比对。
- **项目落点**：适合用于 workstation-net-kit 的 SSH Mesh 隧道协议解析一致性校验模块，快速捕获规则分歧反例。

### `arxiv-2508.19141` · A Theory of Goal-Oriented Medium Access: Protocol Design and Distributed Bandit Learning
- **元数据**：`Core` (`p_core=0.423`) ｜ `cs.NI` ｜ `2025` ｜ 公理 `disproof` ｜ **252 定理 / 7,679 行 Lean** ｜ [arXiv:2508.19141](https://arxiv.org/abs/2508.19141) ｜ 源码：`curated/papers/2025/arxiv-2508.19141/`
- **核心结论**：针对无中心调度的分布式目标导向无线接入干扰问题，证明其多纳什均衡特性，并提出有限反馈分布式老虎机学习算法，能效与性能最高反超集中式调度 100%。
- **项目落点**：可应用于 workstation-net-kit 多机无线/SSH Mesh 信道争用调度与 chimeta-connect 多设备并发避障传输。

### `arxiv-2310.20227` · Achieving Scalable Capacity in Wireless Mesh Networks
- **元数据**：`Core` (`p_core=0.527`) ｜ `cs.IT` ｜ `2023` ｜ 公理 `disproof` ｜ **159 定理 / 3,548 行 Lean** ｜ [arXiv:2310.20227](https://arxiv.org/abs/2310.20227) ｜ 源码：`curated/papers/2023/arxiv-2310.20227/`
- **核心结论**：针对无线 Mesh 网络规模扩张时受限于链路共享与同频干扰导致单节点吞吐坍缩的问题，提出多层分级网络架构，配合层间正交频分与层内时分 MIMO 空间复用突破了可扩展容量瓶颈。
- **项目落点**：用于 workstation-net-kit 多跳中继拓扑规划与 chimeta-connect 多设备无线直连信道隔离设计。

### `arxiv-2011.10446` · Hop-Constrained Oblivious Routing
- **元数据**：`Core` (`p_core=0.451`) ｜ `cs.DS` ｜ `2020` ｜ 公理 `disproof` ｜ **79 定理 / 6,807 行 Lean** ｜ [arXiv:2011.10446](https://arxiv.org/abs/2011.10446) ｜ 源码：`curated/papers/2020/arxiv-2011.10446/`
- **核心结论**：针对有跳数约束的多源多宿拥塞与时延联合优化难题，构造多项式时间可采样的随机盲路由方案，在未知全局流量下使链路拥塞和路径跳数均保持在最优 h 跳路由的多对数因子以内。
- **项目落点**：可用于 workstation-net-kit 与 cpp-rebuild 多跳中继选路模块，在无全局流量监测时兼顾低延迟与抗拥塞。

### `arxiv-2605.06319` · Designing Capacitated Subnetworks for Shortest Path Routing
- **元数据**：`Core` (`p_core=0.468`) ｜ `math` ｜ `2026` ｜ 公理 `disproof` ｜ **138 定理 / 7,135 行 Lean** ｜ [arXiv:2605.06319](https://arxiv.org/abs/2605.06319) ｜ 源码：`curated/papers/2026/arxiv-2605.06319/`
- **核心结论**：针对低流量时段关停冗余链路后仍需满足带容量最短路径路由的难题，建立精确整数线性规划刻画动态变化的最短路径，并设计列生成算法与强化约束求解出最优节能子网。
- **项目落点**：可用于 workstation-net-kit 工作站休眠与 SSH Mesh 拓扑裁剪模块，在按需关停闲置隧道时保障全网可达。

### `arxiv-2402.06941` · Achieving Low Latency at Low Outage: Multilevel Coding for mmWave Channels
- **元数据**：`Core` (`p_core=0.411`) ｜ `cs.IT` ｜ `2024` ｜ 公理 `standard` ｜ **113 定理 / 2,659 行 Lean** ｜ [arXiv:2402.06941](https://arxiv.org/abs/2402.06941) ｜ 源码：`curated/papers/2024/arxiv-2402.06941/`
- **核心结论**：解决毫米波通信中传统交织与重传抗遮挡导致高时延的问题。提出时空域多级编码方案，以低复杂度按信息流优先级提供差异化可靠性，改善速率、时延与中断率权衡。
- **项目落点**：适合用于 chimeta-connect 眼镜低延迟串流与单指针传输模块，优先保障指针控制与关键帧的超低时延可靠送达。

### `arxiv-2308.02324` · Robust mmWave/sub-THz multi-connectivity using minimal coordination and coarse synchronization
- **元数据**：`Core` (`p_core=0.414`) ｜ `cs.IT` ｜ `2023` ｜ 公理 `disproof` ｜ **315 定理 / 6,495 行 Lean** ｜ [arXiv:2308.02324](https://arxiv.org/abs/2308.02324) ｜ 源码：`curated/papers/2023/arxiv-2308.02324/`
- **核心结论**：解决毫米波链路易遮挡而相干协同同步开销过高的问题。在极简协同与粗同步下扩展非相干联合传输，结合分集与类 Alamouti 空时编码即可大幅提升抗遮挡宏观分集增益。
- **项目落点**：适合用于 chimeta-connect 眼镜多路径无线串流模块，在设备轻微遮挡与时钟粗同步下稳住高带宽低延迟链路。

### `arxiv-2104.13556` · Topological Content Delivery with Feedback and Random Receiver Cache
- **元数据**：`Core` (`p_core=0.409`) ｜ `cs.IT` ｜ `2021` ｜ 公理 `disproof` ｜ **443 定理 / 10,919 行 Lean** ｜ [arXiv:2104.13556](https://arxiv.org/abs/2104.13556) ｜ 源码：`curated/papers/2021/arxiv-2104.13556/`
- **核心结论**：解决拓扑动态变化、发射端仅获延迟信道信息下的双用户缓存传输速率界问题。通过量化非目标接收端必然获取的基线熵导出新外界，揭示极少量边信息即可带来显著速率增益。
- **项目落点**：适合用于 workstation-net-kit 与 sc-rebuild 中继传输模块，利用对端随机缓存提升动态链路吞吐。

### `arxiv-2309.01963` · Generalized Simple Regenerating Codes: Trading Sub-packetization and Fault Tolerance
- **元数据**：`Core` (`p_core=0.408`) ｜ `cs.IT` ｜ `2023` ｜ 公理 `disproof` ｜ **171 定理 / 6,414 行 Lean** ｜ [arXiv:2309.01963](https://arxiv.org/abs/2309.01963) ｜ 源码：`curated/papers/2023/arxiv-2309.01963/`
- **核心结论**：解决简单再生码参数受限与单节点修复带宽偏高的问题。提出广义简单再生码（GSRC），揭示子分包数与容错度的线性权衡，实现更低带宽的本地单符号与单节点修复。
- **项目落点**：适合用于 cpp-rebuild / sc-rebuild 投屏前向纠错与 agent-kit 快照备份模块，用极低带宽修复节点丢包。

### `arxiv-2209.12785` · Outage Performance of Cross-Packet HARQ
- **元数据**：`Core` (`p_core=0.402`) ｜ `cs.IT` ｜ `2022` ｜ 公理 `disproof` ｜ **93 定理 / 4,478 行 Lean** ｜ [arXiv:2209.12785](https://arxiv.org/abs/2209.12785) ｜ 源码：`curated/papers/2022/arxiv-2209.12785/`
- **核心结论**：针对传统增量冗余重传浪费剩余信道资源的问题，对跨包混合重传（XP-HARQ）推导精确及紧致中断概率界与高信噪比渐近式，证明其可实现满时间分集增益。
- **项目落点**：适用于 chimeta-connect 低延迟无线串流与 sc-rebuild 弱网中继隧道的抗丢包重传与前向纠错设计。

### `arxiv-2503.04583` · Existence of Deadlock-Free Routing for Arbitrary Networks
- **元数据**：`Core` (`p_core=0.401`) ｜ `math.CO` ｜ `2025` ｜ 公理 `standard` ｜ **168 定理 / 3,537 行 Lean** ｜ [arXiv:2503.04583](https://arxiv.org/abs/2503.04583) ｜ 源码：`curated/papers/2025/arxiv-2503.04583/`
- **核心结论**：针对任意有向网络能否实现无死锁消息路由的判定问题，证明了图存在同根边不相交的一入一出两棵有向生成树的充要条件，填补了必要性证明空白并指导路由验证。
- **项目落点**：适用于 workstation-net-kit 多机 SSH Mesh 拓扑连通性与防路由环路死锁静态检测模块。

### `arxiv-2605.01721` · Automated Channel Fault Analysis with Tofu
- **元数据**：`Core` (`p_core=0.387`) ｜ `cs.CR` ｜ `2026` ｜ 公理 `standard` ｜ **231 定理 / 9,665 行 Lean** ｜ [arXiv:2605.01721](https://arxiv.org/abs/2605.01721) ｜ 源码：`curated/papers/2026/arxiv-2605.01721/`
- **核心结论**：针对丢包、重放、乱序信道下分布式协议脆弱性难以穷举排查问题，提出自动化工具 Tofu，对任意 LTL 协议规约开展完备状态搜索以合成信道故障攻击路径或证伪其存在。
- **项目落点**：适用于 workstation-net-kit 中继隧道通信协议及 bridge-v4 LTL 协议层的信道故障注入与攻击路径验证。
