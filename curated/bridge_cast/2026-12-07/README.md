# 舰桥 × 投屏串流 × 工作站系统 形式化论文精选快照（2026-12-07）

> **筛选日期**：`2026-12-07`  
> **上游目录快照**：`2026-12-06T09:29:09Z`（`pinned_tag: v4.36.0`，全库共 **24,205 篇**）  
> **决策筛选引擎**：`Karpo Decision 4B (ubuntu Qwen3.5-4B)`（一阶段预筛 **2,944 篇** → 二阶段 Karpo Decision 4B 逐篇概率打分；`Core` 口径：非无关且 `p_core >= 0.34` 或 `argmax=core`）  
> **本套件已同步核心论文源码**：**300 / 301 篇**（共享位于 [`curated/papers/`](../../papers/)）  
> **舰桥 `vessel://kb` 知识卡**：[`curated/kb/`](../../kb/)  
> **Excel 摘要全表**：[`formal_papers_bridge_cast_2026-12-07.xlsx`](formal_papers_bridge_cast_2026-12-07.xlsx)

## 一、本期收录总览

| 分级 | 篇数 | 占全库比例 | 较上期新增 | 数据文件 |
|---|---:|---:|---:|---|
| **核心直接相关（Core）** | **301** | 1.24% | +301 | [`core_papers.tsv`](core_papers.tsv) · [`core_papers.jsonl`](core_papers.jsonl) |
| **底层理论与算法支撑（Support）** | **816** | 3.37% | +816 | [`support_papers.tsv`](support_papers.tsv) · [`support_papers.jsonl`](support_papers.jsonl) |
| **合计收录（Core + Support）** | **1,117** | 4.61% | +1,117 | — |
| 候选池淘汰（Irrelevant） | 1,827 | 7.55% | — | 缓存于 `curated/scores_bridge_cast.jsonl` |

## 二、按 8 大工程赛道分布

| 赛道 | 覆盖项目与方向 | Core 篇数 | Support 篇数 | 合计 | 详细清单 |
|---|---|---:|---:|---:|---|
| **多 Agent 协作、跨家盲审与人机治理** (`agent_collab`) | 舰桥协作室收敛理论、依赖图着色并行协作、跨家盲审破除谄媚、最小充分监督（金卡治理）、人类随机接管、拜占庭容错与投票共识 | 57 | 66 | **123** | [查看清单](by_track/agent_collab.md) |
| **上下文编排、分层记忆、知识库与检索索引** (`context_kb`) | AGENTS.md 常驻规则容量选品、分层记忆与轨迹压缩（BDTS）、随 Git 增量知识库、RAG 检索、完美哈希（PtrHash）/位图/草图与文件索引 | 25 | 43 | **68** | [查看清单](by_track/context_kb.md) |
| **形式化验证、状态机、并发与安全 Rust/解析器** (`formal_verify`) | TLA+/LTL/LeanLTL/CSLib、分布式 Agent 工作流因果运行时验证（CPL）、线性一致性监控、unsafe Rust 别名核验、数据包解析器等价性、CRDT 与观测精化 | 61 | 132 | **193** | [查看清单](by_track/formal_verify.md) |
| **隐私门卫、信息流隔离、访问控制与防重放认证** (`security_privacy`) | 跨项目/跨组织可审计策略（JustAct）、多轮可组合信息泄露上界、隐蔽状态授权、LLM 隐蔽信道与水印、隐私 RAG、防重放认证与脱敏签名 | 28 | 176 | **204** | [查看清单](by_track/security_privacy.md) |
| **投屏串流、低延迟编解码、延迟命中缓存与瓦片调度** (`video_cast`) | LumeWorkspace/Chimeta-Connect/cpp-rebuild/sc-rebuild：低延迟图传与无损/熵/FEC 编解码、延迟命中 LRU（4-slot 显存槽）、瓦片/帧截止期调度、抖动缓冲与码率自适应 | 39 | 50 | **89** | [查看清单](by_track/video_cast.md) |
| **网络传输、Path MTU、拥塞控制与 Mesh 路由** (`net_mesh`) | Workstation-Net-Kit/中继隧道/多地域 ICE：Path MTU 探测、TCP 队列同步、无线/边缘 Mesh 路径分配、多连通断流概率、故障连通性证书与规则等价验证 | 22 | 152 | **174** | [查看清单](by_track/net_mesh.md) |
| **按需冷启动、KV-Cache 推理调度与算力/路由编排** (`sys_sched`) | kit-ondemand/kit-job/kit-karpo：带冷启动耗时（setup time）的批服务能效权衡、KV 显存约束 LLM 排队、多机负载均衡、大小模型路由与分类器概率校准 | 15 | 98 | **113** | [查看清单](by_track/sys_sched.md) |
| **3DoF 姿态滤波、跨端同步与低延迟输入预测** (`pose_sync`) | Lume-3DoF-SDK/眼镜投屏跟头/手机控制面：四元数 BCH 高阶球面插值、卡尔曼抗噪容限与丢包临界点、流形/可微滤波、缺失时序对齐、光标在线预测与信息新鲜度 AoII | 54 | 99 | **153** | [查看清单](by_track/pose_sync.md) |

## 三、按 arXiv 学科分布（Top 20）

| 排名 | arXiv 主分类 | Core 篇数 | Support 篇数 | 合计 |
|---:|---|---:|---:|---:|
| 1 | `cs.IT` | 51 | 153 | **204** |
| 2 | `cs.CR` | 16 | 143 | **159** |
| 3 | `cs.LO` | 28 | 92 | **120** |
| 4 | `math.OC` | 35 | 81 | **116** |
| 5 | `math` | 36 | 53 | **89** |
| 6 | `cs.LG` | 14 | 47 | **61** |
| 7 | `cs.DS` | 15 | 23 | **38** |
| 8 | `eess.SY` | 12 | 20 | **32** |
| 9 | `cs.DC` | 12 | 20 | **32** |
| 10 | `cs.AI` | 7 | 21 | **28** |
| 11 | `cs.PL` | 9 | 12 | **21** |
| 12 | `cs.FL` | 7 | 13 | **20** |
| 13 | `cs.DB` | 4 | 11 | **15** |
| 14 | `math.ST` | 3 | 11 | **14** |
| 15 | `math.PR` | 2 | 11 | **13** |
| 16 | `cs.NI` | 6 | 6 | **12** |
| 17 | `cs.MA` | 5 | 7 | **12** |
| 18 | `eess.SP` | 2 | 9 | **11** |
| 19 | `math.DS` | 5 | 5 | **10** |
| 20 | `cs.GT` | 1 | 8 | **9** |

## 四、各赛道高分精选样例（每赛道 Top 5 Core）

### 多 Agent 协作、跨家盲审与人机治理（`agent_collab`）
- **[0.661]** `cs.MA` · `standard` (2026) Parallel AI Agent Collaboration as Graph-Structured Distributed Block Optimization — [arXiv](https://arxiv.org/abs/2610.30074) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2610.30074) · [上游源码](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2610.30074) · [本仓源码](../../papers/2026/arxiv-2610.30074/)
- **[0.633]** `cs.AI` · `disproof` (2026) Minimal Oversight: Uncertainty-Aware Governance for Delegated AI Systems — [arXiv](https://arxiv.org/abs/2606.15563) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2606.15563) · [上游源码](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2606.15563) · [本仓源码](../../papers/2026/arxiv-2606.15563/)
- **[0.625]** `cs.MA` · `standard` (2026) Local Work, Global Progress: A Convergence Theory of AI Agent Collaboration — [arXiv](https://arxiv.org/abs/2610.28286) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2610.28286) · [上游源码](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2610.28286) · [本仓源码](../../papers/2026/arxiv-2610.28286/)
- **[0.549]** `cs.LO` · `erratum` (2022) A logical framework to model software development by multiple agents following a common specification — [arXiv](https://arxiv.org/abs/2211.01341) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2211.01341) · [上游源码](https://github.com/google-deepmind/formal-papers-2022/tree/main/arxiv/2211.01341) · [本仓源码](../../papers/2022/arxiv-2211.01341/)
- **[0.547]** `cs.NI` · `disproof` (2026) Accelerating Heterogeneous Agent Collaboration in Dynamic Edge Networks — [arXiv](https://arxiv.org/abs/2607.18244) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2607.18244) · [上游源码](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2607.18244) · [本仓源码](../../papers/2026/arxiv-2607.18244/)

### 上下文编排、分层记忆、知识库与检索索引（`context_kb`）
- **[0.794]** `cs.IR` · `disproof` (2026) Toward a Theory of Hierarchical Memory for Language Agents — [arXiv](https://arxiv.org/abs/2603.21564) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2603.21564) · [上游源码](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2603.21564) · [本仓源码](../../papers/2026/arxiv-2603.21564/)
- **[0.696]** `cs.AI` · `disproof` (2026) Curating Always-Loaded Context for LLM Agents: A Capacitated Assortment Model with Censored Feedback — [arXiv](https://arxiv.org/abs/2610.11007) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2610.11007) · [上游源码](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2610.11007) · [本仓源码](../../papers/2026/arxiv-2610.11007/)
- **[0.611]** `math` · `standard` (2026) Context Compaction Theory — [arXiv](https://arxiv.org/abs/2608.01326) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2608.01326) · [上游源码](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2608.01326) · [本仓源码](../../papers/2026/arxiv-2608.01326/)
- **[0.521]** `math` · `standard` (2025) PtrHash: Minimal Perfect Hashing at RAM Throughput — [arXiv](https://arxiv.org/abs/2502.15539) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2502.15539) · [上游源码](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2502.15539) · [本仓源码](../../papers/2025/arxiv-2502.15539/)
- **[0.491]** `cs.DB` · `standard` (2014) Better bitmap performance with Roaring bitmaps — [arXiv](https://arxiv.org/abs/1402.6407) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-1402.6407) · [上游源码](https://github.com/google-deepmind/formal-papers-2014/tree/main/arxiv/1402.6407) · [本仓源码](../../papers/2014/arxiv-1402.6407/)

### 形式化验证、状态机、并发与安全 Rust/解析器（`formal_verify`）
- **[0.882]** `cs.PL` · `standard` (2026) Towards verifying unsafe Rust programs against Rust's pointer-aliasing restrictions — [arXiv](https://arxiv.org/abs/2603.28326) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2603.28326) · [上游源码](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2603.28326) · [本仓源码](../../papers/2026/arxiv-2603.28326/)
- **[0.657]** `cs.PL` · `erratum` (2025) Fixed Parameter Tractable Linearizability Monitoring — [arXiv](https://arxiv.org/abs/2509.05586) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2509.05586) · [上游源码](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2509.05586) · [本仓源码](../../papers/2025/arxiv-2509.05586/)
- **[0.636]** `cs.LO` · `standard` (2026) Causal Past Logic for Runtime Verification of Distributed LLM Agent Workflows — [arXiv](https://arxiv.org/abs/2605.20923) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2605.20923) · [上游源码](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2605.20923) · [本仓源码](../../papers/2026/arxiv-2605.20923/)
- **[0.616]** `math` · `disproof` (2022) Modular termination verification with a higher-order concurrent separation logic (Intermediate report) — [arXiv](https://arxiv.org/abs/2212.14126) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2212.14126) · [上游源码](https://github.com/google-deepmind/formal-papers-2022/tree/main/arxiv/2212.14126) · [本仓源码](../../papers/2022/arxiv-2212.14126/)
- **[0.616]** `math` · `standard` (2025) Mechanized Metatheory of Forward Reasoning for End-to-End Linearizability Proofs — [arXiv](https://arxiv.org/abs/2509.06872) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2509.06872) · [上游源码](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2509.06872) · [本仓源码](../../papers/2025/arxiv-2509.06872/)

### 隐私门卫、信息流隔离、访问控制与防重放认证（`security_privacy`）
- **[0.743]** `cs.CR` · `standard` (2024) $$\mathbf{L^2\cdot M = C^2}$$ Large Language Models are Covert Channels — [arXiv](https://arxiv.org/abs/2405.15652) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2405.15652) · [上游源码](https://github.com/google-deepmind/formal-papers-2024/tree/main/arxiv/2405.15652) · [本仓源码](../../papers/2024/arxiv-2405.15652/)
- **[0.665]** `cs.IT` · `standard` (2026) Feedback Coding Enables Inference-Time Covert Agentic Communication — [arXiv](https://arxiv.org/abs/2609.24994) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2609.24994) · [上游源码](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2609.24994) · [本仓源码](../../papers/2026/arxiv-2609.24994/)
- **[0.664]** `cs.IT` · `disproof` (2023) Extremal Mechanisms for Pointwise Maximal Leakage — [arXiv](https://arxiv.org/abs/2310.07381) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2310.07381) · [上游源码](https://github.com/google-deepmind/formal-papers-2023/tree/main/arxiv/2310.07381) · [本仓源码](../../papers/2023/arxiv-2310.07381/)
- **[0.648]** `cs.CR` · `disproof` (2026) Verification of Robust Properties for Access Control Policies — [arXiv](https://arxiv.org/abs/2603.13181) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2603.13181) · [上游源码](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2603.13181) · [本仓源码](../../papers/2026/arxiv-2603.13181/)
- **[0.604]** `cs.LO` · `standard` (2025) JustAct: A Framework for Auditable Multi-Agent Systems Regulated by Inter-Organisational Policies — [arXiv](https://arxiv.org/abs/2502.00138) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2502.00138) · [上游源码](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2502.00138) · [本仓源码](../../papers/2025/arxiv-2502.00138/)

### 投屏串流、低延迟编解码、延迟命中缓存与瓦片调度（`video_cast`）
- **[0.762]** `cs.DS` · `standard` (2025) Latency Guarantees for Caching with Delayed Hits — [arXiv](https://arxiv.org/abs/2501.16535) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2501.16535) · [上游源码](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2501.16535) · [本仓源码](../../papers/2025/arxiv-2501.16535/)
- **[0.728]** `cs.IT` · `disproof` (2023) Distributed Video Coding Based on Polar Codes — [arXiv](https://arxiv.org/abs/2301.07566) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2301.07566) · [上游源码](https://github.com/google-deepmind/formal-papers-2023/tree/main/arxiv/2301.07566) · [本仓源码](../../papers/2023/arxiv-2301.07566/)
- **[0.692]** `cs.IT` · `disproof` (2024) On Streaming Codes for Simultaneously Correcting Burst and Random Erasures — [arXiv](https://arxiv.org/abs/2405.06621) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2405.06621) · [上游源码](https://github.com/google-deepmind/formal-papers-2024/tree/main/arxiv/2405.06621) · [本仓源码](../../papers/2024/arxiv-2405.06621/)
- **[0.549]** `cs.IT` · `disproof` (2023) Explicit Information-Debt-Optimal Streaming Codes With Small Memory — [arXiv](https://arxiv.org/abs/2305.06303) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2305.06303) · [上游源码](https://github.com/google-deepmind/formal-papers-2023/tree/main/arxiv/2305.06303) · [本仓源码](../../papers/2023/arxiv-2305.06303/)
- **[0.537]** `cs.LG` · `erratum` (2021) iFlow: Numerically Invertible Flows for Efficient Lossless Compression via a Uniform Coder — [arXiv](https://arxiv.org/abs/2111.00965) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2111.00965) · [上游源码](https://github.com/google-deepmind/formal-papers-2021/tree/main/arxiv/2111.00965) · [本仓源码](../../papers/2021/arxiv-2111.00965/)

### 网络传输、Path MTU、拥塞控制与 Mesh 路由（`net_mesh`）
- **[0.719]** `cs.NI` · `disproof` (2020) Mathematical Analysis of Path MTU Discovery With New Generation Networks — [arXiv](https://arxiv.org/abs/2011.06935) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2011.06935) · [上游源码](https://github.com/google-deepmind/formal-papers-2020/tree/main/arxiv/2011.06935) · [本仓源码](../../papers/2020/arxiv-2011.06935/)
- **[0.593]** `cs.NI` · `standard` (2024) Path Assignment in Mesh Networks at the Edge of Wireless Networks — [arXiv](https://arxiv.org/abs/2411.10228) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2411.10228) · [上游源码](https://github.com/google-deepmind/formal-papers-2024/tree/main/arxiv/2411.10228) · [本仓源码](../../papers/2024/arxiv-2411.10228/)
- **[0.545]** `cs.NI` · `disproof` (2023) Synchronisation in TCP networks with Drop-Tail Queues — [arXiv](https://arxiv.org/abs/2303.10220) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2303.10220) · [上游源码](https://github.com/google-deepmind/formal-papers-2023/tree/main/arxiv/2303.10220) · [本仓源码](../../papers/2023/arxiv-2303.10220/)
- **[0.530]** `cs.DS` · `standard` (2025) A (Very) Nearly Optimal Sketch for $k$-Edge Connectivity Certificates — [arXiv](https://arxiv.org/abs/2510.16336) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2510.16336) · [上游源码](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2510.16336) · [本仓源码](../../papers/2025/arxiv-2510.16336/)
- **[0.527]** `cs.IT` · `disproof` (2023) Achieving Scalable Capacity in Wireless Mesh Networks — [arXiv](https://arxiv.org/abs/2310.20227) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2310.20227) · [上游源码](https://github.com/google-deepmind/formal-papers-2023/tree/main/arxiv/2310.20227) · [本仓源码](../../papers/2023/arxiv-2310.20227/)

### 按需冷启动、KV-Cache 推理调度与算力/路由编排（`sys_sched`）
- **[0.718]** `cs.LG` · `standard` (2025) Online Scheduling for LLM Inference with KV Cache Constraints — [arXiv](https://arxiv.org/abs/2502.07115) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2502.07115) · [上游源码](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2502.07115) · [本仓源码](../../papers/2025/arxiv-2502.07115/)
- **[0.564]** `cs.AI` · `standard` (2026) Energy-Aware Routing to Large Reasoning Models — [arXiv](https://arxiv.org/abs/2601.00823) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2601.00823) · [上游源码](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2601.00823) · [本仓源码](../../papers/2026/arxiv-2601.00823/)
- **[0.544]** `cs.CR` · `standard` (2026) Full-range Binary Classifier Calibration for Stable Model Updates in Production — [arXiv](https://arxiv.org/abs/2607.05481) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2607.05481) · [上游源码](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2607.05481) · [本仓源码](../../papers/2026/arxiv-2607.05481/)
- **[0.538]** `cs.AI` · `disproof` (2025) Causal LLM Routing: End-to-End Regret Minimization from Observational Data — [arXiv](https://arxiv.org/abs/2505.16037) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2505.16037) · [上游源码](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2505.16037) · [本仓源码](../../papers/2025/arxiv-2505.16037/)
- **[0.501]** `cs.LG` · `standard` (2025) When Can We Reuse a Calibration Set for Multiple Conformal Predictions? — [arXiv](https://arxiv.org/abs/2506.19689) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2506.19689) · [上游源码](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2506.19689) · [本仓源码](../../papers/2025/arxiv-2506.19689/)

### 3DoF 姿态滤波、跨端同步与低延迟输入预测（`pose_sync`）
- **[0.792]** `math.NA` · `standard` (2026) A Quaternion--BCH Framework for the Local Accuracy of SIDER Interpolation — [arXiv](https://arxiv.org/abs/2606.12833) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2606.12833) · [上游源码](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2606.12833) · [本仓源码](../../papers/2026/arxiv-2606.12833/)
- **[0.668]** `math.OC` · `disproof` (2025) A geometric perspective of state estimation using Kalman filters — [arXiv](https://arxiv.org/abs/2506.01086) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2506.01086) · [上游源码](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2506.01086) · [本仓源码](../../papers/2025/arxiv-2506.01086/)
- **[0.656]** `math.NA` · `standard` (2026) Analytic First Derivatives of SIDER Interpolation — [arXiv](https://arxiv.org/abs/2606.13998) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2606.13998) · [上游源码](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2606.13998) · [本仓源码](../../papers/2026/arxiv-2606.13998/)
- **[0.640]** `math.OC` · `disproof` (2010) Towards Finding the Critical Value for Kalman Filtering with Intermittent Observations — [arXiv](https://arxiv.org/abs/1005.2442) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-1005.2442) · [上游源码](https://github.com/google-deepmind/formal-papers-2010/tree/main/arxiv/1005.2442) · [本仓源码](../../papers/2010/arxiv-1005.2442/)
- **[0.621]** `eess.SY` · `standard` (2024) A Convex Optimization Framework for Computing Robustness Margins of Kalman Filters — [arXiv](https://arxiv.org/abs/2403.02996) · [官网](https://google-deepmind.github.io/formal-papers/#/paper/arxiv-2403.02996) · [上游源码](https://github.com/google-deepmind/formal-papers-2024/tree/main/arxiv/2403.02996) · [本仓源码](../../papers/2024/arxiv-2403.02996/)

## 五、PaperLib 公共基础库映射

详见 [paperlib_relevant.md](paperlib_relevant.md)（16 个与舰桥/投屏/网络系统最相关的 `PaperLib/` 主题目录）。
