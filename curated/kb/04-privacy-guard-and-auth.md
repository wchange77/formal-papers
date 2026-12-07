# 隐私门卫、可组合信息泄露上界、RBAC 验证与防重放认证

> **更新日期**：`2026-12-07` ｜ **赛道**：`security_privacy` ｜ **来源**：Google DeepMind Formal Papers（Lean 4 机检通过）  
> **适用项目**：bridge-v4（guard.rs、Privacy 脱敏、oss_sync、vessel/join.rs、plugins 令牌）、lumeworkspace（AirPlay 配对加固、Linux 沙箱）、sc-rebuild（msgId 去重与认证）  
> **召回触发场景**：跨项目信息防串味、多轮累积泄露、LLM 隐蔽信道、访问控制策略验证、沙箱/RBAC 权限审查、隐蔽状态授权、防重放消息认证、加密 RAG  
> **底层 PaperLib 推荐**：`PaperLib/InformationTheory、PaperLib/Logic、PaperLib/Probability`

## 一、工程落地检查清单（设计/评审前先核对）

1. 单次请求无敏感词 ≠ 整体不泄露：参考 Observer-Quotient（2607.03610）与逐点最大泄露（2310.07381），为跨项目会话引入累积泄露审计。
2. 跨组织/多项目协同策略应具备可验证的行动归因链（JustAct，2502.00138），并对成员/插件/项目权限矩阵定期做 SMT/鲁棒性验证（2603.13181 / 2312.04586）。
3. 在高隔离盲审或受限边界场景中，须把 LLM 措辞隐蔽信道（2405.15652 / 2609.24994）纳入威胁模型，避免盲审模型间直接透传自由文本。
4. 局域网配对与控制信令（AirPlay / sc-rebuild / Hub）采用时间密钥哈希 + 唯一消息 ID 防重放（1602.02148），并拒绝配对前任何业务请求。

## 二、核心形式化定理卡片（共 18 篇，均基于真实 arXiv 摘要核验）

### `arxiv-2502.00138` · JustAct: A Framework for Auditable Multi-Agent Systems Regulated by Inter-Organisational Policies
- **元数据**：`Core` (`p_core=0.604`) ｜ `cs.LO` ｜ `2025` ｜ 公理 `standard` ｜ **331 定理 / 5,087 行 Lean** ｜ [arXiv:2502.00138](https://arxiv.org/abs/2502.00138) ｜ 源码：`curated/papers/2025/arxiv-2502.00138/`
- **核心结论**：针对跨组织多 Agent 合规审计难题，提出 JustAct 框架要求凭动态策略证据自证授权，证明已放行决策不被后续规则推翻，并已完成 Rocq 规约与 Rust 运行时实现。
- **项目落点**：用于 agent-kit 的 guard.rs 与 bridge-v4 协作室审计模块，以 Rust 落地不可反悔的授权凭证流转。

### `arxiv-2607.03610` · Observer-Quotient Security: Composable Leakage Bounds for Hidden State Continuations
- **元数据**：`Core` (`p_core=0.591`) ｜ `cs.CR` ｜ `2026` ｜ 公理 `disproof` ｜ **963 定理 / 22,315 行 Lean** ｜ [arXiv:2607.03610](https://arxiv.org/abs/2607.03610) ｜ 源码：`curated/papers/2026/arxiv-2607.03610/`
- **核心结论**：针对交互系统隐藏状态旁路泄漏难定量组合的问题，提出观察者商安全框架，证明顺序与并行泄漏界的组合规律，并将可观核理论用于时序、缓存等旁路审计基准。
- **项目落点**：用于 agent-kit 的 guard.rs 及 sc-rebuild 加密中继隧道，评估多轮交互下的侧信道信息泄漏上界。

### `arxiv-2603.13181` · Verification of Robust Properties for Access Control Policies
- **元数据**：`Core` (`p_core=0.648`) ｜ `cs.CR` ｜ `2026` ｜ 公理 `disproof` ｜ **125 定理 / 2,682 行 Lean** ｜ [arXiv:2603.13181](https://arxiv.org/abs/2603.13181) ｜ 源码：`curated/papers/2026/arxiv-2603.13181/`
- **核心结论**：针对访问控制策略动态扩展导致验证失效的痛点，提出支持局部策略的鲁棒性质验证框架，证明已证实属性满足单调持久性，并可归约至二阶逻辑编程实现可执行证明搜索。
- **项目落点**：用于 agent-kit 的 guard.rs / oss_sync 策略引擎，确保规则增量追加后既有的隔离与放行属性不退化。

### `arxiv-2405.15652` · $$\mathbf{L^2\cdot M = C^2}$$ Large Language Models are Covert Channels
- **元数据**：`Core` (`p_core=0.743`) ｜ `cs.CR` ｜ `2024` ｜ 公理 `standard` ｜ **152 定理 / 4,349 行 Lean** ｜ [arXiv:2405.15652](https://arxiv.org/abs/2405.15652) ｜ 源码：`curated/papers/2024/arxiv-2405.15652/`
- **核心结论**：为评估开源大模型作为抗审查隐蔽信道的可行性，基于 Llama-7B 构建极简生成式隐写方案并实测安全性与容量，表明虽实际比特率不高，但攻击者极难检测出隐蔽通信。
- **项目落点**：用于 agent-kit 的 guard.rs / oss_sync 隐私门卫，评估外发文本中隐藏大模型隐写信道的风险。

### `arxiv-2609.24994` · Feedback Coding Enables Inference-Time Covert Agentic Communication
- **元数据**：`Core` (`p_core=0.665`) ｜ `cs.IT` ｜ `2026` ｜ 公理 `standard` ｜ **443 定理 / 12,069 行 Lean** ｜ [arXiv:2609.24994](https://arxiv.org/abs/2609.24994) ｜ 源码：`curated/papers/2026/arxiv-2609.24994/`
- **核心结论**：针对黑盒大模型隐写误码率高的问题，利用已生成 token 作为因果反馈提出 BAM 后验匹配编码，在多款开源模型上约 50 token 即把 8 位载荷误码率降至 0.1% 以内。
- **项目落点**：用于 agent-kit 的 guard.rs / oss_sync 隐私门卫，提升对低误码自适应反馈隐写外泄通道的审计防御。

### `arxiv-2310.07381` · Extremal Mechanisms for Pointwise Maximal Leakage
- **元数据**：`Core` (`p_core=0.664`) ｜ `cs.IT` ｜ `2023` ｜ 公理 `disproof` ｜ **138 定理 / 6,480 行 Lean** ｜ [arXiv:2310.07381](https://arxiv.org/abs/2310.07381) ｜ 源码：`curated/papers/2023/arxiv-2310.07381/`
- **核心结论**：针对数据对外发布时隐私与效用难两全的问题，在逐点最大泄漏（PML）隐私度量与凸效用函数下分析随机响应机制，推导出多个闭式最优解并给出通用场景的线性规划求解方法。
- **项目落点**：用于 agent-kit 的 guard.rs / oss_sync 脱敏策略模块，量化数据公开或同步时的逐点隐私泄漏上界。

### `arxiv-2312.04586` · Automated SELinux RBAC Policy Verification Using SMT
- **元数据**：`Core` (`p_core=0.522`) ｜ `cs.CR` ｜ `2023` ｜ 公理 `erratum` ｜ **173 定理 / 3,499 行 Lean** ｜ [arXiv:2312.04586](https://arxiv.org/abs/2312.04586) ｜ 源码：`curated/papers/2023/arxiv-2312.04586/`
- **核心结论**：针对 SELinux RBAC 策略手工管理易留权限漏洞的问题，构建工具将 RBAC 策略自动编码为 SMT 公式并通过自动定理证明校验其与用户安全规约的一致性，高效识别常见配置缺陷。
- **项目落点**：用于 bridge-v4 guard.rs 与 agent-kit 跨机权限隔离规约的 SMT 自动一致性核验模块。

### `arxiv-1602.02148` · A replay-attack resistant message authentication scheme using time-based keying hash functions and unique message identifiers
- **元数据**：`Core` (`p_core=0.564`) ｜ `cs.CR` ｜ `2016` ｜ 公理 `standard` ｜ **97 定理 / 2,477 行 Lean** ｜ [arXiv:1602.02148](https://arxiv.org/abs/1602.02148) ｜ 源码：`curated/papers/2016/arxiv-1602.02148/`
- **核心结论**：针对普通 HMAC 易遭重放攻击的缺陷，提出有限有效期的时变密钥 HMAC 并结合唯一消息 ID 生成认证因子，使接收端能精准过滤重放报文，独立使用时亦具更强安全保证。
- **项目落点**：用于 sc-rebuild/cpp-rebuild 远程中继隧道与 bridge-v4 审批卡指令通道的防重放鉴权。

### `arxiv-2610.13685` · On Privacy Mechanism Design Under a Bounded $α$-Lift Leakage Constraint with $χ^2$-Utility
- **元数据**：`Core` (`p_core=0.476`) ｜ `cs.IT` ｜ `2026` ｜ 公理 `standard` ｜ **313 定理 / 7,193 行 Lean** ｜ [arXiv:2610.13685](https://arxiv.org/abs/2610.13685) ｜ 源码：`curated/papers/2026/arxiv-2610.13685/`
- **核心结论**：针对有界 α-lift 泄露约束下最大化效用的问题，利用卡方互信息二次型特性与一致泰勒余项界，给出闭式二元脱敏机制及可算预算范围，效用损失为 O(ε^{3/2})（α=2 时精确）。
- **项目落点**：可用于 bridge-v4 隐私门卫 guard.rs，在同步脱敏时定量约束 α-lift 泄露并保真上下文效用。

### `arxiv-2608.17349` · Brief Announcement: Fair Binding for Hidden-State Authorization in Byzantine SMR
- **元数据**：`Support` (`p_core=0.247`) ｜ `cs.DC` ｜ `2026` ｜ 公理 `erratum` ｜ **101 定理 / 3,027 行 Lean** ｜ [arXiv:2608.17349](https://arxiv.org/abs/2608.17349) ｜ 源码：`formal-papers-2026/arxiv/2608.17349`（上游）
- **核心结论**：研究拜占庭状态机复制中隐藏策略状态下的可消耗资源分配，界定公平排序与先提交绑定后续有效性两项要求并提出显式授权见证接口。

### `arxiv-2411.18746` · Inference Privacy: Properties and Mechanisms
- **元数据**：`Core` (`p_core=0.490`) ｜ `cs.CR` ｜ `2024` ｜ 公理 `disproof` ｜ **160 定理 / 3,363 行 Lean** ｜ [arXiv:2411.18746](https://arxiv.org/abs/2411.18746) ｜ 源码：`curated/papers/2024/arxiv-2411.18746/`
- **核心结论**：针对恶意方通过公开模型输出反推用户推理输入的问题，提出严格的“推理隐私（IP）”框架及理论性质，并设计可由用户自主调节的输入扰动与输出扰动机制以权衡效用与隐私。
- **项目落点**：适用于 agent-kit 隐私门卫（guard.rs / oss_sync）与 Karpo 4B 推理网关，防止外发上下文或模型响应反泄用户私有输入。

### `arxiv-2607.29019` · GoldenRetriever: Non-Interactive Homomorphic Encrypted Retrieval for Privacy-Preserving RAG
- **元数据**：`Support` (`p_core=0.298`) ｜ `cs.CR` ｜ `2026` ｜ 公理 `standard` ｜ **105 定理 / 2,675 行 Lean** ｜ [arXiv:2607.29019](https://arxiv.org/abs/2607.29019) ｜ 源码：`formal-papers-2026/arxiv/2607.29019`（上游）
- **核心结论**：针对隐私RAG密文Top-k排序开销过大的问题，提出基于CKKS同态加密与阈值筛选的非交互检索框架，将计算复杂度从平方级降至线性级。

### `arxiv-2509.11695` · Time-Based State-Management of Hash-Based Signature CAs for VPN-Authentication
- **元数据**：`Support` (`p_core=0.199`) ｜ `cs.CR` ｜ `2025` ｜ 公理 `standard` ｜ **99 定理 / 2,484 行 Lean** ｜ [arXiv:2509.11695](https://arxiv.org/abs/2509.11695) ｜ 源码：`formal-papers-2025/arxiv/2509.11695`（上游）
- **核心结论**：针对IPsec VPN抗量子认证，提出以XMSS哈希签名为根CA按时签发短效传统证书的架构，并设计抗授时篡改与故障恢复机制。

### `arxiv-2305.10092` · Automatic and Incremental Repair for Speculative Information Leaks
- **元数据**：`Core` (`p_core=0.565`) ｜ `math` ｜ `2023` ｜ 公理 `disproof` ｜ **179 定理 / 5,584 行 Lean** ｜ [arXiv:2305.10092](https://arxiv.org/abs/2305.10092) ｜ 源码：`curated/papers/2023/arxiv-2305.10092/`
- **核心结论**：针对推测执行与侧信道泄露，提出基于 SeaHorn 模型检验的 CureSpec 框架，能自动定位漏洞、插入缓解指令并输出可独立校验的安全证书，已验证可自动修复 OpenSSL AES 代码。
- **项目落点**：用于 bridge-v4 的 guard.rs 安全边界检查与 Rust unsafe 核验流程，防范推测侧信道越界。

### `arxiv-1904.01147` · Maximal Information Leakage based Privacy Preserving Data Disclosure Mechanisms
- **元数据**：`Core` (`p_core=0.560`) ｜ `cs.IT` ｜ `2019` ｜ 公理 `disproof` ｜ **309 定理 / 6,842 行 Lean** ｜ [arXiv:1904.01147](https://arxiv.org/abs/1904.01147) ｜ 源码：`curated/papers/2019/arxiv-1904.01147/`
- **核心结论**：针对公开数据时保护敏感标签的需求，以最大信息泄露为度量设计特征扰动机制，证明伯努利-高斯均值扰动的最优解等效于敌手误判率最优，在 MNIST 等数据集上隐私保护更强。
- **项目落点**：用于 bridge-v4 的 oss_sync 与 guard.rs 脱敏导出模块，在共享研发上下文时量化防泄露。

### `arxiv-2405.00423` · $\alpha$-leakage by R\'{e}nyi Divergence and Sibson Mutual Information
- **元数据**：`Core` (`p_core=0.514`) ｜ `cs.IT` ｜ `2024` ｜ 公理 `disproof` ｜ **220 定理 / 5,933 行 Lean** ｜ [arXiv:2405.00423](https://arxiv.org/abs/2405.00423) ｜ 源码：`curated/papers/2024/arxiv-2405.00423/`
- **核心结论**：为刻画攻击者从输出反推敏感数据的最大信息泄露，提出基于指数均值的信息增益度量，证明 Rényi 散度与 Sibson 互信息分别对应单次及全局最优估计下的 α-泄露上界。
- **项目落点**：适合用于 agent-kit 隐私门卫（guard.rs / oss_sync），定量评估对外同步与日志脱敏的信息泄露上界。

### `arxiv-2112.09771` · Privacy Leakage over Dependent Attributes in One-Sided Differential Privacy
- **元数据**：`Core` (`p_core=0.508`) ｜ `cs.CR` ｜ `2021` ｜ 公理 `disproof` ｜ **172 定理 / 4,876 行 Lean** ｜ [arXiv:2112.09771](https://arxiv.org/abs/2112.09771) ｜ 源码：`curated/papers/2021/arxiv-2112.09771/`
- **核心结论**：针对单边差分隐私假设记录相互独立的局限，在记录存在相关性且被攻击者掌握时量化总体隐私泄露量，并构建优化模型以高效权衡数据可用性与隐私保护强度。
- **项目落点**：适用于 agent-kit 隐私门卫（guard.rs / oss_sync），在脱敏关联代码或上下文字段时防止关联属性推导出泄密。

### `arxiv-2305.06276` · Maximal Leakage of Masked Implementations Using Mrs. Gerber's Lemma for Min-Entropy
- **元数据**：`Core` (`p_core=0.469`) ｜ `cs.IT` ｜ `2023` ｜ 公理 `disproof` ｜ **247 定理 / 6,974 行 Lean** ｜ [arXiv:2305.06276](https://arxiv.org/abs/2305.06276) ｜ 源码：`curated/papers/2023/arxiv-2305.06276/`
- **核心结论**：针对 d 阶掩码防侧信道缺乏紧致泄露界的问题，借最大泄露与条件最小熵将 Mrs. Gerber 引理推广至有限阿贝尔群，给出任意掩码阶数下侧信道攻击成功率的严密上界。
- **项目落点**：可用于 bridge-v4 隐私门卫（guard.rs）密钥分片与审计模块，评估多方盲审上下文隔离时的信息泄露上界。
