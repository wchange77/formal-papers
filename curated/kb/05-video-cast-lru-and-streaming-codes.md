# 投屏串流：延迟命中 LRU、抗突发丢包流式纠删码、低延迟编码与瓦片调度

> **更新日期**：`2026-12-07` ｜ **赛道**：`video_cast` ｜ **来源**：Google DeepMind Formal Papers（Lean 4 机检通过）  
> **适用项目**：lumeworkspace（4-slot external-image LRU、Tile 解码调度、抖动缓冲、Per-Tile QoS、LAU1）、chimeta-connect（低延迟眼镜串流）、cpp-rebuild（AppStream/单窗口采集）、sc-rebuild（PC↔手机投屏）  
> **召回触发场景**：4-slot 显存 LRU 抖动、延迟命中缓存、Wi-Fi 突发丢包卡顿、中继投屏抗丢包、流式纠删码 FEC、屏幕文字无损压缩、ANS 熵编码、瓦片帧调度与截止期、单队列码率自适应  
> **底层 PaperLib 推荐**：`PaperLib/InformationTheory、PaperLib/Optimization、PaperLib/Probability、PaperLib/Combinatorics`

## 一、工程落地检查清单（设计/评审前先核对）

1. Box 端 4-slot 外部图像缓存属于典型的“延迟命中（Delayed Hits）”模型（解码/取帧耗时 > 0）：按 2501.16535 评估淘汰与预占位策略，避免高频切瓦片引发 thrashing。
2. Wi-Fi 弱网或经中继节点（roomsrv / 云中转）投屏出现突发连续丢包时，传统重传受 RTT 拖累；优先评估小内存流式纠删码（2405.06621 / 2305.06303）与三节点中继流式码（2509.06912）。
3. 桌面高锐度文字瓦片可关注 GPU 无损压缩（PILC，2206.05279）与高效 ANS 熵编码（2201.02514）；高频数值控制流可用 Pcodec（2502.06112）。
4. 多瓦片解码调度与分档抖动缓冲结合提前通知竞争比（2511.16023）、固定顺序截止期调度（2412.10760）与单队列 Bandit 码率自适应（2512.12016）。

## 二、核心形式化定理卡片（共 18 篇，均基于真实 arXiv 摘要核验）

### `arxiv-2501.16535` · Latency Guarantees for Caching with Delayed Hits
- **元数据**：`Core` (`p_core=0.762`) ｜ `cs.DS` ｜ `2025` ｜ 公理 `standard` ｜ **115 定理 / 3,430 行 Lean** ｜ [arXiv:2501.16535](https://arxiv.org/abs/2501.16535) ｜ 源码：`curated/papers/2025/arxiv-2501.16535/`
- **核心结论**：针对缓存未命中后回源存在延迟 Z 的现实场景，首次给出带延迟命中的紧致在线竞争比保证，证明经典 LRU 及所有标记算法在延迟开销上至多为离线最优的 O(Zk) 倍。
- **项目落点**：用于 lumeworkspace 多瓦片投屏缓存调度，在回源延迟较高时指导 LRU 容量与延迟权衡。

### `arxiv-2405.06621` · On Streaming Codes for Simultaneously Correcting Burst and Random Erasures
- **元数据**：`Core` (`p_core=0.692`) ｜ `cs.IT` ｜ `2024` ｜ 公理 `disproof` ｜ **279 定理 / 7,950 行 Lean** ｜ [arXiv:2405.06621](https://arxiv.org/abs/2405.06621) ｜ 源码：`curated/papers/2024/arxiv-2405.06621/`
- **核心结论**：针对严格时延约束下同时抗突发和随机丢包的流式纠错问题，确定了对角嵌入码的最优码率，并构造出部分参数下仅需亚线性域大小的分组码，兼具高传输效率与低运算域开销。
- **项目落点**：用于 chimeta-connect 眼镜无线串流传输层，在严格时延窗口内同时抵抗突发与随机丢包。

### `arxiv-2305.06303` · Explicit Information-Debt-Optimal Streaming Codes With Small Memory
- **元数据**：`Core` (`p_core=0.549`) ｜ `cs.IT` ｜ `2023` ｜ 公理 `disproof` ｜ **335 定理 / 7,941 行 Lean** ｜ [arXiv:2305.06303](https://arxiv.org/abs/2305.06303) ｜ 源码：`curated/papers/2023/arxiv-2305.06303/`
- **核心结论**：针对擦除信道下此前缺乏显式时不变信息债最优流码的问题，给出单位记忆（m=1）小域显式时不变 iDOS 构造，并拓展全参数通用构造方法，确保丢包债务清零即可即时恢复历史帧。
- **项目落点**：用于 chimeta-connect 与 sc-rebuild 弱网视频流传输通道，实现低缓存无线丢包快速恢复。

### `arxiv-2509.06912` · Rate-Optimal Streaming Codes over Three-Node Relay Networks with Burst Erasures
- **元数据**：`Core` (`p_core=0.504`) ｜ `cs.IT` ｜ `2025` ｜ 公理 `standard` ｜ **143 定理 / 3,037 行 Lean** ｜ [arXiv:2509.06912](https://arxiv.org/abs/2509.06912) ｜ 源码：`curated/papers/2025/arxiv-2509.06912/`
- **核心结论**：针对三节点中继网络在时延约束 T 下遭遇连续突发丢包（长度 b1、b2）的问题，构造了满足新时延阈值的码率最优流式纠删码，拓宽了中继低延迟容错的适用区间。
- **项目落点**：适用于 cpp-rebuild / sc-rebuild 远程桌面与中继隧道模块，在弱网突发丢包下用最优冗余保障低延迟投屏流畅度。

### `arxiv-2301.07566` · Distributed Video Coding Based on Polar Codes
- **元数据**：`Core` (`p_core=0.728`) ｜ `cs.IT` ｜ `2023` ｜ 公理 `disproof` ｜ **326 定理 / 5,131 行 Lean** ｜ [arXiv:2301.07566](https://arxiv.org/abs/2301.07566) ｜ 源码：`curated/papers/2023/arxiv-2301.07566/`
- **核心结论**：针对分布式视频编码中 LDPCA 译码慢的问题，提出适配整数 DCT 的极化码 LLR 改进及嵌套缩短极化码构造，在高运动视频上 PSNR 提升达 0.55 dB 且译码提速至两倍。
- **项目落点**：用于 chimeta-connect 眼镜低延迟串流编解码器，在高动态场景下降低纠错译码耗时并提升画质。

### `arxiv-2206.05279` · PILC: Practical Image Lossless Compression with an End-to-end GPU Oriented Neural Framework
- **元数据**：`Core` (`p_core=0.465`) ｜ `eess.IV` ｜ `2022` ｜ 公理 `standard` ｜ **249 定理 / 4,833 行 Lean** ｜ [arXiv:2206.05279](https://arxiv.org/abs/2206.05279) ｜ 源码：`curated/papers/2022/arxiv-2206.05279/`
- **核心结论**：针对神经无损图像压缩吞吐低难以商用的瓶颈，提出融合轻量自回归 VQ-VAE 与高速熵编码的 PILC 框架，单卡 V100 双向达 200 MB/s，压缩率优于 PNG 30%。
- **项目落点**：可用于 cpp-rebuild / sc-rebuild 高清静态桌面瓦片无损帧传输模块，以极低带宽开销实现无损画质投屏。

### `arxiv-2111.00965` · iFlow: Numerically Invertible Flows for Efficient Lossless Compression via a Uniform Coder
- **元数据**：`Core` (`p_core=0.537`) ｜ `cs.LG` ｜ `2021` ｜ 公理 `erratum` ｜ **400 定理 / 5,442 行 Lean** ｜ [arXiv:2111.00965](https://arxiv.org/abs/2111.00965) ｜ 源码：`curated/papers/2021/arxiv-2111.00965/`
- **核心结论**：针对归一化流神经无损压缩吞吐率低难以落地的瓶颈，提出基于模缩放变换（MST）的数值可逆流与快速均匀编解码器 UBCS 组成 iFlow，保持 SOTA 压缩率同时提速 5 倍。
- **项目落点**：用于 chimeta-connect 与 lumeworkspace 静止文本或 UI 画面瓦片的低耗时无损流压缩编码。

### `arxiv-2201.02514` · Efficiency of ANS Entropy Encoders
- **元数据**：`Core` (`p_core=0.464`) ｜ `cs.IT` ｜ `2022` ｜ 公理 `disproof` ｜ **501 定理 / 8,975 行 Lean** ｜ [arXiv:2201.02514](https://arxiv.org/abs/2201.02514) ｜ 源码：`curated/papers/2022/arxiv-2201.02514/`
- **核心结论**：针对主流熵编码 tANS 冗余度渐近界长期存疑的问题，证明其每符号冗余为 O(σ/n) 并给出 Ω(σ+r) 下界从而否证 Duda 的平方阶猜想，同时提出固定精度的快速 rANS 变体。
- **项目落点**：可用于 lumeworkspace 与 chimeta-connect 视频流熵编码后端，采用定精度 rANS 以压缩表开销并提速。

### `arxiv-2605.22426` · Monotone Erasure Codes
- **元数据**：`Core` (`p_core=0.491`) ｜ `cs.IT` ｜ `2026` ｜ 公理 `disproof` ｜ **542 定理 / 10,899 行 Lean** ｜ [arXiv:2605.22426](https://arxiv.org/abs/2605.22426) ｜ 源码：`curated/papers/2026/arxiv-2605.22426/`
- **核心结论**：突破传统门限容错限制，提出支持任意单调布尔信任/故障结构的线性单调纠删码，给出了有限域高效构造与低存储开销分区方案，并以此构建了更省通信的异步可验证信息分发原语。
- **项目落点**：可用于 cpp-rebuild / sc-rebuild 多路中继与 lumeworkspace 多瓦片投屏传输，按节点可信度异构分配冗余分片并降带宽。

### `arxiv-2005.06921` · On the Performance Analysis of Streaming Codes over the Gilbert-Elliott Channel
- **元数据**：`Core` (`p_core=0.461`) ｜ `cs.IT` ｜ `2020` ｜ 公理 `disproof` ｜ **224 定理 / 5,828 行 Lean** ｜ [arXiv:2005.06921](https://arxiv.org/abs/2005.06921) ｜ 源码：`curated/papers/2020/arxiv-2005.06921/`
- **核心结论**：针对流式纠删码在突发丢包信道（GE 模型）上长期依赖仿真评估的局限，首次对对角/水平嵌入标量分组码推导出块擦除概率的解析上下界，为低延迟抗突发丢包编码提供理论尺度。
- **项目落点**：可用于 chimeta-connect 眼镜串流与 sc-rebuild 隧道前向纠删（FEC）模块，定量配置突发丢包冗余度。

### `arxiv-2412.10760` · Fixed Order Scheduling with Deadlines
- **元数据**：`Core` (`p_core=0.533`) ｜ `math` ｜ `2024` ｜ 公理 `standard` ｜ **175 定理 / 5,795 行 Lean** ｜ [arXiv:2412.10760](https://arxiv.org/abs/2412.10760) ｜ 源码：`curated/papers/2024/arxiv-2412.10760/`
- **核心结论**：针对并行多机需严格按固定序列执行并满足截止期的最少机器数调度问题，证明单位耗时下 First-Fit 最优、四类典型有序情形达 2-近似，一般情形可获 O(log n)-近似界。
- **项目落点**：用于 lumeworkspace 多瓦片按序合成帧调度与 bridge-v4 KV-Cache 保序请求排队机容量规划。

### `arxiv-2511.16023` · Real Time Proportional Throughput Maximization: How much advance notice should you give your scheduler?
- **元数据**：`Support` (`p_core=0.322`) ｜ `cs.DS` ｜ `2025` ｜ 公理 `disproof` ｜ **95 定理 / 6,188 行 Lean** ｜ [arXiv:2511.16023](https://arxiv.org/abs/2511.16023) ｜ 源码：`curated/papers/2025/arxiv-2511.16023/`
- **核心结论**：研究带提前通知时间的实时加权吞吐最大化调度问题，提出τ-Persist在线算法证明提前半个周期即可获1/5竞争比，并确立任何算法均无法达到1/2竞争比的上界。

### `arxiv-2512.12016` · Bandit-Based Rate Adaptation for a Single-Server Queue
- **元数据**：`Core` (`p_core=0.352`) ｜ `eess.SY` ｜ `2025` ｜ 公理 `disproof` ｜ **256 定理 / 10,169 行 Lean** ｜ [arXiv:2512.12016](https://arxiv.org/abs/2512.12016) ｜ 源码：`curated/papers/2025/arxiv-2512.12016/`
- **核心结论**：针对仅能观测二元 ACK/NACK 的单队列连续速率自适应问题，提出无须信道余量先验的分阶段渐进离散化算法；证明其稳态队列上界，并在余量已知时用单阶段 UCB 逼近理论下界。
- **项目落点**：适合用于 chimeta-connect 眼镜低延迟串流在弱反馈下的码率自适应控制模块。

### `arxiv-2502.06112` · Pcodec: Better Compression for Numerical Sequences
- **元数据**：`Core` (`p_core=0.349`) ｜ `cs.IT` ｜ `2025` ｜ 公理 `disproof` ｜ **137 定理 / 2,928 行 Lean** ｜ [arXiv:2502.06112](https://arxiv.org/abs/2502.06112) ｜ 源码：`curated/papers/2025/arxiv-2502.06112/`
- **核心结论**：针对浮点与整数序列的高效无损压缩需求，提出结合模式分解、差分与分箱熵编码的 Pcodec 算法并证明其熵收敛性；在六组数据上压缩率提升 29-94% 且耗时更少。
- **项目落点**：适合用于 lume-3dof-sdk 高频姿态 IMU 时序数据及 sc-rebuild 帧元数据压缩模块。

### `arxiv-2408.12691` · Quantization-aware Matrix Factorization for Low Bit Rate Image Compression
- **元数据**：`Support` (`p_core=0.183`) ｜ `eess.IV` ｜ `2024` ｜ 公理 `disproof` ｜ **157 定理 / 3,287 行 Lean** ｜ [arXiv:2408.12691](https://arxiv.org/abs/2408.12691) ｜ 源码：`curated/papers/2024/arxiv-2408.12691/`
- **核心结论**：针对传统压缩方法分离量化导致极低码率下画质与语义损失的问题，提出量化感知矩阵分解（QMF）及闭式块坐标下降算法，在0.25bpp下画质和分类精度显著优于JPEG。

### `arxiv-2108.10411` · StreaMRAK a Streaming Multi-Resolution Adaptive Kernel Algorithm
- **元数据**：`Core` (`p_core=0.499`) ｜ `cs.LG` ｜ `2021` ｜ 公理 `disproof` ｜ **313 定理 / 7,773 行 Lean** ｜ [arXiv:2108.10411](https://arxiv.org/abs/2108.10411) ｜ 源码：`curated/papers/2021/arxiv-2108.10411/`
- **核心结论**：针对核岭回归需全量数据驻留内存的瓶颈，提出流式多分辨率自适应核算法 StreaMRAK，按核带宽与局部维度动态子采样建草图，实现单遍低内存实时增量预测。
- **项目落点**：适用于 chimeta-connect 眼镜端低延迟串流与 lume-3dof-sdk，在极小内存下对连续姿态与帧特征做流式在线预测。

### `arxiv-2003.13320` · Polar Coded Diversity on Block Fading Channels via Polar Spectrum
- **元数据**：`Core` (`p_core=0.475`) ｜ `cs.IT` ｜ `2020` ｜ 公理 `disproof` ｜ **334 定理 / 8,104 行 Lean** ｜ [arXiv:2003.13320](https://arxiv.org/abs/2003.13320) ｜ 源码：`curated/papers/2020/arxiv-2003.13320/`
- **核心结论**：针对块衰落信道下极化码构造依赖复杂迭代的问题，提出分裂极化谱与 MacWilliams 枚举法推导误码上界，确立满分集与乘积距离构造准则，有效兼顾分集与编码增益。
- **项目落点**：可用于 chimeta-connect 眼镜无线低延迟串流信道编码模块，提升弱网丢包与衰落下的抗误码率。

### `arxiv-2312.14749` · Row-Merged Polar Codes: Analysis, Design and Decoder Implementation
- **元数据**：`Core` (`p_core=0.461`) ｜ `cs.IT` ｜ `2023` ｜ 公理 `disproof` ｜ **393 定理 / 7,250 行 Lean** ｜ [arXiv:2312.14749](https://arxiv.org/abs/2312.14749) ｜ 源码：`curated/papers/2023/arxiv-2312.14749/`
- **核心结论**：针对行合并预变换极化码缺少系统设计方法的难题，提出低复杂度重量枚举算法以优化最小距离，性能超越 CRC 辅助极化码，并给出全流水 Fast-SSCL 硬件译码架构。
- **项目落点**：可用于 chimeta-connect 眼镜端侧低功耗无线传输芯片/FPGA 译码器选型，兼具高纠错增益与低面积延时。
