# 4K 极小高速模糊球检测、稀疏反问题与起飞变点检测

> 更新日期：`2026-12-07` ｜ 赛道：`tiny_obj_inv + monocular_3d_geom` ｜ 来源：Google DeepMind Formal Papers（Lean 4 机检通过）  
> 适用项目：golf-trajectory-model（4K 解耦起飞引擎、Stage-1/2 裁切检测）、TrajectoryApp（iPhone 17 Pro Max 4K 120fps）、DistanceApp（长焦微小球体定位）  
> 召回关键词：4K 高速球漏检、no_launch L3a/L3b、运动拖影去模糊、盒状快门模糊、低 SNR 前景分离、起飞变点延迟、光照变化鲁棒 CNN、U-Net 跨分辨率泛化  
> 对应 PaperLib：`PaperLib/Analysis、PaperLib/Optimization、PaperLib/LinearAlgebra、PaperLib/InformationTheory`

## 一、设计核对项（4K 解耦引擎与 Stage-1/2 评审）

1. `train665` 剩余 27 杆 `no_launch` 中 21 杆（77.8%）卡在 Stage-2 裁切起追（L3a/L3b 阶段起飞初速 `vy ~ 95–156 px/frame`，球体被拖影拉长、热图响应偏低）。检测模型应从静止点源假设改为快门盒状反卷积（2407.11685）+ 多分辨率反卷积（2512.23342）与点源盲超分（2109.11414），并在球刚离杆、间距极小的 0–20ms 窗口参考无分离条件超分界（2210.09979）。
2. Stage-1 起飞窗提取可按有限时域最快变点检测（2303.02324 / 2511.12803）建模：给定虚警率上限最小化检测延迟，收窄 4 杆高速木杆 L2 晚种（`dt >= +0.05s`）和 1 杆 L1 提窗漏盖（`1102/123`）。
3. 参照 U-Net 神经算子跨分辨率分析（2608.05839）与 PnP 物理前向耦合条件（2607.29525），让 4K/1080p 多尺度裁切框与相机快门核、噪声协方差保持一致；`1030`/`1102` 逆光球场占 70.4% `no_launch`，可在输入端叠加抗光照变化前置卷积层（2202.07432）。
4. 云端离线教师精标可用小波多层 IRLS ℓ1 去模糊（2608.17123）或时空稀疏字典（2602.18593）先定位模糊球心，再生成蒸馏监督；端侧低 SNR 裁切块前景分离可评估免迭代 SVD 稀疏恢复（2506.11379）。

## 二、形式化定理清单（14 篇，基于 arXiv 原摘要核验）

### `arxiv-2303.02324` · Modeling and Quickest Detection of a Rapidly Approaching Object
- 元数据：`Core` (`p_core=0.435`) ｜ `eess.SP` ｜ `2023` ｜ 公理 `standard` ｜ 127 定理 / 4,766 行 Lean ｜ [arXiv:2303.02324](https://arxiv.org/abs/2303.02324) ｜ 源码：`curated/papers/2023/arxiv-2303.02324/`
- 结论：用“爆炸过程”刻画高速逼近目标的随机增长观测，设计的变点检测器在平均虚警间隔趋于无穷时达到渐近最优检测延迟。
- 落点：Stage-1 起飞瞬间变点检测器设计参考，在给定虚警率下压缩高速球初段响应延迟。

### `arxiv-2511.12803` · Finite-Horizon Quickest Change Detection Balancing Latency with False Alarm Probability
- 元数据：`Core` (`p_core=0.304`) ｜ `math.IT` ｜ `2025` ｜ 公理 `disproof` ｜ 294 定理 / 6,430 行 Lean ｜ [arXiv:2511.12803](https://arxiv.org/abs/2511.12803) ｜ 源码：`curated/papers/2025/arxiv-2511.12803/`
- 结论：在非平稳有限时域变点检测问题中，给出限定虚警率下的检测延迟普遍下界，并构造分布已知及次高斯未知情形的阶最优检测器。
- 落点：120fps 短片窗口的 Stage-1 提窗阈值设定，平衡窗口延迟与虚警概率上界。

### `arxiv-2407.11685` · Deconvolution with a Box
- 元数据：`Core` (`p_core=0.445`) ｜ `math.NA` ｜ `2024` ｜ 公理 `standard` ｜ 43 定理 / 1,322 行 Lean ｜ [arXiv:2407.11685](https://arxiv.org/abs/2407.11685) ｜ 源码：`curated/papers/2024/arxiv-2407.11685/`
- 结论：针对像素位移超分中的矩形窗反卷积不可逆问题，证明凸优化可精确重建稀疏信号，改进原有恢复界并达到信息论极限。
- 落点：4K 相机快门积分造成的矩形盒状运动模糊反卷积建模，用于恢复高速白球中心坐标。

### `arxiv-2109.11414` · Blind super-resolution of point sources via fast iterative hard thresholding
- 元数据：`Core` (`p_core=0.339`) ｜ `cs.IT` ｜ `2021` ｜ 公理 `disproof` ｜ 173 定理 / 8,703 行 Lean ｜ [arXiv:2109.11414](https://arxiv.org/abs/2109.11414) ｜ 源码：`curated/papers/2021/arxiv-2109.11414/`
- 结论：利用向量化 Hankel 矩阵的低秩结构做点源盲超分，提出的快速迭代硬阈值算法具线性收敛率。
- 落点：4K 远场微小白球（像素直径 3–6px）的亚像素点源定位与云端离线精标。

### `arxiv-2210.09979` · Multivariate Super-Resolution without Separation
- 元数据：`Core` (`p_core=0.291`) ｜ `math.OC` ｜ `2022` ｜ 公理 `disproof` ｜ 133 定理 / 3,865 行 Lean ｜ [arXiv:2210.09979](https://arxiv.org/abs/2210.09979) ｜ 源码：`curated/papers/2022/arxiv-2210.09979/`
- 结论：基于切比雪夫系统提出无最小间距分离条件的高维点源凸测度恢复法，将二维精确恢复与有噪稳定性推广至任意维度。
- 落点：起飞后 0–20ms 球体紧贴杆头或地面高光时的近邻点源分离。

### `arxiv-2608.05839` · A neural operator view on U-Nets for inverse imaging problems
- 元数据：`Core` (`p_core=0.301`) ｜ `math.NA` ｜ `2026` ｜ 公理 `disproof` ｜ 583 定理 / 7,752 行 Lean ｜ [arXiv:2608.05839](https://arxiv.org/abs/2608.05839) ｜ 源码：`curated/papers/2026/arxiv-2608.05839/`
- 结论：从神经算子视角分析逆成像 U-Net 的跨分辨率泛化性质，有限角 CT 实验表明经典 U-Net 对输入分辨率变化具较强鲁棒性。
- 落点：`BallNet224` 在 1080p 与 4K 多尺度裁切（`scale=1.0 / 2.0`）间共享权重的分辨率缩放设计依据。

### `arxiv-2512.23342` · Multi-resolution deconvolution
- 元数据：`Core` (`p_core=0.510`) ｜ `math.SP` ｜ `2025` ｜ 公理 `disproof` ｜ 170 定理 / 7,660 行 Lean ｜ [arXiv:2512.23342](https://arxiv.org/abs/2512.23342) ｜ 源码：`curated/papers/2025/arxiv-2512.23342/`
- 结论：引入空频双变量伪微分算子建立多分辨率反卷积理论，支持广义分布卷积核并给出全局稳定性与收敛阶。
- 落点：不同球速/距离对应不同拖影长度时的多尺度模糊核建模与稳定性约束。

### `arxiv-2608.17123` · Wavelet-based multilevel framework for $\ell_1$-regularized image deblurring
- 元数据：`Core` (`p_core=0.487`) ｜ `math.NA` ｜ `2026` ｜ 公理 `standard` ｜ 351 定理 / 4,628 行 Lean ｜ [arXiv:2608.17123](https://arxiv.org/abs/2608.17123) ｜ 源码：`curated/papers/2026/arxiv-2608.17123/`
- 结论：面向大规模 $\ell_1$ 正则图像去模糊提出嵌入 IRLS、SB 与 MM 的小波多层 V 循环框架并自动选参，IRLS 提速超一个数量级。
- 落点：云端 4K 高速拖影球块离线去模糊精标，用于生成高质量蒸馏训练真值。

### `arxiv-2407.03458` · Analysis of Iterative Deblurring: No Explicit Noise
- 元数据：`Core` (`p_core=0.509`) ｜ `math.NA` ｜ `2024` ｜ 公理 `disproof` ｜ 112 定理 / 3,972 行 Lean ｜ [arXiv:2407.03458](https://arxiv.org/abs/2407.03458) ｜ 源码：`curated/papers/2024/arxiv-2407.03458/`
- 结论：通过 SVD 分析低像素无噪声 Richardson-Lucy 迭代去模糊，阐明非负约束与正则化对模糊矩阵零空间的恢复条件。
- 落点：极小像素块（低像素面积）去模糊迭代次数与非负约束早停设计。

### `arxiv-2409.09810` · Local MALA-within-Gibbs for Bayesian Image Deblurring with Total Variation Prior
- 元数据：`Core` (`p_core=0.333`) ｜ `math.NA` ｜ `2024` ｜ 公理 `disproof` ｜ 575 定理 / 18,593 行 Lean ｜ [arXiv:2409.09810](https://arxiv.org/abs/2409.09810) ｜ 源码：`curated/papers/2024/arxiv-2409.09810/`
- 结论：利用 TV 先验局部稀疏条件结构分块并做块内 MALA-Gibbs 采样，证明接受率与收敛率均与图像维度无关。
- 落点：云端极难模糊样本的贝叶斯 TV 去模糊与位置后验不确定度采样。

### `arxiv-2202.07432` · A precortical module for robust CNNs to light variations
- 元数据：`Core` (`p_core=0.328`) ｜ `cs.CV` ｜ `2022` ｜ 公理 `disproof` ｜ 204 定理 / 3,777 行 Lean ｜ [arXiv:2202.07432](https://arxiv.org/abs/2202.07432) ｜ 源码：`curated/papers/2022/arxiv-2202.07432/`
- 结论：借鉴视觉前皮层通路构造轻量化前置卷积模块，在全局光照与对比度剧变下提升 CNN 鲁棒性。
- 落点：针对 `1030`/`1102` 逆光和强反光草垫球场，在 `BallNet224` 输入前端加装局部对比度归一化前置层。

### `arxiv-2607.29525` · Physics Matters in PnP: Recovery Guarantees with the MMSE and NN Denoisers
- 元数据：`Core` (`p_core=0.402`) ｜ `math.OC` ｜ `2026` ｜ 公理 `disproof` ｜ 242 定理 / 17,490 行 Lean ｜ [arXiv:2607.29525](https://arxiv.org/abs/2607.29525) ｜ 源码：`curated/papers/2026/arxiv-2607.29525/`
- 结论：分析即插即用（PnP）迭代中的 MMSE 与神经网络去噪器，证明去噪器须耦合前向物理模型与噪声协方差并给出逐点及分布恢复界。
- 落点：4K 模糊球神经去噪/增强模块训练时，噪声注入需对齐真实快门与传感噪声协方差。

### `arxiv-2602.18593` · Sparse Dictionary-Based Solution of Dynamic Inverse Problems
- 元数据：`Core` (`p_core=0.307`) ｜ `math.NA` ｜ `2026` ｜ 公理 `disproof` ｜ 272 定理 / 6,233 行 Lean ｜ [arXiv:2602.18593](https://arxiv.org/abs/2602.18593) ｜ 源码：`curated/papers/2026/arxiv-2602.18593/`
- 结论：面向少观测高维动态反问题，将空间特征与帧间相关性编入随机稀疏字典原子，以稀疏线性组合恢复动态目标。
- 落点：连续 3–5 帧 4K 裁切块时空联合稀疏表示，用于改善 L3a 低 SNR 小球起追检出。

### `arxiv-2506.11379` · SVD method for sparse recovery
- 元数据：`Core` (`p_core=0.366`) ｜ `math.OC` ｜ `2025` ｜ 公理 `disproof` ｜ 197 定理 / 4,962 行 Lean ｜ [arXiv:2506.11379](https://arxiv.org/abs/2506.11379) ｜ 源码：`curated/papers/2025/arxiv-2506.11379/`
- 结论：提出免 Landweber/ISTA 迭代的 SVD 稀疏恢复方法，突破传统 SVD 正则局限于二次罚项的限制。
- 落点：移动端低算力预算下，用于 4K 局部块的前景-背景快速稀疏分离。
