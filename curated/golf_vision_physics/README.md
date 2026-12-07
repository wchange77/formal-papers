# 高尔夫视觉 × 弹道物理 × 端侧蒸馏 形式化论文精选库（`golf_vision_physics`）

本套件从 Google DeepMind Formal Papers 筛选高尔夫单目 4K 视觉检测、跨球场防遗忘蒸馏、Stage-3 弹道 ODE 拟合与移动端（iOS/CoreML）低误报部署相关的 Lean 4 论文，按 6 个赛道组织：
1. **极小高速模糊目标检测、反问题与稀疏恢复**（`tiny_obj_inv`）：4K 高速球运动拖影去模糊、点源超分与前景分离、病态反问题和压缩感知。
2. **持续学习、几何梯度冲突、正交投影与防遗忘蒸馏**（`continual_distill`）：跨球场微调防遗忘、正交梯度投影（SGP/OPLoRA）、师生蒸馏与轻量 Adapter/LoRA。
3. **抗离群几何感知（GNC/IRLS）、气动弹道 ODE 与数值积分**（`robust_ode_ballistics`）：高外点几何估计、阻力/马格努斯单轨迹参数可辨识性、变步长/辛积分与落点混合动力学。
4. **单目 3D 几何、相机标定、深度与测距**（`monocular_3d_geom`）：单目内外参标定、单应/PnP/对极几何、人物与地面约束测距和序列 BA。
5. **协变量漂移共形预测、不确定度校准与选择性拒识**（`conformal_selective`）：跨球场漂移加权共形预测、ECE 校准与 Fail-Closed 选择性拒识。
6. **端侧量化、轻量神经算子与实时控制保证**（`edge_quant_ctrl`）：INT8/定点量化误差界、剪枝与紧凑算子、Lipschitz 稳定性界和卡尔曼实时滤波。

- **最新一期快照**：[`2026-12-07`](2026-12-07/README.md)（Core **234 篇** + Support **1,348 篇**，已同步 **232 篇**本套件核心源码到共享池 [`curated/papers/`](../papers/)）
- **舰桥 `vessel://kb` 形式化知识卡目录**：[`curated/kb/`](../kb/README.md)
- **三引擎总览入口**：[`curated/README.md`](../README.md)

## 版本与日期历史

| 快照日期 | 上游目录时间 | 全库篇数 | Core（核心） | Support（支撑） | 已同步核心源码 | 查看 |
|---|---|---:|---:|---:|---:|---|
| `2026-12-07` | `2026-12-06T09:29:09Z` | 24,205 | **234** | 1,348 | 232 | [本期报告](2026-12-07/README.md) |

## 增量更新命令

```bash
# 1. 拉取最新官方目录，仅对新增候选运行 Karpo 4B 打分（已有缓存自动跳过；本机用 127.0.0.1:8009，局域网用 Ubuntu 8009）
python3 curated/scripts/update_golf_vision.py --backend http --karpo-url http://127.0.0.1:8009
# 或在空闲 GPU 本地直跑：
# CUDA_VISIBLE_DEVICES=1 ${KARPO_VENV_PYTHON:-python3} \
#   curated/scripts/update_golf_vision.py --backend local-cuda

# 2. 增量同步新增 Core 论文 Lean 4 源码到共享池 curated/papers/
python3 curated/scripts/sync_core_papers.py --date $(date +%F) --core-jsonl curated/golf_vision_physics/$(date +%F)/core_papers.jsonl --suite golf_vision_physics

# 3. 刷新本仓源码链接
python3 curated/scripts/update_golf_vision.py --backend reuse-only --date $(date +%F)
```
