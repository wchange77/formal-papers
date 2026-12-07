# 形式化理论知识卡总库（`vessel://kb` 就绪版：舰桥×投屏 + 高尔夫视觉×物理）

> **更新日期**：`2026-12-07` ｜ **卡片总数**：**12 张**（`bridge_cast` 8 张 + `golf_vision_physics` 4 张；合计 153.4 KiB，单件最大 14.5 KiB < 15 KiB，全部为常规 `.md` 文件、无软链，符合舰桥 `vessel://kb` 索引约定）

每张卡片围绕具体工程模块整理经 Lean 4 机检通过的论文结论，包含「设计核对项 + arXiv 摘要结论 + 工程落点 + 本地 Lean 4 源码路径」，供四机 Agent 在写方案、代码评审或排障时按需查阅。

## 一、引擎 2：舰桥 × 投屏串流 × 工作站系统知识卡（`01`–`08`）

| 知识卡 | 主题 | 对应项目 | 收录论文 | 体积 |
|---|---|---|---:|---:|
| [`01-agent-collab-and-governance.md`](01-agent-collab-and-governance.md) | 多 Agent 并行协作、跨家盲审与最小充分治理（金卡） | bridge / wchange77/bridge-v4（协作室、pow.rs 三档验收、kit-ask 金卡）、agent-kit（kit-orca / 并行派单） | 18 篇 | 14.5 KiB |
| [`02-context-agents-md-and-kb.md`](02-context-agents-md-and-kb.md) | AGENTS.md 常驻上下文选品、分层记忆与高速知识库索引 | bridge-v4（vessel://kb、recall、HANDOFF.md / log.tsv）、agent-kit（AGENTS-global.md、ROOM-RULES.md、files.db 千万文件检索） | 18 篇 | 13.7 KiB |
| [`03-formal-verify-tla-cpl-rust.md`](03-formal-verify-tla-cpl-rust.md) | 形式化验证跃迁：离线 TLA+ × 在线 CPL 监控 × LeanLTL × unsafe Rust | bridge-v4（tools/tla/、rooms/cards 状态机、dispatch_gate、rust/kernel）、lumeworkspace（Hub TLA+、liblume_rtc.so Rust/JNI/C-ABI） | 18 篇 | 13.9 KiB |
| [`04-privacy-guard-and-auth.md`](04-privacy-guard-and-auth.md) | 隐私门卫、可组合信息泄露上界、RBAC 验证与防重放认证 | bridge-v4（guard.rs、Privacy 脱敏、oss_sync、vessel/join.rs、plugins 令牌）、lumeworkspace（AirPlay 配对加固、Linux 沙箱）、sc-rebuild（msgId 去重与认证） | 18 篇 | 13.8 KiB |
| [`05-video-cast-lru-and-streaming-codes.md`](05-video-cast-lru-and-streaming-codes.md) | 投屏串流：延迟命中 LRU、抗突发丢包流式纠删码、低延迟编码与瓦片调度 | lumeworkspace（4-slot external-image LRU、Tile 解码调度、抖动缓冲、Per-Tile QoS、LAU1）、chimeta-connect（低延迟眼镜串流）、cpp-rebuild（AppStream/单窗口采集）、sc-rebuild（PC↔手机投屏） | 18 篇 | 14.0 KiB |
| [`06-net-mesh-mtu-and-parsers.md`](06-net-mesh-mtu-and-parsers.md) | 工作站网络：Path MTU、TCP 队列同步、Mesh 路径、故障连通性与解析器等价验证 | workstation-net-kit（wnk 局域网/SSH Mesh 诊断）、agent-kit（kit-net-verify / FFSB）、cpp-rebuild（多地域 ICE 换区）、sc-rebuild（直连→中继降级）、lumeworkspace（C 网络解析器） | 18 篇 | 14.2 KiB |
| [`07-ondemand-kvcache-and-calibration.md`](07-ondemand-kvcache-and-calibration.md) | 按需冷启动排队、KV-Cache 调度、大小模型路由与概率校准 | agent-kit（kit-ondemand、kit-karpo 决策模型、kit-upstream 防投毒门槛、kit-job 双 4090 队列）、bridge-v4（多模型派单路由）、lumeworkspace（RK3566 温控/热预算调度） | 18 篇 | 13.4 KiB |
| [`08-3dof-pose-and-cross-device-sync.md`](08-3dof-pose-and-cross-device-sync.md) | 3DoF 四元数插值、卡尔曼抗噪与丢包稳态、跨端时钟与光标同步 | wchange77/lume-3dof-sdk（IMU 零偏与四元数滤波）、chimeta-connect（跟头漂移抑制与一个指针）、lumeworkspace（手机触控/旋转源与音画同步）、sc-rebuild / PersonRangeFinder / garden | 18 篇 | 14.5 KiB |

## 二、引擎 3：高尔夫视觉 × 弹道物理 × 端侧蒸馏知识卡（`09`–`12`）

| 知识卡 | 主题 | 对应项目 | 收录论文 | 体积 |
|---|---|---|---:|---:|
| [`09-golf-4k-tiny-ball-and-inverse.md`](09-golf-4k-tiny-ball-and-inverse.md) | 4K 极小高速模糊球检测、稀疏反问题与起飞变点检测 | golf-trajectory-model（4K 解耦起飞引擎、Stage-1/2 裁切检测）、TrajectoryApp（iPhone 17 Pro Max 4K 120fps）、DistanceApp（长焦微小球体定位） | 14 篇 | 10.0 KiB |
| [`10-golf-continual-distill-and-sgp.md`](10-golf-continual-distill-and-sgp.md) | 跨球场防遗忘持续蒸馏、正交梯度投影（SGP/OPLoRA）与无害迭代边界 | golf-trajectory-model（Stage-17 BallNet224V4 跨球场蒸馏、Adapter/LoRA 微调）、golf-continual-runtime（新球场持续入库增量学习） | 14 篇 | 10.2 KiB |
| [`11-golf-gnc-ballistics-and-mono3d.md`](11-golf-gnc-ballistics-and-mono3d.md) | 抗离群几何（GNC/IRLS）、气动弹道 ODE 可辨识性与单目 3D 测距 | golf-trajectory-model（Stage-3 full_arc_pipeline.py 弹道拟合、ShortArcPriorV3B、off_bay_origin）、PersonRangeFinder（App 6 单目测距与相机标定） | 14 篇 | 10.8 KiB |
| [`12-golf-conformal-abstention-and-edge.md`](12-golf-conformal-abstention-and-edge.md) | 协变量漂移共形拒识、选择性风险控制与端侧量化/实时滤波 | golf-trajectory-model（Fail-Closed 拒识门控、无害升级验收）、TrajectoryApp / DistanceApp（iPhone 17 Pro Max CoreML INT8/FP16 量化与 120fps 实时滤波） | 14 篇 | 10.3 KiB |

## 三、接入舰桥 `vessel://kb` 的两种方式

1. **直接作为独立知识仓挂载**：在舰桥项目注册表里把 `formal-papers`（或仅跟踪 `curated/kb/` 的轻量镜像裸仓）登记为只读项目，舰桥 `kb/follow.rs` 会通过 `git cat-file --batch` 零落盘自动索引本目录全部 `.md` 文件，Agent 即可经 MCP 调用 `vessel://kb/formal-papers/curated/kb/<文件名>` 或 `search_kb` 检索。
2. **按需同步进具体工程 `docs/kb/`**：例如将 `01–04` 与 `07` 同步进 `bridge-v4/docs/kb/`，将 `03/05/06/08` 同步进 `lumeworkspace/docs/kb/`，将 `09–12` 同步进 `golf_15` / `golf-trajectory-model` / `PersonRangeFinder` 的 `docs/kb/`，随对应项目裸仓自动增量索引。

## 四、重新生成命令

```bash
# 重新生成舰桥×投屏卡片（01–08）
python3 curated/scripts/build_kb_cards.py \
  --snapshot-dir curated/bridge_cast/2026-12-07 \
  --summaries /path/to/summaries_bridge_cast.json \
  --sync-manifest curated/papers/SYNC_MANIFEST.json \
  --out-dir curated/kb

# 重新生成高尔夫视觉×物理卡片（09–12）并刷新 12 卡总索引
python3 curated/scripts/build_golf_kb_cards.py \
  --snapshot-dir curated/golf_vision_physics/2026-12-07 \
  --summaries /path/to/summaries_golf_vision.json \
  --sync-manifest curated/papers/SYNC_MANIFEST.json \
  --out-dir curated/kb
```
