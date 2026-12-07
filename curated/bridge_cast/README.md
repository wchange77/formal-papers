# 舰桥 × 投屏串流 × 工作站系统 形式化论文精选库（`bridge_cast`）

本套件覆盖团队两大核心开源与自研基础设施体系的 Lean 4 形式化理论基石：
1. **舰桥生态（`bridge` / `wchange77/bridge-v4` + `agent-kit`）**：多 Agent 协作收敛、跨家盲审防谄媚、最小人工金卡审批、`AGENTS.md` 上下文编排、分层记忆与 Git 增量知识库、隐私门卫与可组合泄露界、TLA+/LTL/CPL 形式化与运行时验证、`unsafe` Rust 核验、按需冷启动与 KV-Cache 排队调度、模型校准与路由。
2. **投屏串流、空间计算与工作站网络（`lumeworkspace` / `chimeta-connect` / `cpp-rebuild` / `sc-rebuild` / `workstation-net-kit` / `lume-3dof-sdk`）**：低延迟视频/屏幕/熵/FEC 编解码、延迟命中 LRU（4-slot 显存槽）、瓦片解码与截止期调度、抖动缓冲与码率自适应、Path MTU / TCP / Mesh 路由与故障连通性证书、防重放配对认证、3DoF 四元数插值/卡尔曼抗噪与跨端同步。

- **最新一期快照**：[`2026-12-07`](2026-12-07/README.md)（Core **301 篇** + Support **816 篇**，已同步 **300 篇**本套件核心源码到共享池 [`curated/papers/`](../papers/)）
- **2026-12-07 逐篇 Abstract 中文解读 Excel**：[`2026-12-07/formal_papers_bridge_cast_2026-12-07.xlsx`](2026-12-07/formal_papers_bridge_cast_2026-12-07.xlsx)（778 KB，4 工作表，全量 1,117 篇，100% 真实 arXiv 摘要 + 中文解读 + 项目模块落点）
- **舰桥 `vessel://kb` 短知识卡目录**：[`curated/kb/`](../kb/README.md)（8 张专题卡，单件 < 15 KiB）
- **双引擎总览（含 XR/AI 眼镜赛道）**：[`curated/README.md`](../README.md)

## 版本与日期历史

| 快照日期 | 上游目录时间 | 全库篇数 | Core（核心） | Support（支撑） | 已同步核心源码 | 查看 |
|---|---|---:|---:|---:|---:|---|
| `2026-12-07` | `2026-12-06T09:29:09Z` | 24,205 | **301** | 816 | 300 | [本期报告](2026-12-07/README.md) |

## 增量更新命令

```bash
# 1. 拉最新官方目录并仅对新增候选跑 Karpo 4B 打分（已有缓存自动跳过）
python3 curated/scripts/update_bridge_cast.py --backend http --karpo-url http://192.168.1.105:8009
# 或在空闲 GPU 本地直跑：
# CUDA_VISIBLE_DEVICES=0 /home/zsyy/agent-tools/kev/.venv/bin/python3 \
#   curated/scripts/update_bridge_cast.py --backend local-cuda

# 2. 增量同步新增 Core 论文 Lean 4 源码到共享池 curated/papers/
python3 curated/scripts/sync_core_papers.py --date $(date +%F) --core-jsonl curated/bridge_cast/$(date +%F)/core_papers.jsonl --suite bridge_cast

# 3. 刷新本仓源码链接并提交推送
python3 curated/scripts/update_bridge_cast.py --backend reuse-only --date $(date +%F)
```
