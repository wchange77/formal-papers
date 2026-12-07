# 形式化论文双引擎精选库（Curated Formal Papers: XR & AI Glasses × Bridge & Casting）

本目录从 Google DeepMind [formal-papers](https://github.com/google-deepmind/formal-papers) 全量 **24,205 篇** Lean 4 形式化论文中，使用 **Karpo Decision 4B 决策模型**逐篇打分筛选，维护**两套互补的工程精选引擎**、一个**共享去重的 Lean 4 核心源码池**，以及一套可直接挂进舰桥的 **`vessel://kb` 形式化知识卡**。

## 双引擎总览（2026-12-07）

| 精选套件 | 面向工程与场景 | 最新快照 | Core（核心） | Support（支撑） | 合计 | 已同步核心源码 | 摘要解读 Excel |
|---|---|---|---:|---:|---:|---:|---|
| **引擎 1：AI MR/AR 眼镜** (`xr_glasses`) | SLAM / 6DoF 定位、手眼追踪、3D 渲染、光学显示、端侧 AI 压缩、实时 Runtime、空间音频 | [`2026-12-07`](2026-12-07/README.md) | **213** | 1,655 | **1,868** | 212 / 213 | [XR 摘要表 (1.12 MB)](2026-12-07/formal_papers_xr_2026-12-07.xlsx) |
| **引擎 2：舰桥 × 投屏串流 × 工作站系统** (`bridge_cast`) | `bridge-v4` / `agent-kit`（多 Agent 协作、跨家盲审、金卡治理、TLA+/CPL/Rust 验证、隐私门卫、`AGENTS.md`/KB、按需调度）+ `lumeworkspace` / `chimeta-connect` / `cpp-rebuild` / `sc-rebuild` / `workstation-net-kit` / `lume-3dof-sdk`（低延迟投屏编解码、流式纠删码、延迟命中 LRU、MTU/Mesh 网络、3DoF 与跨端同步） | [`bridge_cast/2026-12-07`](bridge_cast/2026-12-07/README.md) | **301** | 816 | **1,117** | 300 / 301 | [舰桥×投屏摘要表 (778 KB)](bridge_cast/2026-12-07/formal_papers_bridge_cast_2026-12-07.xlsx) |

- **共享核心 Lean 4 源码池**：[`curated/papers/`](papers/) —— 已增量同步并去重收录 **460 篇** Core 论文完整 Lean 4 包（含双引擎重合的 52 篇；共 6,369 个文件、181.9 MiB；清单见 [`SYNC_MANIFEST.json`](papers/SYNC_MANIFEST.json)；仅 `arxiv-2212.11593` 在上游 `formal-papers-2022` HEAD 缺失）。
- **舰桥 `vessel://kb` 形式化知识卡**：[`curated/kb/`](kb/README.md) —— 8 张按工程痛点组织的短知识卡（单件均 < 15 KiB，合计 112.1 KiB，100% 常规 `.md` 文件、零软链，天然满足 `kb/follow.rs` 索引合约）。
- **PaperLib 30 主题基础库映射**：XR 视角见 [`2026-12-07/paperlib_relevant.md`](2026-12-07/paperlib_relevant.md) ｜ 舰桥×投屏视角见 [`bridge_cast/2026-12-07/paperlib_relevant.md`](bridge_cast/2026-12-07/paperlib_relevant.md)

## 版本与日期历史

| 快照日期 | 套件 | 上游目录时间 | 全库篇数 | Core（核心） | Support（支撑） | 已同步核心源码 | 查看 |
|---|---|---|---:|---:|---:|---:|---|
| `2026-12-07` | `xr_glasses` | `2026-12-06T09:29:09Z` | 24,205 | **213** | 1,655 | 212 | [XR 本期报告](2026-12-07/README.md) |
| `2026-12-07` | `bridge_cast` | `2026-12-06T09:29:09Z` | 24,205 | **301** | 816 | 300 | [舰桥×投屏报告](bridge_cast/2026-12-07/README.md) |

## 后续如何一键增量更新

两套引擎均保留完整打分缓存（`scores_all.jsonl` / `scores_bridge_cast.jsonl`），后续官方新增论文或按新日期刷新时，仅对新增候选调用 Ubuntu 8009 决策模型（Karpo 4B）：

### 1. 增量更新引擎 1（AI MR/AR 眼镜 `xr_glasses`）

```bash
# 可选：同步上游 PaperLib 更新
git fetch upstream && git merge upstream/main

# 仅对新增论文增量打分并生成新日期目录
python3 curated/scripts/update_curated.py --backend http --karpo-url http://192.168.1.105:8009

# （若 8009 按需服务停机或避让训练，也可在空闲 GPU 本地直跑，例如 GPU 0）
# CUDA_VISIBLE_DEVICES=0 /home/zsyy/agent-tools/kev/.venv/bin/python3 \
#   curated/scripts/update_curated.py --backend local-cuda

# 增量同步新增 Core 论文源码并刷新本地源码链接
python3 curated/scripts/sync_core_papers.py --date $(date +%F)
python3 curated/scripts/update_curated.py --backend reuse-only --date $(date +%F)
```

### 2. 增量更新引擎 2（舰桥 × 投屏串流 × 工作站系统 `bridge_cast`）

```bash
# 仅对新增候选增量打分并生成新日期目录
python3 curated/scripts/update_bridge_cast.py --backend http --karpo-url http://192.168.1.105:8009

# （或空闲 GPU 0 本地直跑）
# CUDA_VISIBLE_DEVICES=0 /home/zsyy/agent-tools/kev/.venv/bin/python3 \
#   curated/scripts/update_bridge_cast.py --backend local-cuda

# 增量同步新增 Core 论文源码到共享池 curated/papers/ 并刷新链接
python3 curated/scripts/sync_core_papers.py \
  --date $(date +%F) \
  --core-jsonl curated/bridge_cast/$(date +%F)/core_papers.jsonl \
  --suite bridge_cast
python3 curated/scripts/update_bridge_cast.py --backend reuse-only --date $(date +%F)

# 如需重导 Excel 与舰桥 vessel://kb 知识卡（传入真实摘要与中文解读 JSON）
# python3 curated/scripts/export_bridge_cast_excel.py --snapshot-dir curated/bridge_cast/$(date +%F) ...
# python3 curated/scripts/build_kb_cards.py --snapshot-dir curated/bridge_cast/$(date +%F) ...
```

### 3. 提交推送

```bash
git add curated/ && git commit -m "curated: update $(date +%F)" && git push
```

## 目录结构

```text
curated/
├── README.md                          # 本双引擎总览与历史索引
├── scores_all.jsonl                   # XR 引擎累计打分缓存
├── scores_bridge_cast.jsonl           # 舰桥×投屏引擎累计打分缓存
├── scripts/
│   ├── update_curated.py              # XR 引擎增量打分 + 快照生成
│   ├── update_bridge_cast.py          # 舰桥×投屏引擎增量打分 + 快照生成
│   ├── sync_core_papers.py            # 按年份仓 sparse-checkout 同步共享核心 Lean 源码
│   ├── export_bridge_cast_excel.py    # 舰桥×投屏 4 工作表 Excel 导出脚本
│   └── build_kb_cards.py              # 舰桥 vessel://kb 定理知识卡生成脚本
├── papers/                            # 双引擎共享去重 Core Lean 4 源码池（460 篇）
│   ├── SYNC_MANIFEST.json             # 同步来源、年份仓提交 SHA 与同步日期
│   └── <year>/<slug>/                 # 单篇独立 Lean 4 包（README.md, formalization.yaml, Papers/...）
├── kb/                                # 舰桥 vessel://kb 就绪知识卡（8 张专题卡 + README）
│   ├── README.md
│   └── 01-*.md .. 08-*.md
├── 2026-12-07/                        # XR/AI 眼镜引擎按日期归档快照
│   ├── README.md
│   ├── formal_papers_xr_2026-12-07.xlsx
│   ├── core_papers.tsv/jsonl
│   ├── support_papers.tsv/jsonl
│   ├── paperlib_relevant.md
│   └── by_track/*.md
└── bridge_cast/                       # 舰桥 × 投屏串流 × 工作站系统引擎
    ├── README.md
    └── 2026-12-07/
        ├── README.md
        ├── formal_papers_bridge_cast_2026-12-07.xlsx
        ├── core_papers.tsv/jsonl
        ├── support_papers.tsv/jsonl
        ├── paperlib_relevant.md
        └── by_track/*.md
```
