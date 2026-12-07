# 形式化论文三引擎精选库（Curated Formal Papers: XR & AI Glasses × Bridge & Casting × Golf Vision & Physics）

本目录从 Google DeepMind [formal-papers](https://github.com/google-deepmind/formal-papers) 全量 **24,205 篇** Lean 4 形式化论文中，使用 **Karpo Decision 4B 决策模型**逐篇打分筛选，维护三套工程精选引擎、一个共享去重的 Lean 4 核心源码池，以及舰桥 `vessel://kb` 知识卡。

## 三引擎总览（2026-12-07）

| 精选套件 | 面向工程与场景 | 最新快照 | Core（核心） | Support（支撑） | 合计 | 已同步核心源码 | 摘要解读 Excel |
|---|---|---|---:|---:|---:|---:|---|
| **引擎 1：AI MR/AR 眼镜** (`xr_glasses`) | SLAM / 6DoF 定位、手眼追踪、3D 渲染、光学显示、端侧 AI 压缩、实时 Runtime、空间音频 | [`2026-12-07`](2026-12-07/README.md) | **213** | 1,655 | **1,868** | 212 / 213 | [XR 摘要表 (1.12 MB)](2026-12-07/formal_papers_xr_2026-12-07.xlsx) |
| **引擎 2：舰桥 × 投屏串流 × 工作站系统** (`bridge_cast`) | `bridge-v4` / `agent-kit`（多 Agent 协作、跨家盲审、金卡治理、TLA+/CPL/Rust 验证、隐私门卫、`AGENTS.md`/KB、按需调度）+ `lumeworkspace` / `chimeta-connect` / `cpp-rebuild` / `sc-rebuild` / `workstation-net-kit` / `lume-3dof-sdk`（低延迟投屏编解码、流式纠删码、延迟命中 LRU、MTU/Mesh 网络、3DoF 与跨端同步） | [`bridge_cast/2026-12-07`](bridge_cast/2026-12-07/README.md) | **301** | 816 | **1,117** | 300 / 301 | [舰桥×投屏摘要表 (778 KB)](bridge_cast/2026-12-07/formal_papers_bridge_cast_2026-12-07.xlsx) |
| **引擎 3：高尔夫视觉 × 弹道物理 × 端侧蒸馏** (`golf_vision_physics`) | 4K 极小高速模糊球检测与反问题去模糊、跨球场防遗忘蒸馏与正交梯度投影（SGP/OPLoRA）、Stage-3 抗离群几何（GNC/IRLS/Tukey）与气动弹道 ODE 参数辨识/数值积分、单目 3D 标定测距、协变量漂移共形拒识、iOS/CoreML 端侧量化与实时滤波 | [`golf_vision_physics/2026-12-07`](golf_vision_physics/2026-12-07/README.md) | **234** | 1,348 | **1,582** | 232 / 234 | [高尔夫视觉×物理摘要表 (1.00 MB)](golf_vision_physics/2026-12-07/formal_papers_golf_2026-12-07.xlsx) |

- **共享核心 Lean 4 源码池**：[`curated/papers/`](papers/) —— 已增量同步并去重收录 **631 篇** Core 论文完整 Lean 4 包（共 8,856 个文件、259.1 MiB；清单见 [`SYNC_MANIFEST.json`](papers/SYNC_MANIFEST.json)；仅 `arxiv-2212.11593` 与 `arxiv-2505.07183` 在上游年份仓 HEAD 缺失）。
- **舰桥 `vessel://kb` 形式化知识卡**：[`curated/kb/`](kb/README.md) —— **12 张**专题短卡（`01`–`08` 舰桥×投屏 + `09`–`12` 高尔夫视觉×物理；合计 153.4 KiB，单件最大 14.5 KiB < 15 KiB，全部为常规 `.md` 文件、无软链，符合 `kb/follow.rs` 索引约定）。
- **PaperLib 30 主题基础库映射**：XR 视角见 [`2026-12-07/paperlib_relevant.md`](2026-12-07/paperlib_relevant.md) ｜ 舰桥×投屏视角见 [`bridge_cast/2026-12-07/paperlib_relevant.md`](bridge_cast/2026-12-07/paperlib_relevant.md) ｜ 高尔夫视觉×物理视角见 [`golf_vision_physics/2026-12-07/paperlib_relevant.md`](golf_vision_physics/2026-12-07/paperlib_relevant.md)

## 版本与日期历史

| 快照日期 | 套件 | 上游目录时间 | 全库篇数 | Core（核心） | Support（支撑） | 已同步核心源码 | 查看 |
|---|---|---|---:|---:|---:|---:|---|
| `2026-12-07` | `xr_glasses` | `2026-12-06T09:29:09Z` | 24,205 | **213** | 1,655 | 212 | [XR 本期报告](2026-12-07/README.md) |
| `2026-12-07` | `bridge_cast` | `2026-12-06T09:29:09Z` | 24,205 | **301** | 816 | 300 | [舰桥×投屏报告](bridge_cast/2026-12-07/README.md) |
| `2026-12-07` | `golf_vision_physics` | `2026-12-06T09:29:09Z` | 24,205 | **234** | 1,348 | 232 | [高尔夫视觉×物理报告](golf_vision_physics/2026-12-07/README.md) |

## 后续如何一键增量更新

三套引擎均保留完整打分缓存（`scores_all.jsonl` / `scores_bridge_cast.jsonl` / `scores_golf_vision.jsonl`），后续官方新增论文或按新日期刷新时，仅对新增候选调用 Ubuntu 8009 决策模型（Karpo 4B）：

### 1. 增量更新引擎 1（AI MR/AR 眼镜 `xr_glasses`）

```bash
# 可选：同步上游 PaperLib 更新
git fetch upstream && git merge upstream/main

# 仅对新增论文增量打分并生成新日期目录
python3 curated/scripts/update_curated.py --backend http --karpo-url http://127.0.0.1:8009

# （若 8009 按需服务停机或避让训练，也可在空闲 GPU 本地直跑，例如 GPU 0）
# CUDA_VISIBLE_DEVICES=0 ${KARPO_VENV_PYTHON:-python3} \
#   curated/scripts/update_curated.py --backend local-cuda

# 增量同步新增 Core 论文源码并刷新本地源码链接
python3 curated/scripts/sync_core_papers.py --date $(date +%F)
python3 curated/scripts/update_curated.py --backend reuse-only --date $(date +%F)
```

### 2. 增量更新引擎 2（舰桥 × 投屏串流 × 工作站系统 `bridge_cast`）

```bash
# 仅对新增候选增量打分并生成新日期目录
python3 curated/scripts/update_bridge_cast.py --backend http --karpo-url http://127.0.0.1:8009

# （或空闲 GPU 0 本地直跑）
# CUDA_VISIBLE_DEVICES=0 ${KARPO_VENV_PYTHON:-python3} \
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

### 3. 增量更新引擎 3（高尔夫视觉 × 弹道物理 × 端侧蒸馏 `golf_vision_physics`）

```bash
# 仅对新增候选增量打分并生成新日期目录（本机可用 http://127.0.0.1:8009，局域网用 Ubuntu 8009）
python3 curated/scripts/update_golf_vision.py --backend http --karpo-url http://127.0.0.1:8009

# （或空闲 GPU 本地直跑）
# CUDA_VISIBLE_DEVICES=1 ${KARPO_VENV_PYTHON:-python3} \
#   curated/scripts/update_golf_vision.py --backend local-cuda

# 增量同步新增 Core 论文源码到共享池 curated/papers/ 并刷新链接
python3 curated/scripts/sync_core_papers.py \
  --date $(date +%F) \
  --core-jsonl curated/golf_vision_physics/$(date +%F)/core_papers.jsonl \
  --suite golf_vision_physics
python3 curated/scripts/update_golf_vision.py --backend reuse-only --date $(date +%F)

# 如需重导 Excel 与高尔夫 vessel://kb 知识卡（09–12）
# python3 curated/scripts/export_golf_vision_excel.py --snapshot-dir curated/golf_vision_physics/$(date +%F) ...
# python3 curated/scripts/build_golf_kb_cards.py --snapshot-dir curated/golf_vision_physics/$(date +%F) ...
```

### 4. 本地提交（核验通过并经用户确认后再推送）

```bash
git add curated/ && git commit -m "curated: update $(date +%F)"
```

## 目录结构

```text
curated/
├── README.md                              # 本三引擎总览与历史索引
├── scores_all.jsonl                       # XR 引擎累计打分缓存
├── scores_bridge_cast.jsonl               # 舰桥×投屏引擎累计打分缓存
├── scores_golf_vision.jsonl               # 高尔夫视觉×物理引擎累计打分缓存
├── scripts/
│   ├── update_curated.py                  # XR 引擎增量打分 + 快照生成
│   ├── update_bridge_cast.py              # 舰桥×投屏引擎增量打分 + 快照生成
│   ├── update_golf_vision.py              # 高尔夫视觉×物理引擎增量打分 + 快照生成
│   ├── sync_core_papers.py                # 按年份仓 sparse-checkout 同步共享核心 Lean 源码
│   ├── export_excel.py                    # XR 引擎 Excel 导出脚本
│   ├── export_bridge_cast_excel.py        # 舰桥×投屏 4 工作表 Excel 导出脚本
│   ├── export_golf_vision_excel.py        # 高尔夫视觉×物理 4 工作表 Excel 导出脚本
│   ├── build_kb_cards.py                  # 舰桥×投屏 vessel://kb 知识卡（01–08）生成脚本
│   └── build_golf_kb_cards.py             # 高尔夫视觉×物理 vessel://kb 知识卡（09–12）生成脚本
├── papers/                                # 三引擎共享去重 Core Lean 4 源码池（631 篇）
│   ├── SYNC_MANIFEST.json                 # 同步来源、年份仓提交 SHA、套件归属与同步日期
│   └── <year>/<slug>/                     # 单篇独立 Lean 4 包（README.md, formalization.yaml, Papers/...）
├── kb/                                    # 舰桥 vessel://kb 就绪知识卡（12 张专题卡 + README）
│   ├── README.md
│   ├── 01-*.md .. 08-*.md                 # 引擎 2：舰桥×投屏知识卡
│   └── 09-*.md .. 12-*.md                 # 引擎 3：高尔夫视觉×物理知识卡
├── 2026-12-07/                            # XR/AI 眼镜引擎按日期归档快照
│   ├── README.md
│   ├── formal_papers_xr_2026-12-07.xlsx
│   ├── core_papers.tsv/jsonl
│   ├── support_papers.tsv/jsonl
│   ├── paperlib_relevant.md
│   └── by_track/*.md
├── bridge_cast/                           # 舰桥 × 投屏串流 × 工作站系统引擎
│   ├── README.md
│   └── 2026-12-07/
│       ├── README.md
│       ├── formal_papers_bridge_cast_2026-12-07.xlsx
│       ├── core_papers.tsv/jsonl
│       ├── support_papers.tsv/jsonl
│       ├── paperlib_relevant.md
│       └── by_track/*.md
└── golf_vision_physics/                   # 高尔夫视觉 × 弹道物理 × 端侧蒸馏引擎
    ├── README.md
    └── 2026-12-07/
        ├── README.md
        ├── formal_papers_golf_2026-12-07.xlsx
        ├── core_papers.tsv/jsonl
        ├── support_papers.tsv/jsonl
        ├── paperlib_relevant.md
        └── by_track/*.md
```
