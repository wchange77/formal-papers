# AI MR/AR 眼镜形式化论文精选库（Curated Formal Papers for XR & AI Glasses）

本目录维护面向 **AI MR/AR 智能眼镜研发**（SLAM / 6DoF 定位 / 手部与眼动追踪 / 3D 视觉识别与渲染 / 光学显示 / 端侧 AI 压缩 / 实时 Runtime 与系统调度 / 空间音频 / 底层数学与控制理论）的 Lean 4 形式化论文精选归档，所有论文均从 Google DeepMind [formal-papers](https://github.com/google-deepmind/formal-papers) 体系中经 **Karpo Decision 4B 决策模型**逐篇打分筛选。

- **最新一期快照**：[`2026-12-07`](2026-12-07/README.md)（Core **213 篇** + Support **1,655 篇**，已同步 **212 篇**核心 Lean 源码到 [`curated/papers/`](papers/)）
- **PaperLib 相关基础库映射**：[`paperlib_relevant.md`](2026-12-07/paperlib_relevant.md)

- **2026-12-07 逐篇 Abstract 中文解读 Excel**：[`curated/2026-12-07/formal_papers_xr_2026-12-07.xlsx`](2026-12-07/formal_papers_xr_2026-12-07.xlsx)（1.12 MB，4 工作表，全量 1,868 篇）

## 版本与日期历史

| 快照日期 | 上游目录时间 | 全库篇数 | Core（核心） | Support（支撑） | 已同步核心源码 | 查看 |
|---|---|---:|---:|---:|---:|---|
| `2026-12-07` | `2026-12-06T09:29:09Z` | 24,205 | **213** | 1,655 | 212 | [本期报告](2026-12-07/README.md) |

## 后续如何一键增量更新

仓库内置完整增量更新流程，后续官方新增论文或你想按新日期刷新时，只需运行：

```bash
# 1. 先同步上游 PaperLib 更新（可选）
git fetch upstream && git merge upstream/main

# 2. 拉取最新官方目录，仅对「上次之后新增的论文」调用 Ubuntu 8009 决策模型（Karpo 4B）增量打分，并生成新日期目录
python3 curated/scripts/update_curated.py --backend http --karpo-url http://10.40.92.77:8009

# （若 8009 因训练避让暂停，也可在空闲 GPU 上直接本地推理，例如 GPU 0）
# CUDA_VISIBLE_DEVICES=0 /home/zsyy/agent-tools/kev/.venv/bin/python3 \
#   curated/scripts/update_curated.py --backend local-cuda

# 3. 将新增的 Core 核心论文 Lean 源码从各 formal-papers-YYYY 年份仓增量同步进 curated/papers/
python3 curated/scripts/sync_core_papers.py --date $(date +%F)

# 4. 刷新本地源码链接并推送
python3 curated/scripts/update_curated.py --backend reuse-only --date $(date +%F)
git add curated/ && git commit -m "curated: update $(date +%F)" && git push
```

## 目录结构

```text
curated/
├── README.md                  # 本总览与历史索引
├── scores_all.jsonl           # 累计决策打分缓存（增量更新自动跳过已评分论文）
├── scripts/
│   ├── update_curated.py      # 拉取最新目录 + Karpo 4B 增量打分 + 生成日期快照
│   └── sync_core_papers.py    # 按年份仓 sparse-checkout 同步核心论文 Lean 源码
├── papers/                    # 已同步进仓的核心论文 Lean 源码（按年份/slug 组织）
│   ├── SYNC_MANIFEST.json     # 每篇同步来源、年份仓提交 SHA 与同步日期
│   └── <year>/<slug>/         # 单篇独立 Lean 4 包（README.md, formalization.yaml, Papers/...）
└── 2026-12-07/                # 按日期归档的精选快照
    ├── README.md              # 本期统计看板与精选样例
    ├── metadata.json          # 本期元数据与增量变化
    ├── core_papers.tsv/jsonl  # 核心直接相关完整列表
    ├── support_papers.tsv/jsonl # 底层数学与算法支撑完整列表
    ├── paperlib_relevant.md   # PaperLib 30 主题中的 XR/AI 眼镜相关映射
    └── by_track/*.md          # 8 个细分工程赛道导航页
```
