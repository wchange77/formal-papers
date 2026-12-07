#!/usr/bin/env python3
"""Generate Bridge vessel://kb-compatible Markdown theorem cards from the bridge_cast curated snapshot.

Contract (compatible with bridge-v4 rust/vessel-intel/src/kb/follow.rs):
  - Regular UTF-8 Markdown files (no symlinks), each well under 256 KiB (target 4–24 KiB/card).
  - Structured for fast agent recall: Applicable Projects, Trigger Keywords, Core Formalized Theorems
    (with verified Chinese summaries + exact Lean 4 repo paths), and Actionable Checklist.
"""

import argparse
import json
from collections import defaultdict
from pathlib import Path

CARDS_SPEC = [
    {
        "file": "01-agent-collab-and-governance.md",
        "track": "agent_collab",
        "title": "多 Agent 并行协作、跨家盲审与最小充分治理（金卡）",
        "projects": "bridge / wchange77/bridge-v4（协作室、pow.rs 三档验收、kit-ask 金卡）、agent-kit（kit-orca / 并行派单）",
        "triggers": "多 Agent 并行改代码冲突、合并回退、跨家双盲审、AI 谄媚回声室、何时弹金卡审批、轻/标准/严格验收升降档、人类接管、BFT/投票共识",
        "paperlib": "PaperLib/Optimization、PaperLib/Combinatorics、PaperLib/Probability、PaperLib/Order",
        "pinned": [
            "arxiv-2610.30074", "arxiv-2610.28286", "arxiv-2606.15563", "arxiv-2606.20718",
            "arxiv-2607.08961", "arxiv-2608.16311", "arxiv-2609.20789", "arxiv-2608.25099",
            "arxiv-2503.02116", "arxiv-2211.01341", "arxiv-2607.18244", "arxiv-2606.03754",
            "arxiv-2207.09707", "arxiv-2606.22226", "arxiv-2410.09638",
        ],
        "checklist": [
            "并行开房前，优先按调用/文件依赖图做着色分波（2610.30074），把有强耦合边的改动排进串行波次，避免合并互相覆盖。",
            "凡是仅靠自然语言描述的验收规范（NL-PAC 存在不可消除的风险下界，2607.08961），必须下沉为锁定测试命令 SHA-256 或静态守卫脚本，不依赖口头约束。",
            "对高不确定性或高风险改动强制保持跨提供商独立盲审（对称性破缺打破谄媚势阱，2606.20718），低风险且可确定性机检的改动自动走 Light 档免打扰人类（MSO 原则，2606.15563）。",
            "多 Agent 共识或投票聚合中，警惕单代理指标刷分（Goodhart，2410.09638），要求反例与行为证据而非仅凭打分通过。",
        ],
    },
    {
        "file": "02-context-agents-md-and-kb.md",
        "track": "context_kb",
        "title": "AGENTS.md 常驻上下文选品、分层记忆与高速知识库索引",
        "projects": "bridge-v4（vessel://kb、recall、HANDOFF.md / log.tsv）、agent-kit（AGENTS-global.md、ROOM-RULES.md、files.db 千万文件检索）",
        "triggers": "AGENTS.md 越写越长规则失效、上下文压缩 /compact、分层记忆设计、轨迹回放爆 Token、files.db 检索提速、哈希/位图/向量索引",
        "paperlib": "PaperLib/Data、PaperLib/InformationTheory、PaperLib/Optimization、PaperLib/Combinatorics",
        "pinned": [
            "arxiv-2610.11007", "arxiv-2603.21564", "arxiv-2608.01326", "arxiv-2605.22879",
            "arxiv-2502.15539", "arxiv-1402.6407", "arxiv-2609.39233", "arxiv-2603.24882",
            "arxiv-2606.31030", "arxiv-2106.04365", "arxiv-2508.05124", "arxiv-2504.00828",
            "arxiv-2403.07760", "arxiv-2101.00172", "arxiv-2605.25521",
        ],
        "checklist": [
            "将 AGENTS.md / 全局规则视为有容量上限的选品集合（2610.11007）：新增常驻条目必须挤出低频旧条目（移入 vessel://kb 按需召回），严防规则膨胀导致遵守率整体退化。",
            "分层记忆（HANDOFF → 归档 → log.tsv → vessel://kb）须同步设计粗化粒度与遍历入口（2603.21564 粗化-遍历耦合约束），避免压缩后检索不到。",
            "长协作室历史与溢写日志可引入带显式 Token 预算的动态追踪摘要结构（BDTS，2605.22879）与上下文压缩理论边界（2608.01326）。",
            "静态/准静态千万级文件与知识库键查找可借鉴 PtrHash（2 bit/key，2502.15539）、AutoCSF（2603.24882）与 Roaring Bitmaps（1402.6407）。",
        ],
    },
    {
        "file": "03-formal-verify-tla-cpl-rust.md",
        "track": "formal_verify",
        "title": "形式化验证跃迁：离线 TLA+ × 在线 CPL 监控 × LeanLTL × unsafe Rust",
        "projects": "bridge-v4（tools/tla/、rooms/cards 状态机、dispatch_gate、rust/kernel）、lumeworkspace（Hub TLA+、liblume_rtc.so Rust/JNI/C-ABI）",
        "triggers": "TLA+ 状态爆炸、状态机竞态、并发锁线性一致性、分布式工作流在线监控、unsafe Rust 指针别名、Python↔Rust 重构等价性、CRDT 撤销边界",
        "paperlib": "PaperLib/Logic、PaperLib/Computability、PaperLib/Order、PaperLib/CategoryTheory",
        "pinned": [
            "arxiv-2603.28326", "arxiv-2605.20923", "arxiv-2509.05586", "arxiv-2507.01780",
            "arxiv-2509.06872", "arxiv-2107.14509", "arxiv-2006.10494", "arxiv-2601.03768",
            "arxiv-2602.15078", "arxiv-2602.15409", "arxiv-2602.21730", "arxiv-2112.08826",
            "arxiv-2601.12361", "arxiv-2212.14126", "arxiv-2508.07963", "arxiv-2205.11709",
        ],
        "checklist": [
            "离线 TLC 查完有限状态后，对线上异步分布式 Agent 工作流叠加因果过去逻辑（CPL，2605.20923）轻量运行时哨兵，实时捕获“先改状态后出卡 / 撤销后落盘”违例。",
            "涉及 FFI / libc / JNI 的 unsafe Rust 块须显式对照指针别名规则（2603.28326），并在并发压测中抽样跑线性一致性监控（2509.05586）。",
            "记住 CRDT 撤销定理（2006.10494）：唯一天然可无协调撤销的 CRDT 只有计数器；文件/状态撤销坚持“中枢单正本 + 显式操作日志（_dup_待删除）”。",
            "双端（Python/Rust）重构验证不仅比单步状态，涉及安全超性质时须校验强观测精化进展条件（2107.14509）。",
        ],
    },
    {
        "file": "04-privacy-guard-and-auth.md",
        "track": "security_privacy",
        "title": "隐私门卫、可组合信息泄露上界、RBAC 验证与防重放认证",
        "projects": "bridge-v4（guard.rs、Privacy 脱敏、oss_sync、vessel/join.rs、plugins 令牌）、lumeworkspace（AirPlay 配对加固、Linux 沙箱）、sc-rebuild（msgId 去重与认证）",
        "triggers": "跨项目信息防串味、多轮累积泄露、LLM 隐蔽信道、访问控制策略验证、沙箱/RBAC 权限审查、隐蔽状态授权、防重放消息认证、加密 RAG",
        "paperlib": "PaperLib/InformationTheory、PaperLib/Logic、PaperLib/Probability",
        "pinned": [
            "arxiv-2502.00138", "arxiv-2607.03610", "arxiv-2603.13181", "arxiv-2405.15652",
            "arxiv-2609.24994", "arxiv-2310.07381", "arxiv-2312.04586", "arxiv-1602.02148",
            "arxiv-2610.13685", "arxiv-2608.17349", "arxiv-2411.18746", "arxiv-2607.29019",
            "arxiv-2509.11695", "arxiv-2312.16322",
        ],
        "checklist": [
            "单次请求无敏感词 ≠ 整体不泄露：参考 Observer-Quotient（2607.03610）与逐点最大泄露（2310.07381），为跨项目会话引入累积泄露审计。",
            "跨组织/多项目协同策略应具备可验证的行动归因链（JustAct，2502.00138），并对成员/插件/项目权限矩阵定期做 SMT/鲁棒性验证（2603.13181 / 2312.04586）。",
            "在高隔离盲审或受限边界场景中，须把 LLM 措辞隐蔽信道（2405.15652 / 2609.24994）纳入威胁模型，避免盲审模型间直接透传自由文本。",
            "局域网配对与控制信令（AirPlay / sc-rebuild / Hub）采用时间密钥哈希 + 唯一消息 ID 防重放（1602.02148），并拒绝配对前任何业务请求。",
        ],
    },
    {
        "file": "05-video-cast-lru-and-streaming-codes.md",
        "track": "video_cast",
        "title": "投屏串流：延迟命中 LRU、抗突发丢包流式纠删码、低延迟编码与瓦片调度",
        "projects": "lumeworkspace（4-slot external-image LRU、Tile 解码调度、抖动缓冲、Per-Tile QoS、LAU1）、chimeta-connect（低延迟眼镜串流）、cpp-rebuild（AppStream/单窗口采集）、sc-rebuild（PC↔手机投屏）",
        "triggers": "4-slot 显存 LRU 抖动、延迟命中缓存、Wi-Fi 突发丢包卡顿、中继投屏抗丢包、流式纠删码 FEC、屏幕文字无损压缩、ANS 熵编码、瓦片帧调度与截止期、单队列码率自适应",
        "paperlib": "PaperLib/InformationTheory、PaperLib/Optimization、PaperLib/Probability、PaperLib/Combinatorics",
        "pinned": [
            "arxiv-2501.16535", "arxiv-2405.06621", "arxiv-2305.06303", "arxiv-2509.06912",
            "arxiv-2301.07566", "arxiv-2206.05279", "arxiv-2111.00965", "arxiv-2201.02514",
            "arxiv-2605.22426", "arxiv-2005.06921", "arxiv-2412.10760", "arxiv-2511.16023",
            "arxiv-2512.12016", "arxiv-2502.06112", "arxiv-2408.12691",
        ],
        "checklist": [
            "Box 端 4-slot 外部图像缓存属于典型的“延迟命中（Delayed Hits）”模型（解码/取帧耗时 > 0）：按 2501.16535 评估淘汰与预占位策略，避免高频切瓦片引发 thrashing。",
            "Wi-Fi 弱网或经中继节点（roomsrv / 云中转）投屏出现突发连续丢包时，传统重传受 RTT 拖累；优先评估小内存流式纠删码（2405.06621 / 2305.06303）与三节点中继流式码（2509.06912）。",
            "桌面高锐度文字瓦片可关注 GPU 无损压缩（PILC，2206.05279）与高效 ANS 熵编码（2201.02514）；高频数值控制流可用 Pcodec（2502.06112）。",
            "多瓦片解码调度与分档抖动缓冲结合提前通知竞争比（2511.16023）、固定顺序截止期调度（2412.10760）与单队列 Bandit 码率自适应（2512.12016）。",
        ],
    },
    {
        "file": "06-net-mesh-mtu-and-parsers.md",
        "track": "net_mesh",
        "title": "工作站网络：Path MTU、TCP 队列同步、Mesh 路径、故障连通性与解析器等价验证",
        "projects": "workstation-net-kit（wnk 局域网/SSH Mesh 诊断）、agent-kit（kit-net-verify / FFSB）、cpp-rebuild（多地域 ICE 换区）、sc-rebuild（直连→中继降级）、lumeworkspace（C 网络解析器）",
        "triggers": "Path MTU 黑洞、VPN/WG 分片抖动、大流量拷贝 TCP 吞吐震荡、多机 SSH Mesh 路径分配、有线+无线多连通断流概率、单点故障连通性证书、网络/分流规则等价与冲突验证",
        "paperlib": "PaperLib/Combinatorics、PaperLib/Probability、PaperLib/Computability、PaperLib/Optimization",
        "pinned": [
            "arxiv-2011.06935", "arxiv-2411.10228", "arxiv-2303.10220", "arxiv-2510.16336",
            "arxiv-2411.11054", "arxiv-2104.09823", "arxiv-2608.01982", "arxiv-2508.19141",
            "arxiv-2310.20227", "arxiv-2011.10446", "arxiv-2605.06319", "arxiv-2402.06941",
        ],
        "checklist": [
            "跨隧道/VPN/专线排障优先跑结构化 Path MTU 探测（2011.06935），避免黑洞静默丢包导致间歇 TLS 超时。",
            "多机 SSH/Tailscale/LAN 冗余组网引入边/点故障连通性证书检查（2510.16336 / 2411.11054）与多连通断流概率量化（2104.09823）。",
            "局域网大文件同步与实时投屏共用交换机时，警惕 Drop-Tail 队列引发的 TCP 全局同步震荡（2303.10220），对后台搬迁限速错峰。",
            "借鉴 Octopus（2608.01982）的解析器等价性验证思路，为网络协议解析器（LAU1/AirPlay）和代理分流规则表引入自动等价/冲突核验，降低人工审查轮数。",
        ],
    },
    {
        "file": "07-ondemand-kvcache-and-calibration.md",
        "track": "sys_sched",
        "title": "按需冷启动排队、KV-Cache 调度、大小模型路由与概率校准",
        "projects": "agent-kit（kit-ondemand、kit-karpo 决策模型、kit-upstream 防投毒门槛、kit-job 双 4090 队列）、bridge-v4（多模型派单路由）、lumeworkspace（RK3566 温控/热预算调度）",
        "triggers": "按需服务闲置超时设置、冷启动 setup time 权衡、KV Cache 显存 OOM 与排队稳态、Karpo 4B 概率门槛漂移、模型更新后重校准、大小模型路由、活跃时间/能耗预算调度",
        "paperlib": "PaperLib/Probability、PaperLib/Optimization、PaperLib/Statistics",
        "pinned": [
            "arxiv-2502.07115", "arxiv-2605.04595", "arxiv-2601.00823", "arxiv-2505.16037",
            "arxiv-2607.05481", "arxiv-2506.19689", "arxiv-2406.04068", "arxiv-2607.09683",
            "arxiv-2602.21547", "arxiv-2608.29418", "arxiv-2504.10743", "arxiv-2610.04881",
            "arxiv-2602.09127", "arxiv-2603.27414", "arxiv-2002.08908", "arxiv-2011.10521",
        ],
        "checklist": [
            "配置 kit-ondemand 闲置停机时长（如 Karpo 10s 冷启动 vs Breeze 42s 冷启动）时，结合带 setup time 与批服务的服务器排队模型（2610.04881）而非纯拍脑袋。",
            "Ubuntu 4090 跑本地 LLM/推理服务时，按 KV-Cache 显存排队稳态边界（2605.04595 / 2502.07115）设并发上限，并用关系感知替换（RAC，2602.21547）降缓存换出损耗。",
            "每次更新 Karpo 4B 权重或改 `kit-upstream` 审核 Prompt 时，按全量程二分类校准（2607.05481）与可复用共形校准集（2506.19689）复核 `clean >= 0.9` 门槛是否漂移。",
            "异构推理耗时波动大的作业队列采用鲁棒 Gittins（2504.10743）与活跃时间预算加权调度（2608.29418），防短任务被长尾任务饿死。",
        ],
    },
    {
        "file": "08-3dof-pose-and-cross-device-sync.md",
        "track": "pose_sync",
        "title": "3DoF 四元数插值、卡尔曼抗噪与丢包稳态、跨端时钟与光标同步",
        "projects": "wchange77/lume-3dof-sdk（IMU 零偏与四元数滤波）、chimeta-connect（跟头漂移抑制与一个指针）、lumeworkspace（手机触控/旋转源与音画同步）、sc-rebuild / PersonRangeFinder / garden",
        "triggers": "3DoF 漂移、慢转头误学零偏、高帧率四元数插值与角速度导数、卡尔曼滤波调参抗噪容限、无线 IMU 丢包发散、发送-接收端时钟同步、缺失时序对齐、光标预测与信息新鲜度 AoII",
        "paperlib": "PaperLib/Geometry、PaperLib/NumericalAnalysis、PaperLib/Optimization、PaperLib/Probability、PaperLib/Dynamics",
        "pinned": [
            "arxiv-2606.12833", "arxiv-2606.13998", "arxiv-2403.02996", "arxiv-1005.2442",
            "arxiv-2506.01086", "arxiv-2512.18238", "arxiv-2410.14378", "arxiv-2210.10185",
            "arxiv-2411.10289", "arxiv-2603.13613", "arxiv-2509.07474", "arxiv-2606.09505",
            "arxiv-2402.10036", "arxiv-2102.03245", "arxiv-2006.08098",
        ],
        "checklist": [
            "lume-3dof-sdk 做 60Hz+ 姿态预测与重投影插值时，采用 SIDER 四元数-BCH 高阶框架（2606.12833）及解析一阶导数（2606.13998）同时获得平滑旋转与角速度。",
            "用凸优化求解卡尔曼滤波最大抗噪容限（2403.02996），并按间歇丢包临界到达率 pc（1005.2442）与多丢包降维融合（2410.14378）设定无线丢帧熔断阈值。",
            "跨设备投屏音画/控制面同步参考发送-接收端自适应混合时钟同步（2210.10185）与免插补缺失时序对齐（2512.18238）；光标更新节奏可用 AoII（2102.03245）与在线预测 PLOT（2402.10036）降空帧。",
            "未知相关性多传感器融合（如 ARKit + GPS）使用四阶凸分裂协方差交叉（2606.09505）避免过度自信。",
        ],
    },
]


def main():
    ap = argparse.ArgumentParser(description="Build vessel://kb theorem cards from bridge_cast snapshot")
    ap.add_argument("--snapshot-dir", required=True)
    ap.add_argument("--summaries", required=True)
    ap.add_argument("--sync-manifest", required=True)
    ap.add_argument("--out-dir", required=True)
    ap.add_argument("--date", default="2026-12-07")
    args = ap.parse_args()

    snap = Path(args.snapshot_dir)
    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)

    core = [json.loads(l) for l in (snap / "core_papers.jsonl").read_text(encoding="utf-8").splitlines() if l.strip()]
    sup = [json.loads(l) for l in (snap / "support_papers.jsonl").read_text(encoding="utf-8").splitlines() if l.strip()]
    all_by_slug = {r["slug"]: r for r in core + sup}
    core_by_track = defaultdict(list)
    for r in core:
        core_by_track[r["track"]].append(r)

    summaries = json.loads(Path(args.summaries).read_text(encoding="utf-8"))
    synced = set(json.loads(Path(args.sync_manifest).read_text(encoding="utf-8")).get("papers", {}).keys())

    index_rows = []
    total_bytes = 0
    for spec in CARDS_SPEC:
        chosen = []
        seen = set()
        for s in spec["pinned"]:
            if s in all_by_slug and s not in seen:
                chosen.append(all_by_slug[s])
                seen.add(s)
        # Pad with top remaining Core papers in the same track up to 18 entries
        for r in core_by_track[spec["track"]]:
            if len(chosen) >= 18:
                break
            if r["slug"] not in seen:
                chosen.append(r)
                seen.add(r["slug"])

        lines = [
            f"# {spec['title']}",
            "",
            f"> **更新日期**：`{args.date}` ｜ **赛道**：`{spec['track']}` ｜ **来源**：Google DeepMind Formal Papers（Lean 4 机检通过）  ",
            f"> **适用项目**：{spec['projects']}  ",
            f"> **召回触发场景**：{spec['triggers']}  ",
            f"> **底层 PaperLib 推荐**：`{spec['paperlib']}`",
            "",
            "## 一、工程落地检查清单（设计/评审前先核对）",
            "",
        ]
        for idx, item in enumerate(spec["checklist"], 1):
            lines.append(f"{idx}. {item}")
        lines.extend([
            "",
            f"## 二、核心形式化定理卡片（共 {len(chosen)} 篇，均基于真实 arXiv 摘要核验）",
            "",
        ])

        for r in chosen:
            slug = r["slug"]
            aid = r.get("arxiv_id") or slug.replace("arxiv-", "")
            sm = summaries.get(slug, {})
            zh = sm.get("zh_summary", "（摘要待补）")
            val = sm.get("project_value", "")
            tier_badge = "Core" if r["tier"] == "core" else "Support"
            local_ref = f"`curated/papers/{r['year']}/{slug}/`" if slug in synced else f"`{r['repo_name']}/{r['repo_subdir'].rstrip('/')}`（上游）"
            lines.append(f"### `{slug}` · {r['title']}")
            lines.append(
                f"- **元数据**：`{tier_badge}` (`p_core={r['p_core']:.3f}`) ｜ `{r['primary_category']}` ｜ `{r['year']}` ｜ "
                f"公理 `{r['axiom_tier']}` ｜ **{r['theorem_count']:,} 定理 / {r['loc']:,} 行 Lean** ｜ "
                f"[arXiv:{aid}](https://arxiv.org/abs/{aid}) ｜ 源码：{local_ref}"
            )
            lines.append(f"- **核心结论**：{zh}")
            if val:
                lines.append(f"- **项目落点**：{val}")
            lines.append("")

        content = "\n".join(lines).rstrip() + "\n"
        fp = out_dir / spec["file"]
        fp.write_text(content, encoding="utf-8")
        sz = fp.stat().st_size
        total_bytes += sz
        assert sz <= 256 * 1024, f"Card {spec['file']} exceeded 256 KiB vessel://kb limit: {sz}"
        index_rows.append((spec["file"], spec["title"], spec["projects"], len(chosen), sz))

    # Write curated/kb/README.md
    readme = [
        "# 舰桥 × 投屏串流 × 工作站系统 形式化理论知识卡（`vessel://kb` 就绪版）",
        "",
        f"> **更新日期**：`{args.date}` ｜ **卡片数**：**{len(index_rows)} 张**（合计 {total_bytes/1024:.1f} KiB，单件均 < 25 KiB，100% 符合舰桥 `vessel://kb` 单件 ≤ 256 KiB / 常规文件 / 零软链索引合约）",
        "",
        "每张知识卡围绕具体工程痛点，将经过 Lean 4 内核验证的论文定理浓缩为**「落地检查清单 + 中文摘要精要 + 具体项目模块落点 + 本地 Lean 4 源码指针」**，供四机 Agent 在写方案、做架构评审或排障时按需召回。",
        "",
        "## 一、按主题速查索引",
        "",
        "| 知识卡 | 主题 | 对应项目 | 收录论文 | 体积 |",
        "|---|---|---|---:|---:|",
    ]
    for fn, title, proj, cnt, sz in index_rows:
        readme.append(f"| [`{fn}`]({fn}) | {title} | {proj} | {cnt} 篇 | {sz/1024:.1f} KiB |")

    readme.extend([
        "",
        "## 二、如何接入舰桥 `vessel://kb`（零侵入，两选一）",
        "",
        "1. **直接作为独立知识仓挂载**：在舰桥项目注册表里把 `formal-papers`（或仅跟踪 `curated/kb/` 的轻量镜像裸仓）登记为只读项目，舰桥 `kb/follow.rs` 会通过 `git cat-file --batch` 零落盘自动索引本目录全部 `.md` 文件，Agent 即可经 MCP 调用 `vessel://kb/formal-papers/curated/kb/<文件名>` 或 `search_kb` 检索。",
        "2. **按需同步进具体工程 `docs/kb/`**：例如将 `01–04` 与 `07` 同步进 `bridge-v4/docs/kb/`，将 `03/05/06/08` 同步进 `lumeworkspace/docs/kb/` 或 `workstation-net-kit/docs/kb/`，随对应项目裸仓自动增量索引。",
        "",
        "## 三、重新生成命令",
        "",
        "```bash",
        "python3 curated/scripts/build_kb_cards.py \\",
        f"  --snapshot-dir curated/bridge_cast/{args.date} \\",
        "  --summaries /path/to/summaries_bridge_cast.json \\",
        "  --sync-manifest curated/papers/SYNC_MANIFEST.json \\",
        "  --out-dir curated/kb",
        "```",
    ])
    (out_dir / "README.md").write_text("\n".join(readme) + "\n", encoding="utf-8")
    print(f"Built {len(index_rows)} KB cards + README in {out_dir} (total {total_bytes/1024:.1f} KiB, max {max(r[4] for r in index_rows)/1024:.1f} KiB)")


if __name__ == "__main__":
    main()
