#!/usr/bin/env python3
"""Bridge, Multi-Agent Systems, Casting/Streaming & Workstation Network Curated Paper Pipeline
for google-deepmind/formal-papers.

Second curation engine alongside the XR/AR Glasses suite (curated/scripts/update_curated.py).
Covers:
  - Bridge v4 / agent-kit: multi-agent collaboration, cross-family blind review, minimal oversight,
    AGENTS.md context curation, hierarchical memory & KB indexing, privacy/info-flow guards,
    TLA+/LTL/CPL formal & runtime verification, unsafe Rust/parser verification, on-demand LLM
    cold-start & KV-cache scheduling, routing & calibration.
  - Casting / Streaming / Workstation Network / 3DoF projects (lumeworkspace, chimeta-connect,
    cpp-rebuild, sc-rebuild, workstation-net-kit, lume-3dof-sdk): low-latency video/screen/entropy/FEC
    coding, delayed-hits LRU caching, real-time tile/frame scheduling, pacing & jitter buffers,
    Path MTU / TCP / mesh routing / failover, replay-safe auth, 3DoF quaternion/Kalman & sync.
"""

import argparse
import datetime as dt
import importlib.machinery
import importlib.util
import json
import os
import re
import time
import urllib.error
import urllib.request
from collections import Counter, defaultdict
from pathlib import Path

BASE_DATA_URL = "https://google-deepmind.github.io/formal-papers/data"
DEFAULT_KARPO_URL = os.environ.get("KIT_KEV_URL", "http://192.168.1.105:8009").rstrip("/")
DEFAULT_CHECKPOINT = "/home/data_1/store/models/karpo-decision-4B"
DEFAULT_KIT_KARPO = "/home/zsyy/work/agent-kit/bin/kit-karpo"

TIER_A_CATS = {
    "cs.MA", "cs.DC", "cs.LO", "cs.CR", "cs.PL", "cs.DB", "cs.IR", "cs.NI", "cs.PF", "cs.SE", "cs.HC",
    "cs.AI", "cs.CL", "cs.GT", "cs.FL", "cs.GR", "cs.SD", "eess.IV", "eess.AS",
}

BROAD_RX = re.compile(
    r"\b(?:"
    # Multi-agent, LLM orchestration, governance, voting, oversight
    r"agent|agents|agentic|llm|llms|large language|multi-agent|collaborat\w*|peer review|blind review|condorcet|"
    r"social choice|mechanism design|incentive\w*|collusion|sycophancy|oversight|delegat\w*|takeover|"
    r"voting|committee|goodhart|persuasion|prompt\w*|reasoning model\w*|llm routing|alignment|"
    # Context, memory, KB, search, indexing, hashing, sketches
    r"always-loaded|context\w*|hierarchical memory|trace structure\w*|knowledge base\w*|knowledge evolution|"
    r"retrieval|rag|view maintenance|incremental|indexing|search tree\w*|range quer\w*|hash table\w*|perfect hash\w*|"
    r"roaring bitmap\w*|bloom filter\w*|sketch\w*|suffix\w*|prefix|string matching|product quantization|anns|"
    r"deduplicat\w*|snapshot\w*|versioning|regex|regular expression\w*|"
    # Formal verification, state machines, concurrency, Rust, parsers, CRDT
    r"model[- ]check\w*|temporal logic\w*|ltl|ctl|tla|automata|automaton|state machine\w*|transition system\w*|bisimul\w*|"
    r"linearizab\w*|concurren\w*|lock-free|wait-free|deadlock\w*|consensus|byzantine|\w*bft|quorum\w*|smr|raft|paxos|"
    r"crdt\w*|undoable|logical clock\w*|unsafe rust|pointer-aliasing|formal verif\w*|proof automation|lean|cslib|"
    r"certificat\w*|observational refinement|forward simulation|packet parser\w*|p4|fuzz\w*|sandbox\w*|"
    # Security, privacy, info flow, access control, auth
    r"information flow|noninterference|access control|capability|authoriz\w*|authenticat\w*|"
    r"privacy|leakage|covert channel\w*|watermark\w*|sanitiz\w*|audit\w*|provenance|replay[- ]attack\w*|merkle|signature\w*|"
    # Video casting, streaming, caching, scheduling, queueing, pacing, jitter, compression, network
    r"video|stream\w*|codec\w*|bitrate\w*|jitter|pacing|congestion|qos|packet\w*|mtu|mesh|routing|"
    r"multi-connectivity|outage|failover|drop-tail|tcp|quic|webrtc|airplay|wireless|relay\w*|medium access|"
    r"bandwidth|latency|buffer\w*|display|compositor|frame\w*|rendering|screen\w*|cursor|"
    r"desktop|remote control|mirroring|clipboard|encoder\w*|decoder\w*|transcod\w*|multicast|"
    r"tunnel\w*|firewall\w*|dns|tls|ssh|rtp|rtsp|rtmp|flow control|rate control|erasure cod\w*|polar cod\w*|"
    r"cach\w*|delayed hit\w*|lru|evict\w*|paging|lossless compression|lossy compression|entropy encod\w*|"
    r"image compression|semantic compression|pcodec|super-resolution|denoising|"
    r"schedul\w*|queue\w*|queuing|load balanc\w*|dispatch\w*|setup time\w*|cold start|kv[- ]cache|"
    r"deadline\w*|real-time|realtime|throughput|overload|gittins|event-triggered|rate adaptation|"
    r"active-time budget|minimum-energy|heterogeneous dag|multitask\w*|preempt\w*|workflow\w*|pipeline\w*|"
    # Calibration, decision models, uncertainty
    r"calibrat\w*|conformal|uncertainty|out-of-distribution|epistemic|prediction-powered|"
    # 3DoF, pose, sync, tracking, time-series alignment, audio
    r"quaternion\w*|sider|kalman|intermittent observation\w*|covariance intersection|time series alignment|"
    r"age of incorrect|online tracking|residual learning|bearing-only|pose estimation|synchroniz\w*|"
    r"beamform\w*|wiener filter\w*|direction[- ]of[- ]arrival|acoustic|spatial audio"
    r")\b",
    re.I,
)

TRACK_ORDER = [
    "agent_collab",
    "context_kb",
    "formal_verify",
    "security_privacy",
    "video_cast",
    "net_mesh",
    "sys_sched",
    "pose_sync",
]

TRACK_META = {
    "agent_collab": (
        "多 Agent 协作、跨家盲审与人机治理",
        "舰桥协作室收敛理论、依赖图着色并行协作、跨家盲审破除谄媚、最小充分监督（金卡治理）、人类随机接管、拜占庭容错与投票共识",
    ),
    "context_kb": (
        "上下文编排、分层记忆、知识库与检索索引",
        "AGENTS.md 常驻规则容量选品、分层记忆与轨迹压缩（BDTS）、随 Git 增量知识库、RAG 检索、完美哈希（PtrHash）/位图/草图与文件索引",
    ),
    "formal_verify": (
        "形式化验证、状态机、并发与安全 Rust/解析器",
        "TLA+/LTL/LeanLTL/CSLib、分布式 Agent 工作流因果运行时验证（CPL）、线性一致性监控、unsafe Rust 别名核验、数据包解析器等价性、CRDT 与观测精化",
    ),
    "security_privacy": (
        "隐私门卫、信息流隔离、访问控制与防重放认证",
        "跨项目/跨组织可审计策略（JustAct）、多轮可组合信息泄露上界、隐蔽状态授权、LLM 隐蔽信道与水印、隐私 RAG、防重放认证与脱敏签名",
    ),
    "video_cast": (
        "投屏串流、低延迟编解码、延迟命中缓存与瓦片调度",
        "LumeWorkspace/Chimeta-Connect/cpp-rebuild/sc-rebuild：低延迟图传与无损/熵/FEC 编解码、延迟命中 LRU（4-slot 显存槽）、瓦片/帧截止期调度、抖动缓冲与码率自适应",
    ),
    "net_mesh": (
        "网络传输、Path MTU、拥塞控制与 Mesh 路由",
        "Workstation-Net-Kit/中继隧道/多地域 ICE：Path MTU 探测、TCP 队列同步、无线/边缘 Mesh 路径分配、多连通断流概率、故障连通性证书与规则等价验证",
    ),
    "sys_sched": (
        "按需冷启动、KV-Cache 推理调度与算力/路由编排",
        "kit-ondemand/kit-job/kit-karpo：带冷启动耗时（setup time）的批服务能效权衡、KV 显存约束 LLM 排队、多机负载均衡、大小模型路由与分类器概率校准",
    ),
    "pose_sync": (
        "3DoF 姿态滤波、跨端同步与低延迟输入预测",
        "Lume-3DoF-SDK/眼镜投屏跟头/手机控制面：四元数 BCH 高阶球面插值、卡尔曼抗噪容限与丢包临界点、流形/可微滤波、缺失时序对齐、光标在线预测与信息新鲜度 AoII",
    ),
}

QUESTIONS = {
    "relevance": {
        "type": "choice",
        "instructions": (
            "Evaluate this formalized paper for an engineering team building two tightly connected open-source ecosystems: "
            "(1) Bridge / Agent-Kit: a multi-agent coding orchestration & governance platform (parallel agent collaboration rooms, "
            "cross-provider blind peer review, minimal human approval cards, AGENTS.md context curation, hierarchical memory & Git KB/search, "
            "privacy & information-flow guards, TLA+/LTL/runtime verification, unsafe Rust/concurrency verification, on-demand LLM cold-start & KV-cache scheduling, "
            "LLM routing & classifier calibration); "
            "(2) Low-latency screen casting, spatial multi-tile desktop streaming, remote desktop, workstation networking & 3DoF XR casting "
            "(LumeWorkspace, Chimeta-Connect, Workstation-Net-Kit, Lume-3DoF-SDK: video/screen/lossless/entropy/FEC coding, delayed-hits LRU caching, "
            "real-time tile/frame deadline scheduling, pacing & jitter buffers, Path MTU/TCP/mesh routing/failover, packet parser & replay-safe auth, "
            "3DoF quaternion/Kalman filtering, cursor prediction & time-series sync). Pick the relevance tier."
        ),
        "criteria": {
            "core": (
                "Directly applicable as a theoretical cornerstone, algorithm, or verification foundation for Bridge/Agent-Kit OR casting/streaming/networked workstation/3DoF projects: "
                "multi-agent collaboration/convergence/parallelism, sycophancy/oversight/human takeover/blind review/consensus/BFT, "
                "AGENTS.md/context curation, hierarchical agent memory, trace compression, KB/RAG/fast hashing/bitmap/SIMD indexing, "
                "TLA+/LTL/CPL runtime verification, linearizability, observational refinement, unsafe Rust/parser verification, CRDT/undo/logical clocks, "
                "information-flow/leakage bounds, access control policy verification, auditable agent policies, LLM covert channels, replay-safe auth, "
                "video/screen/lossless/ANS/polar/erasure/numeric coding, delayed-hits caching/LRU, real-time/deadline/DAG/energy/KV-cache/setup-time scheduling, "
                "bandit rate adaptation, Path MTU/TCP congestion/mesh path assignment/multi-connectivity/fault connectivity certificates, "
                "LLM routing, classifier calibration/conformal reuse, 3DoF quaternion interpolation, Kalman robustness/packet-loss stability, AoII/cursor tracking, time-series alignment."
            ),
            "support": (
                "Useful foundational math, logic, distributed computing, security/crypto, queueing/scheduling, networking, database, calibration, "
                "information theory, or filtering/control building block supporting multi-agent systems, formal verification, streaming/casting, or networked systems."
            ),
            "irrelevant": (
                "Unrelated pure math (number theory, algebraic geometry, knot theory, abstract algebra, pure topology, pure combinatorics without CS/systems link), "
                "quantum/astrophysics/HEP/condensed-matter/fluid physics, biology/medicine/genomics, financial markets/options/economics/ride-hailing/power-grid "
                "with no direct link to Bridge multi-agent systems, formal verification, security, casting/streaming, or networked workstations."
            ),
        },
    },
    "track": {
        "type": "choice",
        "instructions": "Pick the single closest domain track among the 8 Bridge + Casting/Streaming/Workstation tracks.",
        "criteria": {
            "agent_collab": "Multi-agent collaboration/convergence, parallel agent edits, peer/blind review, sycophancy mitigation, minimal human oversight, human-AI takeover, voting/social choice, BFT/consensus.",
            "context_kb": "Always-loaded context/AGENTS.md curation, prompt complexity, hierarchical agent memory, trace structures (BDTS), KB evolution, RAG/retrieval, hashing/bitmaps/sketches/string & vector indexing.",
            "formal_verify": "TLA+/LTL/LeanLTL/CSLib, runtime verification (CPL), model checking, linearizability monitoring, observational refinement, unsafe Rust/C++/parser verification, CRDT/undoability, logical clocks, agentic proof automation.",
            "security_privacy": "Information-flow/observer-quotient leakage bounds, auditable multi-agent policies (JustAct), access control verification, hidden-state auth, LLM covert channels/watermarking, encrypted RAG/LDP/DP, replay-resistant auth/signatures/audit logs.",
            "video_cast": "Video/screen/image/lossless/ANS/polar/erasure/numeric coding, delayed-hits caching/LRU, real-time frame/tile deadline scheduling, jitter buffers/pacing, rate adaptation, compositor/rendering/streaming compression.",
            "net_mesh": "Path MTU discovery, TCP congestion/Drop-Tail synchronization, wireless/edge mesh routing & path assignment, multi-connectivity/outage, fault connectivity certificates, medium access, relay/tunnel/firewall/P4 parser equivalence.",
            "sys_sched": "Server farms with setup times/cold start/batching, KV-cache LLM inference scheduling & queueing, heterogeneous load balancing/DAG scheduling, energy/active-time budgets, robust Gittins, LLM routing, classifier calibration & conformal prediction.",
            "pose_sync": "3DoF/6DoF quaternion/BCH interpolation (SIDER), Kalman robustness margins & intermittent packet-loss stability, geometric/differentiable Kalman filters, outlier-robust tracking, cursor/target online prediction, AoII freshness, time-series alignment, distributed audio beamforming.",
        },
    },
}

PAPERLIB_BRIDGE_CAST_MAP = [
    ("Logic", "逻辑学", 630, "核心", "模态/认知/时序逻辑、跨组织策略推理与规则冲突消解（guard.rs / JustAct / CPL）"),
    ("Computability", "可计算性理论", 1523, "核心", "自动机、形式语言、协议/解析器可判定性与 Runtime/编译器语义基础"),
    ("Order", "序理论", 858, "核心", "偏序、格理论（Lattice）、单调性、CRDT 与 Git 祖先链/状态机收敛基础"),
    ("Probability", "概率论", 7808, "核心", "排队论、集中不等式（校准/共形预测）、随机调度、丢包滤波与断流概率"),
    ("InformationTheory", "信息论", 1789, "核心", "率失真、熵编码（ANS/极化码/无损图传）、信息泄露上界与隐蔽信道容量"),
    ("Optimization", "优化理论", 3446, "核心", "容量选品（AGENTS.md）、DAG/能耗/截止期调度、凸优化滤波容限与流形优化"),
    ("Data", "基础数据结构", 201, "高相关", "哈希、树、图、位图与索引结构的形式化正确性基石（files.db / vessel://kb）"),
    ("CategoryTheory", "范畴论", 1218, "高相关", "组合式系统精化、观测等价、效应系统与模块化合约抽象"),
    ("Statistics", "统计学", 1227, "高相关", "分类器全量程校准、共形预测复用、重尾打分与外点鲁棒估计"),
    ("Combinatorics", "组合数学", 8540, "高相关", "依赖图着色（并行 Agent 协作）、故障连通性证书、编码缓存与投票社会选择"),
    ("Geometry", "几何学", 5079, "支撑", "SO(3)/SE(3)/四元数球面插值、空间瓦片几何与测距定位几何"),
    ("LinearAlgebra", "线性代数", 1902, "支撑", "SVD/低秩压缩、协方差交叉融合与信号滤波矩阵算子"),
    ("Dynamics", "动力系统", 2772, "支撑", "AI 谄媚回声阱动力学、多智能体演化博弈与 3DoF 姿态稳定控制"),
    ("Analysis", "分析学", 18941, "支撑", "傅里叶/信号处理、随机微分方程与压缩/滤波误差界分析"),
    ("NumericalAnalysis", "数值分析", 2218, "支撑", "浮点误差界、数值稳定迭代求解与滤波精修"),
    ("ModelTheory", "模型论", 672, "支撑", "规格可满足性、约束求解与形式化语义模型基础"),
]


def fetch_remote_catalog():
    req = urllib.request.Request(f"{BASE_DATA_URL}/manifest.json", headers={"User-Agent": "formal-papers-bridge-cast/1.0"})
    with urllib.request.urlopen(req, timeout=60) as r:
        manifest = json.loads(r.read().decode("utf-8"))
    n_shards = int(manifest["buckets"]["catalog_shards"])
    records = []
    for i in range(n_shards):
        url = f"{BASE_DATA_URL}/catalog/c_{i}.json"
        sreq = urllib.request.Request(url, headers={"User-Agent": "formal-papers-bridge-cast/1.0"})
        with urllib.request.urlopen(sreq, timeout=60) as sr:
            records.extend(json.loads(sr.read().decode("utf-8")))
    return manifest, records


def load_local_catalog(path):
    records = [json.loads(line) for line in Path(path).read_text(encoding="utf-8").splitlines() if line.strip()]
    manifest = {
        "built_at": "2026-12-06T09:29:09Z",
        "pinned_tag": "v4.36.0",
        "toolchain": "leanprover/lean4:v4.36.0",
        "paper_count": len(records),
    }
    return manifest, records


def prefilter_candidates(records):
    cands = []
    for r in records:
        in_a = r["primary_category"] in TIER_A_CATS
        in_b = bool(BROAD_RX.search(r["title"]))
        if in_a or in_b:
            cands.append((r, "A" if in_a else "B"))
    return cands


def make_http_scorer(karpo_url, timeout=90):
    opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))

    def score_one(state):
        body = json.dumps({"state": state, "questions": QUESTIONS}).encode("utf-8")
        last_err = None
        for attempt in range(2):
            try:
                req = urllib.request.Request(
                    f"{karpo_url}/v1/systemone",
                    data=body,
                    headers={"Content-Type": "application/json"},
                )
                with opener.open(req, timeout=timeout) as resp:
                    return json.loads(resp.read().decode("utf-8"))
            except (urllib.error.URLError, OSError, TimeoutError) as e:
                last_err = e
                if attempt == 0:
                    time.sleep(2)
        raise RuntimeError(f"Karpo HTTP call failed ({karpo_url}): {last_err}")

    return score_one


def make_local_cuda_scorer(checkpoint, kit_karpo_path):
    os.environ.setdefault("HF_HUB_OFFLINE", "1")
    spec = importlib.util.spec_from_loader(
        "kit_karpo",
        importlib.machinery.SourceFileLoader("kit_karpo", kit_karpo_path),
    )
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    decide_fn, info = mod.load_engine(checkpoint, device="cuda")
    print(f"Loaded local Karpo engine: {info}", flush=True)

    def score_one(state):
        return decide_fn({"state": state, "questions": QUESTIONS})

    return score_one


def paper_links(r, synced_set, papers_rel="../../../papers"):
    slug = r["slug"]
    repo = r["repo_name"]
    sub = r["repo_subdir"].rstrip("/")
    gh_url = f"https://github.com/google-deepmind/{repo}/tree/main/{sub}"
    site_url = f"https://google-deepmind.github.io/formal-papers/#/paper/{slug}"
    parts = [f"[官网]({site_url})", f"[上游源码]({gh_url})"]
    if slug.startswith("arxiv-"):
        aid = r["arxiv_id"]
        parts.insert(0, f"[arXiv](https://arxiv.org/abs/{aid})")
    if slug in synced_set:
        parts.append(f"[本仓源码]({papers_rel}/{r['year']}/{slug}/)")
    return " · ".join(parts)


def escape_md(s):
    return s.replace("|", "\\|").replace("\n", " ").strip()


def write_tsv(path, rows):
    cols = [
        "slug", "tier", "track", "p_core", "p_support", "p_irrelevant", "track_prob",
        "primary_category", "year", "repo_name", "repo_subdir",
        "theorem_count", "loc", "lean_files", "axiom_tier", "title",
    ]
    with Path(path).open("w", encoding="utf-8") as f:
        f.write("\t".join(cols) + "\n")
        for r in rows:
            vals = [str(r.get(c, "")).replace("\t", " ").replace("\n", " ") for c in cols]
            f.write("\t".join(vals) + "\n")


def write_jsonl(path, rows):
    with Path(path).open("w", encoding="utf-8") as f:
        for r in rows:
            f.write(json.dumps(r, ensure_ascii=False) + "\n")


def build_outputs(repo_root, date_str, manifest, records, scores_by_slug, scorer_label, core_threshold=0.15):
    curated_dir = Path(repo_root) / "curated"
    suite_dir = curated_dir / "bridge_cast"
    snap_dir = suite_dir / date_str
    track_dir = snap_dir / "by_track"
    track_dir.mkdir(parents=True, exist_ok=True)

    papers_root = curated_dir / "papers"
    synced_set = set()
    if papers_root.exists():
        for year_d in papers_root.iterdir():
            if year_d.is_dir():
                for p_d in year_d.iterdir():
                    if p_d.is_dir():
                        synced_set.add(p_d.name)

    prev_dates = sorted(
        d.name for d in suite_dir.iterdir()
        if d.is_dir() and re.fullmatch(r"\d{4}-\d{2}-\d{2}", d.name) and d.name < date_str
    )
    prev_core_slugs, prev_sup_slugs = set(), set()
    prev_date = prev_dates[-1] if prev_dates else None
    if prev_date:
        pc = suite_dir / prev_date / "core_papers.jsonl"
        ps = suite_dir / prev_date / "support_papers.jsonl"
        if pc.exists():
            prev_core_slugs = {json.loads(l)["slug"] for l in pc.read_text(encoding="utf-8").splitlines() if l.strip()}
        if ps.exists():
            prev_sup_slugs = {json.loads(l)["slug"] for l in ps.read_text(encoding="utf-8").splitlines() if l.strip()}

    rec_by_slug = {r["slug"]: r for r in records}
    core_rows, support_rows = [], []
    irrelevant_count = 0

    for slug, sc in scores_by_slug.items():
        if slug not in rec_by_slug:
            continue
        r = rec_by_slug[slug]
        raw_tier = sc["tier"]
        eff_tier = "core" if (raw_tier == "core" or (raw_tier == "support" and sc["p_core"] >= core_threshold)) else raw_tier
        merged = {
            **r,
            "tier": eff_tier,
            "karpo_raw_tier": raw_tier,
            "track": sc["track"],
            "p_core": sc["p_core"],
            "p_support": sc["p_support"],
            "p_irrelevant": sc["p_irrelevant"],
            "rel_conf": sc.get("rel_conf", 0.0),
            "track_prob": sc.get("track_prob", 0.0),
            "scored_at": sc.get("scored_at", date_str),
        }
        if eff_tier == "core":
            core_rows.append(merged)
        elif eff_tier == "support":
            support_rows.append(merged)
        else:
            irrelevant_count += 1

    core_rows.sort(key=lambda x: (-x["p_core"], -x["year"], x["slug"]))
    support_rows.sort(key=lambda x: (-x["p_support"], -x["p_core"], -x["year"], x["slug"]))

    write_jsonl(snap_dir / "core_papers.jsonl", core_rows)
    write_tsv(snap_dir / "core_papers.tsv", core_rows)
    write_jsonl(snap_dir / "support_papers.jsonl", support_rows)
    write_tsv(snap_dir / "support_papers.tsv", support_rows)

    new_core = [r for r in core_rows if r["slug"] not in prev_core_slugs] if prev_date else core_rows
    new_sup = [r for r in support_rows if r["slug"] not in prev_sup_slugs] if prev_date else support_rows
    synced_core_in_suite = sum(1 for r in core_rows if r["slug"] in synced_set)

    by_track_core = defaultdict(list)
    by_track_sup = defaultdict(list)
    for r in core_rows:
        by_track_core[r["track"]].append(r)
    for r in support_rows:
        by_track_sup[r["track"]].append(r)

    for trk in TRACK_ORDER:
        zh_name, desc = TRACK_META[trk]
        c_list = by_track_core[trk]
        s_list = by_track_sup[trk]
        md = [
            f"# {zh_name}（`{trk}`）",
            "",
            f"- **快照日期**：`{date_str}`",
            f"- **覆盖范围**：{desc}",
            f"- **收录数量**：核心直接相关 **{len(c_list)} 篇** ｜ 底层理论支撑 **{len(s_list)} 篇** ｜ 合计 **{len(c_list) + len(s_list)} 篇**",
            f"- **返回总览**：[本期总览 README](../README.md)",
            "",
            f"## 一、核心直接相关（Core，共 {len(c_list)} 篇）",
            "",
        ]
        if c_list:
            md.append("| # | 置信度 `p_core` | 年份 | 主分类 | 公理档位 | 论文标题 | 定理数 / LOC | 链接 |")
            md.append("|---:|---:|---:|---|---|---|---:|---|")
            for i, r in enumerate(c_list, 1):
                md.append(
                    f"| {i} | {r['p_core']:.3f} | {r['year']} | `{r['primary_category']}` | `{r['axiom_tier']}` | "
                    f"{escape_md(r['title'])} | {r['theorem_count']:,} / {r['loc']:,} | {paper_links(r, synced_set, '../../../papers')} |"
                )
        else:
            md.append("_本期暂无该赛道核心论文。_")
        md.append("")
        md.append(f"## 二、底层理论与算法支撑（Support，共 {len(s_list)} 篇）")
        md.append("")
        if s_list:
            md.append("| # | `p_support` / `p_core` | 年份 | 主分类 | 公理档位 | 论文标题 | 定理数 / LOC | 链接 |")
            md.append("|---:|---:|---:|---|---|---|---:|---|")
            for i, r in enumerate(s_list, 1):
                md.append(
                    f"| {i} | {r['p_support']:.3f} / {r['p_core']:.3f} | {r['year']} | `{r['primary_category']}` | `{r['axiom_tier']}` | "
                    f"{escape_md(r['title'])} | {r['theorem_count']:,} / {r['loc']:,} | {paper_links(r, synced_set, '../../../papers')} |"
                )
        else:
            md.append("_本期暂无该赛道支撑论文。_")
        (track_dir / f"{trk}.md").write_text("\n".join(md) + "\n", encoding="utf-8")

    # PaperLib relevance map
    pl_md = [
        f"# PaperLib 与舰桥 / 投屏串流 / 工作站系统核心模块映射（{date_str}）",
        "",
        "本仓库根目录 `PaperLib/` 包含 **30 个数学与理论主题目录（84,032 个 Lean 模块）**。",
        "下表精选与 **舰桥 v4 / Agent-Kit / LumeWorkspace / Chimeta-Connect / Workstation-Net-Kit / Lume-3DoF-SDK** 最相关的 **16 个 PaperLib 主题目录**：",
        "",
        "| 优先级 | PaperLib 目录 | 中文对应 | 模块数 | 工程对应用途 |",
        "|---|---|---|---:|---|",
    ]
    for area, zh, mods, prio, usage in PAPERLIB_BRIDGE_CAST_MAP:
        pl_md.append(f"| {prio} | [`PaperLib/{area}`](../../../PaperLib/{area}) | {zh} | {mods:,} | {usage} |")
    (snap_dir / "paperlib_relevant.md").write_text("\n".join(pl_md) + "\n", encoding="utf-8")

    core_cats = Counter(r["primary_category"] for r in core_rows)
    sup_cats = Counter(r["primary_category"] for r in support_rows)
    all_sel_cats = Counter({c: core_cats[c] + sup_cats[c] for c in set(core_cats) | set(sup_cats)})

    snap_md = [
        f"# 舰桥 × 投屏串流 × 工作站系统 形式化论文精选快照（{date_str}）",
        "",
        f"> **筛选日期**：`{date_str}`  ",
        f"> **上游目录快照**：`{manifest.get('built_at', 'unknown')}`（`pinned_tag: {manifest.get('pinned_tag', 'unknown')}`，全库共 **{len(records):,} 篇**）  ",
        f"> **决策筛选引擎**：`{scorer_label}`（一阶段预筛 **{len(scores_by_slug):,} 篇** → 二阶段 Karpo Decision 4B 逐篇概率打分；`Core` 口径：非无关且 `p_core >= {core_threshold:.2f}` 或 `argmax=core`）  ",
        f"> **本套件已同步核心论文源码**：**{synced_core_in_suite:,} / {len(core_rows):,} 篇**（共享位于 [`curated/papers/`](../../papers/)）  ",
        f"> **舰桥 `vessel://kb` 知识卡**：[`curated/kb/`](../../kb/)  ",
        f"> **Excel 摘要全表**：[`formal_papers_bridge_cast_{date_str}.xlsx`](formal_papers_bridge_cast_{date_str}.xlsx)",
        "",
        "## 一、本期收录总览",
        "",
        "| 分级 | 篇数 | 占全库比例 | 较上期新增 | 数据文件 |",
        "|---|---:|---:|---:|---|",
        f"| **核心直接相关（Core）** | **{len(core_rows):,}** | {len(core_rows)/len(records)*100:.2f}% | +{len(new_core):,} | [`core_papers.tsv`](core_papers.tsv) · [`core_papers.jsonl`](core_papers.jsonl) |",
        f"| **底层理论与算法支撑（Support）** | **{len(support_rows):,}** | {len(support_rows)/len(records)*100:.2f}% | +{len(new_sup):,} | [`support_papers.tsv`](support_papers.tsv) · [`support_papers.jsonl`](support_papers.jsonl) |",
        f"| **合计收录（Core + Support）** | **{len(core_rows)+len(support_rows):,}** | {(len(core_rows)+len(support_rows))/len(records)*100:.2f}% | +{len(new_core)+len(new_sup):,} | — |",
        f"| 候选池淘汰（Irrelevant） | {irrelevant_count:,} | {irrelevant_count/len(records)*100:.2f}% | — | 缓存于 `curated/scores_bridge_cast.jsonl` |",
        "",
        "## 二、按 8 大工程赛道分布",
        "",
        "| 赛道 | 覆盖项目与方向 | Core 篇数 | Support 篇数 | 合计 | 详细清单 |",
        "|---|---|---:|---:|---:|---|",
    ]
    for trk in TRACK_ORDER:
        zh, desc = TRACK_META[trk]
        cc, sc_n = len(by_track_core[trk]), len(by_track_sup[trk])
        snap_md.append(f"| **{zh}** (`{trk}`) | {desc} | {cc:,} | {sc_n:,} | **{cc+sc_n:,}** | [查看清单](by_track/{trk}.md) |")
    snap_md.append("")
    snap_md.append("## 三、按 arXiv 学科分布（Top 20）")
    snap_md.append("")
    snap_md.append("| 排名 | arXiv 主分类 | Core 篇数 | Support 篇数 | 合计 |")
    snap_md.append("|---:|---|---:|---:|---:|")
    for idx, (cat, tot) in enumerate(all_sel_cats.most_common(20), 1):
        snap_md.append(f"| {idx} | `{cat}` | {core_cats[cat]:,} | {sup_cats[cat]:,} | **{tot:,}** |")
    snap_md.append("")
    snap_md.append("## 四、各赛道高分精选样例（每赛道 Top 5 Core）")
    snap_md.append("")
    for trk in TRACK_ORDER:
        zh, _ = TRACK_META[trk]
        top5 = by_track_core[trk][:5]
        if not top5:
            continue
        snap_md.append(f"### {zh}（`{trk}`）")
        for r in top5:
            snap_md.append(
                f"- **[{r['p_core']:.3f}]** `{r['primary_category']}` · `{r['axiom_tier']}` ({r['year']}) "
                f"{escape_md(r['title'])} — {paper_links(r, synced_set, papers_rel='../../papers')}"
            )
        snap_md.append("")
    snap_md.append("## 五、PaperLib 公共基础库映射")
    snap_md.append("")
    snap_md.append("详见 [paperlib_relevant.md](paperlib_relevant.md)（16 个与舰桥/投屏/网络系统最相关的 `PaperLib/` 主题目录）。")
    (snap_dir / "README.md").write_text("\n".join(snap_md) + "\n", encoding="utf-8")

    meta = {
        "suite": "bridge_cast",
        "snapshot_date": date_str,
        "generated_at_utc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "upstream_manifest": {
            "built_at": manifest.get("built_at"),
            "pinned_tag": manifest.get("pinned_tag"),
            "toolchain": manifest.get("toolchain"),
            "total_catalog_papers": len(records),
        },
        "scorer": scorer_label,
        "core_threshold": core_threshold,
        "candidate_pool_size": len(scores_by_slug),
        "counts": {
            "core": len(core_rows),
            "support": len(support_rows),
            "total_selected": len(core_rows) + len(support_rows),
            "irrelevant_in_pool": irrelevant_count,
            "synced_core_source_dirs_in_suite": synced_core_in_suite,
            "total_synced_source_dirs_shared": len(synced_set),
            "delta_new_core": len(new_core),
            "delta_new_support": len(new_sup),
        },
        "by_track": {
            t: {"core": len(by_track_core[t]), "support": len(by_track_sup[t])}
            for t in TRACK_ORDER
        },
        "previous_snapshot": prev_date,
    }
    (snap_dir / "metadata.json").write_text(json.dumps(meta, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

    # Suite README
    all_dates = sorted(
        (d.name for d in suite_dir.iterdir() if d.is_dir() and re.fullmatch(r"\d{4}-\d{2}-\d{2}", d.name)),
        reverse=True,
    )
    history_lines = [
        "| 快照日期 | 上游目录时间 | 全库篇数 | Core（核心） | Support（支撑） | 已同步核心源码 | 查看 |",
        "|---|---|---:|---:|---:|---:|---|",
    ]
    for d in all_dates:
        mp = suite_dir / d / "metadata.json"
        if mp.exists():
            m = json.loads(mp.read_text(encoding="utf-8"))
            c_info = m["counts"]
            u_info = m["upstream_manifest"]
            history_lines.append(
                f"| `{d}` | `{u_info.get('built_at', '-')}` | {u_info.get('total_catalog_papers', 0):,} | "
                f"**{c_info.get('core', 0):,}** | {c_info.get('support', 0):,} | {c_info.get('synced_core_source_dirs_in_suite', 0):,} | "
                f"[本期报告]({d}/README.md) |"
            )

    suite_md = [
        "# 舰桥 × 投屏串流 × 工作站系统 形式化论文精选库（`bridge_cast`）",
        "",
        "本套件覆盖团队两大核心开源与自研基础设施体系的 Lean 4 形式化理论基石：",
        "1. **舰桥生态（`bridge` / `wchange77/bridge-v4` + `agent-kit`）**：多 Agent 协作收敛、跨家盲审防谄媚、最小人工金卡审批、`AGENTS.md` 上下文编排、分层记忆与 Git 增量知识库、隐私门卫与可组合泄露界、TLA+/LTL/CPL 形式化与运行时验证、`unsafe` Rust 核验、按需冷启动与 KV-Cache 排队调度、模型校准与路由。",
        "2. **投屏串流、空间计算与工作站网络（`lumeworkspace` / `chimeta-connect` / `cpp-rebuild` / `sc-rebuild` / `workstation-net-kit` / `lume-3dof-sdk`）**：低延迟视频/屏幕/熵/FEC 编解码、延迟命中 LRU（4-slot 显存槽）、瓦片解码与截止期调度、抖动缓冲与码率自适应、Path MTU / TCP / Mesh 路由与故障连通性证书、防重放配对认证、3DoF 四元数插值/卡尔曼抗噪与跨端同步。",
        "",
        f"- **最新一期快照**：[`{date_str}`]({date_str}/README.md)（Core **{len(core_rows):,} 篇** + Support **{len(support_rows):,} 篇**，已同步 **{synced_core_in_suite:,} 篇**本套件核心源码到共享池 [`curated/papers/`](../papers/)）",
        "- **舰桥 `vessel://kb` 短知识卡目录**：[`curated/kb/`](../kb/)",
        "- **并列 XR/AI 眼镜赛道**：[`curated/README.md`](../README.md)",
        "",
        "## 版本与日期历史",
        "",
        *history_lines,
        "",
        "## 增量更新命令",
        "",
        "```bash",
        "# 1. 拉最新官方目录并仅对新增候选跑 Karpo 4B 打分（已有缓存自动跳过）",
        "python3 curated/scripts/update_bridge_cast.py --backend http --karpo-url http://192.168.1.105:8009",
        "# 或在空闲 GPU 本地直跑：",
        "# CUDA_VISIBLE_DEVICES=0 /home/zsyy/agent-tools/kev/.venv/bin/python3 \\",
        "#   curated/scripts/update_bridge_cast.py --backend local-cuda",
        "",
        "# 2. 增量同步新增 Core 论文 Lean 4 源码到共享池 curated/papers/",
        "python3 curated/scripts/sync_core_papers.py --date $(date +%F) --core-jsonl curated/bridge_cast/$(date +%F)/core_papers.jsonl --suite bridge_cast",
        "",
        "# 3. 刷新本仓源码链接并提交推送",
        "python3 curated/scripts/update_bridge_cast.py --backend reuse-only --date $(date +%F)",
        "```",
    ]
    (suite_dir / "README.md").write_text("\n".join(suite_md) + "\n", encoding="utf-8")
    return meta


def main():
    ap = argparse.ArgumentParser(description="Update Bridge + Casting/Streaming + Workstation curated formal-papers snapshot")
    ap.add_argument("--repo-root", default=str(Path(__file__).resolve().parents[2]))
    ap.add_argument("--date", default=dt.date.today().strftime("%Y-%m-%d"))
    ap.add_argument("--catalog", default="", help="Local catalog JSONL (omit to fetch latest from GitHub Pages)")
    ap.add_argument("--backend", choices=["http", "local-cuda", "reuse-only"], default="http")
    ap.add_argument("--karpo-url", default=DEFAULT_KARPO_URL)
    ap.add_argument("--checkpoint", default=DEFAULT_CHECKPOINT)
    ap.add_argument("--kit-karpo", default=DEFAULT_KIT_KARPO)
    ap.add_argument("--core-threshold", type=float, default=0.34)
    ap.add_argument("--smoke-slugs", default="", help="Optional comma-separated slugs for quick calibration test (no write)")
    args = ap.parse_args()

    repo_root = Path(args.repo_root)
    curated_dir = repo_root / "curated"
    curated_dir.mkdir(parents=True, exist_ok=True)
    scores_cache_path = curated_dir / "scores_bridge_cast.jsonl"

    if args.catalog:
        manifest, records = load_local_catalog(args.catalog)
    else:
        print("Fetching latest catalog from google-deepmind.github.io/formal-papers/data/ ...", flush=True)
        manifest, records = fetch_remote_catalog()
    print(f"Catalog loaded: {len(records):,} papers (built_at={manifest.get('built_at')})", flush=True)

    if args.smoke_slugs:
        want = [s.strip() for s in args.smoke_slugs.split(",") if s.strip()]
        rec_map = {r["slug"]: r for r in records}
        score_fn = (
            make_http_scorer(args.karpo_url)
            if args.backend == "http"
            else make_local_cuda_scorer(args.checkpoint, args.kit_karpo)
        )
        for slug in want:
            r = rec_map.get(slug)
            if not r:
                print(f"MISSING {slug}")
                continue
            state = f"Paper ID: {r['slug']}\nPrimary Category: {r['primary_category']}\nYear: {r['year']}\nTitle: {r['title']}"
            res = score_fn(state)["answers"]
            rel, trk = res["relevance"], res["track"]
            print(
                f"{slug:17s} | {rel['choice']:10s} (c={rel['probabilities']['core']:.3f}, s={rel['probabilities']['support']:.3f}, i={rel['probabilities']['irrelevant']:.3f}) "
                f"| {trk['choice']:16s} ({trk['probabilities'][trk['choice']]:.2f}) | {r['title'][:65]}",
                flush=True,
            )
        return

    scores_by_slug = {}
    if scores_cache_path.exists():
        for line in scores_cache_path.read_text(encoding="utf-8").splitlines():
            if line.strip():
                obj = json.loads(line)
                obj.setdefault("scored_at", args.date)
                scores_by_slug[obj["slug"]] = obj

    cands = prefilter_candidates(records)
    to_score = [(r, src) for r, src in cands if r["slug"] not in scores_by_slug]
    print(f"Pre-filtered candidates: {len(cands):,} | Cached: {len(cands)-len(to_score):,} | To score: {len(to_score):,}", flush=True)

    scorer_label = "Karpo Decision 4B (ubuntu Qwen3.5-4B)"
    if to_score and args.backend != "reuse-only":
        if args.backend == "http":
            score_fn = make_http_scorer(args.karpo_url)
            scorer_label = f"Karpo Decision 4B HTTP ({args.karpo_url})"
        else:
            score_fn = make_local_cuda_scorer(args.checkpoint, args.kit_karpo)
            scorer_label = "Karpo Decision 4B local-cuda (ubuntu RTX 4090 GPU 0)"
        t0 = time.perf_counter()
        with scores_cache_path.open("a", encoding="utf-8") as fout:
            for idx, (r, _) in enumerate(to_score, 1):
                state = (
                    f"Paper ID: {r['slug']}\n"
                    f"Primary Category: {r['primary_category']}\n"
                    f"Year: {r['year']}\n"
                    f"Title: {r['title']}"
                )
                res = score_fn(state)
                ans = res["answers"]
                rel, trk = ans["relevance"], ans["track"]
                row = {
                    "slug": r["slug"],
                    "cat": r["primary_category"],
                    "year": r["year"],
                    "title": r["title"],
                    "tier": rel["choice"],
                    "p_core": round(rel["probabilities"]["core"], 4),
                    "p_support": round(rel["probabilities"]["support"], 4),
                    "p_irrelevant": round(rel["probabilities"]["irrelevant"], 4),
                    "rel_conf": round(rel["confidence"], 4),
                    "track": trk["choice"],
                    "track_prob": round(trk["probabilities"][trk["choice"]], 4),
                    "scored_at": args.date,
                }
                scores_by_slug[r["slug"]] = row
                fout.write(json.dumps(row, ensure_ascii=False) + "\n")
                if idx % 100 == 0 or idx == len(to_score):
                    fout.flush()
                    el = time.perf_counter() - t0
                    print(f"Scored {idx}/{len(to_score)} ({idx/el:.1f}/s)", flush=True)

    with scores_cache_path.open("w", encoding="utf-8") as fout:
        for slug in sorted(scores_by_slug):
            fout.write(json.dumps(scores_by_slug[slug], ensure_ascii=False) + "\n")

    meta = build_outputs(repo_root, args.date, manifest, records, scores_by_slug, scorer_label, core_threshold=args.core_threshold)
    print("Snapshot built:", json.dumps(meta["counts"], ensure_ascii=False), flush=True)


if __name__ == "__main__":
    main()
