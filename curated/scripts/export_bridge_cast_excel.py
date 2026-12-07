#!/usr/bin/env python3
"""Zero-dependency OOXML (.xlsx) workbook generator for Bridge + Casting/Streaming + Workstation Systems Formal Papers.

Generates a formatted multi-sheet Excel workbook with:
  1. 总览看板 (Overview & Track Summary)
  2. 核心论文_Core (Core papers: Chinese abstract summary + Bridge/Casting value + English abstract + links)
  3. 底层支撑_Support (Support papers: Chinese abstract summary + English abstract + links)
  4. PaperLib_系统映射 (16 Bridge/Casting/Systems-relevant PaperLib subject areas)
"""

import argparse
import json
import re
import zipfile
from collections import Counter, defaultdict
from pathlib import Path
from xml.sax.saxutils import escape

ILLEGAL_XML_RE = re.compile(r"[\x00-\x08\x0b\x0c\x0e-\x1f\ufffe\uffff]")

TRACK_ORDER = [
    "agent_collab", "context_kb", "formal_verify", "security_privacy",
    "video_cast", "net_mesh", "sys_sched", "pose_sync",
]

TRACK_ZH = {
    "agent_collab": "多Agent协作、跨家盲审与人机治理",
    "context_kb": "上下文编排、分层记忆与知识库检索",
    "formal_verify": "形式化验证、状态机、并发与安全Rust",
    "security_privacy": "隐私门卫、信息流隔离与防重放认证",
    "video_cast": "投屏串流、低延迟编解码与延迟命中缓存",
    "net_mesh": "网络传输、Path MTU、拥塞与Mesh路由",
    "sys_sched": "按需冷启动、KV-Cache调度与路由校准",
    "pose_sync": "3DoF姿态滤波、跨端同步与输入预测",
}

AXIOM_ZH = {
    "standard": "标准公理(最干净)",
    "disproof": "含声明差异备注",
    "erratum": "含形式化备注",
    "megatheorems": "引用大定理公理",
}

PAPERLIB_MAP = [
    ("核心", "PaperLib/Logic", "逻辑学", 630, "模态/认知/时序逻辑、跨组织策略推理与规则冲突消解（guard.rs / JustAct / CPL）"),
    ("核心", "PaperLib/Computability", "可计算性理论", 1523, "自动机、形式语言、协议/解析器可判定性与 Runtime/编译器语义基础"),
    ("核心", "PaperLib/Order", "序理论", 858, "偏序、格理论、单调性、CRDT 与 Git 祖先链/状态机收敛基础"),
    ("核心", "PaperLib/Probability", "概率论", 7808, "排队论、集中不等式（校准/共形预测）、随机调度、丢包滤波与断流概率"),
    ("核心", "PaperLib/InformationTheory", "信息论", 1789, "率失真、熵编码（ANS/极化码/无损图传）、信息泄露上界与隐蔽信道容量"),
    ("核心", "PaperLib/Optimization", "优化理论", 3446, "容量选品（AGENTS.md）、DAG/能耗/截止期调度、凸优化滤波容限与流形优化"),
    ("高相关", "PaperLib/Data", "基础数据结构", 201, "哈希、树、图、位图与索引结构的形式化正确性基石（files.db / vessel://kb）"),
    ("高相关", "PaperLib/CategoryTheory", "范畴论", 1218, "组合式系统精化、观测等价、效应系统与模块化合约抽象"),
    ("高相关", "PaperLib/Statistics", "统计学", 1227, "分类器全量程校准、共形预测复用、重尾打分与外点鲁棒估计"),
    ("高相关", "PaperLib/Combinatorics", "组合数学", 8540, "依赖图着色（并行 Agent 协作）、故障连通性证书、编码缓存与投票社会选择"),
    ("支撑", "PaperLib/Geometry", "几何学", 5079, "SO(3)/SE(3)/四元数球面插值、空间瓦片几何与测距定位几何"),
    ("支撑", "PaperLib/LinearAlgebra", "线性代数", 1902, "SVD/低秩压缩、协方差交叉融合与信号滤波矩阵算子"),
    ("支撑", "PaperLib/Dynamics", "动力系统", 2772, "AI 谄媚回声阱动力学、多智能体演化博弈与 3DoF 姿态稳定控制"),
    ("支撑", "PaperLib/Analysis", "分析学", 18941, "傅里叶/信号处理、随机微分方程与压缩/滤波误差界分析"),
    ("支撑", "PaperLib/NumericalAnalysis", "数值分析", 2218, "浮点误差界、数值稳定迭代求解与滤波精修"),
    ("支撑", "PaperLib/ModelTheory", "模型论", 672, "规格可满足性、约束求解与形式化语义模型基础"),
]


def clean_text(v):
    if v is None:
        return ""
    s = ILLEGAL_XML_RE.sub("", str(v))
    return s[:32000]


def col_letter(idx_1based):
    res = ""
    n = idx_1based
    while n > 0:
        n, rem = divmod(n - 1, 26)
        res = chr(65 + rem) + res
    return res


class SharedStrings:
    def __init__(self):
        self.items = []
        self.index = {}

    def add(self, text):
        s = clean_text(text)
        idx = self.index.get(s)
        if idx is None:
            idx = len(self.items)
            self.items.append(s)
            self.index[s] = idx
        return idx

    def to_xml(self):
        parts = [
            '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>',
            f'<sst xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main" count="{len(self.items)}" uniqueCount="{len(self.items)}">',
        ]
        for s in self.items:
            esc = escape(s)
            if s != s.strip():
                parts.append(f'<si><t xml:space="preserve">{esc}</t></si>')
            else:
                parts.append(f"<si><t>{esc}</t></si>")
        parts.append("</sst>")
        return "".join(parts).encode("utf-8")


STYLES_XML = """<?xml version="1.0" encoding="UTF-8" standalone="yes"?>
<styleSheet xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main">
  <numFmts count="2">
    <numFmt numFmtId="164" formatCode="0.000"/>
    <numFmt numFmtId="165" formatCode="#,##0"/>
  </numFmts>
  <fonts count="5">
    <font><sz val="10"/><color rgb="FF1E293B"/><name val="PingFang SC"/></font>
    <font><b/><sz val="10"/><color rgb="FFFFFFFF"/><name val="PingFang SC"/></font>
    <font><b/><sz val="14"/><color rgb="FF0F172A"/><name val="PingFang SC"/></font>
    <font><b/><sz val="11"/><color rgb="FF1E3A5F"/><name val="PingFang SC"/></font>
    <font><u/><sz val="10"/><color rgb="FF0563C1"/><name val="PingFang SC"/></font>
  </fonts>
  <fills count="6">
    <fill><patternFill patternType="none"/></fill>
    <fill><patternFill patternType="gray125"/></fill>
    <fill><patternFill patternType="solid"><fgColor rgb="FF1F4E78"/><bgColor indexed="64"/></patternFill></fill>
    <fill><patternFill patternType="solid"><fgColor rgb="FFF8FAFC"/><bgColor indexed="64"/></patternFill></fill>
    <fill><patternFill patternType="solid"><fgColor rgb="FFE2E8F0"/><bgColor indexed="64"/></patternFill></fill>
    <fill><patternFill patternType="solid"><fgColor rgb="FFFFFBEB"/><bgColor indexed="64"/></patternFill></fill>
  </fills>
  <borders count="3">
    <border><left/><right/><top/><bottom/><diagonal/></border>
    <border>
      <left style="thin"><color rgb="FFE2E8F0"/></left>
      <right style="thin"><color rgb="FFE2E8F0"/></right>
      <top style="thin"><color rgb="FFE2E8F0"/></top>
      <bottom style="thin"><color rgb="FFE2E8F0"/></bottom>
      <diagonal/>
    </border>
    <border>
      <left/><right/><top/>
      <bottom style="medium"><color rgb="FF1F4E78"/></bottom>
      <diagonal/>
    </border>
  </borders>
  <cellStyleXfs count="1">
    <xf numFmtId="0" fontId="0" fillId="0" borderId="0"/>
  </cellStyleXfs>
  <cellXfs count="10">
    <xf numFmtId="0" fontId="0" fillId="0" borderId="1" xfId="0" applyFont="1" applyBorder="1" applyAlignment="1"><alignment vertical="top" wrapText="1"/></xf>
    <xf numFmtId="0" fontId="1" fillId="2" borderId="1" xfId="0" applyFont="1" applyFill="1" applyBorder="1" applyAlignment="1"><alignment horizontal="center" vertical="center" wrapText="1"/></xf>
    <xf numFmtId="0" fontId="0" fillId="3" borderId="1" xfId="0" applyFont="1" applyFill="1" applyBorder="1" applyAlignment="1"><alignment vertical="top" wrapText="1"/></xf>
    <xf numFmtId="0" fontId="2" fillId="0" borderId="2" xfId="0" applyFont="1" applyBorder="1" applyAlignment="1"><alignment vertical="center"/></xf>
    <xf numFmtId="0" fontId="3" fillId="4" borderId="1" xfId="0" applyFont="1" applyFill="1" applyBorder="1" applyAlignment="1"><alignment vertical="center"/></xf>
    <xf numFmtId="0" fontId="4" fillId="0" borderId="1" xfId="0" applyFont="1" applyBorder="1" applyAlignment="1"><alignment vertical="top" horizontal="center" wrapText="1"/></xf>
    <xf numFmtId="164" fontId="0" fillId="0" borderId="1" xfId="0" applyNumberFormat="1" applyFont="1" applyBorder="1" applyAlignment="1"><alignment horizontal="right" vertical="top"/></xf>
    <xf numFmtId="165" fontId="0" fillId="0" borderId="1" xfId="0" applyNumberFormat="1" applyFont="1" applyBorder="1" applyAlignment="1"><alignment horizontal="right" vertical="top"/></xf>
    <xf numFmtId="0" fontId="0" fillId="5" borderId="1" xfId="0" applyFont="1" applyFill="1" applyBorder="1" applyAlignment="1"><alignment vertical="top" wrapText="1"/></xf>
    <xf numFmtId="0" fontId="0" fillId="0" borderId="1" xfId="0" applyFont="1" applyBorder="1" applyAlignment="1"><alignment horizontal="center" vertical="top" wrapText="1"/></xf>
  </cellXfs>
</styleSheet>
""".encode("utf-8")


def build_sheet_xml(rows, col_widths, sst, freeze_row=1, autofilter=True, header_height=28):
    parts = [
        '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>',
        '<worksheet xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main" '
        'xmlns:r="http://schemas.openxmlformats.org/officeDocument/2006/relationships">',
    ]
    if freeze_row > 0:
        parts.append(
            f'<sheetViews><sheetView workbookViewId="0">'
            f'<pane ySplit="{freeze_row}" topLeftCell="A{freeze_row + 1}" activePane="bottomLeft" state="frozen"/>'
            f"</sheetView></sheetViews>"
        )
    else:
        parts.append('<sheetViews><sheetView workbookViewId="0"/></sheetViews>')

    parts.append("<cols>")
    for idx, w in enumerate(col_widths, 1):
        parts.append(f'<col min="{idx}" max="{idx}" width="{w}" customWidth="1"/>')
    parts.append("</cols>")

    hyperlinks = []
    rel_entries = []
    parts.append("<sheetData>")
    for r_idx, row in enumerate(rows, 1):
        ht = f' ht="{header_height}" customHeight="1"' if (r_idx == 1 and freeze_row == 1) else ""
        parts.append(f'<row r="{r_idx}"{ht}>')
        for c_idx, cell in enumerate(row, 1):
            ref = f"{col_letter(c_idx)}{r_idx}"
            val = cell[0]
            style = cell[1]
            url = cell[2] if len(cell) > 2 else None
            if url:
                rid = f"rId{len(rel_entries) + 1}"
                rel_entries.append((rid, url))
                hyperlinks.append((ref, rid))
            if val is None or val == "":
                parts.append(f'<c r="{ref}" s="{style}"/>')
            elif isinstance(val, (int, float)) and not isinstance(val, bool):
                parts.append(f'<c r="{ref}" s="{style}"><v>{val}</v></c>')
            else:
                si = sst.add(val)
                parts.append(f'<c r="{ref}" s="{style}" t="s"><v>{si}</v></c>')
        parts.append("</row>")
    parts.append("</sheetData>")

    if autofilter and rows:
        last_col = col_letter(len(col_widths))
        parts.append(f'<autoFilter ref="A{freeze_row}:{last_col}{len(rows)}"/>')

    if hyperlinks:
        parts.append("<hyperlinks>")
        for ref, rid in hyperlinks:
            parts.append(f'<hyperlink ref="{ref}" r:id="{rid}"/>')
        parts.append("</hyperlinks>")

    parts.append("</worksheet>")
    rels_xml = None
    if rel_entries:
        rparts = [
            '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>',
            '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">',
        ]
        for rid, url in rel_entries:
            rparts.append(
                f'<Relationship Id="{rid}" '
                'Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/hyperlink" '
                f'Target="{escape(url)}" TargetMode="External"/>'
            )
        rparts.append("</Relationships>")
        rels_xml = "".join(rparts).encode("utf-8")
    return "".join(parts).encode("utf-8"), rels_xml


def write_xlsx(out_path, sheets):
    sst = SharedStrings()
    sheet_blobs = []
    for name, rows, widths, freeze_row, autofilter in sheets:
        xml_bytes, rels_bytes = build_sheet_xml(rows, widths, sst, freeze_row=freeze_row, autofilter=autofilter)
        sheet_blobs.append((name, xml_bytes, rels_bytes))

    ct_parts = [
        '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>',
        '<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">',
        '<Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/>',
        '<Default Extension="xml" ContentType="application/xml"/>',
        '<Override PartName="/xl/workbook.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.sheet.main+xml"/>',
        '<Override PartName="/xl/styles.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.styles+xml"/>',
        '<Override PartName="/xl/sharedStrings.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.sharedStrings+xml"/>',
    ]
    for i in range(1, len(sheet_blobs) + 1):
        ct_parts.append(
            f'<Override PartName="/xl/worksheets/sheet{i}.xml" '
            'ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.worksheet+xml"/>'
        )
    ct_parts.append("</Types>")

    root_rels = (
        '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
        '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
        '<Relationship Id="rId1" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/officeDocument" Target="xl/workbook.xml"/>'
        "</Relationships>"
    ).encode("utf-8")

    wb_parts = [
        '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>',
        '<workbook xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main" '
        'xmlns:r="http://schemas.openxmlformats.org/officeDocument/2006/relationships"><sheets>',
    ]
    wb_rels = [
        '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>',
        '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">',
    ]
    for i, (name, _, _) in enumerate(sheet_blobs, 1):
        wb_parts.append(f'<sheet name="{escape(name)}" sheetId="{i}" r:id="rId{i}"/>')
        wb_rels.append(
            f'<Relationship Id="rId{i}" '
            'Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/worksheet" '
            f'Target="worksheets/sheet{i}.xml"/>'
        )
    wb_parts.append("</sheets></workbook>")
    wb_rels.append(
        f'<Relationship Id="rId{len(sheet_blobs)+1}" '
        'Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/styles" Target="styles.xml"/>'
    )
    wb_rels.append(
        f'<Relationship Id="rId{len(sheet_blobs)+2}" '
        'Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/sharedStrings" Target="sharedStrings.xml"/>'
    )
    wb_rels.append("</Relationships>")

    out_path = Path(out_path)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(out_path, "w", compression=zipfile.ZIP_DEFLATED) as zf:
        zf.writestr("[Content_Types].xml", "".join(ct_parts).encode("utf-8"))
        zf.writestr("_rels/.rels", root_rels)
        zf.writestr("xl/workbook.xml", "".join(wb_parts).encode("utf-8"))
        zf.writestr("xl/_rels/workbook.xml.rels", "".join(wb_rels).encode("utf-8"))
        zf.writestr("xl/styles.xml", STYLES_XML)
        zf.writestr("xl/sharedStrings.xml", sst.to_xml())
        for i, (_, xml_bytes, rels_bytes) in enumerate(sheet_blobs, 1):
            zf.writestr(f"xl/worksheets/sheet{i}.xml", xml_bytes)
            if rels_bytes:
                zf.writestr(f"xl/worksheets/_rels/sheet{i}.xml.rels", rels_bytes)


def main():
    ap = argparse.ArgumentParser(description="Export Bridge & Casting/Streaming Formal Papers Excel workbook")
    ap.add_argument("--snapshot-dir", required=True)
    ap.add_argument("--abstracts", required=True)
    ap.add_argument("--summaries", required=True)
    ap.add_argument("--sync-manifest", default="")
    ap.add_argument("--output", required=True)
    ap.add_argument("--github-fork", default="https://github.com/wchange77/formal-papers")
    args = ap.parse_args()

    snap = Path(args.snapshot_dir)
    core = [json.loads(l) for l in (snap / "core_papers.jsonl").read_text(encoding="utf-8").splitlines() if l.strip()]
    sup = [json.loads(l) for l in (snap / "support_papers.jsonl").read_text(encoding="utf-8").splitlines() if l.strip()]
    meta = json.loads((snap / "metadata.json").read_text(encoding="utf-8"))
    abstracts = json.loads(Path(args.abstracts).read_text(encoding="utf-8"))
    summaries = json.loads(Path(args.summaries).read_text(encoding="utf-8"))
    synced = set()
    if args.sync_manifest and Path(args.sync_manifest).exists():
        synced = set(json.loads(Path(args.sync_manifest).read_text(encoding="utf-8")).get("papers", {}).keys())

    date_str = meta["snapshot_date"]
    by_trk_c = Counter(r["track"] for r in core)
    by_trk_s = Counter(r["track"] for r in sup)
    cat_c = Counter(r["primary_category"] for r in core)
    cat_s = Counter(r["primary_category"] for r in sup)

    # Sheet 1: Overview
    s1_rows = [
        [(f"舰桥 × 投屏串流 × 工作站系统 形式化论文精选全景表（{date_str}）", 3), ("", 3), ("", 3), ("", 3), ("", 3), ("", 3)],
        [("筛选口径", 4), (f"上游全库 {meta['upstream_manifest']['total_catalog_papers']:,} 篇 → 预筛 {meta['candidate_pool_size']:,} 篇 → Karpo 4B 选出 Core {len(core):,} 篇 + Support {len(sup):,} 篇（合计 {len(core)+len(sup):,} 篇）", 0), ("", 0), ("", 0), ("", 0), ("", 0)],
        [("覆盖生态", 4), ("舰桥 (bridge-v4 / agent-kit) · 多瓦片空间投屏 (lumeworkspace) · 眼镜低延迟串流 (chimeta-connect) · 远程桌面/互联 (cpp-rebuild / sc-rebuild) · 工作站网络 (workstation-net-kit) · 3DoF SDK (lume-3dof-sdk)", 0), ("", 0), ("", 0), ("", 0), ("", 0)],
        [("仓库入口", 4), ("Fork 仓库主页", 5, args.github_fork), ("bridge_cast 套件", 5, f"{args.github_fork}/tree/main/curated/bridge_cast/{date_str}"), ("舰桥知识卡 KB", 5, f"{args.github_fork}/tree/main/curated/kb"), ("共享核心源码池", 5, f"{args.github_fork}/tree/main/curated/papers"), ("", 0)],
        [("", 0)] * 6,
        [("一、8 大工程赛道分布", 4), ("", 4), ("", 4), ("", 4), ("", 4), ("", 4)],
        [("赛道代码", 1), ("工程赛道名称", 1), ("Core（核心）", 1), ("Support（支撑）", 1), ("合计", 1), ("已同步本仓源码", 1)],
    ]
    for trk in TRACK_ORDER:
        c_n = by_trk_c[trk]
        s_n = by_trk_s[trk]
        sync_n = sum(1 for r in core if r["track"] == trk and r["slug"] in synced)
        s1_rows.append([(trk, 9), (TRACK_ZH[trk], 0), (c_n, 7), (s_n, 7), (c_n + s_n, 7), (sync_n, 7)])
    total_sync_suite = sum(1 for r in core if r["slug"] in synced)
    s1_rows.append([("TOTAL", 4), ("总计", 4), (len(core), 7), (len(sup), 7), (len(core) + len(sup), 7), (total_sync_suite, 7)])
    s1_rows.append([("", 0)] * 6)
    s1_rows.append([("二、Top 15 arXiv 主分类分布", 4), ("", 4), ("", 4), ("", 4), ("", 4), ("", 4)])
    s1_rows.append([("排名", 1), ("arXiv 主分类", 1), ("Core", 1), ("Support", 1), ("合计", 1), ("占比", 1)])
    tot_all = Counter({k: cat_c[k] + cat_s[k] for k in set(cat_c) | set(cat_s)})
    for idx, (c, cnt) in enumerate(tot_all.most_common(15), 1):
        s1_rows.append([(idx, 9), (c, 9), (cat_c[c], 7), (cat_s[c], 7), (cnt, 7), (f"{cnt/(len(core)+len(sup))*100:.1f}%", 9)])

    # Sheet 2: Core papers
    s2_headers = [
        "序号", "赛道", "Core 概率", "年份", "主分类", "ArXiv ID",
        "英文标题", "中文摘要精要（基于真实 Abstract）", "舰桥 / 投屏 / 开源项目落地价值与适用工程",
        "公理验证状态", "定理数", "Lean 行数", "作者", "英文原文 Abstract",
        "arXiv 链接", "本仓 Lean 源码", "上游源码",
    ]
    s2_rows = [[(h, 1) for h in s2_headers]]
    for idx, r in enumerate(core, 1):
        slug = r["slug"]
        aid = r.get("arxiv_id") or slug.replace("arxiv-", "")
        sm = summaries.get(slug, {})
        zh_abs = sm.get("zh_summary", "")
        val_txt = sm.get("project_value", "")
        en_abs = abstracts.get(aid, "")
        arxiv_url = f"https://arxiv.org/abs/{aid}" if slug.startswith("arxiv-") else f"https://google-deepmind.github.io/formal-papers/#/paper/{slug}"
        up_url = f"https://github.com/google-deepmind/{r['repo_name']}/tree/main/{r['repo_subdir'].rstrip('/')}"
        local_cell = (
            ("本仓源码", 5, f"{args.github_fork}/tree/main/curated/papers/{r['year']}/{slug}")
            if slug in synced
            else ("见上游", 9)
        )
        base_s = 2 if idx % 2 == 0 else 0
        s2_rows.append([
            (idx, 9),
            (TRACK_ZH.get(r["track"], r["track"]), base_s),
            (round(r["p_core"], 3), 6),
            (r["year"], 9),
            (r["primary_category"], 9),
            (aid, 9),
            (r["title"], base_s),
            (zh_abs, 8),
            (val_txt, 8),
            (AXIOM_ZH.get(r["axiom_tier"], r["axiom_tier"]), 9),
            (r["theorem_count"], 7),
            (r["loc"], 7),
            (r.get("authors", ""), base_s),
            (en_abs, base_s),
            ("arXiv", 5, arxiv_url),
            local_cell,
            ("GitHub", 5, up_url),
        ])

    # Sheet 3: Support papers
    s3_headers = [
        "序号", "赛道", "Support 概率", "Core 概率", "年份", "主分类", "ArXiv ID",
        "英文标题", "中文摘要精要（基于真实 Abstract）",
        "公理验证状态", "定理数", "Lean 行数", "作者", "英文原文 Abstract",
        "arXiv 链接", "上游 Lean 源码",
    ]
    s3_rows = [[(h, 1) for h in s3_headers]]
    for idx, r in enumerate(sup, 1):
        slug = r["slug"]
        aid = r.get("arxiv_id") or slug.replace("arxiv-", "")
        sm = summaries.get(slug, {})
        zh_abs = sm.get("zh_summary", "")
        en_abs = abstracts.get(aid, "")
        arxiv_url = f"https://arxiv.org/abs/{aid}" if slug.startswith("arxiv-") else f"https://google-deepmind.github.io/formal-papers/#/paper/{slug}"
        up_url = f"https://github.com/google-deepmind/{r['repo_name']}/tree/main/{r['repo_subdir'].rstrip('/')}"
        base_s = 2 if idx % 2 == 0 else 0
        s3_rows.append([
            (idx, 9),
            (TRACK_ZH.get(r["track"], r["track"]), base_s),
            (round(r["p_support"], 3), 6),
            (round(r["p_core"], 3), 6),
            (r["year"], 9),
            (r["primary_category"], 9),
            (aid, 9),
            (r["title"], base_s),
            (zh_abs, 8),
            (AXIOM_ZH.get(r["axiom_tier"], r["axiom_tier"]), 9),
            (r["theorem_count"], 7),
            (r["loc"], 7),
            (r.get("authors", ""), base_s),
            (en_abs, base_s),
            ("arXiv", 5, arxiv_url),
            ("GitHub", 5, up_url),
        ])

    # Sheet 4: PaperLib
    s4_rows = [[(h, 1) for h in ["优先级", "PaperLib 目录", "中文学科名", "Lean 模块数", "舰桥 / 投屏 / 工作站系统对应用途", "目录链接"]]]
    for prio, folder, zh, mods, usage in PAPERLIB_MAP:
        s4_rows.append([
            (prio, 9), (folder, 0), (zh, 9), (mods, 7), (usage, 8),
            ("打开目录", 5, f"{args.github_fork}/tree/main/{folder}"),
        ])

    sheets = [
        ("总览看板", s1_rows, [20, 44, 15, 15, 14, 18], 0, False),
        ("核心论文_Core", s2_rows, [7, 26, 10, 8, 12, 14, 42, 48, 44, 16, 10, 11, 28, 60, 10, 12, 10], 1, True),
        ("底层支撑_Support", s3_rows, [7, 26, 11, 10, 8, 12, 14, 42, 50, 16, 10, 11, 28, 60, 10, 12], 1, True),
        ("PaperLib_系统映射", s4_rows, [10, 26, 16, 14, 66, 12], 1, True),
    ]
    write_xlsx(args.output, sheets)
    print(f"Wrote Excel: {args.output} ({Path(args.output).stat().st_size:,} bytes) | Core={len(core)}, Support={len(sup)}")


if __name__ == "__main__":
    main()
