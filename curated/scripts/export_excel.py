#!/usr/bin/env python3
"""Zero-dependency OOXML (.xlsx) workbook generator for AI MR/AR Glasses Formal Papers.

Generates a formatted multi-sheet Excel workbook with:
  1. 总览看板 (Overview & Track Summary)
  2. 核心论文_Core (213 papers: Chinese abstract summary + XR value + English abstract + links)
  3. 底层支撑_Support (1,655 papers: Chinese abstract summary + English abstract + links)
  4. PaperLib_XR映射 (14 XR-relevant PaperLib subject areas)
"""

import argparse
import json
import re
import zipfile
import xml.etree.ElementTree as ET
from collections import Counter, defaultdict
from pathlib import Path
from xml.sax.saxutils import escape

ILLEGAL_XML_RE = re.compile(r"[\x00-\x08\x0b\x0c\x0e-\x1f\ufffe\uffff]")

TRACK_ORDER = [
    "slam_loc", "tracking_hci", "vision_3d", "optics_display",
    "edge_ai", "runtime_sys", "audio_signal", "math_control",
]

TRACK_ZH = {
    "slam_loc": "SLAM 与 6DoF 定位/传感器融合",
    "tracking_hci": "手部/眼动/人体追踪与 XR 交互",
    "vision_3d": "视觉识别、3D 感知与实时渲染",
    "optics_display": "光学显示与计算成像",
    "edge_ai": "端侧 AI 推理与模型压缩",
    "runtime_sys": "Runtime、实时调度与系统/编译器",
    "audio_signal": "空间音频、语音与信号处理",
    "math_control": "底层数学与控制理论支撑",
}

AXIOM_ZH = {
    "standard": "标准公理(最干净)",
    "disproof": "含声明差异备注",
    "erratum": "含形式化备注",
    "megatheorems": "引用大定理公理",
}

PAPERLIB_XR_MAP = [
    ("核心", "PaperLib/Optimization", "优化理论", 3446, "Bundle Adjustment、姿态图优化、凸/非凸/近端/锥优化、稀疏与鲁棒优化"),
    ("核心", "PaperLib/Geometry", "几何学", 5079, "欧氏/度量/黎曼/射影几何、多面体与凸几何、SO(3)/SE(3) 与空间变换"),
    ("核心", "PaperLib/NumericalAnalysis", "数值分析", 2218, "非线性最小二乘、稀疏矩阵求解、数值积分、插值与误差界"),
    ("核心", "PaperLib/LinearAlgebra", "线性代数", 1902, "SVD/QR/特征值分解、正定矩阵、张量与低秩分解（SLAM/AI 推理基础）"),
    ("核心", "PaperLib/Probability", "概率论", 7808, "卡尔曼/粒子滤波理论基础、高斯过程、集中不等式、马尔可夫与随机过程"),
    ("核心", "PaperLib/Analysis", "分析学", 18941, "傅里叶/调和分析（信号与光学）、凸分析、变分法、矩阵分析、ODE/PDE"),
    ("高相关", "PaperLib/InformationTheory", "信息论", 1789, "率失真理论、视觉/音频压缩、传感器融合信息界与信道编码"),
    ("高相关", "PaperLib/Statistics", "统计学", 1227, "鲁棒估计、外点剔除(RANSAC 理论基础)、高维统计与泛化误差界"),
    ("高相关", "PaperLib/Dynamics", "动力系统", 2772, "运动学/惯性轨迹稳定性、控制与状态演化、平滑流形动力学"),
    ("支撑", "PaperLib/Computability", "可计算性理论", 1523, "形式验证、自动机、复杂度与 Runtime/编译器语义基础"),
    ("支撑", "PaperLib/Topology", "拓扑学", 2043, "流形拓扑、网格与形状连续性、持久同调/形状匹配基础"),
    ("支撑", "PaperLib/MeasureTheory", "测度论", 1173, "最优传输(Wasserstein)、概率测度与积分严格化基础"),
    ("支撑", "PaperLib/GroupTheory", "群论", 2278, "李群/对称群与三维刚体变换群基础"),
    ("支撑", "PaperLib/Data", "基础数据结构", 201, "图/树/空间索引等形式化数据结构基础"),
]


def clean_text(v):
    if v is None:
        return ""
    s = ILLEGAL_XML_RE.sub("", str(v))
    # Excel cell hard limit is 32,767 characters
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
            # Preserve leading/trailing spaces if any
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
    <!-- 0: Normal wrapped text -->
    <xf numFmtId="0" fontId="0" fillId="0" borderId="1" xfId="0" applyFont="1" applyBorder="1" applyAlignment="1">
      <alignment vertical="top" wrapText="1"/>
    </xf>
    <!-- 1: Table header -->
    <xf numFmtId="0" fontId="1" fillId="2" borderId="1" xfId="0" applyFont="1" applyFill="1" applyBorder="1" applyAlignment="1">
      <alignment horizontal="center" vertical="center" wrapText="1"/>
    </xf>
    <!-- 2: Zebra row text -->
    <xf numFmtId="0" fontId="0" fillId="3" borderId="1" xfId="0" applyFont="1" applyFill="1" applyBorder="1" applyAlignment="1">
      <alignment vertical="top" wrapText="1"/>
    </xf>
    <!-- 3: Big title -->
    <xf numFmtId="0" fontId="2" fillId="0" borderId="2" xfId="0" applyFont="1" applyBorder="1" applyAlignment="1">
      <alignment vertical="center"/>
    </xf>
    <!-- 4: Section subheader -->
    <xf numFmtId="0" fontId="3" fillId="4" borderId="1" xfId="0" applyFont="1" applyFill="1" applyBorder="1" applyAlignment="1">
      <alignment vertical="center"/>
    </xf>
    <!-- 5: Hyperlink -->
    <xf numFmtId="0" fontId="4" fillId="0" borderId="1" xfId="0" applyFont="1" applyBorder="1" applyAlignment="1">
      <alignment vertical="top" horizontal="center" wrapText="1"/>
    </xf>
    <!-- 6: Float 0.000 -->
    <xf numFmtId="164" fontId="0" fillId="0" borderId="1" xfId="0" applyNumberFormat="1" applyFont="1" applyBorder="1" applyAlignment="1">
      <alignment horizontal="right" vertical="top"/>
    </xf>
    <!-- 7: Integer #,##0 -->
    <xf numFmtId="165" fontId="0" fillId="0" borderId="1" xfId="0" applyNumberFormat="1" applyFont="1" applyBorder="1" applyAlignment="1">
      <alignment horizontal="right" vertical="top"/>
    </xf>
    <!-- 8: Highlighted Chinese summary -->
    <xf numFmtId="0" fontId="0" fillId="5" borderId="1" xfId="0" applyFont="1" applyFill="1" applyBorder="1" applyAlignment="1">
      <alignment vertical="top" wrapText="1"/>
    </xf>
    <!-- 9: Centered short text -->
    <xf numFmtId="0" fontId="0" fillId="0" borderId="1" xfId="0" applyFont="1" applyBorder="1" applyAlignment="1">
      <alignment horizontal="center" vertical="top" wrapText="1"/>
    </xf>
  </cellXfs>
</styleSheet>
""".encode("utf-8")


def build_sheet_xml(rows, col_widths, sst, freeze_row=1, autofilter=True, header_height=28):
    """rows: list of list of cell specs: (value, style_id[, hyperlink_url])"""
    parts = [
        '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>',
        '<worksheet xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main" '
        'xmlns:r="http://schemas.openxmlformats.org/officeDocument/2006/relationships">',
    ]
    if freeze_row > 0:
        parts.append(
            f'<sheetViews><sheetView workbookViewId="0">'
            f'<pane ySplit="{freeze_row}" topLeftCell="A{freeze_row + 1}" activePane="bottomLeft" state="frozen"/>'
            f'</sheetView></sheetViews>'
        )
    else:
        parts.append('<sheetViews><sheetView workbookViewId="0"/></sheetViews>')

    parts.append('<sheetFormatPr defaultRowHeight="22"/>')
    parts.append("<cols>")
    for idx, w in enumerate(col_widths, 1):
        parts.append(f'<col min="{idx}" max="{idx}" width="{w}" customWidth="1"/>')
    parts.append("</cols>")

    hyperlinks = []  # (cell_ref, url)
    parts.append("<sheetData>")
    for r_idx, row in enumerate(rows, 1):
        ht = ""
        if r_idx == 1 and freeze_row == 1:
            ht = f' ht="{header_height}" customHeight="1"'
        parts.append(f'<row r="{r_idx}"{ht}>')
        for c_idx, cell in enumerate(row, 1):
            ref = f"{col_letter(c_idx)}{r_idx}"
            val = cell[0]
            style = cell[1]
            url = cell[2] if len(cell) > 2 else None
            if url:
                hyperlinks.append((ref, url))
            if val is None or val == "":
                parts.append(f'<c r="{ref}" s="{style}"/>')
            elif isinstance(val, (int, float)) and not isinstance(val, bool):
                parts.append(f'<c r="{ref}" s="{style}"><v>{val}</v></c>')
            else:
                s_idx = sst.add(val)
                parts.append(f'<c r="{ref}" t="s" s="{style}"><v>{s_idx}</v></c>')
        parts.append("</row>")
    parts.append("</sheetData>")

    if autofilter and rows:
        last_col = col_letter(len(col_widths))
        parts.append(f'<autoFilter ref="A1:{last_col}{len(rows)}"/>')

    rels_xml = None
    if hyperlinks:
        parts.append("<hyperlinks>")
        rel_parts = [
            '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>',
            '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">',
        ]
        for h_idx, (ref, url) in enumerate(hyperlinks, 1):
            rid = f"rId{h_idx}"
            parts.append(f'<hyperlink ref="{ref}" r:id="{rid}"/>')
            rel_parts.append(
                f'<Relationship Id="{rid}" '
                f'Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/hyperlink" '
                f'Target="{escape(url)}" TargetMode="External"/>'
            )
        parts.append("</hyperlinks>")
        rel_parts.append("</Relationships>")
        rels_xml = "".join(rel_parts).encode("utf-8")

    parts.append("</worksheet>")
    return "".join(parts).encode("utf-8"), rels_xml


def write_xlsx(out_path, sheets):
    """sheets: list of (sheet_name, sheet_xml_bytes, rels_xml_bytes_or_None)"""
    sst_bytes = None  # injected via caller
    raise NotImplementedError


def save_workbook(out_path, sheet_specs, sst):
    """sheet_specs: list of (name, rows, col_widths, freeze_row, autofilter)"""
    built = []
    for name, rows, widths, freeze_row, autofilter in sheet_specs:
        s_xml, r_xml = build_sheet_xml(rows, widths, sst, freeze_row=freeze_row, autofilter=autofilter)
        built.append((name, s_xml, r_xml))

    ct_parts = [
        '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>',
        '<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">',
        '<Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/>',
        '<Default Extension="xml" ContentType="application/xml"/>',
        '<Override PartName="/xl/workbook.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.sheet.main+xml"/>',
        '<Override PartName="/xl/styles.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.styles+xml"/>',
        '<Override PartName="/xl/sharedStrings.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.sharedStrings+xml"/>',
    ]
    for i in range(1, len(built) + 1):
        ct_parts.append(
            f'<Override PartName="/xl/worksheets/sheet{i}.xml" '
            f'ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.worksheet+xml"/>'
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
        'xmlns:r="http://schemas.openxmlformats.org/officeDocument/2006/relationships">',
        "<sheets>",
    ]
    wb_rels_parts = [
        '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>',
        '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">',
    ]
    for i, (name, _, _) in enumerate(built, 1):
        wb_parts.append(f'<sheet name="{escape(name)}" sheetId="{i}" r:id="rId{i}"/>')
        wb_rels_parts.append(
            f'<Relationship Id="rId{i}" '
            f'Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/worksheet" '
            f'Target="worksheets/sheet{i}.xml"/>'
        )
    sid = len(built) + 1
    wb_rels_parts.append(
        f'<Relationship Id="rId{sid}" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/styles" Target="styles.xml"/>'
    )
    wb_rels_parts.append(
        f'<Relationship Id="rId{sid + 1}" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/sharedStrings" Target="sharedStrings.xml"/>'
    )
    wb_parts.append("</sheets></workbook>")
    wb_rels_parts.append("</Relationships>")

    out_path = Path(out_path)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(out_path, "w", compression=zipfile.ZIP_DEFLATED) as zf:
        zf.writestr("[Content_Types].xml", "".join(ct_parts).encode("utf-8"))
        zf.writestr("_rels/.rels", root_rels)
        zf.writestr("xl/workbook.xml", "".join(wb_parts).encode("utf-8"))
        zf.writestr("xl/_rels/workbook.xml.rels", "".join(wb_rels_parts).encode("utf-8"))
        zf.writestr("xl/styles.xml", STYLES_XML)
        zf.writestr("xl/sharedStrings.xml", sst.to_xml())
        for i, (_, s_xml, r_xml) in enumerate(built, 1):
            zf.writestr(f"xl/worksheets/sheet{i}.xml", s_xml)
            if r_xml:
                zf.writestr(f"xl/worksheets/_rels/sheet{i}.xml.rels", r_xml)

    # Self-verify ZIP integrity and parse every XML inside
    with zipfile.ZipFile(out_path, "r") as zf:
        bad = zf.testzip()
        if bad:
            raise RuntimeError(f"Corrupt zip entry: {bad}")
        for info in zf.infolist():
            ET.fromstring(zf.read(info.filename))


def main():
    ap = argparse.ArgumentParser(description="Build formatted Excel workbook with paper abstracts & Chinese summaries")
    ap.add_argument("--snapshot-dir", required=True)
    ap.add_argument("--abstracts", required=True)
    ap.add_argument("--summaries", required=True)
    ap.add_argument("--sync-manifest", default="")
    ap.add_argument("--out", required=True)
    args = ap.parse_args()

    snap = Path(args.snapshot_dir)
    meta = json.loads((snap / "metadata.json").read_text(encoding="utf-8"))
    core_rows = [json.loads(l) for l in (snap / "core_papers.jsonl").read_text(encoding="utf-8").splitlines() if l.strip()]
    sup_rows = [json.loads(l) for l in (snap / "support_papers.jsonl").read_text(encoding="utf-8").splitlines() if l.strip()]
    abstracts = json.loads(Path(args.abstracts).read_text(encoding="utf-8"))
    summaries = json.loads(Path(args.summaries).read_text(encoding="utf-8"))
    synced = set()
    if args.sync_manifest and Path(args.sync_manifest).exists():
        synced = set(json.loads(Path(args.sync_manifest).read_text(encoding="utf-8")).get("papers", {}).keys())

    # 1. Overview Sheet
    ov_rows = [
        [(f"AI MR/AR 眼镜 Lean 4 形式化论文精选清单（{meta['snapshot_date']}）", 3), ("", 3), ("", 3), ("", 3), ("", 3), ("", 3)],
        [("项目仓库", 4), ("https://github.com/wchange77/formal-papers", 5, "https://github.com/wchange77/formal-papers"), ("上游目录快照", 4), (meta["upstream_manifest"]["built_at"], 0), ("决策模型", 4), ("Ubuntu Karpo Decision 4B", 0)],
        [("上游全库篇数", 4), (meta["upstream_manifest"]["total_catalog_papers"], 7), ("一阶段预筛候选", 4), (meta["candidate_pool_size"], 7), ("入选合计", 4), (len(core_rows) + len(sup_rows), 7)],
        [("Core 核心直相关", 4), (len(core_rows), 7), ("Support 底层支撑", 4), (len(sup_rows), 7), ("已同步核心 Lean 源码", 4), (len(synced), 7)],
        [("", 0), ("", 0), ("", 0), ("", 0), ("", 0), ("", 0)],
        [("各工程赛道统计（点击底部工作表查看逐篇中文摘要解读与原文 Abstract）", 4), ("", 4), ("", 4), ("", 4), ("", 4), ("", 4)],
        [("赛道代码", 1), ("赛道中文名称", 1), ("Core 核心篇数", 1), ("Support 支撑篇数", 1), ("合计篇数", 1), ("占比(占入选)", 1)],
    ]
    c_trk = Counter(r["track"] for r in core_rows)
    s_trk = Counter(r["track"] for r in sup_rows)
    tot_sel = len(core_rows) + len(sup_rows)
    for t in TRACK_ORDER:
        cc, sc = c_trk[t], s_trk[t]
        ov_rows.append([
            (t, 9), (TRACK_ZH[t], 0), (cc, 7), (sc, 7), (cc + sc, 7), (f"{(cc + sc) / tot_sel * 100:.1f}%", 9)
        ])
    ov_rows.append([
        ("TOTAL", 4), ("全部 8 大赛道总计", 4), (len(core_rows), 7), (len(sup_rows), 7), (tot_sel, 7), ("100.0%", 9)
    ])
    ov_rows.append([("", 0)] * 6)
    ov_rows.append([("工作表导航说明", 4), ("", 4), ("", 4), ("", 4), ("", 4), ("", 4)])
    ov_rows.append([("工作表名称", 1), ("篇数", 1), ("核心内容说明", 1), ("", 1), ("", 1), ("", 1)])
    ov_rows.append([("核心论文_Core_213", 9), (len(core_rows), 7), ("直接面向 SLAM/定位/手眼追踪/3D视觉/光学/端侧AI/Runtime/音频，含中文简要解读、AI眼镜应用场景、英文原Abstract、可点击链接与本仓Lean源码路径", 0), ("", 0), ("", 0), ("", 0)])
    ov_rows.append([("底层支撑_Support_1655", 9), (len(sup_rows), 7), ("流形优化、凸/非凸/SDP、控制理论、概率滤波、数值分析、信息论与ML理论等支撑论文，同样逐篇配中文简要解读与英文原Abstract", 0), ("", 0), ("", 0), ("", 0)])
    ov_rows.append([("PaperLib_XR映射_14", 9), (len(PAPERLIB_XR_MAP), 7), ("主仓 PaperLib 公共 Lean 4 地基库中与 AI MR/AR 眼镜最相关的 14 个主题目录对照", 0), ("", 0), ("", 0), ("", 0)])

    # 2. Core Sheet (213 papers)
    core_header = [
        ("#", 1), ("赛道", 1), ("Core概率", 1), ("年份", 1), ("arXiv主分类", 1),
        ("论文标题", 1), ("中文简要解读（基于真实 Abstract）", 1), ("对 AI MR/AR 眼镜的价值", 1),
        ("英文原文 Abstract", 1), ("定理数", 1), ("Lean行数", 1), ("验证状态", 1),
        ("arXiv链接", 1), ("本仓Lean源码", 1),
    ]
    core_table = [core_header]
    for i, r in enumerate(core_rows, 1):
        aid = r["arxiv_id"]
        slug = r["slug"]
        abs_en = abstracts.get(aid, "(arXiv abstract unavailable)")
        sm = summaries.get(slug, {})
        zh_sum = sm.get("zh_summary", "")
        xr_val = sm.get("xr_value", "")
        st = 2 if i % 2 == 0 else 0
        arxiv_url = f"https://arxiv.org/abs/{aid}"
        if slug in synced:
            src_cell = (
                f"curated/papers/{r['year']}/{slug}/",
                5,
                f"https://github.com/wchange77/formal-papers/tree/main/curated/papers/{r['year']}/{slug}",
            )
        else:
            src_cell = (
                "上游已移除(见清单)",
                9,
                f"https://google-deepmind.github.io/formal-papers/#/paper/{slug}",
            )
        core_table.append([
            (i, 7),
            (TRACK_ZH.get(r["track"], r["track"]), st),
            (r["p_core"], 6),
            (r["year"], 9),
            (r["primary_category"], 9),
            (r["title"], st),
            (zh_sum, 8),
            (xr_val, 8),
            (abs_en, st),
            (r["theorem_count"], 7),
            (r["loc"], 7),
            (AXIOM_ZH.get(r["axiom_tier"], r["axiom_tier"]), 9),
            (f"arXiv:{aid}", 5, arxiv_url),
            src_cell,
        ])

    # 3. Support Sheet (1,655 papers)
    sup_header = [
        ("#", 1), ("赛道", 1), ("Support概率", 1), ("Core概率", 1), ("年份", 1),
        ("arXiv主分类", 1), ("论文标题", 1), ("中文简要解读（基于真实 Abstract）", 1),
        ("英文原文 Abstract", 1), ("定理数", 1), ("Lean行数", 1), ("验证状态", 1),
        ("arXiv链接", 1), ("上游Lean源码", 1),
    ]
    sup_table = [sup_header]
    for i, r in enumerate(sup_rows, 1):
        aid = r["arxiv_id"]
        slug = r["slug"]
        abs_en = abstracts.get(aid, "(arXiv abstract unavailable)")
        sm = summaries.get(slug, {})
        zh_sum = sm.get("zh_summary", "")
        st = 2 if i % 2 == 0 else 0
        arxiv_url = f"https://arxiv.org/abs/{aid}"
        gh_url = f"https://github.com/google-deepmind/{r['repo_name']}/tree/main/{r['repo_subdir'].rstrip('/')}"
        sup_table.append([
            (i, 7),
            (TRACK_ZH.get(r["track"], r["track"]), st),
            (r["p_support"], 6),
            (r["p_core"], 6),
            (r["year"], 9),
            (r["primary_category"], 9),
            (r["title"], st),
            (zh_sum, 8),
            (abs_en, st),
            (r["theorem_count"], 7),
            (r["loc"], 7),
            (AXIOM_ZH.get(r["axiom_tier"], r["axiom_tier"]), 9),
            (f"arXiv:{aid}", 5, arxiv_url),
            (r["repo_name"], 5, gh_url),
        ])

    # 4. PaperLib Sheet
    pl_table = [[("优先级", 1), ("PaperLib 路径", 1), ("中文主题", 1), ("Lean 模块数", 1), ("对 AI MR/AR 眼镜的工程/数学用途", 1)]]
    for i, (prio, path_s, zh, mods, usage) in enumerate(PAPERLIB_XR_MAP, 1):
        st = 2 if i % 2 == 0 else 0
        pl_url = f"https://github.com/wchange77/formal-papers/tree/main/{path_s}"
        pl_table.append([(prio, 9), (path_s, 5, pl_url), (zh, st), (mods, 7), (usage, st)])

    sst = SharedStrings()
    sheet_specs = [
        ("总览看板", ov_rows, [22, 34, 16, 20, 20, 26], 0, False),
        (f"核心论文_Core_{len(core_rows)}", core_table, [6, 26, 10, 8, 13, 38, 48, 34, 62, 10, 11, 16, 16, 30], 1, True),
        (f"底层支撑_Support_{len(sup_rows)}", sup_table, [6, 26, 11, 10, 8, 13, 38, 48, 62, 10, 11, 16, 16, 22], 1, True),
        (f"PaperLib_XR映射_{len(PAPERLIB_XR_MAP)}", pl_table, [10, 28, 14, 14, 64], 1, True),
    ]
    save_workbook(args.out, sheet_specs, sst)
    print(f"Wrote & verified {args.out} ({Path(args.out).stat().st_size / 1024 / 1024:.2f} MiB, {len(sst.items):,} shared strings)")


if __name__ == "__main__":
    main()
