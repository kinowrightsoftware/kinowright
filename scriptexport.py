from __future__ import annotations

import datetime
import html as _html
import io
import json
import re
import textwrap
import uuid
import zipfile
import xml.etree.ElementTree as ET

import scriptcore as sc
import strings

def _S(_group, _key, **kw):
    text = getattr(strings, _group)[_key]
    return text.format(**kw) if kw else text

CELL_TW = 144
LINE_TW = 240


def _runs(text, fmt, flags=0):
    n = len(text)
    if not sc.fmt_active(fmt, n):
        fmt = [sc.PLAIN] * n
    out, i = [], 0
    while i < n:
        st = tuple(fmt[i])
        j = i
        while j < n and tuple(fmt[j]) == st:
            j += 1
        out.append((text[i:j], st[0] | flags, st[1], st[2]))
        i = j
    return out or [("", flags, "", "")]


def _shown(el):
    t = el.text.upper() if el.kind in sc.CAPS else el.text
    if len(t) != len(el.text):
        return el.text, el.fmt
    return t, el.fmt


def layout_items(elements, meta):
    sc.set_page(meta)
    sc.settle_act_breaks(elements)
    left_on, right_on = sc.number_sides(meta)
    nums, omitted, runs = sc.analyze(elements, sc.omit_thru(meta))
    rights = sc.dual_right_map(elements)
    lefts, rset = set(rights.values()), set(rights)
    auto = sc.auto_contd(elements, omitted, meta)
    out, side = [], None
    for i, el in enumerate(elements):
        if not el.text.strip() and el.kind != sc.IMAGE:
            continue
        if el.kind == sc.CHARACTER:
            side = 0 if i in lefts else (1 if i in rset else None)
        elif el.kind not in sc.SPEECH:
            side = None
        if i in runs:
            col, width, before, align = sc.LAYOUT[sc.SCENE]
            t, fmt, flags = sc.run_text(runs[i]), [], 0
            label = sc.run_label(runs[i])
            kind = sc.SCENE
        elif omitted[i]:
            continue
        else:
            kind = el.kind
            lay = (sc.DUAL_LAYOUT.get(side, {}).get(kind) if side is not None else None) or sc.LAYOUT[kind]
            col, width, before, align = lay
            if el.align in sc.ALIGN_KEYS:
                align = el.align
            t, fmt = sc.affixed(kind, *_shown(el))
            if i in auto and kind == sc.CHARACTER:
                t, fmt = sc.contd_cue(t, fmt, meta)
            flags = sc.ELEM_STYLE.get(kind, 0)
            label = str(el.snum or nums[i]) if nums[i] is not None else None
        out.append(dict(i=i, kind=kind, text=t, fmt=fmt, flags=flags, align=align, col=col, width=width,
                        before=before, label=label if (left_on or right_on) else None,
                        left_on=left_on, right_on=right_on, pbreak=el.pbreak or el.autobreak, side=side, note=el.note))
    return out


def _blocks(items):
    out, k = [], 0
    while k < len(items):
        it = items[k]
        if it["side"] == 0:
            L, R = [], []
            while k < len(items) and items[k]["side"] == 0:
                L.append(items[k])
                k += 1
            while k < len(items) and items[k]["side"] == 1:
                R.append(items[k])
                k += 1
            if R:
                out.append(("dual", L, R))
            else:
                out.extend(("one", x) for x in L)
            continue
        out.append(("one", it))
        k += 1
    return out


def _title_lines(meta):
    out = []
    t = (meta.get("title") or "").upper()
    for k in ("season_episode", "episode_title"):
        pass
    out.append((t, "center"))
    for k in ("season_episode", "episode_title"):
        if meta.get(k):
            out.append(("", "center"))
            out.append((meta[k], "center"))
    if meta.get("author"):
        out.append(("", "center"))
        out.append((meta.get("written_by") or _S('EXPORT_TEXT', 'written_by'), "center"))
        out.append(("", "center"))
        for ln in meta["author"].split("\n"):
            out.append((ln, "center"))
    if meta.get("based_on"):
        out.append(("", "center"))
        out.append((meta["based_on"], "center"))
    return out, [ln for ln in (meta.get("contact") or "").split("\n") if ln], \
        [meta[k] for k in ("network", "production_company") if meta.get(k)], \
        meta.get("draft_date") or "", meta.get("production_no") or "", meta.get("copyright") or ""


_ASCII = {"\u2018": "'", "\u2019": "'", "\u201c": '"', "\u201d": '"', "\u2013": "-", "\u2014": "--",
          "\u2026": "...", "\xa0": " "}


def to_avid_txt(elements, meta) -> bytes:
    items = layout_items(elements, meta)
    lines = []
    for b in _blocks(items):
        seq = [b[1]] if b[0] == "one" else b[1] + b[2]
        for it in seq:
            if it["kind"] == sc.IMAGE:
                continue
            col, width, before, align = it["col"], it["width"], it["before"], it["align"]
            if it["side"] is not None:
                col, width, _b, align = sc.LAYOUT.get(it["kind"], (col, width, before, align))
            text = it["text"].replace("\n", " ")
            for k, v in _ASCII.items():
                text = text.replace(k, v)
            if it["kind"] in sc.SPEECH and lines and lines[-1].strip() and it["kind"] != sc.CHARACTER:
                gap = 0
            else:
                gap = min(before, 1) if lines else 0
            lines.extend([""] * gap)
            ind = " " * max(0, col - sc.PAGE_LEFT + 0)
            ind = " " * col
            wrapped = textwrap.wrap(text, width=max(10, width), break_long_words=True, break_on_hyphens=False) or [""]
            for w in wrapped:
                if align == "right":
                    w = w.rjust(width)
                elif align == "center":
                    w = w.center(width).rstrip()
                lines.append((" " * col + w).rstrip())
    txt = "\r\n".join(lines).strip("\r\n") + "\r\n"
    return txt.encode("cp1252", "replace")


def _xhtml_runs(text, fmt, flags=0):
    out = []
    for seg, fl, fg, bg in _runs(text, fmt, flags):
        s = _html.escape(seg).replace("\n", "<br/>")
        css = []
        if fg:
            css.append("color:" + fg)
        if bg:
            css.append("background:" + bg)
        if fl & sc.UNDERLINE and fl & sc.STRIKE:
            css.append("text-decoration:underline line-through")
        elif fl & sc.UNDERLINE:
            css.append("text-decoration:underline")
        elif fl & sc.STRIKE:
            css.append("text-decoration:line-through")
        if fl & sc.BOLD:
            css.append("font-weight:bold")
        if fl & sc.ITALIC:
            css.append("font-style:italic")
        out.append('<span style="%s">%s</span>' % (";".join(css), s) if css else s)
    return "".join(out)


def to_epub(elements, meta) -> bytes:
    items = layout_items(elements, meta)
    title = meta.get("title") or (_S('EXPORT_TEXT', 'a_v_script') if sc.AV_COLUMNS else "Screenplay")
    author = (meta.get("author") or "").replace("\n", ", ")
    uid = "urn:uuid:" + str(uuid.uuid4())
    em = 0.6
    body, toc, n = [], [], 0
    for b in _blocks(items):
        if b[0] == "dual":
            L = "".join(_p_html(it, em, 0) for it in b[1])
            R = "".join(_p_html(it, em, 1) for it in b[2])
            body.append('<div class="dual"><div class="dl">%s</div><div class="dr">%s</div></div>' % (L, R))
            continue
        it = b[1]
        anchor = ""
        if it["kind"] == sc.SCENE:
            n += 1
            anchor = ' id="s%d"' % n
            toc.append((n, it["text"]))
        body.append(_p_html(it, em, None, anchor))
    css = ("body{font-family:'Courier New',Courier,monospace;font-size:1em;line-height:1.2;margin:0}"
           "p{margin:0;white-space:pre-wrap;orphans:2;widows:2}"
           ".dual{display:flex}.dual>div{width:50%}"
           ".tp{text-align:center}.tp p{margin:0}.pb{page-break-before:always;break-before:page}"
           "p.k{page-break-after:avoid}")
    tp, contact, orgs, ddate, pno, cr = _title_lines(meta)
    tpx = ['<div class="tp" style="margin-top:12em">']
    for t, _a in tp:
        tpx.append("<p>%s</p>" % (_html.escape(t) or "&#160;"))
    tpx.append("</div>")
    if contact or orgs or ddate:
        tpx.append('<div style="margin-top:6em">')
        for ln in contact + orgs + ([ddate] if ddate else []):
            tpx.append("<p>%s</p>" % _html.escape(ln))
        tpx.append("</div>")
    xh = ('<?xml version="1.0" encoding="utf-8"?>\n<!DOCTYPE html>\n<html xmlns="http://www.w3.org/1999/xhtml" '
          'xmlns:epub="http://www.idpf.org/2007/ops" lang="en"><head><meta charset="utf-8"/><title>%s</title>'
          '<link rel="stylesheet" type="text/css" href="style.css"/></head><body>%s</body></html>')
    title_xhtml = xh % (_html.escape(title), "".join(tpx))
    script_xhtml = xh % (_html.escape(title), "\n".join(body))
    nav = ('<?xml version="1.0" encoding="utf-8"?>\n<!DOCTYPE html>\n<html xmlns="http://www.w3.org/1999/xhtml" '
           'xmlns:epub="http://www.idpf.org/2007/ops"><head><title>Contents</title></head><body>'
           '<nav epub:type="toc" id="toc"><h1>Contents</h1><ol><li><a href="title.xhtml">Title page</a></li>%s</ol></nav>'
           '</body></html>') % "".join('<li><a href="script.xhtml#s%d">%s</a></li>' % (k, _html.escape(t)) for k, t in toc)
    ncx = ('<?xml version="1.0" encoding="utf-8"?>\n<ncx xmlns="http://www.daisy.org/z3986/2005/ncx/" version="2005-1">'
           '<head><meta name="dtb:uid" content="%s"/></head><docTitle><text>%s</text></docTitle><navMap>'
           '<navPoint id="n0" playOrder="1"><navLabel><text>Title page</text></navLabel><content src="title.xhtml"/></navPoint>%s'
           '</navMap></ncx>') % (uid, _html.escape(title), "".join(
               '<navPoint id="n%d" playOrder="%d"><navLabel><text>%s</text></navLabel><content src="script.xhtml#s%d"/></navPoint>'
               % (k, k + 1, _html.escape(t), k) for k, t in toc))
    now = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    opf = ('<?xml version="1.0" encoding="utf-8"?>\n<package xmlns="http://www.idpf.org/2007/opf" version="3.0" '
           'unique-identifier="uid"><metadata xmlns:dc="http://purl.org/dc/elements/1.1/">'
           '<dc:identifier id="uid">%s</dc:identifier><dc:title>%s</dc:title>%s<dc:language>en</dc:language>'
           '<meta property="dcterms:modified">%s</meta></metadata><manifest>'
           '<item id="nav" href="nav.xhtml" media-type="application/xhtml+xml" properties="nav"/>'
           '<item id="ncx" href="toc.ncx" media-type="application/x-dtbncx+xml"/>'
           '<item id="css" href="style.css" media-type="text/css"/>'
           '<item id="title" href="title.xhtml" media-type="application/xhtml+xml"/>'
           '<item id="script" href="script.xhtml" media-type="application/xhtml+xml"/></manifest>'
           '<spine toc="ncx"><itemref idref="title"/><itemref idref="script"/></spine></package>'
           ) % (uid, _html.escape(title), ("<dc:creator>%s</dc:creator>" % _html.escape(author)) if author else "", now)
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w") as z:
        z.writestr(zipfile.ZipInfo("mimetype"), "application/epub+zip", compress_type=zipfile.ZIP_STORED)
        z.writestr("META-INF/container.xml",
                   '<?xml version="1.0"?><container version="1.0" xmlns="urn:oasis:names:tc:opendocument:xmlns:container">'
                   '<rootfiles><rootfile full-path="OEBPS/content.opf" media-type="application/oebps-package+xml"/>'
                   '</rootfiles></container>', compress_type=zipfile.ZIP_DEFLATED)
        for name, data in (("content.opf", opf), ("nav.xhtml", nav), ("toc.ncx", ncx), ("style.css", css),
                           ("title.xhtml", title_xhtml), ("script.xhtml", script_xhtml)):
            z.writestr("OEBPS/" + name, data, compress_type=zipfile.ZIP_DEFLATED)
    return buf.getvalue()


def _p_html(it, em, dual, anchor=""):
    col, width, before = it["col"], it["width"], it["before"]
    if dual is not None:
        base = 15 if dual == 0 else 47 - 2
        ml = (col - (15 if dual == 0 else 45)) * em
    else:
        ml = (col - sc.PAGE_LEFT) * em
    style = "margin:%dem 0 0 %.2fem;width:%.2fem;text-align:%s" % (before if not dual and dual is not None else before,
                                                                  max(0, ml), width * em,
                                                                  it["align"] if it["align"] in sc.ALIGN_KEYS else "left")
    cls = ' class="pb k"' if it["pbreak"] else (' class="k"' if it["kind"] in (sc.SCENE, sc.CHARACTER, sc.PAREN) else "")
    num = ""
    if it["label"] and it["kind"] == sc.SCENE:
        lab = _html.escape(it["label"])
        num = '<span style="display:inline-block;width:4em;margin-left:-5em;text-align:right">%s</span>' % lab \
            if it["left_on"] else ""
        if it["right_on"]:
            num += '<span style="float:right;margin-right:-5em">%s</span>' % lab
    return "<p%s%s style=\"%s\">%s%s</p>" % (anchor, cls, style, num, _xhtml_runs(it["text"], it["fmt"], it["flags"]))


def _x(s):
    return (s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;"))


def _slug(kind):
    return "KW" + re.sub(r"[^A-Za-z0-9]", "", kind)


def _w_run(seg, fl, fg, bg, font_attr=""):
    props = []
    if fl & sc.BOLD:
        props.append("<w:b/>")
    if fl & sc.ITALIC:
        props.append("<w:i/>")
    if fl & sc.STRIKE:
        props.append("<w:strike/>")
    if fg:
        props.append('<w:color w:val="%s"/>' % fg.lstrip("#").upper())
    if fl & sc.UNDERLINE:
        props.append('<w:u w:val="single"/>')
    if bg:
        props.append('<w:shd w:val="clear" w:color="auto" w:fill="%s"/>' % bg.lstrip("#").upper())
    rpr = "<w:rPr>%s</w:rPr>" % "".join(props) if props else ""
    parts = seg.split("\n")
    xs = []
    for k, part in enumerate(parts):
        if k:
            xs.append("<w:br/>")
        if part:
            xs.append('<w:t xml:space="preserve">%s</w:t>' % _x(part))
    return "<w:r>%s%s</w:r>" % (rpr, "".join(xs))


def _w_para(it, cell_start=None):
    col, width = it["col"], it["width"]
    kind = it["kind"]
    base_col = sc.LAYOUT[kind][0] if it["side"] is None else None
    ppr = ["<w:pStyle w:val=\"%s\"/>" % _slug(kind)]
    if kind in (sc.SCENE, sc.CHARACTER, sc.PAREN):
        ppr.append("<w:keepNext/>")
    if it["pbreak"]:
        ppr.append("<w:pageBreakBefore/>")
    tabs = ""
    lab = it["label"] if kind == sc.SCENE else None
    left_tw = (col - (sc.PAGE_LEFT if cell_start is None else cell_start)) * CELL_TW
    right_tw = max(0, (sc.PAGE_RIGHT - (col + width))) * CELL_TW if cell_start is None else \
        max(0, ((cell_start + (45 - 15 if cell_start == sc.PAGE_LEFT else sc.PAGE_RIGHT - 45)) - (col + width))) * CELL_TW
    ind = None
    if it["side"] is not None or (base_col is not None and False):
        ind = '<w:ind w:left="%d" w:right="%d"/>' % (max(0, left_tw), right_tw)
    if lab and (it["left_on"] or it["right_on"]):
        hang = left_tw + 4 * CELL_TW
        ind = '<w:ind w:left="%d" w:right="%d" w:hanging="%d"/>' % (max(0, left_tw), right_tw, hang)
        if it["right_on"]:
            tabs = '<w:tabs><w:tab w:val="right" w:pos="%d"/></w:tabs>' % ((sc.PAGE_RIGHT - sc.PAGE_LEFT + 2) * CELL_TW - left_tw + left_tw)
    if tabs:
        ppr.append(tabs)
    if it["side"] is not None:
        ppr.append('<w:spacing w:before="%d" w:after="0" w:line="240" w:lineRule="exact"/>' % (it["before"] * LINE_TW))
    if ind:
        ppr.append(ind)
    al = {"left": "left", "center": "center", "right": "right", "justify": "both"}.get(it["align"], "left")
    if al != {"left": "left", "center": "center", "right": "right", "justify": "both"}.get(sc.LAYOUT[kind][3], "left") or it["side"] is not None:
        ppr.append('<w:jc w:val="%s"/>' % al)
    runs = []
    if lab and it["left_on"]:
        runs.append(_w_run(lab, 0, "", ""))
        runs.append("<w:r><w:tab/></w:r>")
    runs.extend(_w_run(s, f, c, b) for s, f, c, b in _runs(it["text"], it["fmt"], it["flags"]))
    if lab and it["right_on"]:
        runs.append("<w:r><w:tab/></w:r>")
        runs.append(_w_run(lab, 0, "", ""))
    return "<w:p><w:pPr>%s</w:pPr>%s</w:p>" % ("".join(ppr), "".join(runs))


def to_docx(elements, meta) -> bytes:
    items = layout_items(elements, meta)
    sc.set_page(meta)
    font = (meta.get("font_family") or "Courier New").replace('"', "")
    page_w, page_h = int(round(sc.PAGE_W * 20)), int(round(sc.PAGE_H * 20))
    mar_l = sc.PAGE_LEFT * CELL_TW
    mar_r = max(720, page_w - sc.PAGE_RIGHT * CELL_TW)
    used = []
    for it in items:
        if it["kind"] not in used:
            used.append(it["kind"])
    styles = ['<w:style w:type="paragraph" w:default="1" w:styleId="Normal"><w:name w:val="Normal"/><w:qFormat/>'
              '<w:pPr><w:spacing w:after="0" w:line="240" w:lineRule="exact"/></w:pPr>'
              '<w:rPr><w:rFonts w:ascii="%s" w:hAnsi="%s" w:cs="%s" w:eastAsia="%s"/><w:sz w:val="24"/><w:szCs w:val="24"/></w:rPr></w:style>'
              % ((font,) * 4)]
    for k in used + [sc.ACTION]:
        if k == sc.ACTION and k in used and styles and False:
            continue
        col, width, before, align = sc.LAYOUT[k]
        left = (col - sc.PAGE_LEFT) * CELL_TW
        right = max(0, (sc.PAGE_RIGHT - (col + width))) * CELL_TW
        fl = sc.ELEM_STYLE.get(k, 0)
        rpr = ("<w:b/>" if fl & sc.BOLD else "") + ("<w:i/>" if fl & sc.ITALIC else "") + \
              ('<w:u w:val="single"/>' if fl & sc.UNDERLINE else "") + ("<w:strike/>" if fl & sc.STRIKE else "")
        jc = {"left": "left", "center": "center", "right": "right", "justify": "both"}.get(align, "left")
        sid = _slug(k)
        if any(s.startswith('<w:style w:type="paragraph" w:styleId="%s"' % sid) for s in styles):
            continue
        styles.append('<w:style w:type="paragraph" w:styleId="%s"><w:name w:val="%s"/><w:basedOn w:val="Normal"/><w:qFormat/>'
                      '<w:pPr><w:spacing w:before="%d" w:after="0" w:line="240" w:lineRule="exact"/>'
                      '<w:ind w:left="%d" w:right="%d"/><w:jc w:val="%s"/></w:pPr>%s</w:style>'
                      % (sid, _x(k), before * LINE_TW, left, right, jc, "<w:rPr>%s</w:rPr>" % rpr if rpr else ""))
    styles_xml = ('<?xml version="1.0" encoding="UTF-8" standalone="yes"?><w:styles xmlns:w="http://schemas.openxmlformats.org/wordprocessingml/2006/main">'
                  '<w:docDefaults><w:rPrDefault><w:rPr><w:rFonts w:ascii="%s" w:hAnsi="%s" w:cs="%s"/><w:sz w:val="24"/></w:rPr></w:rPrDefault></w:docDefaults>%s</w:styles>'
                  % (font, font, font, "".join(styles)))
    body = []
    tp, contact, orgs, ddate, pno, cr = _title_lines(meta)
    has_title = any(t for t, _a in tp) or contact
    sect_common = ('<w:pgSz w:w="%d" w:h="%d"/><w:pgMar w:top="1440" w:right="%d" w:bottom="1440" w:left="%d" '
                   'w:header="720" w:footer="720" w:gutter="0"/>' % (page_w, page_h, mar_r, mar_l))
    if has_title:
        body.append('<w:p><w:pPr><w:spacing w:before="%d" w:after="0"/><w:jc w:val="center"/></w:pPr></w:p>' % (9 * LINE_TW))
        for t, a in tp:
            body.append('<w:p><w:pPr><w:jc w:val="center"/></w:pPr>%s</w:p>' % (_w_run(t, 0, "", "") if t else ""))
        side = contact + orgs
        if side or ddate or pno:
            body.append('<w:p><w:pPr><w:spacing w:before="%d"/></w:pPr></w:p>' % (8 * LINE_TW))
            for ln in side:
                body.append('<w:p><w:r><w:t xml:space="preserve">%s</w:t></w:r></w:p>' % _x(ln))
            for ln in ([pno] if pno else []) + ([ddate] if ddate else []):
                body.append('<w:p><w:pPr><w:jc w:val="right"/></w:pPr><w:r><w:t xml:space="preserve">%s</w:t></w:r></w:p>' % _x(ln))
        body.append('<w:p><w:pPr><w:sectPr><w:type w:val="nextPage"/>%s</w:sectPr></w:pPr></w:p>' % sect_common)
    for b in _blocks(items):
        if b[0] == "one":
            if b[1]["kind"] == sc.IMAGE:
                continue
            body.append(_w_para(b[1]))
        else:
            c0, c1 = sc.PAGE_LEFT, 45
            w0, w1 = (45 - sc.PAGE_LEFT) * CELL_TW, (sc.PAGE_RIGHT - 45) * CELL_TW
            L = "".join(_w_para(x, c0) for x in b[1])
            R = "".join(_w_para(x, c1) for x in b[2])
            body.append('<w:tbl><w:tblPr><w:tblW w:w="%d" w:type="dxa"/><w:tblLayout w:type="fixed"/>'
                        '<w:tblCellMar><w:left w:w="0" w:type="dxa"/><w:right w:w="0" w:type="dxa"/></w:tblCellMar></w:tblPr>'
                        '<w:tblGrid><w:gridCol w:w="%d"/><w:gridCol w:w="%d"/></w:tblGrid><w:tr>'
                        '<w:tc><w:tcPr><w:tcW w:w="%d" w:type="dxa"/></w:tcPr>%s</w:tc>'
                        '<w:tc><w:tcPr><w:tcW w:w="%d" w:type="dxa"/></w:tcPr>%s</w:tc></w:tr></w:tbl>'
                        % (w0 + w1, w0, w1, w0, L, w1, R))
            body.append('<w:p><w:pPr><w:spacing w:before="0" w:after="0" w:line="240" w:lineRule="exact"/></w:pPr></w:p>')
    first_numbered = bool(meta.get("page_first"))
    start = int(meta.get("page_start") or 1)
    final_sect = ('<w:sectPr><w:headerReference w:type="default" r:id="rIdH1"/>%s%s%s<w:pgNumType w:start="%d"/>%s</w:sectPr>'
                  % ("" if first_numbered else '<w:headerReference w:type="first" r:id="rIdH2"/>', sect_common, "",
                     start, "" if first_numbered else "<w:titlePg/>"))
    final_sect = ('<w:sectPr><w:headerReference w:type="default" r:id="rIdH1"/>%s%s<w:pgNumType w:start="%d"/>%s</w:sectPr>'
                  % ("" if first_numbered else '<w:headerReference w:type="first" r:id="rIdH2"/>', sect_common, start,
                     "" if first_numbered else "<w:titlePg/>"))
    ns = ('xmlns:w="http://schemas.openxmlformats.org/wordprocessingml/2006/main" '
          'xmlns:r="http://schemas.openxmlformats.org/officeDocument/2006/relationships"')
    doc = '<?xml version="1.0" encoding="UTF-8" standalone="yes"?><w:document %s><w:body>%s%s</w:body></w:document>' % (
        ns, "".join(body), final_sect)
    hdr_text = ""
    header1 = ('<?xml version="1.0" encoding="UTF-8" standalone="yes"?><w:hdr %s><w:p><w:pPr><w:jc w:val="right"/></w:pPr>'
               '<w:r><w:fldChar w:fldCharType="begin"/></w:r><w:r><w:instrText xml:space="preserve"> PAGE </w:instrText></w:r>'
               '<w:r><w:fldChar w:fldCharType="separate"/></w:r><w:r><w:t>2</w:t></w:r><w:r><w:fldChar w:fldCharType="end"/></w:r>'
               '<w:r><w:t>.</w:t></w:r></w:p></w:hdr>' % ns)
    header2 = '<?xml version="1.0" encoding="UTF-8" standalone="yes"?><w:hdr %s><w:p/></w:hdr>' % ns
    ctypes = ('<?xml version="1.0" encoding="UTF-8" standalone="yes"?><Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">'
              '<Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/>'
              '<Default Extension="xml" ContentType="application/xml"/>'
              '<Override PartName="/word/document.xml" ContentType="application/vnd.openxmlformats-officedocument.wordprocessingml.document.main+xml"/>'
              '<Override PartName="/word/styles.xml" ContentType="application/vnd.openxmlformats-officedocument.wordprocessingml.styles+xml"/>'
              '<Override PartName="/word/header1.xml" ContentType="application/vnd.openxmlformats-officedocument.wordprocessingml.header+xml"/>'
              '<Override PartName="/word/header2.xml" ContentType="application/vnd.openxmlformats-officedocument.wordprocessingml.header+xml"/>'
              '<Override PartName="/docProps/core.xml" ContentType="application/vnd.openxmlformats-package.core-properties+xml"/>'
              '</Types>')
    rels = ('<?xml version="1.0" encoding="UTF-8" standalone="yes"?><Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
            '<Relationship Id="rId1" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/officeDocument" Target="word/document.xml"/>'
            '<Relationship Id="rId2" Type="http://schemas.openxmlformats.org/package/2006/relationships/metadata/core-properties" Target="docProps/core.xml"/>'
            '</Relationships>')
    drels = ('<?xml version="1.0" encoding="UTF-8" standalone="yes"?><Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
             '<Relationship Id="rIdS" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/styles" Target="styles.xml"/>'
             '<Relationship Id="rIdH1" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/header" Target="header1.xml"/>'
             '<Relationship Id="rIdH2" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/header" Target="header2.xml"/>'
             '</Relationships>')
    now = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    core = ('<?xml version="1.0" encoding="UTF-8" standalone="yes"?><cp:coreProperties xmlns:cp="http://schemas.openxmlformats.org/package/2006/metadata/core-properties" '
            'xmlns:dc="http://purl.org/dc/elements/1.1/" xmlns:dcterms="http://purl.org/dc/terms/" xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance">'
            '<dc:title>%s</dc:title><dc:creator>%s</dc:creator><dcterms:created xsi:type="dcterms:W3CDTF">%s</dcterms:created></cp:coreProperties>'
            % (_x(meta.get("title") or ""), _x((meta.get("author") or "").replace("\n", ", ")), now))
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w", zipfile.ZIP_DEFLATED) as z:
        z.writestr("[Content_Types].xml", ctypes)
        z.writestr("_rels/.rels", rels)
        z.writestr("word/document.xml", doc)
        z.writestr("word/styles.xml", styles_xml)
        z.writestr("word/_rels/document.xml.rels", drels)
        z.writestr("word/header1.xml", header1)
        z.writestr("word/header2.xml", header2)
        z.writestr("docProps/core.xml", core)
    return buf.getvalue()


def _rtf_esc(s):
    out = []
    for ch in s:
        o = ord(ch)
        if ch in "\\{}":
            out.append("\\" + ch)
        elif ch == "\n":
            out.append("\\line ")
        elif o < 128:
            out.append(ch)
        else:
            out.append("\\u%d?" % (o if o < 32768 else o - 65536))
    return "".join(out)


def _rtf_runs(text, fmt, flags, colors):
    out = []
    for seg, fl, fg, bg in _runs(text, fmt, flags):
        if not seg:
            continue
        cmds = ""
        cmds += "\\b" if fl & sc.BOLD else ""
        cmds += "\\i" if fl & sc.ITALIC else ""
        cmds += "\\ul" if fl & sc.UNDERLINE else ""
        cmds += "\\strike" if fl & sc.STRIKE else ""
        if fg:
            cmds += "\\cf%d" % _ci(colors, fg)
        if bg:
            cmds += "\\highlight%d" % _ci(colors, bg)
        out.append("{%s %s}" % (cmds, _rtf_esc(seg)) if cmds else _rtf_esc(seg))
    return "".join(out)


def _ci(colors, c):
    c = c.lower()
    if c not in colors:
        colors.append(c)
    return colors.index(c) + 1


def _rtf_para(it, colors, cell_start=None, last_in_cell=False):
    kind, col, width = it["kind"], it["col"], it["width"]
    start = sc.PAGE_LEFT if cell_start is None else cell_start
    li = max(0, (col - start) * CELL_TW)
    end = sc.PAGE_RIGHT if cell_start is None else (45 if cell_start == sc.PAGE_LEFT else sc.PAGE_RIGHT)
    ri = max(0, (end - (col + width)) * CELL_TW)
    q = {"left": "\\ql", "center": "\\qc", "right": "\\qr", "justify": "\\qj"}.get(it["align"], "\\ql")
    head = "\\pard\\plain\\f0\\fs24%s\\li%d\\ri%d\\sb%d\\sa0\\sl-240\\slmult0" % (q, li, ri, it["before"] * LINE_TW)
    if kind in (sc.SCENE, sc.CHARACTER, sc.PAREN):
        head += "\\keepn"
    if it["pbreak"]:
        head += "\\pagebb"
    lab = it["label"] if kind == sc.SCENE else None
    pre = post = ""
    if lab and (it["left_on"] or it["right_on"]):
        head += "\\fi-%d" % (li + 4 * CELL_TW)
        if it["right_on"]:
            head += "\\tqr\\tx%d" % ((sc.PAGE_RIGHT - sc.PAGE_LEFT + 2) * CELL_TW)
        if it["left_on"]:
            pre = _rtf_esc(lab) + "\\tab "
        if it["right_on"]:
            post = "\\tab " + _rtf_esc(lab)
    body = pre + _rtf_runs(it["text"], it["fmt"], it["flags"], colors) + post
    return head + " " + body + ("\\cell" if last_in_cell else "\\par")


def _rtf_doc(elements, meta, split_marker=None):
    items = layout_items(elements, meta)
    sc.set_page(meta)
    colors = []
    page_w, page_h = int(round(sc.PAGE_W * 20)), int(round(sc.PAGE_H * 20))
    mar_l = sc.PAGE_LEFT * CELL_TW
    mar_r = max(720, page_w - sc.PAGE_RIGHT * CELL_TW)
    font = (meta.get("font_family") or "Courier New").replace(";", "").replace("{", "").replace("}", "")
    body = []
    tp, contact, orgs, ddate, pno, cr = _title_lines(meta)
    if split_marker is None and (any(t for t, _a in tp) or contact):
        body.append("\\pard\\plain\\f0\\fs24\\qc\\sb%d\\par" % (9 * LINE_TW))
        for t, a in tp:
            body.append("\\pard\\plain\\f0\\fs24\\qc %s\\par" % _rtf_esc(t))
        side = contact + orgs
        if side or ddate or pno:
            body.append("\\pard\\plain\\f0\\fs24\\sb%d\\par" % (8 * LINE_TW))
            for ln in side:
                body.append("\\pard\\plain\\f0\\fs24 %s\\par" % _rtf_esc(ln))
            for ln in ([pno] if pno else []) + ([ddate] if ddate else []):
                body.append("\\pard\\plain\\f0\\fs24\\qr %s\\par" % _rtf_esc(ln))
        body.append("\\pard\\plain\\f0\\fs24\\page\\par" if False else "\\pard\\plain\\f0\\fs24\\pagebb\\par")
    seen_scene = False
    for b in _blocks(items):
        if b[0] == "one":
            it = b[1]
            if it["kind"] == sc.IMAGE:
                continue
            if split_marker is not None and it["kind"] == sc.SCENE:
                if seen_scene:
                    body.append("\\pard\\plain\\f0\\fs24 %s\\par" % _rtf_esc(split_marker))
                seen_scene = True
            body.append(_rtf_para(it, colors))
        else:
            w0, w1 = (45 - sc.PAGE_LEFT) * CELL_TW, (sc.PAGE_RIGHT - 45) * CELL_TW
            row = ["\\trowd\\trgaph0\\trleft0\\cellx%d\\cellx%d" % (w0, w0 + w1)]
            for k, (blk, st) in enumerate(((b[1], sc.PAGE_LEFT), (b[2], 45))):
                for j, it in enumerate(blk):
                    row.append(_rtf_para(it, colors, st, last_in_cell=(j == len(blk) - 1)))
            row.append("\\row")
            body.append("".join(row))
            body.append("\\pard\\plain\\f0\\fs24\\sl-240\\slmult0\\par")
    ctbl = "".join("\\red%d\\green%d\\blue%d;" % (int(c[1:3], 16), int(c[3:5], 16), int(c[5:7], 16)) for c in colors)
    head = ("{\\rtf1\\ansi\\ansicpg1252\\deff0\\uc1{\\fonttbl{\\f0\\fmodern\\fcharset0 %s;}}{\\colortbl;%s}"
            "\\paperw%d\\paperh%d\\margl%d\\margr%d\\margt1440\\margb1440\\headery720%s\\pgnstart%d"
            "{\\info{\\title %s}{\\author %s}}" %
            (_rtf_esc(font), ctbl, page_w, page_h, mar_l, mar_r, "" if meta.get("page_first") else "\\titlepg",
             int(meta.get("page_start") or 1), _rtf_esc(meta.get("title") or ""),
             _rtf_esc((meta.get("author") or "").replace("\n", ", "))))
    if split_marker is None:
        head += "{\\header\\pard\\plain\\f0\\fs24\\qr\\chpgn.\\par}"
        if not meta.get("page_first"):
            head += "{\\headerf\\pard\\plain\\f0\\fs24\\par}"
    return (head + "\r\n".join(body) + "}").encode("ascii", "replace")


def to_rtf(elements, meta) -> bytes:
    return _rtf_doc(elements, meta)


def to_scriv_rtf(elements, meta, separator="###") -> bytes:
    return _rtf_doc(elements, meta, split_marker=separator)


def to_sbx(elements, meta) -> bytes:
    nums, omitted, _runs_ = sc.analyze(elements, sc.omit_thru(meta))
    rights = sc.dual_right_map(elements)
    paras = []
    for i, el in enumerate(elements):
        if not el.text.strip() or omitted[i]:
            continue
        t, fmt = _shown(el)
        styles = []
        if sc.fmt_active(fmt, len(t)):
            for seg, fl, fg, bg in _runs(t, fmt):
                styles.append({"text": seg, "bold": bool(fl & sc.BOLD), "italic": bool(fl & sc.ITALIC),
                               "underline": bool(fl & sc.UNDERLINE), "strike": bool(fl & sc.STRIKE)})
        d = {"type": sc._FDX_OUT.get(el.kind, "General"), "text": t, "align": sc.eff_align(el)}
        if styles:
            d["runs"] = styles
        if el.kind == sc.SCENE and nums[i] is not None:
            d["scene_number"] = str(el.snum or nums[i])
        if i in rights or (el.kind == sc.CHARACTER and i in set(rights.values())):
            d["dual"] = 2 if i in rights else 1
        if el.pbreak:
            d["page_break"] = True
        paras.append(d)
    doc = {"format": "studiobinder-script", "version": 1,
           "title": meta.get("title") or "", "written_by": meta.get("written_by") or "",
           "author": meta.get("author") or "", "contact": meta.get("contact") or "",
           "draft_date": meta.get("draft_date") or "", "paragraphs": paras}
    return json.dumps(doc, ensure_ascii=False, indent=1).encode("utf-8")


def to_open_scheduling_xml(elements, meta) -> bytes:
    sc.set_page(meta)
    nums, omitted, _r = sc.analyze(elements, sc.omit_thru(meta))
    try:
        lay = sc.paginate(elements, meta=meta, include_empty=False)
        lines_of = {}
        page_of = {}
        for pn, pg in enumerate(lay.pages, 1):
            for ln in pg:
                if ln.src is not None:
                    lines_of[ln.src] = lines_of.get(ln.src, 0) + 1
                    page_of.setdefault(ln.src, pn)
    except Exception:
        lines_of, page_of = {}, {}
    lpp = float(getattr(sc, "LINES_PER_PAGE", 55) or 55)
    root = ET.Element("OpenSchedulingFormat", version="1.0")
    prod = ET.SubElement(root, "Production")
    for tag, key in (("Title", "title"), ("Author", "author"), ("DraftDate", "draft_date"),
                     ("ProductionCompany", "production_company")):
        ET.SubElement(prod, tag).text = (meta.get(key) or "").replace("\n", ", ")
    scenes = ET.SubElement(root, "Scenes")
    heads = [i for i, e in enumerate(elements) if e.kind == sc.SCENE and e.text.strip()]
    for h_i, i in enumerate(heads):
        end = heads[h_i + 1] if h_i + 1 < len(heads) else len(elements)
        e = elements[i]
        pre, loc, tod = sc.parse_heading(e.text)
        sn = ET.SubElement(scenes, "Scene", number=str(e.snum or nums[i] or h_i + 1))
        if omitted[i]:
            sn.set("omitted", "true")
        ET.SubElement(sn, "Heading").text = e.text
        ET.SubElement(sn, "IntExt").text = pre.replace(".", "").strip()
        ET.SubElement(sn, "Location").text = loc
        ET.SubElement(sn, "TimeOfDay").text = tod
        n_lines = sum(lines_of.get(k, 0) for k in range(i, end))
        eighths = max(1, int(round(n_lines / lpp * 8))) if n_lines else 1
        pg = ET.SubElement(sn, "PageLength")
        pg.set("eighths", str(eighths))
        pg.text = ("%d %d/8" % (eighths // 8, eighths % 8) if eighths >= 8 and eighths % 8 else
                   (str(eighths // 8) if eighths % 8 == 0 else "%d/8" % eighths))
        if i in page_of:
            ET.SubElement(sn, "Page").text = str(page_of[i])
        syn = e.synopsis.strip()
        if not syn:
            syn = sc.auto_synopsis(elements, i)
        ET.SubElement(sn, "Description").text = syn
        cast = ET.SubElement(sn, "Characters")
        seen = []
        for k in range(i + 1, end):
            if elements[k].kind == sc.CHARACTER and elements[k].text.strip():
                nm = sc.clean_name(elements[k].text)
                if nm and nm not in seen:
                    seen.append(nm)
                    ET.SubElement(cast, "Character", name=nm)
        notes = [elements[k].note.strip() for k in range(i, end) if elements[k].note.strip()]
        if notes:
            ET.SubElement(sn, "Notes").text = "\n".join(notes)
    ET.indent(root) if hasattr(ET, "indent") else None
    return b'<?xml version="1.0" encoding="UTF-8"?>\n' + ET.tostring(root, encoding="utf-8")


def to_fadein(elements, meta) -> bytes:
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w", zipfile.ZIP_DEFLATED) as z:
        z.writestr("document.xml", sc.to_osf(elements, meta))
    return buf.getvalue()
