from __future__ import annotations

import collections
import html as _html
import io
import json
import os
import re
import struct
import zipfile
import xml.etree.ElementTree as ET
from dataclasses import dataclass, field
from html.parser import HTMLParser

import scriptcore as sc

IMPORT_EXTS = (".celtx", ".highland", ".html", ".htm", ".docx", ".odt", ".rtf", ".pdf",
               ".scriv", ".scrivx", ".sbx", ".fadein")

PLAIN = (0, "", "")


@dataclass
class Para:
    text: str = ""
    fmt: list = field(default_factory=list)
    hint: str = ""
    indent: float = None
    align: str = ""
    pbreak: bool = False
    snum: str = ""
    dual: bool = False
    note: str = ""


_STYLE_HINTS = [
    (r"scene.?head|sceneheading|slug|heading ?1?$|^sh$", sc.SCENE),
    (r"parenthetical|^paren|wryly", sc.PAREN),
    (r"dialog", sc.DIALOGUE),
    (r"^character|^char$|^cue$|character.?name|speaker", sc.CHARACTER),
    (r"transition", sc.TRANSITION),
    (r"^shot|camera", sc.SHOT),
    (r"new.?act|^act$|act.?break", sc.ACT),
    (r"end.?of.?act", sc.END_ACT),
    (r"cast.?list", sc.CAST),
    (r"show.?/?.?ep|show.?title|episode.?title", sc.SHOW_TITLE),
    (r"montage.?item", sc.MONTAGE_ITEM),
    (r"montage", sc.MONTAGE),
    (r"lyric|song", sc.LYRICS),
    (r"intercut", sc.INTERCUT),
    (r"^super|title.?card", sc.SUPER),
    (r"sound|sfx", sc.SOUND),
    (r"^action$|^text$|^normal$|^body|^description|^general$|^default|^p$|^standard", None),
]


def hint_for(name):
    n = re.sub(r"[_\-\s]+", " ", (name or "").strip().lower())
    if not n:
        return ""
    for rx, kind in _STYLE_HINTS:
        if re.search(rx, n):
            if kind is None:
                return sc.ACTION if "gener" not in n else sc.GENERAL
            return kind if kind in sc.ELEMENTS else ""
    return ""


SCENE_RE = re.compile(r"^\s*([A-Z]{0,2}\d+[A-Z]{0,2}[\.\s]+)?(INT|EXT|EST|INT\.?\s*[/-]\s*EXT|EXT\.?\s*[/-]\s*INT|I\s*/\s*E|INTERIOR|EXTERIOR)\b[\.\s\-]", re.I)
OMITTED_RE = re.compile(r"^\(?\s*(?:SCENES?\s+[A-Z]{0,2}\d+[A-Z]{0,2}\s*(?:THRU|THROUGH|TO|-)\s*[A-Z]{0,2}\d+[A-Z]{0,2}\s+)?OMITTED\s*\)?\.?$", re.I)
CONTINUED_LINE_RE = re.compile(r"^(?:[A-Z]{0,2}\d+[A-Z]{0,2}\s+)?\(?(?:MORE|CONTINUED|CONT'?D)\)?:?(?:\s*\(?\d+[A-Z]?\)?)?"
                               r"(?:\s+[A-Z]{0,2}\d+[A-Z]{0,2})?$", re.I)
REV_STAR_RE = re.compile(r"(?:\s{2,}|\t)\*+\s*$")
TRANS_RE = re.compile(r"^\s*(FADE (IN|OUT)\.?|FADE TO( BLACK)?[\.:]?|[A-Z][A-Z \.\-']*\bTO:|CUT TO BLACK\.?|"
                      r"DISSOLVE TO:|SMASH CUT:|MATCH CUT:|JUMP CUT:|THE END\.?|CUT TO:)\s*$")
SHOT_RE = re.compile(r"^\s*(ANGLE|CLOSE|CLOSEUP|CLOSE-UP|WIDE|POV|INSERT|TRACKING|PAN|TILT|ZOOM|CRANE|SUPER|"
                     r"ON |BACK TO|RESUME|SERIES OF SHOTS|MONTAGE|INTERCUT)\b", re.I)
EXT_RE = re.compile(r"\s*\((CONT'?D|CONT’D|CONTINUED)\)\s*$", re.I)


def _is_caps(t):
    return bool(re.search(r"[A-Z]", t)) and t == t.upper()


def _bare(t):
    return re.sub(r"\(.*?\)|\^", "", t).strip()


def classify(paras):
    out = []
    n = len(paras)
    have_indent = sum(1 for p in paras if p.indent is not None) > max(3, n // 3)
    prev = None
    for i, p in enumerate(paras):
        t = p.text
        if not t.strip():
            prev = None if prev not in sc.SPEECH + [sc.CHARACTER] else prev
            continue
        s = t.strip()
        if CONTINUED_LINE_RE.match(s) and len(s) < 30:
            continue
        m_star = REV_STAR_RE.search(t)
        if m_star:
            t = t[:m_star.start()]
            s = t.strip()
            if not s:
                continue
        kind = p.hint if p.hint in sc.ELEMENTS else ""
        m_om = re.match(r"^([A-Z]{0,2}\d+[A-Z]{0,2})\.?\s+(\(?OMITTED\)?)\.?$", s, re.I)
        if m_om and not p.snum:
            p.snum, t, s = m_om.group(1), m_om.group(2), m_om.group(2)
        if not kind and p.snum and OMITTED_RE.match(s):
            kind = sc.SCENE
        ind = p.indent
        if not kind and have_indent and ind is not None:
            if p.align == "right" or ind >= 3.6:
                kind = sc.TRANSITION if len(s) < 40 else sc.ACTION
            elif ind >= 1.9:
                kind = sc.CHARACTER
            elif ind >= 1.35:
                kind = sc.PAREN
            elif ind >= 0.5:
                kind = sc.DIALOGUE
            if kind == sc.DIALOGUE and s.startswith("(") and s.endswith(")"):
                kind = sc.PAREN
            if kind == sc.CHARACTER and not _is_caps(_bare(s)) and len(s) > 45:
                kind = sc.DIALOGUE
        if not kind:
            if SCENE_RE.match(s) and len(s) < 140 and "\n" not in s:
                kind = sc.SCENE
            elif TRANS_RE.match(s) and (p.align == "right" or _is_caps(s)):
                kind = sc.TRANSITION
            elif prev in (sc.CHARACTER, sc.PAREN) and not have_indent:
                kind = sc.PAREN if (s.startswith("(") and s.endswith(")")) else sc.DIALOGUE
            elif prev in (sc.CHARACTER,) and have_indent and (ind or 0) < 0.5 and not _is_caps(_bare(s)):
                kind = sc.DIALOGUE
            elif (not have_indent and _is_caps(_bare(s)) and len(s) <= 38 and "\n" not in s
                  and not SHOT_RE.match(s) and _next_is_speech(paras, i)):
                kind = sc.CHARACTER
            elif have_indent and ind is not None and ind < 0.5 and _is_caps(_bare(s)) and len(s) <= 38 \
                    and SHOT_RE.match(s):
                kind = sc.SHOT
            elif SHOT_RE.match(s) and _is_caps(s) and len(s) <= 60:
                kind = sc.SHOT
            else:
                kind = sc.ACTION
        if kind == sc.CHARACTER:
            s2 = EXT_RE.sub("", t.rstrip())
            if s2 != t:
                t = s2
        fmt = p.fmt[:len(t)] if len(p.fmt) == len(p.text) and p.text.startswith(t) else []
        text = t.replace("\r", "").replace("\x0b", "\n")
        snum = p.snum
        if kind == sc.SCENE:
            text, fmt, snum = _strip_scene_numbers(text, fmt, snum)
        if kind in sc.CAPS:
            up = text.upper()
            if len(up) == len(text):
                text = up
        text = text.strip("\n") if not fmt else text
        e = sc.Element(kind, text)
        if fmt and sc.fmt_active(fmt, len(text)):
            e.fmt = [tuple(x) for x in fmt]
        al = (p.align or "").lower()
        if al in sc.ALIGN_KEYS and al != sc.default_align(kind):
            e.align = al
        e.pbreak = bool(p.pbreak)
        if kind == sc.SCENE and snum:
            e.snum = snum
        e.dual = bool(p.dual and kind == sc.CHARACTER)
        if p.note:
            e.note = sc.clean_note(p.note)
        out.append(e)
        prev = kind
    return out



_NUM_L = re.compile(r"^\s*([A-Z]{0,2}\d+[A-Z]{0,2})(?:\.|\s)\s*(?=\S)")
_NUM_R = re.compile(r"(?<=\S)\s{2,}([A-Z]{0,2}\d+[A-Z]{0,2})\.?\s*$")


def _strip_scene_numbers(text, fmt, snum):
    lo, hi = 0, len(text)
    m = _NUM_L.match(text)
    if m and SCENE_RE.match(text[m.end():] + " "):
        snum = snum or m.group(1)
        lo = m.end()
    m = _NUM_R.search(text, lo)
    if m and SCENE_RE.match(text[lo:] + " "):
        snum = snum or m.group(1)
        hi = m.start()
    if (lo, hi) != (0, len(text)):
        text2 = text[lo:hi]
        fmt = fmt[lo:hi] if len(fmt) == len(text) else []
        return text2, fmt, snum
    return text, fmt, snum


def _fix_dual_cell(paras):
    first = True
    for q in paras:
        if not q.text.strip():
            continue
        if q.hint in (sc.CHARACTER, sc.PAREN, sc.DIALOGUE):
            first = False
            continue
        s = q.text.strip()
        q.indent = None
        if first and _is_caps(_bare(s)):
            q.hint = sc.CHARACTER
        elif s.startswith("(") and s.endswith(")"):
            q.hint = sc.PAREN
        else:
            q.hint = sc.DIALOGUE
        first = False


def _next_is_speech(paras, i):
    for q in paras[i + 1:i + 3]:
        s = q.text.strip()
        if not s:
            return False
        if SCENE_RE.match(s) or TRANS_RE.match(s):
            return False
        return True
    return False


def split_title_page(paras):
    first = None
    for i, p in enumerate(paras):
        s = p.text.strip()
        if s and (SCENE_RE.match(s) or re.match(r"^FADE IN", s, re.I) or p.hint in (sc.SCENE, sc.TRANSITION)):
            first = i
            break
    if first is None or first == 0 or first > 40:
        return {}, paras
    head = paras[:first]
    texts = [p.text.strip() for p in head if p.text.strip()]
    if not texts or len(texts) > 18:
        return {}, paras
    meta = {}
    meta["title"] = texts[0].title() if texts[0].isupper() else texts[0]
    for j, t in enumerate(texts[1:], 1):
        if re.match(r"^(written by|screenplay by|by|story by|teleplay by)\b", t, re.I) and j + 1 < len(texts):
            meta["written_by"] = t.rstrip(":").capitalize() if t.islower() else t
            meta["author"] = texts[j + 1]
            rest = texts[j + 2:]
            if rest:
                meta["contact"] = "\n".join(rest)
            break
    return meta, paras[first:]


def build(paras, meta=None, title_page=True):
    m = dict(sc.DEFAULT_META)
    if meta:
        m.update({k: v for k, v in meta.items() if v})
    if title_page and not (meta or {}).get("title"):
        tm, paras = split_title_page(paras)
        m.update(tm)
    els = classify(paras)
    if any(e.snum for e in els if e.kind == sc.SCENE):
        m["scene_numbers"] = True
    return els or [sc.Element(sc.SCENE, "")], m


class Run:

    def __init__(self):
        self.text, self.fmt = [], []

    def add(self, s, flags=0, fg="", bg=""):
        if not s:
            return
        self.text.append(s)
        self.fmt.extend([(flags, fg, bg)] * len(s))

    def done(self):
        t = "".join(self.text)
        f = self.fmt if sc.fmt_active(self.fmt, len(t)) else []
        return t, f


def _css(style):
    d = {}
    for part in (style or "").split(";"):
        if ":" in part:
            k, v = part.split(":", 1)
            d[k.strip().lower()] = v.strip().lower()
    return d


def _len_in(v, base_ch=0.1):
    m = re.match(r"^(-?[\d\.]+)\s*(ch|em|rem|in|pt|px|cm|mm|%)?$", (v or "").strip())
    if not m:
        return None
    x = float(m.group(1))
    u = m.group(2) or "px"
    return {"ch": x * base_ch, "em": x * 0.1667, "rem": x * 0.1667, "in": x, "pt": x / 72.0,
            "px": x / 96.0, "cm": x / 2.54, "mm": x / 25.4, "%": 0}[u]


class _HtmlScript(HTMLParser):
    BLOCKS = {"p", "div", "h1", "h2", "h3", "h4", "h5", "h6", "li", "tr", "pre", "blockquote"}

    def __init__(self, left_in):
        super().__init__(convert_charrefs=True)
        self.paras, self.cur, self.meta = [], None, {}
        self.stack = []
        self.skip = 0
        self.left_in = left_in
        self.title = ""
        self.in_title = False
        self.page_break_next = False
        self.num_depth = 0
        self.nums = []

    def _flags(self):
        fl, fg, bg = 0, "", ""
        for _t, f, c, b in self.stack:
            fl |= f
            fg = c or fg
            bg = b or bg
        return fl, fg, bg

    def _open(self, attrs):
        a = dict(attrs)
        cls = (a.get("class") or "").split()
        hint = ""
        for c in cls + [a.get("data-type", ""), a.get("data-element", "")]:
            hint = hint_for(c) or hint
            if hint:
                break
        st = _css(a.get("style"))
        ind = None
        mleft = st.get("margin-left", "")
        if not mleft and st.get("margin"):
            parts = st["margin"].split()
            if len(parts) >= 2:
                mleft = parts[3] if len(parts) == 4 else parts[1]
            elif parts:
                mleft = parts[0]
        ml = _len_in(mleft or st.get("padding-left", ""))
        if ml is not None:
            ind = max(0.0, ml)
        al = st.get("text-align", a.get("align", "")).strip().lower()
        self.cur = (Run(), hint, ind, al if al in sc.ALIGN_KEYS else "",
                    st.get("page-break-before", "") == "always" or st.get("break-before", "") == "page"
                    or self.page_break_next, a.get("data-scene-number", a.get("data-number", "")))
        self.page_break_next = False

    def _close(self):
        if self.cur is None:
            return
        run, hint, ind, al, pb, num = self.cur
        t, f = run.done()
        self.cur = None
        t2 = t.replace("\xa0", " ")
        if t2.strip() or hint:
            if len(t2) == len(t):
                t = t2
            lead = len(t) - len(t.lstrip(" "))
            if lead and ind is None and False:
                pass
            if not num and self.nums:
                num = self.nums[0]
            self.nums = []
            self.paras.append(Para(t.strip() if not f else t, f if f else [], hint, ind, al, pb, num))
        elif pb:
            self.page_break_next = True

    def handle_starttag(self, tag, attrs):
        tag = tag.lower()
        a = dict(attrs)
        if tag in ("script", "style", "head") and tag != "head":
            self.skip += 1
            return
        if tag == "title":
            self.in_title = True
            return
        if tag == "br":
            if self.cur is None:
                self._open([])
            fl, fg, bg = self._flags()
            self.cur[0].add("\x0b", fl, fg, bg)
            return
        if tag in self.BLOCKS:
            self._close()
            self._open(attrs)
        if tag == "span" and "n" in (a.get("class") or "").split():
            self.num_depth = len(self.stack) + 1
        fl, fg, bg = 0, "", ""
        st = _css(a.get("style"))
        if tag in ("b", "strong"):
            fl |= sc.BOLD
        if tag in ("i", "em", "cite"):
            fl |= sc.ITALIC
        if tag == "u" or tag == "ins":
            fl |= sc.UNDERLINE
        if tag in ("s", "strike", "del"):
            fl |= sc.STRIKE
        if st.get("font-weight", "") in ("bold", "700", "800", "900"):
            fl |= sc.BOLD
        if st.get("font-style", "") in ("italic", "oblique"):
            fl |= sc.ITALIC
        deco = st.get("text-decoration", "") + " " + st.get("text-decoration-line", "")
        if "underline" in deco:
            fl |= sc.UNDERLINE
        if "line-through" in deco:
            fl |= sc.STRIKE
        fg = _hex(st.get("color", ""))
        bg = _hex(st.get("background", st.get("background-color", "")))
        if tag == "font" and a.get("color"):
            fg = _hex(a["color"])
        self.stack.append((tag, fl, fg, bg))

    def handle_endtag(self, tag):
        tag = tag.lower()
        if tag in ("script", "style"):
            self.skip = max(0, self.skip - 1)
            return
        if tag == "title":
            self.in_title = False
            return
        for i in range(len(self.stack) - 1, -1, -1):
            if self.stack[i][0] == tag:
                if self.num_depth and len(self.stack) <= self.num_depth:
                    self.num_depth = 0
                del self.stack[i:]
                break
        if tag in self.BLOCKS:
            self._close()

    def handle_data(self, data):
        if self.in_title:
            self.title += data
            return
        if self.skip:
            return
        if self.num_depth:
            if data.strip():
                self.nums.append(data.strip())
            return
        if self.cur is None:
            if not data.strip():
                return
            self._open([])
        data = re.sub(r"[ \t\r\n]+", " ", data) if "pre" not in [s[0] for s in self.stack] else data
        run = self.cur[0]
        if not run.text and data.startswith(" "):
            data = data.lstrip(" ")
        fl, fg, bg = self._flags()
        run.add(data, fl, fg, bg)


def _hex(v):
    v = (v or "").strip().lower()
    m = re.match(r"^#([0-9a-f]{6})$", v)
    if m:
        return "#" + m.group(1)
    m = re.match(r"^#([0-9a-f]{3})$", v)
    if m:
        return "#" + "".join(c * 2 for c in m.group(1))
    m = re.match(r"^rgb\(\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*\)$", v)
    if m:
        return "#%02x%02x%02x" % tuple(min(255, int(x)) for x in m.groups())
    return {"black": "", "red": "#ff0000", "blue": "#0000ff", "green": "#008000"}.get(v, "")


def paras_from_html(text):
    left_in = sc.PAGE_LEFT / 10.0
    p = _HtmlScript(left_in)
    p.feed(text)
    p._close()
    paras = p.paras
    for q in paras:
        q.text = q.text.replace("\x0b", "\n")
    return paras, (p.title or "").strip()


def from_html(data):
    text = data.decode("utf-8-sig", "replace") if isinstance(data, bytes) else data
    paras, title = paras_from_html(text)
    meta = {}
    if title and title.lower() not in ("screenplay", "a/v script", "untitled"):
        meta["title"] = title
    return build(paras, meta, title_page=not meta.get("title"))


def from_celtx(path):
    with zipfile.ZipFile(path) as z:
        names = z.namelist()
        meta = {}
        rdf = next((n for n in names if n.lower().endswith("project.rdf")), None)
        if rdf:
            try:
                raw = z.read(rdf).decode("utf-8", "replace")
                m = re.search(r"<dc:title[^>]*>([^<]+)</dc:title>", raw)
                if m:
                    meta["title"] = _html.unescape(m.group(1)).strip()
            except Exception:
                pass
        cands = [n for n in names if re.search(r"(^|/)(local/)?script[^/]*\.html?$", n, re.I)
                 or (n.lower().endswith((".html", ".htm")) and "script" in n.lower())]
        if not cands:
            cands = [n for n in names if n.lower().endswith((".html", ".htm"))]
        if cands:
            cands.sort(key=lambda n: -z.getinfo(n).file_size)
            raw = z.read(cands[0]).decode("utf-8-sig", "replace")
            body = raw
            paras, _t = paras_from_html(body)
            els, m2 = build(paras, meta, title_page=False)
            return els, m2
        js = [n for n in names if n.lower().endswith(".json")]
        for n in sorted(js, key=lambda n: -z.getinfo(n).file_size):
            try:
                els = _json_script(json.loads(z.read(n).decode("utf-8", "replace")))
            except Exception:
                els = None
            if els:
                return build(els, meta, title_page=False)
    raise ValueError("No script was found in this Celtx file.")


def _json_script(obj):
    found = []

    def txt(x):
        if isinstance(x, str):
            return x
        if isinstance(x, dict):
            if "text" in x and isinstance(x["text"], str):
                return x["text"]
            for k in ("content", "children", "runs", "spans"):
                if k in x:
                    return txt(x[k])
        if isinstance(x, list):
            return "".join(txt(i) for i in x)
        return ""

    def walk(o):
        if isinstance(o, list):
            got = []
            for it in o:
                if isinstance(it, dict):
                    k = it.get("type") or it.get("style") or it.get("kind") or it.get("element") or it.get("class")
                    t = txt(it.get("text", it.get("content", it.get("children", ""))))
                    if isinstance(k, str) and (t or hint_for(k)) and hint_for(k):
                        fmt = []
                        if isinstance(it.get("runs"), list) and "".join(r.get("text", "") for r in it["runs"]) == t:
                            for r in it["runs"]:
                                fl = (sc.BOLD if r.get("bold") else 0) | (sc.ITALIC if r.get("italic") else 0) | \
                                    (sc.UNDERLINE if r.get("underline") else 0) | (sc.STRIKE if r.get("strike") else 0)
                                fmt.extend([(fl, "", "")] * len(r.get("text", "")))
                        al = it.get("align") if it.get("align") in ("center", "right", "justify") else ""
                        got.append(Para(t, fmt, hint_for(k), None, al, bool(it.get("page_break")),
                                        str(it.get("scene_number") or ""), it.get("dual") == 2))
            if len(got) >= 3:
                found.append(got)
            for it in o:
                walk(it)
        elif isinstance(o, dict):
            for v in o.values():
                walk(v)
    walk(obj)
    return max(found, key=len) if found else None


def from_highland(path):
    raw = open(path, "rb").read()
    if raw[:2] == b"PK":
        with zipfile.ZipFile(io.BytesIO(raw)) as z:
            names = [n for n in z.namelist() if not n.startswith("__MACOSX") and not n.endswith("/")]
            pick = (next((n for n in names if n.lower().endswith(("text.md", "text.markdown", "text.fountain"))), None)
                    or next((n for n in names if n.lower().endswith((".fountain", ".md", ".markdown", ".txt"))), None))
            if not pick:
                raise ValueError("This Highland file holds no script text.")
            text = z.read(pick).decode("utf-8-sig", "replace")
    else:
        text = raw.decode("utf-8-sig", "replace")
    return sc.from_fountain(text)


_W = "{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"


def _wval(el, name, default=None):
    if el is None:
        return default
    return el.get(_W + name, default)


def from_docx(path):
    with zipfile.ZipFile(path) as z:
        doc = ET.fromstring(z.read("word/document.xml"))
        styles = {}
        try:
            st = ET.fromstring(z.read("word/styles.xml"))
            for s in st.findall(_W + "style"):
                nm = s.find(_W + "name")
                ppr = s.find(_W + "pPr")
                ind = ppr.find(_W + "ind") if ppr is not None else None
                jc = ppr.find(_W + "jc") if ppr is not None else None
                styles[s.get(_W + "styleId")] = {
                    "name": _wval(nm, "val", ""),
                    "based": _wval(s.find(_W + "basedOn"), "val"),
                    "left": _tw(ind, "left") if ind is not None else None,
                    "jc": _wval(jc, "val"),
                }
        except KeyError:
            pass
    body = doc.find(_W + "body")
    left_margin = 0.0
    sect = body.find(_W + "sectPr") if body is not None else None
    paras = []

    def style_info(sid):
        info, seen = {"name": "", "left": None, "jc": None}, set()
        chain = []
        while sid and sid not in seen and sid in styles:
            seen.add(sid)
            chain.append(styles[sid])
            sid = styles[sid]["based"]
        for s in reversed(chain):
            info["name"] = s["name"] or info["name"]
            if s["left"] is not None:
                info["left"] = s["left"]
            if s["jc"]:
                info["jc"] = s["jc"]
        return info

    def read_p(p):
        ppr = p.find(_W + "pPr")
        sid = _wval(ppr.find(_W + "pStyle"), "val") if ppr is not None and ppr.find(_W + "pStyle") is not None else None
        info = style_info(sid)
        ind = ppr.find(_W + "ind") if ppr is not None else None
        left = _tw(ind, "left") if ind is not None and ind.get(_W + "left") is not None else \
            (_tw(ind, "start") if ind is not None and ind.get(_W + "start") is not None else info["left"])
        jc = _wval(ppr.find(_W + "jc"), "val") if ppr is not None and ppr.find(_W + "jc") is not None else info["jc"]
        al = {"center": "center", "right": "right", "both": "justify", "left": "", "start": "", "end": "right"}.get(jc or "", "")
        pb = ppr is not None and ppr.find(_W + "pageBreakBefore") is not None
        run = Run()
        brk_after = False
        for r in p.iter():
            if r.tag == _W + "r":
                rpr = r.find(_W + "rPr")
                fl, fg, bg = 0, "", ""
                if rpr is not None:
                    if _on(rpr, "b"):
                        fl |= sc.BOLD
                    if _on(rpr, "i"):
                        fl |= sc.ITALIC
                    u = rpr.find(_W + "u")
                    if u is not None and _wval(u, "val", "single") != "none":
                        fl |= sc.UNDERLINE
                    if _on(rpr, "strike") or _on(rpr, "dstrike"):
                        fl |= sc.STRIKE
                    c = rpr.find(_W + "color")
                    if c is not None and re.match(r"^[0-9A-Fa-f]{6}$", _wval(c, "val", "") or "") and _wval(c, "val").lower() != "000000":
                        fg = "#" + _wval(c, "val").lower()
                    h = rpr.find(_W + "highlight")
                    if h is not None:
                        bg = {"yellow": "#ffff00", "green": "#00ff00", "cyan": "#00ffff", "magenta": "#ff00ff",
                              "red": "#ff0000", "blue": "#0000ff", "lightGray": "#d3d3d3"}.get(_wval(h, "val"), "")
                for ch in r:
                    if ch.tag == _W + "t":
                        run.add(ch.text or "", fl, fg, bg)
                    elif ch.tag == _W + "tab":
                        run.add("    ", fl, fg, bg)
                    elif ch.tag == _W + "br":
                        if _wval(ch, "type") == "page":
                            if run.text:
                                brk_after = True
                            else:
                                pb = True
                        else:
                            run.add("\n", fl, fg, bg)
                    elif ch.tag == _W + "noBreakHyphen":
                        run.add("-", fl, fg, bg)
        t, f = run.done()
        name = info["name"]
        hint = hint_for(name)
        if name.strip().lower() in ("normal", "body text", "default paragraph style", "no spacing", "plain text"):
            hint = ""
        rel = None if left is None else max(0.0, left)
        if rel is None:
            rel = 0.0
        q = Para(t if f else t, f, hint, rel, al, pb)
        paras.append(q)
        if brk_after:
            paras.append(Para("", [], "", None, "", True))

    def walk(parent):
        for ch in parent:
            if ch.tag == _W + "p":
                read_p(ch)
            elif ch.tag == _W + "tbl":
                cells = ch.findall(".//" + _W + "tc")
                if len(cells) == 2:
                    n0 = len(paras)
                    walk(cells[0])
                    n1 = len(paras)
                    walk(cells[1])
                    for q in paras[n1:]:
                        if q.hint == sc.CHARACTER or (q.hint == "" and _is_caps(_bare(q.text))):
                            q.dual = True
                            break
                else:
                    for tc in cells:
                        walk(tc)
            elif ch.tag in (_W + "sdt", _W + "sdtContent"):
                walk(ch)
    if body is not None:
        walk(body)
    ins = [p.indent for p in paras if p.indent is not None and p.text.strip()]
    base = collections.Counter(round(i, 2) for i in ins).most_common(1)
    if base:
        b = base[0][0]
        for p in paras:
            if p.indent is not None:
                p.indent = max(0.0, p.indent - b) if b < 1.0 else p.indent
    return build(paras)


def _on(rpr, name):
    e = rpr.find(_W + name)
    return e is not None and _wval(e, "val", "true") not in ("0", "false", "off")


def _tw(ind, attr):
    v = ind.get(_W + attr) if ind is not None else None
    try:
        return float(v) / 1440.0
    except (TypeError, ValueError):
        return None


_RTF_SKIP = {"fonttbl", "colortbl", "stylesheet", "info", "pict", "header", "footer", "headerl", "headerr",
             "footerl", "footerr", "headerf", "footerf", "listtable", "listoverridetable", "rsidtbl",
             "generator", "themedata", "colorschememapping", "datastore", "latentstyles", "fldinst",
             "xmlnstbl", "mmathPr", "private", "revtbl", "object", "shppict", "nonshppict", "bkmkstart",
             "bkmkend", "pgdsctbl", "formfield", "operator", "title", "subject", "author", "template"}


def paras_from_rtf(data):
    raw = data.decode("latin-1") if isinstance(data, bytes) else data
    if "\\rtf" not in raw[:20]:
        raise ValueError("This is not an RTF file.")
    tok = re.compile(r"\\([a-zA-Z]+)(-?\d+)? ?|\\'([0-9a-fA-F]{2})|\\([\\{}~_\-\*\n\r])|([{}])|([^\\{}]+)", re.S)
    colors = [""]
    cm = re.search(r"\{\\colortbl\s*;?(.*?)\}", raw, re.S)
    if cm:
        for part in cm.group(1).split(";"):
            r = re.search(r"\\red(\d+)", part)
            g = re.search(r"\\green(\d+)", part)
            b = re.search(r"\\blue(\d+)", part)
            colors.append("#%02x%02x%02x" % (int(r.group(1)), int(g.group(1)), int(b.group(1)))
                          if r and g and b else "")
    cp = "cp1252"
    m = re.search(r"\\ansicpg(\d+)", raw)
    if m:
        cp = "cp" + m.group(1)
    st = {"b": 0, "i": 0, "u": 0, "s": 0, "cf": 0, "hl": 0, "li": 0.0, "fi": 0.0, "q": "", "uc": 1}
    stack = []
    skip_depth = None
    paras, run = [], Run()
    cur = {"li": 0.0, "q": "", "pb": False, "fi": 0.0}
    pending_pb = [False]
    skip_chars = 0
    star_next = False
    row = None
    in_row = False

    def flags():
        return ((sc.BOLD if st["b"] else 0) | (sc.ITALIC if st["i"] else 0) |
                (sc.UNDERLINE if st["u"] else 0) | (sc.STRIKE if st["s"] else 0))

    def color(i):
        return colors[i] if 0 < i < len(colors) else ""

    def emit(s):
        run.add(s, flags(), color(st["cf"]), color(st["hl"]))

    def end_para():
        nonlocal run
        t, f = run.done()
        al = {"c": "center", "r": "right", "j": "justify"}.get(st["q"], "")
        paras.append(Para(t, f, "", max(0.0, st["li"] + (st["fi"] if st["fi"] > 0 else 0)), al, pending_pb[0]))
        pending_pb[0] = False
        run = Run()

    for m in tok.finditer(raw):
        word, num, hexc, sym, brace, text = m.groups()
        if skip_depth is not None:
            if brace == "{":
                stack.append(dict(st))
            elif brace == "}":
                if stack:
                    st = stack.pop()
                if len(stack) < skip_depth:
                    skip_depth = None
            continue
        if brace == "{":
            stack.append(dict(st))
            star_next = False
        elif brace == "}":
            if stack:
                st = stack.pop()
        elif sym:
            if sym == "*":
                star_next = True
            elif sym in "\\{}":
                emit(sym)
            elif sym == "~":
                emit("\xa0")
            elif sym == "_":
                emit("\u2011")
            elif sym == "-":
                pass
        elif hexc:
            if skip_chars:
                skip_chars -= 1
            else:
                try:
                    emit(bytes([int(hexc, 16)]).decode(cp, "replace"))
                except Exception:
                    emit("?")
        elif word:
            n = int(num) if num is not None else None
            if star_next:
                skip_depth = len(stack)
                star_next = False
                continue
            if word in _RTF_SKIP:
                skip_depth = len(stack)
                continue
            if word in ("par", "sect"):
                end_para()
            elif word == "line":
                emit("\n")
            elif word == "tab":
                emit("    ")
            elif word in ("page", "pagebb"):
                if word == "page":
                    if run.text:
                        end_para()
                    pending_pb[0] = True
                else:
                    cur["pb"] = True
            elif word == "trowd":
                row = {"start": len(paras), "cells": []}
                in_row = True
            elif word == "cell":
                end_para()
                if row is not None:
                    row["cells"].append(len(paras))
            elif word == "row":
                if row is not None and len(row["cells"]) == 2:
                    a, b = row["start"], row["cells"][0]
                    _fix_dual_cell(paras[a:b])
                    _fix_dual_cell(paras[b:row["cells"][1]])
                    for q in paras[b:row["cells"][1]]:
                        if q.hint == sc.CHARACTER:
                            q.dual = True
                            break
                row = None
            elif word == "pard":
                st["li"] = st["fi"] = 0.0
                st["q"] = ""
            elif word in ("b", "i", "s", "ul", "strike", "ulw", "uld", "uldb", "ulth"):
                key = {"ul": "u", "ulw": "u", "uld": "u", "uldb": "u", "ulth": "u", "strike": "s"}.get(word, word)
                if word == "s":
                    key = "s"
                st[key] = 0 if n == 0 else 1
            elif word == "ulnone":
                st["u"] = 0
            elif word == "plain":
                st["b"] = st["i"] = st["u"] = st["s"] = st["cf"] = st["hl"] = 0
            elif word == "cf":
                st["cf"] = n or 0
            elif word in ("highlight", "cb"):
                st["hl"] = n or 0
            elif word in ("li", "margl", "leftindent"):
                if word == "li":
                    st["li"] = (n or 0) / 1440.0
            elif word == "fi":
                st["fi"] = (n or 0) / 1440.0
            elif word in ("ql", "qc", "qr", "qj"):
                st["q"] = {"ql": "", "qc": "c", "qr": "r", "qj": "j"}[word]
            elif word == "uc":
                st["uc"] = n if n is not None else 1
            elif word == "u":
                code = n if n is not None else 63
                if code < 0:
                    code += 65536
                emit(chr(code))
                skip_chars = st["uc"]
            elif word in ("lquote", "rquote", "ldblquote", "rdblquote", "endash", "emdash", "bullet", "emspace", "enspace"):
                emit({"lquote": "\u2018", "rquote": "\u2019", "ldblquote": "\u201c", "rdblquote": "\u201d",
                      "endash": "\u2013", "emdash": "\u2014", "bullet": "\u2022", "emspace": " ", "enspace": " "}[word])
        elif text:
            s = text.replace("\r", "").replace("\n", "")
            if skip_chars:
                k = min(skip_chars, len(s))
                s = s[k:]
                skip_chars -= k
            if s:
                try:
                    s = s.encode("latin-1").decode(cp, "replace") if cp != "cp1252" else s.encode("latin-1").decode("cp1252", "replace")
                except Exception:
                    pass
                emit(s)
    if run.text:
        end_para()
    return paras


def from_rtf(data, meta=None):
    paras = paras_from_rtf(data)
    ins = [p.indent for p in paras if p.text.strip() and p.indent is not None]
    base = collections.Counter(round(i, 2) for i in ins).most_common(1)
    if base and base[0][0] > 0.3:
        b = base[0][0]
        for p in paras:
            if p.indent is not None:
                p.indent = max(0.0, p.indent - b)
    return build(paras, meta)


_NO_TEXT_MSG = "This PDF has no text layer (it is a scan). Run OCR on it first."
_LIGATURES = {"\ufb00": "ff", "\ufb01": "fi", "\ufb02": "fl", "\ufb03": "ffi", "\ufb04": "ffl",
              "\u00ad": "", "\u200b": "", "\u200c": "", "\u200d": "", "\ufeff": "", "\u00a0": " "}
_LIG_RE = re.compile("[" + "".join(_LIGATURES) + "]")
_SNUM_RE = re.compile(r"^[A-Z]{0,2}\d+[A-Z]{0,2}$")
_REV_HDR_RE = re.compile(r"\b(?:revisions?|revised|rev\.)\b.*\d|\d.*\b(?:revisions?|revised|rev\.)\b|"
                         r"\bdraft\b.*\d|^(?:white|blue|pink|yellow|green|goldenrod|buff|salmon|cherry|tan)\b.*\d", re.I)


def _clean_word(t):
    return _LIG_RE.sub(lambda m: _LIGATURES[m.group(0)], t or "").strip()


def _pymupdf():
    try:
        import pymupdf
        return pymupdf
    except ImportError:
        import fitz
        return fitz


def _pdf_pages(path):
    backends = (("pdfplumber", _pdf_pages_plumber), ("PyMuPDF", _pdf_pages_fitz), ("pypdf", _pdf_pages_pypdf))
    found, first_err, empty = False, None, None
    for name, fn in backends:
        try:
            pages = fn(path)
        except ImportError:
            continue
        except Exception as ex:
            found = True
            if isinstance(ex, ValueError):
                raise
            first_err = first_err or ex
            continue
        found = True
        if pages and any(ln["words"] for _w, ls, _h in pages for ln in ls):
            return pages
        empty = pages
    if not found:
        raise ImportError("Importing a PDF needs one of the Python packages 'pdfplumber', 'PyMuPDF' or 'pypdf'.\n"
                          "Install one with:  pip install pymupdf")
    if empty is not None:
        return empty
    raise first_err


def _flags_from_font(name):
    n = (name or "").lower()
    fl = 0
    if "bold" in n or "black" in n or n.endswith("-bd") or "heavy" in n or n.endswith(",bold"):
        fl |= sc.BOLD
    if "italic" in n or "oblique" in n or n.endswith("-it") or n.endswith(",italic"):
        fl |= sc.ITALIC
    return fl


def _mark_underlines(words, segs):
    if not segs:
        return
    for w in words:
        ww = w["x1"] - w["x0"]
        if ww <= 0:
            continue
        for x0, x1, y in segs:
            if w["bottom"] - 3.0 <= y <= w["bottom"] + 3.5 and min(x1, w["x1"]) - max(x0, w["x0"]) >= 0.6 * ww:
                w["flags"] |= sc.UNDERLINE
                break


def _group_words(words, width):
    if len(words) >= 40:
        hs = sorted(w["bottom"] - w["top"] for w in words)
        lim = max(2.4 * hs[len(hs) // 2], 30.0)
        words = [w for w in words if (w["bottom"] - w["top"]) <= lim]
    words = sorted(words, key=lambda w: (round(w["top"] / 2.5), w["x0"]))
    lines, cur, cy = [], [], None
    for w in words:
        mid = (w["top"] + w["bottom"]) / 2.0
        if cy is not None and abs(mid - cy) <= max(2.5, (w["bottom"] - w["top"]) * 0.45):
            cur.append(w)
        else:
            if cur:
                lines.append(cur)
            cur, cy = [w], mid
    if cur:
        lines.append(cur)
    out = []
    for ws in lines:
        ws.sort(key=lambda w: w["x0"])
        out.append({"top": min(w["top"] for w in ws), "words": ws})
    out.sort(key=lambda ln: ln["top"])
    return out


def _pdf_pages_plumber(path):
    import pdfplumber
    pages = []
    with pdfplumber.open(path) as pdf:
        for pg in pdf.pages:
            try:
                fpg = pg.filter(lambda o: o.get("object_type") != "char" or
                                (abs(o["matrix"][1]) < 0.05 and abs(o["matrix"][2]) < 0.05))
            except Exception:
                fpg = pg
            ws = fpg.extract_words(x_tolerance=1.5, y_tolerance=2, keep_blank_chars=False,
                                   extra_attrs=["fontname", "upright"], use_text_flow=False)
            words = []
            for w in ws:
                if not w.get("upright", True):
                    continue
                t = _clean_word(w["text"])
                if t:
                    words.append({"x0": w["x0"], "x1": w["x1"], "top": w["top"], "bottom": w["bottom"], "text": t,
                                  "flags": _flags_from_font(w.get("fontname"))})
            segs = []
            try:
                for ln in pg.lines:
                    if abs(ln["bottom"] - ln["top"]) < 1.5:
                        segs.append((ln["x0"], ln["x1"], ln["top"]))
                for r in pg.rects:
                    if r["bottom"] - r["top"] < 1.8 and r["x1"] - r["x0"] > 3:
                        segs.append((r["x0"], r["x1"], r["top"]))
            except Exception:
                pass
            _mark_underlines(words, segs)
            pages.append((float(pg.width), _group_words(words, pg.width), float(pg.height)))
    return pages


def _pdf_pages_fitz(path):
    pm = _pymupdf()
    doc = pm.open(path)
    try:
        if getattr(doc, "needs_pass", False) and not doc.authenticate(""):
            raise ValueError("This PDF is password protected. Remove its password (or print it to a new PDF) and try again.")
        pages = []
        for pg in doc:
            words = []
            d = pg.get_text("rawdict")
            for b in d.get("blocks", []):
                for ln in b.get("lines", []):
                    dx, dy = ln.get("dir", (1.0, 0.0))
                    if abs(dy) > 0.05 or dx < 0:
                        continue
                    cur, cur_fl = None, None
                    for sp in ln.get("spans", []):
                        fl = (sc.BOLD if sp.get("flags", 0) & 16 else 0) | (sc.ITALIC if sp.get("flags", 0) & 2 else 0) | \
                            _flags_from_font(sp.get("font"))
                        for ch in sp.get("chars", []):
                            c = ch.get("c", "")
                            x0, y0, x1, y1 = ch["bbox"]
                            if not c or c.isspace():
                                cur = None
                                continue
                            if cur is not None and x0 - cur["x1"] > max(1.0, (y1 - y0) * 0.3):
                                cur = None
                            if cur is None:
                                cur = {"x0": x0, "x1": x1, "top": y0, "bottom": y1, "text": c, "flags": fl}
                                words.append(cur)
                                cur_fl = fl
                            elif fl != cur_fl:
                                cur = {"x0": x0, "x1": x1, "top": y0, "bottom": y1, "text": c, "flags": fl, "glue": True}
                                words.append(cur)
                                cur_fl = fl
                            else:
                                cur["text"] += c
                                cur["x1"] = x1
                                cur["top"] = min(cur["top"], y0)
                                cur["bottom"] = max(cur["bottom"], y1)
            for w in words:
                w["text"] = _clean_word(w["text"])
            words = [w for w in words if w["text"]]
            segs = []
            try:
                for dr in pg.get_drawings():
                    r = dr.get("rect")
                    if r is not None and r.height < 1.8 and r.width > 3:
                        segs.append((r.x0, r.x1, r.y0))
                        continue
                    for it in dr.get("items", []):
                        if it[0] == "l" and abs(it[1].y - it[2].y) < 0.6:
                            segs.append((min(it[1].x, it[2].x), max(it[1].x, it[2].x), it[1].y))
            except Exception:
                pass
            _mark_underlines(words, segs)
            pages.append((float(pg.rect.width), _group_words(words, pg.rect.width), float(pg.rect.height)))
        return pages
    finally:
        try:
            doc.close()
        except Exception:
            pass


def _pdf_pages_pypdf(path):
    import pypdf
    rd = pypdf.PdfReader(path)
    if getattr(rd, "is_encrypted", False):
        try:
            if not rd.decrypt(""):
                raise ValueError("This PDF is password protected. Remove its password (or print it to a new PDF) and try again.")
        except ValueError:
            raise
        except Exception:
            raise ValueError("This PDF is encrypted and could not be opened.")
    pages = []
    for pg in rd.pages:
        H = float(pg.mediabox.height)
        W = float(pg.mediabox.width)
        items = []

        def vis(text, cm, tm, fd, fs):
            if text and text.strip():
                x, y = tm[4], tm[5]
                name = fd.get("/BaseFont", "") if isinstance(fd, dict) else ""
                if abs(tm[1]) < 0.05 and tm[0] > 0:
                    items.append((x, H - y, text, fs or 12, str(name)))
        pg.extract_text(visitor_text=vis)
        words = []
        for x, top, text, fs, name in items:
            cw = fs * 0.6
            for m in re.finditer(r"\S+", text):
                t = _clean_word(m.group(0))
                if t:
                    words.append({"x0": x + m.start() * cw, "x1": x + m.end() * cw, "top": top - fs, "bottom": top,
                                  "text": t, "flags": _flags_from_font(name)})
        pages.append((W, _group_words(words, W), H))
    return pages


def _check_readable(pages):
    texts = [w["text"] for _w, ls, _h in pages for ln in ls for w in ln["words"]]
    if not texts:
        raise ValueError(_NO_TEXT_MSG)
    junk = sum(1 for t in texts if re.search(r"\(cid:\d+\)|[\ue000-\uf8ff\ufffd]", t))
    if junk > 0.3 * len(texts):
        raise ValueError("The text in this PDF cannot be read (its fonts carry no text map, which is common with "
                         "'print to PDF' or protected files). Run OCR on it, or re-export the PDF from the original program.")


def _strip_rev_stars(ws, W):
    while ws and re.fullmatch(r"\*+", ws[-1]["text"]) and ws[-1]["x0"] > W - 72 * 1.0:
        ws = ws[:-1]
    while ws and re.fullmatch(r"\*+", ws[0]["text"]) and ws[0]["x1"] < 72 * 0.9:
        ws = ws[1:]
    return ws


def _strip_page_furniture(pages):
    n = len(pages)

    def text_of(ln):
        return " ".join(w["text"] for w in ln["words"]).strip()

    def key(ln):
        return re.sub(r"\d+", "#", text_of(ln).lower())

    def zone(ln, H):
        return ln["top"] < 0.8 * 72 or ln["top"] > H - 0.85 * 72

    seen = collections.Counter()
    for _W, ls, H in pages:
        for k in {key(ln) for ln in ls if zone(ln, H)}:
            seen[k] += 1
    need = max(2, int(n * 0.25))
    fixed = collections.Counter()
    for _W, ls, H in pages:
        for k in {(key(ln), round(ln["top"] / 2.0)) for ln in ls}:
            fixed[k] += 1
    fixed_need = max(3, int(n * 0.6))
    out = []
    for pi, (W, ls, H) in enumerate(pages):
        new = []
        for ln in ls:
            ws = ln["words"]
            ws = _strip_rev_stars(ws, W)
            if not ws:
                continue
            if ws is not ln["words"]:
                ln = dict(ln, words=ws, top=min(w["top"] for w in ws))
            if n >= 4 and fixed[(key(ln), round(ln["top"] / 2.0))] >= fixed_need and len(ws) > 1:
                continue
            if zone(ln, H):
                t = text_of(ln)
                if (re.match(r"^\W*[A-Z]{0,2}\d+[A-Z]{0,2}\W*$", t) or (n >= 3 and seen[key(ln)] >= need)
                        or _REV_HDR_RE.search(t)):
                    continue
            new.append(ln)
        out.append((W, new, H))
    return out


def _indent_model(lines, left):
    dial, par, cue = collections.Counter(), collections.Counter(), collections.Counter()
    for ln in lines:
        if ln.get("dual"):
            continue
        t = ln["text"].strip()
        rel = round(ln["x0"] - left, 1)
        if not t or rel < 0.4 or rel > 3.6:
            continue
        if t.startswith("("):
            par[rel] += 1
        elif _is_caps(_bare(t)) and len(t) <= 38 and rel >= 1.5 and not SCENE_RE.match(t) and not TRANS_RE.match(t):
            cue[rel] += 1
        elif rel < 2.0:
            dial[rel] += 1
    D, P, C = 1.0, 1.6, 2.2
    if sum(dial.values()) >= 4:
        D = dial.most_common(1)[0][0]
    cands = [(c, r) for r, c in cue.items() if r > D + 0.4]
    if cands and max(cands)[0] >= 2:
        C = max(cands)[1]
    pc = [(c, r) for r, c in par.items() if D + 0.1 < r < C - 0.1]
    P = max(pc)[1] if pc else (D + C) / 2.0
    return {"D": D, "P": P, "C": C, "t_d": min(0.5, D * 0.5), "t_p": (D + P) / 2.0, "t_c": (P + C) / 2.0}


_DEFAULT_MODEL = {"D": 1.0, "P": 1.6, "C": 2.2, "t_d": 0.5, "t_p": 1.35, "t_c": 1.9}


def _indent_class(ind, right, m=None):
    m = m or _DEFAULT_MODEL
    if right and ind > m["C"] + 1.0:
        return "right"
    if ind >= m["t_c"]:
        return "char"
    if ind >= m["t_p"]:
        return "paren"
    if ind >= m["t_d"]:
        return "dialogue"
    return "left"


def from_pdf(path):
    pages = _pdf_pages(path)
    if not pages or not any(ln["words"] for _w, ls, _h in pages for ln in ls):
        raise ValueError(_NO_TEXT_MSG)
    _check_readable(pages)
    pages = _strip_page_furniture(pages)
    if not any(ln["words"] for _w, ls, _h in pages for ln in ls):
        raise ValueError(_NO_TEXT_MSG)
    ws_ = sorted(w for w, _l, _h in pages)
    Wi = ws_[len(ws_) // 2] / 72.0
    right_edge = Wi - 1.15
    heads = collections.Counter()
    allx = collections.Counter()
    for _w, ls, _h in pages:
        for ln in ls:
            ws = ln["words"]
            t = " ".join(w["text"] for w in ws)
            x0 = round(ws[0]["x0"] / 72.0, 1)
            allx[x0] += 1
            if SCENE_RE.match(t) or re.match(r"^[A-Z]{0,2}\d+[A-Z]*\s+(INT|EXT)", t):
                if (len(ws) > 2 and _SNUM_RE.match(ws[0]["text"]) and (ws[1]["x0"] - ws[0]["x1"]) / 72.0 > 0.3
                        and SCENE_RE.match(" ".join(w["text"] for w in ws[1:]))):
                    x0 = round(ws[1]["x0"] / 72.0, 1)
                heads[x0] += 1
    left = (heads.most_common(1)[0][0] if heads else
            min((x for x, c in allx.items() if c >= max(3, sum(allx.values()) // 30)), default=1.5))
    title_meta = {}
    first_page_lines = pages[0][1]
    p1_text = [" ".join(w["text"] for w in ln["words"]) for ln in first_page_lines]
    has_body = any(SCENE_RE.match(t.strip()) or re.match(r"^\s*FADE IN", t, re.I) for t in p1_text)
    start_page = 0
    if not has_body and len(pages) > 1 and 0 < len(p1_text) <= 24:
        title_meta = _pdf_title_page(pages[0])
        start_page = 1
    rows = []
    for pi in range(start_page, len(pages)):
        W, ls, _H = pages[pi]
        for li, ln in enumerate(ls):
            text = " ".join(w["text"] for w in ln["words"]).strip()
            top_in = ln["top"] / 72.0
            if li == 0 and top_in < 0.95 and re.match(r"^[A-Z]{0,2}\d+[A-Z]?\.?$|^[\w\s\.\-]*\d+\.?$", text) and len(text) < 40:
                continue
            if _CONTINUED_RE.match(text):
                continue
            rows.append((pi, ln))
    recs = []
    for pi, ln in rows:
        ws = ln["words"]
        snum = ""
        if len(ws) > 1 and _SNUM_RE.match(ws[0]["text"]) and ws[0]["x1"] / 72.0 < left - 0.05 and \
                ws[1]["x0"] / 72.0 >= left - 0.12:
            snum = ws[0]["text"]
            ws = ws[1:]
        elif len(ws) > 1 and _SNUM_RE.match(ws[0]["text"]) and ws[1]["x0"] / 72.0 - ws[0]["x1"] / 72.0 > 0.3 \
                and ws[0]["x0"] / 72.0 < left + 0.1 and SCENE_RE.match(ws[1]["text"] + " "):
            snum = ws[0]["text"]
            ws = ws[1:]
        if len(ws) > 1 and _SNUM_RE.match(ws[-1]["text"]) and ws[-1]["x0"] / 72.0 > right_edge and \
                ws[-1]["x0"] / 72.0 - ws[-2]["x1"] / 72.0 > 0.3:
            snum = snum or ws[-1]["text"]
            ws = ws[:-1]
        if not ws:
            continue
        clusters, cur = [], [ws[0]]
        for a, b in zip(ws, ws[1:]):
            if (b["x0"] - a["x1"]) / 72.0 > 0.55:
                clusters.append(cur)
                cur = [b]
            else:
                cur.append(b)
        clusters.append(cur)
        recs.append({"pi": pi, "top": ln["top"], "clusters": clusters, "snum": snum})
    dual_rows = []
    for r in recs:
        cs = r["clusters"]
        d = False
        if len(cs) == 2:
            a0 = cs[0][0]["x0"] / 72.0 - left
            b0 = cs[1][0]["x0"] / 72.0 - left
            if a0 >= -0.1 and b0 > a0 + 1.5 and b0 < 5.5 and cs[1][-1]["x1"] / 72.0 < Wi - 0.5:
                if not SCENE_RE.match(" ".join(w["text"] for w in cs[0])):
                    d = True
        dual_rows.append(d)

    def mk_text(cluster):
        parts, fmt = [], []
        for j, w in enumerate(cluster):
            if j and not w.get("glue"):
                parts.append(" ")
                fmt.append((cluster[j - 1]["flags"] & w["flags"], "", ""))
            parts.append(w["text"])
            fmt.extend([(w["flags"], "", "")] * len(w["text"]))
        return "".join(parts), fmt

    lines = []
    i = 0
    while i < len(recs):
        r = recs[i]
        if dual_rows[i]:
            j = i
            block = []
            while j < len(recs) and recs[j]["pi"] == r["pi"]:
                rj = recs[j]
                if dual_rows[j]:
                    block.append(rj)
                    j += 1
                    continue
                one = " ".join(w["text"] for w in rj["clusters"][0]) if len(rj["clusters"]) == 1 else ""
                if one and block and rj["top"] - block[-1]["top"] < 20 and not SCENE_RE.match(one) \
                        and not TRANS_RE.match(one) and (rj["clusters"][0][0]["x0"] / 72.0 - left) < 5.5:
                    block.append(rj)
                    j += 1
                    continue
                break
            for col in (0, 1):
                for b in block:
                    if len(b["clusters"]) == 2:
                        cl = b["clusters"][col]
                    else:
                        cx = b["clusters"][0][0]["x0"] / 72.0 - left
                        if (col == 1) != (cx > 3.1):
                            continue
                        cl = b["clusters"][0]
                    t, f = mk_text(cl)
                    lines.append({"text": t, "fmt": f, "x0": cl[0]["x0"] / 72.0, "x1": cl[-1]["x1"] / 72.0,
                                  "top": b["top"], "page": b["pi"], "snum": "", "dual": col + 1,
                                  "dcol": cl[0]["x0"] / 72.0 - left})
            i = j
            continue
        for cl in r["clusters"]:
            t, f = mk_text(cl)
            lines.append({"text": t, "fmt": f, "x0": cl[0]["x0"] / 72.0, "x1": cl[-1]["x1"] / 72.0,
                          "top": r["top"], "page": r["pi"], "snum": r["snum"], "dual": 0, "dcol": 0})
        i += 1
    model = _indent_model(lines, left)
    paras = []
    prev = None
    for ln in lines:
        ind = ln["x0"] - left
        d = ln["dual"]
        if d:
            rel = ln["dcol"] - (0.0 if d == 1 else 3.2)
            if ln["text"].strip().startswith("(") and rel >= 0.2:
                ind = 1.6
            elif rel >= 0.6 and _is_caps(_bare(ln["text"])):
                ind = 2.2
            else:
                ind = 1.0
        right = ind > model["C"] + 1.0 and len(ln["text"]) < 40
        cls = _indent_class(ind, right, model)
        new = True
        if prev is not None and prev["cls"] == cls and (prev["page"] == ln["page"] or cls in ("dialogue", "left")):
            gap = ln["top"] - prev["top"]
            if gap < prev["lh"] * 1.45 and prev["dual"] == d:
                new = False
        if prev is not None and cls == "left":
            if SCENE_RE.match(ln["text"]) or (ln["snum"] and prev["snum"] != ln["snum"]):
                new = True
            if prev["text"].strip() and SCENE_RE.match(prev["text"]) and prev["page"] == ln["page"]:
                new = True
        if prev is not None and cls == "char":
            new = True
        if new:
            if prev is not None:
                paras.append(prev)
            prev = {"text": ln["text"], "fmt": list(ln["fmt"]), "ind": ind, "cls": cls, "page": ln["page"],
                    "top": ln["top"], "lh": 12.0, "snum": ln["snum"], "dual": d, "right": right,
                    "x1": ln["x1"], "x0": ln["x0"]}
        else:
            gap = ln["top"] - prev["top"]
            prev["lh"] = max(8.0, min(16.0, gap if gap > 6 else prev["lh"]))
            prev["text"] += " " + ln["text"]
            prev["fmt"] += [(0, "", "")] + list(ln["fmt"])
            prev["top"] = ln["top"]
            prev["x1"] = max(prev["x1"], ln["x1"])
    if prev is not None:
        paras.append(prev)
    canon = {"dialogue": 1.0, "paren": 1.6, "char": 2.2}
    near = (model["D"], model["P"], model["C"])
    out = []
    for q in paras:
        al, hint = ("right" if q["right"] else ""), ""
        ind = q["ind"] if (q["dual"] or q["cls"] not in canon) else canon[q["cls"]]
        mid = (q["x0"] + q["x1"]) / 2.0
        if (not q["dual"] and not q["right"] and q["ind"] > 0.5 and abs(mid - Wi / 2.0) < 0.12 and len(q["text"]) < 60
                and not q["text"].lstrip().startswith("(") and all(abs(q["ind"] - v) > 0.15 for v in near)):
            al, ind = "center", 0.0
        if q["snum"] and re.fullmatch(r"\(?\s*OMITTED\s*\)?", q["text"].strip(), re.I):
            hint = sc.SCENE
        out.append(Para(q["text"], q["fmt"] if sc.fmt_active(q["fmt"], len(q["text"])) else [], hint, ind, al,
                        False, q["snum"], q["dual"] == 2))
    els, m = build(out, dict(title_meta), title_page=False)
    els = _merge_page_cues(els)
    return els, m


_CONTINUED_RE = CONTINUED_LINE_RE


def _merge_page_cues(els):
    out = []
    join = False
    for e in els:
        if e.kind == sc.CHARACTER and out and out[-1].kind == sc.DIALOGUE and not e.dual:
            j = len(out) - 1
            while j >= 0 and out[j].kind in sc.SPEECH:
                j -= 1
            if j >= 0 and out[j].kind == sc.CHARACTER and out[j].text.strip() == e.text.strip():
                join = True
                continue
        if join and e.kind == sc.DIALOGUE and out and out[-1].kind == sc.DIALOGUE:
            a = out[-1]
            fa = list(a.fmt) if len(a.fmt) == len(a.text) else [(0, "", "")] * len(a.text)
            fb = list(e.fmt) if len(e.fmt) == len(e.text) else [(0, "", "")] * len(e.text)
            a.text = a.text.rstrip() + " " + e.text.lstrip()
            merged = fa + [(0, "", "")] + fb
            a.fmt = merged if len(merged) == len(a.text) and sc.fmt_active(merged, len(a.text)) else []
            join = False
            continue
        join = False
        out.append(e)
    return out


def _nice_title(s):
    if not s.isupper():
        return s
    return re.sub(r"(?<=[A-Za-z])'([A-Z])", lambda m: "'" + m.group(1).lower(), s.title())


_DATE_RE = re.compile(r"\b(?:\d{1,2}[/.\-]\d{1,2}[/.\-]\d{2,4}|(?:jan|feb|mar|apr|may|jun|jul|aug|sep|oct|nov|dec)[a-z]*\.?\s+\d{1,2},?\s+\d{4}|"
                      r"\d{1,2}\s+(?:jan|feb|mar|apr|may|jun|jul|aug|sep|oct|nov|dec)[a-z]*\.?\s+\d{4})\b", re.I)


def _pdf_title_page(page):
    ls = page[1]
    lines = [" ".join(w["text"] for w in ln["words"]).strip() for ln in ls]
    lines = [t for t in lines if t]
    meta = {}
    if not lines:
        return meta
    by = next((j for j, t in enumerate(lines) if j > 0 and re.match(r"^(written by|screenplay by|by|story by|teleplay by)\b", t, re.I)), None)
    head = lines[:by] if by else lines[:1]
    meta["title"] = _nice_title(" ".join(head))
    rest = []
    if by is not None:
        meta["written_by"] = lines[by]
        if by + 1 < len(lines):
            meta["author"] = lines[by + 1]
            rest = lines[by + 2:]
        else:
            meta.pop("written_by")
    else:
        rest = lines[1:]
    contact = []
    for t in rest:
        if re.match(r"^(based on|adapted from|from the|inspired by)\b", t, re.I):
            meta["based_on"] = t
        elif re.match(r"^(©|\(c\)|copyright)", t, re.I):
            meta["copyright"] = t
        elif _DATE_RE.search(t) or re.match(r"^(draft|production draft|shooting script|first draft|final draft|revised)\b", t, re.I):
            meta["draft_date"] = t
        else:
            contact.append(t)
    if contact:
        meta["contact"] = "\n".join(contact)
    return meta


def from_scriv(path):
    z = None
    if os.path.isfile(path) and zipfile.is_zipfile(path):
        z = zipfile.ZipFile(path)
        names = z.namelist()
        scrivx = next((n for n in names if n.lower().endswith(".scrivx")), None)
        if not scrivx:
            raise ValueError("No Scrivener project (.scrivx) was found inside this archive.")
        root_prefix = scrivx.rsplit("/", 1)[0] + "/" if "/" in scrivx else ""

        def read(rel):
            try:
                return z.read(root_prefix + rel)
            except KeyError:
                return None
        xml = z.read(scrivx)
    else:
        if os.path.isfile(path) and path.lower().endswith(".scrivx"):
            base = os.path.dirname(path)
            xml = open(path, "rb").read()
        else:
            base = path
            sx = [f for f in os.listdir(base) if f.lower().endswith(".scrivx")]
            if not sx:
                raise ValueError("No Scrivener project (.scrivx) was found in that folder.")
            xml = open(os.path.join(base, sx[0]), "rb").read()

        def read(rel):
            p = os.path.join(base, *rel.split("/"))
            return open(p, "rb").read() if os.path.isfile(p) else None
    root = ET.fromstring(xml)
    binder = root.find("Binder")
    ids = []

    def collect(item, in_draft):
        typ = item.get("Type", "")
        draft = in_draft or typ == "DraftFolder"
        if draft and typ in ("Text", "DraftFolder", "Folder") or (draft and typ == ""):
            ids.append((item.get("UUID") or "", item.get("ID") or "", typ, (item.findtext("Title") or "")))
        ch = item.find("Children")
        if ch is not None:
            for c in ch.findall("BinderItem"):
                collect(c, draft)

    if binder is None:
        raise ValueError("This Scrivener project has no binder.")
    for it in binder.findall("BinderItem"):
        collect(it, False)
    paras = []
    for uuid, num, typ, title in ids:
        data = None
        for rel in (f"Files/Data/{uuid}/content.rtf", f"Files/Docs/{num}.rtf", f"Files/Data/{uuid}/content.txt"):
            if uuid or "Docs" in rel:
                data = read(rel)
                if data:
                    break
        if not data:
            continue
        try:
            if data[:5] == b"{\\rtf":
                chunk = paras_from_rtf(data)
            else:
                chunk = [Para(l) for l in data.decode("utf-8", "replace").splitlines()]
        except Exception:
            continue
        while chunk and not chunk[-1].text.strip():
            chunk.pop()
        paras.extend(chunk)
    if not paras:
        raise ValueError("No script text was found in the Draft folder of this Scrivener project.")
    ins = [p.indent for p in paras if p.text.strip() and p.indent is not None]
    base_i = collections.Counter(round(i, 2) for i in ins).most_common(1)
    if base_i and base_i[0][0] > 0.3:
        for p in paras:
            if p.indent is not None:
                p.indent = max(0.0, p.indent - base_i[0][0])
    meta = {}
    pt = root.find("ProjectProperties/ProjectTitle")
    if pt is not None and pt.text:
        meta["title"] = pt.text.strip()
    return build(paras, meta, title_page=False)


def from_sbx(path):
    raw = open(path, "rb").read()
    blobs = []
    if raw[:2] == b"PK":
        with zipfile.ZipFile(io.BytesIO(raw)) as z:
            for n in z.namelist():
                if n.endswith("/"):
                    continue
                blobs.append((n, z.read(n)))
    else:
        blobs.append((path, raw))
    for n, b in blobs:
        low = n.lower()
        if low.endswith(".fdx") or b.lstrip()[:200].lower().find(b"<finaldraft") >= 0:
            return sc.from_fdx(b)
    for n, b in blobs:
        if n.lower().endswith(".fountain"):
            return sc.from_fountain(b.decode("utf-8-sig", "replace"))
    for n, b in sorted(blobs, key=lambda x: -len(x[1])):
        s = b.lstrip()
        if s[:1] in (b"{", b"["):
            try:
                obj = json.loads(b.decode("utf-8-sig", "replace"))
            except Exception:
                continue
            meta = {}
            if isinstance(obj, dict):
                for k_src, k in (("title", "title"), ("author", "author"), ("written_by", "written_by")):
                    if isinstance(obj.get(k_src), str):
                        meta[k] = obj[k_src]
            paras = _json_script(obj)
            if paras:
                return build(paras, meta, title_page=False)
        elif s[:1] == b"<":
            try:
                root = ET.fromstring(b)
            except ET.ParseError:
                continue
            paras = _xml_script(root)
            if paras:
                return build(paras, {}, title_page=False)
    for n, b in blobs:
        if n.lower().endswith((".txt", ".md")):
            return sc.from_fountain(b.decode("utf-8-sig", "replace"))
    raise ValueError("Could not find a script in this StudioBinder file.\n"
                     "In StudioBinder, export the script as Final Draft (.fdx) and import that instead.")


def _xml_script(root):
    paras = []
    for el in root.iter():
        tag = el.tag.split("}")[-1].lower()
        if tag in ("para", "paragraph", "p", "line", "element", "block"):
            k = el.get("type") or el.get("style") or el.get("class") or el.get("kind") or ""
            st = el.find("style")
            if st is not None:
                k = st.get("basestyle") or st.get("baseStyleName") or st.get("name") or k
            t = "".join(x.text or "" for x in el.iter() if x.tag.split("}")[-1].lower() in ("text", "t") and x.text)
            if not t:
                t = (el.text or "").strip()
            h = hint_for(k)
            if t.strip() and h:
                paras.append(Para(t.strip(), [], h))
    return paras if len(paras) >= 3 else []


def from_fadein(path):
    raw = open(path, "rb").read()
    if raw[:2] == b"PK":
        with zipfile.ZipFile(io.BytesIO(raw)) as z:
            n = next((x for x in z.namelist() if x.lower().endswith("document.xml")), None)
            if not n:
                raise ValueError("This Fade In file holds no document.xml.")
            raw = z.read(n)
    els, meta = sc.from_osf(raw)
    return els, meta


def decode_text(data):
    if data[:3] == b"\xef\xbb\xbf":
        return data[3:].decode("utf-8", "replace")
    if data[:2] in (b"\xff\xfe", b"\xfe\xff"):
        return data.decode("utf-16", "replace")
    if len(data) > 3 and data[1:2] == b"\x00" and data[3:4] == b"\x00":
        return data.decode("utf-16-le", "replace")
    try:
        return data.decode("utf-8")
    except UnicodeDecodeError:
        return data.decode("cp1252", "replace")


def looks_like_indented_text(text):
    lines = [ln.expandtabs(4) for ln in text.replace("\r\n", "\n").replace("\r", "\n").split("\n") if ln.strip()]
    if len(lines) < 12:
        return False
    deep = sum(1 for ln in lines if len(ln) - len(ln.lstrip(" ")) >= 10)
    if deep < 0.2 * len(lines):
        return False
    fountain = sum(1 for ln in lines if re.match(r"^(\.[A-Za-z]|>|=\s|#\s|@[A-Za-z]|!)", ln.strip()))
    return fountain < 0.05 * len(lines)


def from_plain_text(text):
    raw = text.replace("\r\n", "\n").replace("\r", "\n").replace("\f", "\n\n").split("\n")
    rows = [(len(ln.expandtabs(4)) - len(ln.expandtabs(4).lstrip(" ")), ln.expandtabs(4).strip()) for ln in raw]
    cnt = collections.Counter(n for n, t in rows if t and n < 20)
    left = min((n for n, c in cnt.items() if c >= 3), default=0)
    paras, cur, prev_n, prev_scene = [], None, None, False
    for n, t in rows:
        if not t:
            cur = None
            prev_n = None
            paras.append(Para("", [], "", None))
            continue
        if CONTINUED_LINE_RE.match(t) and len(t) < 30:
            continue
        scene = bool(SCENE_RE.match(t)) and len(t) < 140
        if cur is not None and abs(n - prev_n) <= 2 and not scene and not prev_scene and not TRANS_RE.match(t):
            cur.text += " " + t
        else:
            cur = Para(t, [], "", max(0.0, (n - left) / 10.0))
            paras.append(cur)
        prev_n, prev_scene = n, scene
    return build(paras)


_ODT_NS = {"office": "urn:oasis:names:tc:opendocument:xmlns:office:1.0", "text": "urn:oasis:names:tc:opendocument:xmlns:text:1.0",
           "style": "urn:oasis:names:tc:opendocument:xmlns:style:1.0", "fo": "urn:oasis:names:tc:opendocument:xmlns:xsl-fo-compatible:1.0",
           "table": "urn:oasis:names:tc:opendocument:xmlns:table:1.0"}


def _oq(prefix, name):
    return "{%s}%s" % (_ODT_NS[prefix], name)


def _odt_len(v):
    m = re.match(r"^\s*(-?[\d.]+)\s*(in|cm|mm|pt|px)?", v or "")
    if not m:
        return None
    x = float(m.group(1))
    return x * {"in": 1.0, "cm": 1 / 2.54, "mm": 1 / 25.4, "pt": 1 / 72.0, "px": 1 / 96.0, None: 1.0}[m.group(2)]


def from_odt(path):
    with zipfile.ZipFile(path) as z:
        content = ET.fromstring(z.read("content.xml"))
        try:
            styles_xml = ET.fromstring(z.read("styles.xml"))
        except KeyError:
            styles_xml = None
    styles = {}

    def collect(root):
        if root is None:
            return
        for st in root.iter(_oq("style", "style")):
            name = st.get(_oq("style", "name"))
            pp, tp = st.find(_oq("style", "paragraph-properties")), st.find(_oq("style", "text-properties"))
            d = {"parent": st.get(_oq("style", "parent-style-name")), "left": None, "align": None, "fl": None, "pb": False}
            if pp is not None:
                d["left"] = _odt_len(pp.get(_oq("fo", "margin-left")))
                d["align"] = pp.get(_oq("fo", "text-align"))
                d["pb"] = pp.get(_oq("fo", "break-before")) == "page"
            if tp is not None:
                fl = 0
                if tp.get(_oq("fo", "font-weight")) == "bold":
                    fl |= sc.BOLD
                if tp.get(_oq("fo", "font-style")) in ("italic", "oblique"):
                    fl |= sc.ITALIC
                u = tp.get(_oq("style", "text-underline-style"))
                if u and u != "none":
                    fl |= sc.UNDERLINE
                d["fl"] = fl
            styles[name] = d
    collect(styles_xml)
    collect(content)

    def info(name):
        out, seen = {"left": None, "align": None, "fl": 0, "pb": False, "name": name or ""}, set()
        chain = []
        while name and name in styles and name not in seen:
            seen.add(name)
            chain.append(styles[name])
            name = styles[name]["parent"]
        for d in reversed(chain):
            for k in ("left", "align"):
                if d[k] is not None:
                    out[k] = d[k]
            if d["fl"] is not None:
                out["fl"] = d["fl"]
            out["pb"] = out["pb"] or d["pb"]
        return out

    paras = []

    def read_p(p):
        pi = info(p.get(_oq("text", "style-name")))
        run = Run()

        def walk(el, fl):
            if el.text and el.tag != _oq("text", "note"):
                run.add(el.text, fl)
            for ch in el:
                tag = ch.tag
                if tag == _oq("text", "span"):
                    walk(ch, pi["fl"] | info(ch.get(_oq("text", "style-name")))["fl"])
                elif tag == _oq("text", "s"):
                    run.add(" " * int(ch.get(_oq("text", "c"), "1")), fl)
                elif tag == _oq("text", "tab"):
                    run.add("    ", fl)
                elif tag == _oq("text", "line-break"):
                    run.add("\n", fl)
                elif tag in (_oq("text", "note"), _oq("text", "bookmark"), _oq("text", "bookmark-start")):
                    pass
                else:
                    walk(ch, fl)
                if ch.tail:
                    run.add(ch.tail, fl)
        walk(p, pi["fl"])
        t, f = run.done()
        al = {"center": "center", "end": "right", "right": "right", "justify": "justify"}.get(pi["align"] or "", "")
        hint = hint_for(pi["name"].replace("_20_", " "))
        if pi["name"].strip().lower() in ("standard", "text_20_body", "text body", "default", "table_20_contents"):
            hint = ""
        paras.append(Para(t, f, hint, max(0.0, pi["left"] or 0.0), al, pi["pb"]))

    def walk_body(parent):
        for ch in parent:
            if ch.tag in (_oq("text", "p"), _oq("text", "h")):
                read_p(ch)
            elif ch.tag == _oq("table", "table"):
                cells = ch.findall(".//" + _oq("table", "table-cell"))
                if len(cells) == 2:
                    walk_body(cells[0])
                    n1 = len(paras)
                    walk_body(cells[1])
                    for q in paras[n1:]:
                        if q.hint == sc.CHARACTER or (q.hint == "" and _is_caps(_bare(q.text))):
                            q.dual = True
                            break
                else:
                    for c in cells:
                        walk_body(c)
            else:
                walk_body(ch)
    body = content.find(_oq("office", "body"))
    if body is not None:
        walk_body(body)
    ins = [p.indent for p in paras if p.indent is not None and p.text.strip()]
    base = collections.Counter(round(i, 2) for i in ins).most_common(1)
    if base and base[0][0] < 1.0:
        for p in paras:
            p.indent = max(0.0, (p.indent or 0.0) - base[0][0])
    return build(paras)


READERS = {
    ".celtx": from_celtx, ".highland": from_highland, ".docx": lambda p: from_docx(p),
    ".pdf": from_pdf, ".odt": from_odt, ".scriv": from_scriv, ".scrivx": from_scriv, ".sbx": from_sbx, ".fadein": from_fadein,
}


def read_any(path):
    ext = os.path.splitext(path.rstrip("/\\"))[1].lower()
    if os.path.isdir(path):
        return from_scriv(path)
    if ext in (".html", ".htm"):
        return from_html(open(path, "rb").read())
    if ext == ".rtf":
        return from_rtf(open(path, "rb").read())
    if ext in (".txt", ".fountain", ".text"):
        text = decode_text(open(path, "rb").read())
        if looks_like_indented_text(text):
            return from_plain_text(text)
        return sc.from_fountain(text)
    fn = READERS.get(ext)
    if fn is None:
        raise ValueError("Unsupported file type: " + ext)
    return fn(path)
