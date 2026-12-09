from __future__ import annotations

import csv
import io
import re
import textwrap

import scriptcore as sc
import strings


def _S(key, **kw):
    text = strings.POST_TEXT[key]
    return text.format(**kw) if kw else text


def lane_name(lane):
    return strings.POST_TEXT.get('lane_' + lane, lane)

FPS_CHOICES = [
    ("23.976 fps", 23.976, False), ("24 fps", 24.0, False), ("25 fps", 25.0, False),
    ("29.97 fps drop-frame", 29.97, True), ("29.97 fps non-drop", 29.97, False), ("30 fps", 30.0, False),
    ("50 fps", 50.0, False), ("59.94 fps drop-frame", 59.94, True), ("60 fps", 60.0, False),
]
DEFAULTS = {"fps": 25.0, "drop": False, "wpm": 150, "start": "00:00:00:00", "gap": 0.4, "action": True}

SPEECH_LANE = {sc.DIALOGUE: "DIALOGUE", sc.LYRICS: "LYRICS", sc.NARRATION: "VO"}
LANES = {
    sc.SCENE: "SCENE", sc.ACTION: "PICTURE", sc.SHOT: "PICTURE", sc.VISUAL: "PICTURE", sc.BROLL: "B-ROLL",
    sc.MONTAGE: "PICTURE", sc.MONTAGE_ITEM: "PICTURE", sc.INTERCUT: "PICTURE", sc.TRANSITION: "TRANSITION",
    sc.SUPER: "GRAPHICS", sc.SHOW_TITLE: "GRAPHICS", sc.SOUND: "SFX", sc.AUDIO: "SFX", sc.MUSIC: "MUSIC",
    sc.ACT: "ACT", sc.END_ACT: "ACT", sc.GENERAL: "NOTE", sc.SUBHEADING: "NOTE", sc.CAST: "NOTE",
    sc.NARRATION: "VO",
}
OVERLAY = {"GRAPHICS", "SFX", "MUSIC"}
MARKERS = {"SCENE", "ACT", "NOTE"}
FIXED_SECS = {"TRANSITION": 1.0, "SFX": 2.0, "GRAPHICS": 3.0}
ACTION_WPS = 2.5
MIN_PICTURE = 2.0

_TC_RE = re.compile(r"\bTC\s*[:=]?\s*(\d{1,2}):(\d{2}):(\d{2})[:;.](\d{2})\b", re.I)
_DUR_RE = re.compile(r"\bDUR(?:ATION)?\s*[:=]?\s*(\d+(?:\.\d+)?)\s*s?\b", re.I)


def settings(meta=None, **over):
    st = dict(DEFAULTS)
    st.update({k: v for k, v in ((meta or {}).get("post") or {}).items() if k in DEFAULTS})
    st.update({k: v for k, v in over.items() if k in DEFAULTS})
    try:
        st["fps"] = max(1.0, float(st["fps"]))
        st["wpm"] = max(40, min(400, int(st["wpm"])))
        st["gap"] = max(0.0, float(st["gap"]))
    except (TypeError, ValueError):
        st.update({k: DEFAULTS[k] for k in ("fps", "wpm", "gap")})
    st["drop"] = bool(st["drop"]) and round(st["fps"]) in (30, 60) and abs(st["fps"] - round(st["fps"])) > 0.001
    st["action"] = bool(st["action"])
    return st


def _drop_n(fps):
    return 2 if round(fps) == 30 else 4


def tc_to_frames(tc, fps, drop=False):
    m = re.match(r"^\s*(\d{1,2}):(\d{2}):(\d{2})[:;.](\d{2})\s*$", tc or "")
    if not m:
        return None
    h, mi, s, f = (int(x) for x in m.groups())
    nom = round(fps)
    total = ((h * 60 + mi) * 60 + s) * nom + f
    if drop:
        tm = h * 60 + mi
        total -= _drop_n(fps) * (tm - tm // 10)
    return max(0, total)


def frames_to_tc(n, fps, drop=False):
    n, nom = max(0, int(n)), round(fps)
    sep = ":"
    if drop:
        d = _drop_n(fps)
        f10, f1 = nom * 600 - 9 * d, nom * 60 - d
        tens, rem = divmod(n, f10)
        n += 9 * d * tens + (d * ((rem - d) // f1) if rem > d else 0)
        sep = ";"
    ff, ss = n % nom, n // nom
    return f"{ss // 3600:02d}:{ss // 60 % 60:02d}:{ss % 60:02d}{sep}{ff:02d}"


def _words(text):
    return len(re.findall(r"\S+", text or ""))


def build(elements, meta=None, **over):
    meta = meta or {}
    st = settings(meta, **over)
    fps, drop = st["fps"], st["drop"]
    start = tc_to_frames(st["start"], fps, drop) or 0
    nums, omitted, _r = sc.analyze(elements, sc.omit_thru(meta))
    cur = start
    rows, scene, head = [], "", ""

    def secs(x):
        return int(round(x * fps))

    def override(*els):
        tc = dur = None
        for e in els:
            m = _TC_RE.search(e.note or "")
            if m and tc is None:
                tc = tc_to_frames(":".join(m.groups()), fps, drop)
            m = _DUR_RE.search(e.note or "")
            if m and dur is None:
                dur = secs(float(m.group(1)))
        return tc, dur

    def add(i, lane, kind, who, text, note, dur, tc):
        nonlocal cur
        if tc is not None:
            cur = tc
        rows.append({"i": i, "tc_in": cur, "dur": dur, "lane": lane, "kind": kind, "scene": scene, "head": head,
                     "who": who, "text": text, "note": note, "pinned": tc is not None})
        if lane not in OVERLAY and lane not in MARKERS:
            cur += dur

    i, n = 0, len(elements)
    while i < n:
        e = elements[i]
        txt = " ".join((e.text or "").split())
        if omitted[i] or e.kind == sc.IMAGE or not txt:
            i += 1
            continue
        if nums[i] is not None:
            scene = e.snum or str(nums[i])
        if e.kind == sc.CHARACTER:
            who, parts, block, j = sc.clean_name(e.text), [], [e], i + 1
            lane = "DIALOGUE"
            while j < n and elements[j].kind in (sc.PAREN, sc.DIALOGUE, sc.LYRICS):
                b = elements[j]
                t = " ".join((b.text or "").split())
                if t and not omitted[j]:
                    block.append(b)
                    if b.kind == sc.PAREN:
                        parts.append("(" + t.strip("()") + ")")
                    else:
                        parts.append(t)
                        lane = SPEECH_LANE[b.kind]
                j += 1
            spoken = " ".join(p for p in parts if not p.startswith("("))
            tc, dur = override(*block)
            if dur is None:
                dur = max(secs(1.0), secs(_words(spoken) * 60.0 / st["wpm"]))
            add(i, lane, sc.CHARACTER, who, " ".join(parts), "; ".join(b.note for b in block if b.note), dur, tc)
            cur += secs(st["gap"])
            i = j
            continue
        lane = LANES.get(e.kind)
        if e.kind in SPEECH_LANE:
            lane = SPEECH_LANE[e.kind]
            dur = max(secs(1.0), secs(_words(txt) * 60.0 / st["wpm"]))
        elif lane is None:
            lane = "PICTURE"
        tc, d_over = override(e)
        if e.kind == sc.SCENE:
            head = txt.upper()
        if lane in SPEECH_LANE.values():
            pass
        elif lane in MARKERS or (e.kind == sc.MUSIC):
            dur = 0
        elif lane in FIXED_SECS:
            dur = secs(FIXED_SECS[lane])
        else:
            dur = secs(max(MIN_PICTURE, _words(txt) / ACTION_WPS))
        if d_over is not None:
            dur = d_over
        if lane == "PICTURE" and not st["action"] and tc is None and d_over is None:
            i += 1
            continue
        add(i, lane, e.kind, "", txt.upper() if e.kind in sc.CAPS else txt, e.note or "", dur, tc)
        i += 1

    markers = [r for r in rows if r["lane"] in ("SCENE", "ACT")]
    for k, r in enumerate(markers):
        nxt = markers[k + 1]["tc_in"] if k + 1 < len(markers) else cur
        r["dur"] = max(0, nxt - r["tc_in"])
    music = [r for r in rows if r["lane"] == "MUSIC" and not r["dur"]]
    for r in music:
        later = [x["tc_in"] for x in rows if x["tc_in"] > r["tc_in"] and (x["lane"] == "MUSIC" or x["lane"] == "SCENE")]
        r["dur"] = max(0, (min(later) if later else cur) - r["tc_in"])
    for r in rows:
        r["tc_out"] = r["tc_in"] + r["dur"]
    info = {"fps": fps, "drop": drop, "start": start, "end": cur, "total": max(0, cur - start), "wpm": st["wpm"],
            "scenes": len(markers), "settings": st}
    return rows, info


def _tc(rows_n, info):
    return frames_to_tc(rows_n, info["fps"], info["drop"])


def _runtime(frames, info):
    s = int(round(max(0, frames) / info["fps"]))
    return f"{s // 3600:d}:{s // 60 % 60:02d}:{s % 60:02d}"


def _dur_text(r, info):
    return "" if not r["dur"] else f"{r['dur'] / info['fps']:.1f}s"


def parse_tc(text, fps, drop=False):
    parts = re.split(r"[:;.]", (text or "").strip())
    if not 1 <= len(parts) <= 4 or not all(p.isdigit() for p in parts):
        return None
    nums = [int(p) for p in parts]
    nom = round(fps)
    h = m = s = f = 0
    if len(nums) == 1:
        s = nums[0]
        h, m, s = s // 3600, s // 60 % 60, s % 60
    elif len(nums) == 2:
        m, s = nums
    elif len(nums) == 3:
        h, m, s = nums
    else:
        h, m, s, f = nums
    if h > 99 or m > 59 or s > 59 or f >= nom:
        return None
    frames = tc_to_frames(f"{h:02d}:{m:02d}:{s:02d}:{f:02d}", fps, drop)
    if frames is None:
        return None
    return frames_to_tc(frames, fps, drop).replace(";", ":")


def parse_dur(text):
    t = (text or "").strip().lower().rstrip("s").strip()
    if re.fullmatch(r"\d+:[0-5]?\d(?:[.,]\d+)?", t):
        mm, ss = t.split(":")
        v = int(mm) * 60 + float(ss.replace(",", "."))
    elif re.fullmatch(r"\d+(?:[.,]\d+)?", t):
        v = float(t.replace(",", "."))
    else:
        return None
    return v if v < 36000 else None


def block_indices(elements, i):
    out = [i]
    if elements[i].kind == sc.CHARACTER:
        j = i + 1
        while j < len(elements) and elements[j].kind in (sc.PAREN, sc.DIALOGUE, sc.LYRICS):
            out.append(j)
            j += 1
    return out


def strip_timing(note):
    s = _DUR_RE.sub("", _TC_RE.sub("", note or ""))
    s = re.sub(r"[ \t]{2,}", " ", s)
    return "\n".join(ln.strip() for ln in s.split("\n")).strip()


def row_timing(elements, i):
    tc = dur = ""
    for k in block_indices(elements, i):
        note = elements[k].note or ""
        m = _TC_RE.search(note)
        if m and not tc:
            tc = ":".join(m.groups())
        m = _DUR_RE.search(note)
        if m and not dur:
            dur = m.group(1)
    return tc, dur


def set_timing(elements, i, tc=None, dur=None):
    for k in block_indices(elements, i):
        note = elements[k].note or ""
        if _TC_RE.search(note) or _DUR_RE.search(note):
            elements[k].note = strip_timing(note)
    toks = []
    if tc:
        toks.append("TC " + tc)
    if dur is not None:
        toks.append("DUR " + ("%.3f" % dur).rstrip("0").rstrip("."))
    if toks:
        head = elements[i]
        head.note = (head.note + "  " if head.note else "") + "  ".join(toks)


def clear_all_timing(elements):
    n = 0
    for e in elements:
        if _TC_RE.search(e.note or "") or _DUR_RE.search(e.note or ""):
            e.note = strip_timing(e.note)
            n += 1
    return n


def to_post_txt(elements, meta=None, **over) -> bytes:
    meta = meta or {}
    rows, info = build(elements, meta, **over)
    fmt = lambda n: _tc(n, info)
    title = meta.get("title") or _S("untitled")
    out = [_S("title", title=title), "=" * 78,
           _S("summary", fps=f"{info['fps']:g}", df=" DF" if info["drop"] else "", start=fmt(info["start"]),
              end=fmt(info["end"]), runtime=_runtime(info["total"], info)),
           _S("summary_wpm", wpm=info["wpm"]), ""]
    w_in = len(fmt(info["start"]))
    pad = " " * (w_in * 2 + 2 + 2 + 11 + 16 + 3)
    for r in rows:
        if r["lane"] in ("SCENE", "ACT"):
            label = _S("scene", n=r["scene"]) + "  " if r["lane"] == "SCENE" and r["scene"] else ""
            out += ["", f"{fmt(r['tc_in'])}  {label}{r['text']}  [{_runtime(r['dur'], info)}]", "-" * 78]
            continue
        who = r["who"][:15]
        body = r["text"] + (f"  <{r['note']}>" if r["note"] else "")
        head = f"{fmt(r['tc_in'])}  {fmt(r['tc_out']) if r['dur'] else ' ' * w_in}  {lane_name(r['lane']):<10} {who:<15} "
        lines = textwrap.wrap(body, max(30, 110 - len(head))) or [""]
        out.append(head + lines[0])
        out += [pad[:len(head)] + ln for ln in lines[1:]]
    return ("\n".join(out).rstrip() + "\n").encode("utf-8")


def to_post_csv(elements, meta=None, **over) -> bytes:
    rows, info = build(elements, meta, **over)
    buf = io.StringIO(newline="")
    w = csv.writer(buf, lineterminator="\r\n")
    w.writerow([_S(k) for k in ("col_num", "col_scene", "col_in", "col_out", "col_dur", "col_lane", "col_element",
                                "col_character", "col_text", "col_note", "col_pinned")])
    for n, r in enumerate(rows, 1):
        w.writerow([n, r["scene"], _tc(r["tc_in"], info), _tc(r["tc_out"], info) if r["dur"] else "",
                    f"{r['dur'] / info['fps']:.2f}" if r["dur"] else "", lane_name(r["lane"]), r["kind"],
                    r["who"], r["text"], r["note"], _S("yes") if r["pinned"] else ""])
    return buf.getvalue().encode("utf-8-sig")


def _srt_time(frames, info):
    ms = int(round((frames - info["start"]) * 1000.0 / info["fps"]))
    ms = max(0, ms)
    return f"{ms // 3600000:02d}:{ms // 60000 % 60:02d}:{ms // 1000 % 60:02d},{ms % 1000:03d}"


def to_post_srt(elements, meta=None, **over) -> bytes:
    rows, info = build(elements, meta, **over)
    out, n = [], 0
    for r in rows:
        if r["lane"] not in ("DIALOGUE", "VO", "LYRICS") or not r["dur"]:
            continue
        text = re.sub(r"\([^)]*\)\s*", "", r["text"]).strip()
        if not text:
            continue
        n += 1
        lines = textwrap.wrap(text, 42)
        if r["lane"] == "LYRICS":
            lines = ["\u266a " + lines[0]] + lines[1:]
        out += [str(n), f"{_srt_time(r['tc_in'], info)} --> {_srt_time(r['tc_out'], info)}", *lines, ""]
    return "\r\n".join(out).encode("utf-8")


_PDF_SCALE = 0.75
_PDF_LINE = 11.5
_PDF_MARGIN = 40.0


def _pdf_wrap(F, text, width, bold=False):
    lines = []
    for para in (text or "").split("\n"):
        cur = ""
        for word in para.split():
            while F.width(word, bold) * _PDF_SCALE > width and len(word) > 1:
                k = len(word) - 1
                while k > 1 and F.width(word[:k], bold) * _PDF_SCALE > width:
                    k -= 1
                if cur:
                    lines.append(cur)
                    cur = ""
                lines.append(word[:k])
                word = word[k:]
            trial = (cur + " " + word) if cur else word
            if cur and F.width(trial, bold) * _PDF_SCALE > width:
                lines.append(cur)
                cur = word
            else:
                cur = trial
        lines.append(cur)
    return lines or [""]


def to_post_pdf(elements, meta=None, warnings=None, **over) -> bytes:
    meta = meta or {}
    rows, info = build(elements, meta, **over)
    F = sc._PdfFonts(meta.get("font_family", ""), warnings)
    _n, pw0, ph0 = sc.page_dims(meta)
    pw, ph = max(pw0, ph0), min(pw0, ph0)
    S = _PDF_SCALE
    M, LH = _PDF_MARGIN, _PDF_LINE
    top, bottom = ph - M - 30, M + 16
    fmt = lambda n: _tc(n, info)
    tcw = F.width("00:00:00:00") * S
    lane_w = F.width("TRANSITION") * S
    who_w = F.width("W" * 12) * S
    gap = 10.0
    x_in = M
    x_out = x_in + tcw + gap
    x_lane = x_out + tcw + gap
    x_who = x_lane + lane_w + gap
    x_txt = x_who + who_w + gap
    txt_w = pw - M - x_txt
    title = meta.get("title") or _S("untitled")
    summary = _S("summary", fps=f"{info['fps']:g}", df=" DF" if info["drop"] else "", start=fmt(info["start"]),
                 end=fmt(info["end"]), runtime=_runtime(info["total"], info))

    def txt(x, y, s, bold=False):
        return F.text(x, y, s, bold, False, None, (S, 0, 0, S))

    pages, cur, y = [], [], top

    def new_page():
        nonlocal cur, y
        if cur:
            pages.append(cur)
        cur, y = [], top
        cur.append(txt(M, ph - M - 8, _S("pdf_title") + "  -  " + title, True))
        cur.append(txt(M, ph - M - 20, summary))
        cur.append(f"q 0.5 w 0 G {M:.2f} {ph - M - 26:.2f} m {pw - M:.2f} {ph - M - 26:.2f} l S Q\n")
        heads = ((x_in, _S("col_in")), (x_out, _S("col_out")), (x_lane, _S("col_lane")),
                 (x_who, _S("col_character")), (x_txt, _S("col_text")))
        for x, h in heads:
            cur.append(txt(x, top - 8, h, True))
        y = top - 8 - LH

    new_page()
    for r in rows:
        if r["lane"] in ("SCENE", "ACT"):
            label = (_S("scene", n=r["scene"]) + "  " if r["lane"] == "SCENE" and r["scene"] else "") + r["text"]
            lines = _pdf_wrap(F, label, pw - 2 * M - 2 * tcw - 3 * gap, True)
            need = (len(lines) + 3) * LH
            if y - need < bottom:
                new_page()
            y -= LH * 0.6
            h = len(lines) * LH + 4
            cur.append(f"q 0.92 g {M:.2f} {y - h + LH - 2:.2f} {pw - 2 * M:.2f} {h:.2f} re f Q\n")
            cur.append(txt(x_in, y - 1, fmt(r["tc_in"]), True))
            for k, ln in enumerate(lines):
                cur.append(txt(x_out, y - 1 - k * LH, ln, True))
            dur = f"[{_runtime(r['dur'], info)}]"
            cur.append(txt(pw - M - F.width(dur, True) * S - 4, y - 1, dur, True))
            y -= len(lines) * LH + 4
            continue
        body = r["text"] + (f"  <{r['note']}>" if r["note"] else "")
        t_lines = _pdf_wrap(F, body, txt_w)
        w_lines = _pdf_wrap(F, r["who"], who_w) if r["who"] else [""]
        n = max(len(t_lines), len(w_lines))
        if y - n * LH < bottom:
            new_page()
        cur.append(txt(x_in, y, fmt(r["tc_in"])))
        if r["dur"]:
            cur.append(txt(x_out, y, fmt(r["tc_out"])))
        cur.append(txt(x_lane, y, lane_name(r["lane"])))
        for k, ln in enumerate(w_lines):
            cur.append(txt(x_who, y - k * LH, ln, True))
        for k, ln in enumerate(t_lines):
            cur.append(txt(x_txt, y - k * LH, ln))
        y -= n * LH + 2
    pages.append(cur)
    streams = []
    for k, pg in enumerate(pages, 1):
        label = _S("page_n", n=k, total=len(pages))
        streams.append("".join(pg) + txt((pw - F.width(label) * S) / 2, M - 4, label))
    return sc._finish_pdf(streams, F, meta, page=(pw, ph))
