from __future__ import annotations

import base64
import collections
import copy
import datetime
import difflib
import hashlib
import html as _html
import io
import json
import logging
import math
import os
import re
import struct
import sys
import textwrap
import zlib
import xml.etree.ElementTree as ET
import zipfile
from dataclasses import dataclass, field
import strings

def _S(_group, _key, **kw):
    text = getattr(strings, _group)[_key]
    return text.format(**kw) if kw else text

SCENE = "Scene Heading"
ACTION = "Action"
CHARACTER = "Character"
PAREN = "Parenthetical"
DIALOGUE = "Dialogue"
TRANSITION = "Transition"
SHOT = "Shot"
GENERAL = "General"
ACT = "Act Break"
MONTAGE = "Montage"
MONTAGE_ITEM = "Montage Item"
LYRICS = "Lyrics"
INTERCUT = "Intercut"
SUPER = "Super"
SOUND = "Sound Cue"
CAST = "Cast List"
END_ACT = "End of Act"
SHOW_TITLE = "Show Title"
SUBHEADING = "Scene Sub-heading"
VISUAL = "Visual"
BROLL = "B-Roll"
AUDIO = "Audio"
NARRATION = "Narration"
MUSIC = "Music Cue"
IMAGE = "Image"

CORE_ELEMENTS = [SCENE, ACTION, CHARACTER, PAREN, DIALOGUE, TRANSITION, SHOT, GENERAL, ACT]
EXTRA_ELEMENTS = [MONTAGE, MONTAGE_ITEM, LYRICS, INTERCUT, SUPER, SOUND, CAST, END_ACT, SHOW_TITLE, SUBHEADING]
NEW_ELEMENTS = [VISUAL, BROLL, AUDIO, NARRATION, MUSIC]
ELEMENTS = CORE_ELEMENTS + EXTRA_ELEMENTS + NEW_ELEMENTS + [IMAGE]
BUILTIN_KINDS = tuple(ELEMENTS)
FORMAT_ELEMENTS = list(CORE_ELEMENTS + EXTRA_ELEMENTS)
TAB_ELEMENTS = []
LABELS = {}
CAPS = {SCENE, CHARACTER, TRANSITION, SHOT, ACT, MONTAGE, INTERCUT, SUPER, SOUND, END_ACT, SHOW_TITLE, MUSIC, SUBHEADING}
EXTRA_CAPS = [MONTAGE, INTERCUT, SUPER, SOUND, END_ACT, SHOW_TITLE, MUSIC, SUBHEADING]
SPEECH = [PAREN, DIALOGUE, LYRICS]

NEXT_ELEMENT = {
    SCENE: ACTION, ACTION: ACTION, CHARACTER: DIALOGUE, PAREN: DIALOGUE,
    DIALOGUE: ACTION, TRANSITION: SCENE, SHOT: ACTION, GENERAL: GENERAL, ACT: SCENE,
    MONTAGE: MONTAGE_ITEM, MONTAGE_ITEM: MONTAGE_ITEM, LYRICS: ACTION, INTERCUT: ACTION,
    SUPER: ACTION, SOUND: ACTION, CAST: CAST, END_ACT: ACT, SHOW_TITLE: ACT, IMAGE: ACTION, SUBHEADING: ACTION,
    VISUAL: AUDIO, BROLL: AUDIO, AUDIO: VISUAL, NARRATION: VISUAL, MUSIC: VISUAL,
}

LAYOUT = {
    SCENE: (15, 60, 2, "left"),
    ACTION: (15, 60, 1, "left"),
    CHARACTER: (37, 38, 1, "left"),
    PAREN: (31, 24, 0, "left"),
    DIALOGUE: (25, 35, 0, "left"),
    TRANSITION: (15, 60, 1, "right"),
    SHOT: (15, 60, 1, "left"),
    GENERAL: (15, 60, 1, "left"),
    ACT: (15, 60, 2, "center"),
    MONTAGE: (15, 60, 2, "left"),
    MONTAGE_ITEM: (20, 55, 1, "left"),
    LYRICS: (25, 35, 0, "left"),
    INTERCUT: (15, 60, 1, "left"),
    SUPER: (15, 60, 1, "left"),
    SOUND: (15, 60, 1, "left"),
    CAST: (15, 60, 0, "left"),
    END_ACT: (15, 60, 2, "center"),
    SHOW_TITLE: (15, 60, 1, "center"),
    SUBHEADING: (15, 60, 1, "left"),
    IMAGE: (15, 60, 1, "center"),
    VISUAL: (15, 60, 1, "left"),
    BROLL: (15, 60, 1, "left"),
    AUDIO: (15, 60, 1, "left"),
    NARRATION: (15, 60, 1, "left"),
    MUSIC: (15, 60, 1, "left"),
}

DUAL_LAYOUT = {
    0: {CHARACTER: (24, 19, 1, "left"), PAREN: (19, 20, 0, "left"), DIALOGUE: (15, 28, 0, "left"),
        LYRICS: (15, 28, 0, "left")},
    1: {CHARACTER: (56, 19, 1, "left"), PAREN: (51, 20, 0, "left"), DIALOGUE: (47, 28, 0, "left"),
        LYRICS: (47, 28, 0, "left")},
}
_BASE_DUAL = {side: dict(rows) for side, rows in DUAL_LAYOUT.items()}
PAGE_COLS = 85
LINES_PER_PAGE = 55

PAGE_SIZES = {
    "US Letter": (612.0, 792.0),
    "US Legal": (612.0, 1008.0),
    "A4": (595.28, 841.89),
    "Executive": (522.0, 756.0),
    "A5": (419.53, 595.28),
}
PAGE_SIZE_ORDER = ["US Letter", "US Legal", "A4", "Executive", "A5"]
DEFAULT_PAGE = "US Letter"
CUSTOM_PAGE = "Custom"
PAGE_MIN_W, PAGE_MIN_H, PAGE_MAX_W, PAGE_MAX_H = 360.0, 504.0, 792.0, 1440.0
PAGE_W, PAGE_H = PAGE_SIZES[DEFAULT_PAGE]
PAGE_NAME = DEFAULT_PAGE
RIGHT_MARGIN_PT = 72.0
PAGE_LEFT, PAGE_RIGHT = 15, 75

BOLD, ITALIC, UNDERLINE, STRIKE = 1, 2, 4, 8
DEFAULT_FORMAT = "Screenplay"
FORMAT_NAME = DEFAULT_FORMAT
FORMATS_PATH = None
LINES_MIN, LINES_MAX = 30, 58
_BASE_STYLE = {ACT: BOLD, END_ACT: BOLD, SHOW_TITLE: UNDERLINE, LYRICS: ITALIC}
ELEM_STYLE = dict(_BASE_STYLE)
SPACING = {}
PRE_TEXT = {}
POST_TEXT = {}
ENDACT_BREAK = True
RUNIN = False
AV_COLUMNS = False
TWO_COLUMNS = False
_AV_VIDEO_DEFAULT = ("Shot", "Action", "Super", "Montage", "Montage Item", "Intercut", "Visual", "B-Roll")
_AV_AUDIO_DEFAULT = ("Character", "Sound Cue", "General", "Lyrics", "Audio", "Narration", "Music Cue")
AV_VIDEO = _AV_VIDEO_DEFAULT
AV_AUDIO = _AV_AUDIO_DEFAULT
AV_TITLES = ("AUDIO", "VIDEO")
AV_HEAD_LINES = 2
FORMAT_META_KEYS = ("header", "footer")
_ALIGNS = ("left", "center", "right", "justify")
_BASE_LAYOUT = {k: list(v) for k, v in LAYOUT.items()}
_BASE_NEXT = dict(NEXT_ELEMENT)
_BASE_CAPS = sorted(CAPS)
_BASE_LINES = LINES_PER_PAGE
_FMT_LAYOUT = {k: tuple(v) for k, v in LAYOUT.items()}
_FMT_LINES = _BASE_LINES


def label(kind):
    return LABELS.get(kind, kind)


def format_elements():
    return list(FORMAT_ELEMENTS)


def cycle_elements():
    base = [k for k in FORMAT_ELEMENTS if k != IMAGE] or list(CORE_ELEMENTS)
    return [k for k in TAB_ELEMENTS if k in base] or base


def _register_kind(name):
    if name in _BASE_LAYOUT:
        return
    ELEMENTS.insert(ELEMENTS.index(IMAGE), name)
    _BASE_LAYOUT[name] = list(_BASE_LAYOUT[GENERAL])
    _BASE_NEXT[name] = ACTION
    LAYOUT.setdefault(name, tuple(_BASE_LAYOUT[name]))
    NEXT_ELEMENT.setdefault(name, ACTION)


def custom_defs(fmt):
    return list((fmt or {}).get("custom") or [])


def page_dims(meta=None):
    m = meta or {}
    name = str(m.get("page_size") or DEFAULT_PAGE)
    if name == CUSTOM_PAGE:
        try:
            w = float(m.get("page_w_in", 8.5)) * 72.0
            h = float(m.get("page_h_in", 11.0)) * 72.0
        except (TypeError, ValueError):
            w, h = PAGE_SIZES[DEFAULT_PAGE]
        return name, max(PAGE_MIN_W, min(PAGE_MAX_W, w)), max(PAGE_MIN_H, min(PAGE_MAX_H, h))
    if name not in PAGE_SIZES:
        name = DEFAULT_PAGE
    return (name,) + PAGE_SIZES[name]


def page_label(meta=None):
    name, w, h = page_dims(meta)
    return f"{name} ({w / 72:.2f} x {h / 72:.2f} in)" if name == CUSTOM_PAGE else name


def _fit_cells(col, width, r):
    if r < 0.9:
        col = max(0, PAGE_LEFT + int(round((col - 15) * r)))
        width = max(5, int(width * r))
    if col + width > PAGE_RIGHT:
        width = max(5, PAGE_RIGHT - col)
    return col, width


def _fit_page():
    global LINES_PER_PAGE
    r = min(1.0, (PAGE_RIGHT - PAGE_LEFT) / 60.0)
    LAYOUT.clear()
    for k, (col, width, before, align) in {**{k: tuple(v) for k, v in _BASE_LAYOUT.items()}, **_FMT_LAYOUT}.items():
        c, w = _fit_cells(col, width, r)
        LAYOUT[k] = (c, w, before, align)
    DUAL_LAYOUT.clear()
    for side, rows in _BASE_DUAL.items():
        DUAL_LAYOUT[side] = {}
        for k, (col, width, before, align) in rows.items():
            c, w = _fit_cells(col, width, r)
            DUAL_LAYOUT[side][k] = (c, w, before, align)
    LINES_PER_PAGE = max(20, _FMT_LINES + int((PAGE_H - 792.0) // 12))


def set_page(meta=None):
    global PAGE_NAME, PAGE_W, PAGE_H, PAGE_LEFT, PAGE_RIGHT
    global TITLE_LEFT_X, TITLE_RIGHT_X, TITLE_BOTTOM_BASE, TITLE_CENTER_LIMIT, TITLE_PAGE_LIMIT
    global TITLE_CENTER_WRAP, TITLE_LEFT_WRAP
    PAGE_NAME, PAGE_W, PAGE_H = page_dims(meta)
    PAGE_RIGHT = min(75, int((PAGE_W - RIGHT_MARGIN_PT) / CW + 1e-6))
    PAGE_LEFT = 15 if PAGE_RIGHT >= 62 else 10
    TITLE_LEFT_X = PAGE_LEFT * CW
    TITLE_RIGHT_X = PAGE_RIGHT * CW
    TITLE_BOTTOM_BASE = PAGE_H - 150
    TITLE_CENTER_LIMIT = PAGE_H - 174
    TITLE_PAGE_LIMIT = PAGE_H - 36
    TITLE_CENTER_WRAP = max(20, min(50, PAGE_RIGHT - PAGE_LEFT))
    TITLE_LEFT_WRAP = max(18, min(42, PAGE_RIGHT - PAGE_LEFT - 8))
    _fit_page()


def margin_cols():
    return {"page_no": PAGE_RIGHT, "left": PAGE_LEFT, "num_left": PAGE_LEFT - 2, "num_right": PAGE_RIGHT + 1}


def settle_act_breaks(elements):
    ended = False
    for i, el in enumerate(elements):
        el.autobreak = False
        if el.kind == END_ACT:
            ended = True
        elif el.kind == ACT:
            el.autobreak = bool(ENDACT_BREAK and ended and i > 0)
            ended = False


def runin_forced(twocol=None, av=None):
    return bool(TWO_COLUMNS if twocol is None else twocol) and not bool(AV_COLUMNS if av is None else av)


def runin_on(meta=None):
    return True if runin_forced() else bool(RUNIN)


def suggest_runin(layout):
    try:
        cc, cw, _b, ca = layout[CHARACTER]
        dc = layout[DIALOGUE][0]
    except (KeyError, IndexError, TypeError, ValueError):
        return False
    return ca == "left" and cc + cw <= dc and dc - cc <= 20


AFFIX_MAX = 20


def _affix_text(v):
    return str(v if v is not None else "").replace("\r", " ").replace("\n", " ").replace("\t", " ")[:AFFIX_MAX]


def _clamp_int(v, lo, hi, dflt):
    try:
        v = int(round(float(v)))
    except (TypeError, ValueError):
        v = dflt
    return max(lo, min(hi, v))


def normalize_format(f, builtin=None):
    f = f if isinstance(f, dict) else {}
    src = f.get("layout") if isinstance(f.get("layout"), dict) else {}
    customs, seen = [], set()
    for c in (f.get("custom") if isinstance(f.get("custom"), list) else [])[:40]:
        if not isinstance(c, dict):
            continue
        nm = " ".join(str(c.get("name") or "").split())[:30]
        if not nm or nm in seen or nm in BUILTIN_KINDS:
            continue
        seen.add(nm)
        customs.append({"name": nm, "role": "speech" if c.get("role") == "speech" else "text",
                        "col": c.get("col") if c.get("col") in ("video", "audio") else ""})
        _register_kind(nm)
    kinds = list(ELEMENTS)
    layout = {}
    for k in kinds:
        base = _BASE_LAYOUT[k]
        row = src.get(k)
        row = list(row) if isinstance(row, (list, tuple)) and len(row) >= 4 else list(base)
        col = _clamp_int(row[0], 0, PAGE_COLS - 5, base[0])
        width = _clamp_int(row[1], 5, PAGE_COLS - col, base[1])
        layout[k] = [col, width, _clamp_int(row[2], 0, 4, base[2]), row[3] if row[3] in _ALIGNS else base[3]]
    caps = f.get("caps") if isinstance(f.get("caps"), list) else _BASE_CAPS
    style = f.get("style") if isinstance(f.get("style"), dict) else dict(_BASE_STYLE)
    unknown = [k for k in EXTRA_ELEMENTS + NEW_ELEMENTS if k not in src]
    caps = list(caps) + [k for k in unknown if k in _BASE_CAPS and k not in caps]
    style = dict(style)
    for k in unknown:
        if k in _BASE_STYLE and not style.get(k):
            style[k] = _BASE_STYLE[k]
    spacing = f.get("spacing") if isinstance(f.get("spacing"), dict) else {}
    nxt = f.get("next") if isinstance(f.get("next"), dict) else {}
    pre_src = f.get("pre") if isinstance(f.get("pre"), dict) else {}
    post_src = f.get("post") if isinstance(f.get("post"), dict) else {}
    meta = f.get("meta") if isinstance(f.get("meta"), dict) else {}
    starter = []
    for row in (f.get("starter") if isinstance(f.get("starter"), list) else [])[:20]:
        if isinstance(row, (list, tuple)) and len(row) >= 2 and row[0] in kinds:
            starter.append([row[0], str(row[1])[:200]])
    name = str(f.get("name") or "").strip()[:60] or _S('CORE_TEXT', 'untitled_format')
    els = f.get("elements") if isinstance(f.get("elements"), list) else None
    if els is None:
        els = list(CORE_ELEMENTS + EXTRA_ELEMENTS)
    els = [k for k in dict.fromkeys(els) if k in kinds and k != IMAGE]
    if SUBHEADING not in src and SUBHEADING not in els:
        els.append(SUBHEADING)
    els += [c["name"] for c in customs if c["name"] not in els]
    tab = [k for k in dict.fromkeys(f.get("tab") if isinstance(f.get("tab"), list) else []) if k in els]
    lab_src = f.get("labels") if isinstance(f.get("labels"), dict) else {}
    labels = {k: " ".join(str(lab_src[k]).split())[:30] for k in kinds if k in lab_src and str(lab_src[k]).strip()
              and " ".join(str(lab_src[k]).split()) != k}
    dv = f.get("av_video") if isinstance(f.get("av_video"), list) else list(_AV_VIDEO_DEFAULT)
    da = f.get("av_audio") if isinstance(f.get("av_audio"), list) else list(_AV_AUDIO_DEFAULT)
    for c in customs:
        if c["col"] == "video" and c["name"] not in dv:
            dv.append(c["name"])
        if c["col"] == "audio" and c["name"] not in da:
            da.append(c["name"])
        if not c["col"]:
            dv = [k for k in dv if k != c["name"]]
            da = [k for k in da if k != c["name"]]
    dv = [k for k in dict.fromkeys(dv) if k in kinds and k != IMAGE]
    da = [k for k in dict.fromkeys(da) if k in kinds and k not in dv and k != IMAGE]
    tt = f.get("av_titles") if isinstance(f.get("av_titles"), (list, tuple)) and len(f.get("av_titles")) >= 2 else AV_TITLES
    titles = [str(tt[0])[:20] or "AUDIO", str(tt[1])[:20] or "VIDEO"]
    for c in customs:
        if c["name"] not in src and c["col"]:
            ref = next((k for k in (dv if c["col"] == "video" else da) if k != c["name"] and k in layout), None)
            if ref:
                layout[c["name"]] = list(layout[ref])
    return {"name": name, "description": str(f.get("description") or "")[:200],
            "builtin": bool(f.get("builtin")) if builtin is None else bool(builtin),
            "lines": _clamp_int(f.get("lines"), LINES_MIN, LINES_MAX, _BASE_LINES),
            "runin": True if (f.get("twocol") and not f.get("av")) else (bool(f["runin"]) if f.get("runin") is not None else suggest_runin(layout)),
            "endact_break": bool(f["endact_break"]) if f.get("endact_break") is not None else True,
            "av": bool(f.get("av")), "twocol": bool(f.get("twocol")), "av_video": dv, "av_audio": da, "av_titles": titles,
            "elements": els, "tab": tab, "labels": labels, "custom": customs,
            "layout": layout, "caps": [k for k in kinds if k in caps],
            "style": {k: _clamp_int(style.get(k), 0, 15, 0) for k in kinds if style.get(k)},
            "spacing": {k: 2 for k in kinds if spacing.get(k) == 2},
            "pre": {k: _affix_text(pre_src[k]) for k in kinds if k in pre_src and _affix_text(pre_src[k])},
            "post": {k: _affix_text(post_src[k]) for k in kinds if k in post_src and _affix_text(post_src[k])},
            "next": {k: (nxt.get(k) if nxt.get(k) in kinds else _BASE_NEXT.get(k, ACTION)) for k in kinds},
            "meta": {k: str(meta.get(k))[:200] for k in FORMAT_META_KEYS if meta.get(k)},
            "starter": starter}


def _make_format(name, desc, layout=None, caps=None, style=None, spacing=None, nxt=None,
                 lines=None, starter=None, meta=None, runin=None, av=False, elements=None, labels=None,
                 av_video=None, av_audio=None, av_titles=None, twocol=False):
    lay = {k: list(v) for k, v in _BASE_LAYOUT.items()}
    lay.update({k: list(v) for k, v in (layout or {}).items()})
    nx = dict(_BASE_NEXT)
    nx.update(nxt or {})
    return normalize_format({"name": name, "description": desc, "lines": lines or _BASE_LINES,
                             "layout": lay, "caps": _BASE_CAPS if caps is None else list(caps) + [k for k in EXTRA_CAPS if k not in caps],
                             "style": dict(_BASE_STYLE) if style is None else {**{k: v for k, v in _BASE_STYLE.items() if k in EXTRA_ELEMENTS}, **style},
                             "spacing": spacing or {}, "next": nx, "starter": starter or [],
                             "meta": meta or {}, "runin": runin, "av": av, "twocol": twocol, "elements": elements, "labels": labels or {},
                             "av_video": av_video, "av_audio": av_audio, "av_titles": av_titles}, builtin=True)


_AV_HEADER = "VIDEO" + " " * 26 + "AUDIO"
OUTLINE_ELEMENTS = [ACT, END_ACT, SUBHEADING]


def _with_outline(els):
    return list(els) + [k for k in OUTLINE_ELEMENTS if k not in els]


_SCREENPLAY_ELEMENTS = _with_outline([SCENE, ACTION, CHARACTER, PAREN, DIALOGUE, TRANSITION, SHOT, GENERAL, MONTAGE, MONTAGE_ITEM,
                        INTERCUT, SUPER, LYRICS])
_TV_ELEMENTS = _with_outline([ACT, SCENE, ACTION, CHARACTER, PAREN, DIALOGUE, TRANSITION, SHOT, GENERAL, MONTAGE, MONTAGE_ITEM,
                INTERCUT, SUPER, LYRICS, CAST, END_ACT, SHOW_TITLE])
_STAGE_NEXT = {SCENE: ACTION, ACTION: CHARACTER, DIALOGUE: CHARACTER, TRANSITION: ACTION}
_STAGE_ELEMENTS = _with_outline([ACT, SCENE, ACTION, CHARACTER, PAREN, DIALOGUE, LYRICS, TRANSITION, SOUND, MUSIC, CAST, SHOW_TITLE, GENERAL])
_STAGE_LABELS = {ACT: _S('CORE_TEXT', 'act_heading'), ACTION: _S('CORE_TEXT', 'stage_direction'), PAREN: _S('CORE_TEXT', 'acting_direction'), TRANSITION: _S('CORE_TEXT', 'blackout_transition'),
                 SOUND: "Sound Cue"}
_AV_ELEMENTS = _with_outline([SCENE, AUDIO, NARRATION, CHARACTER, PAREN, DIALOGUE, MUSIC, SOUND, VISUAL, BROLL, SHOT, SUPER,
                TRANSITION, GENERAL])
_AV_LABELS = {SCENE: _S('CORE_TEXT', 'section_heading'), SHOT: _S('CORE_TEXT', 'shot_camera'), SUPER: _S('CORE_TEXT', 'on_screen_graphic'), CHARACTER: "Speaker",
              PAREN: "Delivery", DIALOGUE: "Speech", SOUND: _S('CORE_TEXT', 'sound_effect'), GENERAL: _S('CORE_TEXT', 'production_note')}
_RADIO_ELEMENTS = _with_outline([SCENE, ACTION, CHARACTER, PAREN, DIALOGUE, NARRATION, SOUND, MUSIC, TRANSITION, ACT, CAST, SHOW_TITLE, GENERAL])
_RADIO_LABELS = {SCENE: _S('CORE_TEXT', 'segment_heading'), ACTION: "Direction", PAREN: "Delivery", SOUND: "Sound Cue",
                 NARRATION: "Narrator", ACT: "Act Break"}

_AVV_ELEMENTS = _with_outline([SCENE, NARRATION, VISUAL, BROLL, CHARACTER, PAREN, DIALOGUE, AUDIO, MUSIC, SOUND, SUPER, SHOT,
                TRANSITION, GENERAL])
_AVV_LAYOUT = {SCENE: (15, 60, 2, "left"),
              VISUAL: (15, 28, 0, "left"), BROLL: (15, 28, 1, "left"), SHOT: (15, 28, 0, "left"),
              ACTION: (15, 28, 0, "left"), SUPER: (15, 28, 1, "left"), MONTAGE: (15, 28, 0, "left"),
              MONTAGE_ITEM: (15, 28, 0, "left"), INTERCUT: (15, 28, 0, "left"),
              AUDIO: (45, 30, 0, "left"), NARRATION: (45, 30, 1, "left"), CHARACTER: (45, 30, 1, "left"),
              PAREN: (45, 30, 0, "left"), DIALOGUE: (45, 30, 0, "left"), LYRICS: (45, 30, 0, "left"),
              MUSIC: (45, 30, 1, "left"), SOUND: (45, 30, 1, "left"),
              GENERAL: (15, 60, 1, "left"), TRANSITION: (15, 60, 1, "right"), ACT: (15, 60, 2, "center")}
_AVV_STYLE = {ACT: BOLD, SCENE: BOLD, SHOT: BOLD, SUPER: BOLD, BROLL: ITALIC, MUSIC: ITALIC, SOUND: ITALIC,
             GENERAL: ITALIC}
_AVV_VIDEO_KINDS = [VISUAL, BROLL, SHOT, SUPER, ACTION, MONTAGE, MONTAGE_ITEM, INTERCUT]
_AVV_AUDIO_KINDS = [AUDIO, NARRATION, CHARACTER, MUSIC, SOUND, LYRICS]
_AVV_NEXT = {SCENE: NARRATION, NARRATION: VISUAL, VISUAL: NARRATION, BROLL: NARRATION, SHOT: NARRATION,
            SUPER: NARRATION, CHARACTER: DIALOGUE, PAREN: DIALOGUE, DIALOGUE: VISUAL, AUDIO: VISUAL,
            MUSIC: VISUAL, SOUND: VISUAL, TRANSITION: SCENE, GENERAL: NARRATION}
_AV_LABELS = {SCENE: _S('CORE_TEXT', 'section_heading'), SHOT: _S('CORE_TEXT', 'shot_camera'), SUPER: _S('CORE_TEXT', 'on_screen_graphic'), CHARACTER: "Speaker",
              PAREN: "Delivery", DIALOGUE: "Speech", SOUND: _S('CORE_TEXT', 'sound_effect'), GENERAL: _S('CORE_TEXT', 'production_note')}
_DOC_LABELS = {SCENE: _S('CORE_TEXT', 'section_heading'), NARRATION: _S('CORE_TEXT', 'narration_vo'), VISUAL: "Visual", BROLL: _S('CORE_TEXT', 'b_roll_archive'),
               CHARACTER: _S('CORE_TEXT', 'interviewee_speaker'), PAREN: "Delivery", DIALOGUE: "Soundbite",
               AUDIO: _S('CORE_TEXT', 'natural_sound_audio'), SOUND: _S('CORE_TEXT', 'sound_effect'), SUPER: _S('CORE_TEXT', 'lower_third_super'),
               SHOT: _S('CORE_TEXT', 'shot_camera'), GENERAL: _S('CORE_TEXT', 'production_note')}
_TRAIN_LABELS = {SCENE: _S('CORE_TEXT', 'module_heading'), NARRATION: _S('CORE_TEXT', 'narration_vo'), VISUAL: _S('CORE_TEXT', 'on_screen_action'),
                 BROLL: _S('CORE_TEXT', 'screen_capture_demo'), CHARACTER: "Presenter", PAREN: "Delivery",
                 DIALOGUE: _S('CORE_TEXT', 'presenter_line'), AUDIO: _S('CORE_TEXT', 'audio_note'), SOUND: _S('CORE_TEXT', 'sound_effect'),
                 SUPER: _S('CORE_TEXT', 'on_screen_text_callout'), SHOT: _S('CORE_TEXT', 'shot_camera'), GENERAL: _S('CORE_TEXT', 'production_note')}


def _av_format(name, desc, labels, starter, nxt=None):
    nx = dict(_AVV_NEXT)
    nx.update(nxt or {})
    return _make_format(name, desc, layout=_AVV_LAYOUT, caps=[SCENE, CHARACTER, SHOT, TRANSITION, ACT],
                        style=_AVV_STYLE, nxt=nx, av=True, starter=starter, elements=_AVV_ELEMENTS,
                        labels=labels, av_video=_AVV_VIDEO_KINDS, av_audio=_AVV_AUDIO_KINDS,
                        av_titles=("VIDEO", "AUDIO"))


BUILTIN_FORMATS = [
    _make_format("Screenplay", _S('CORE_TEXT', 'us_feature_screenplay_courier_12_55_lines'), elements=_SCREENPLAY_ELEMENTS),
    _make_format(_S('CORE_TEXT', 'television_one_hour_drama'),
                 _S('CORE_TEXT', 'screenplay_layout_with_centred_underlined_act_br'),
                 layout={ACT: (15, 60, 2, "center")}, style={ACT: BOLD | UNDERLINE},
                 starter=[[ACT, "TEASER"], [SCENE, ""]], elements=_TV_ELEMENTS),
    _make_format(_S('CORE_TEXT', 'television_half_hour_sitcom'),
                 _S('CORE_TEXT', 'multi_camera_sitcom_dialogue_and_capital_action'),
                 layout={ACT: (15, 60, 2, "center")},
                 caps=[SCENE, ACTION, CHARACTER, TRANSITION, SHOT, ACT],
                 style={ACT: BOLD | UNDERLINE, SCENE: UNDERLINE}, spacing={ACTION: 2, DIALOGUE: 2},
                 starter=[[ACT, _S('CORE_TEXT', 'act_one')], [SCENE, ""]], elements=_TV_ELEMENTS),
    _make_format(_S('CORE_TEXT', 'stage_play'),
                 _S('CORE_TEXT', 'centred_character_names_italic_stage_directions'),
                 layout={SCENE: (15, 60, 2, "center"), ACTION: (25, 45, 1, "left"),
                         CHARACTER: (15, 60, 1, "center"), PAREN: (25, 45, 0, "left"),
                         DIALOGUE: (20, 50, 0, "left"), TRANSITION: (15, 60, 1, "center"),
                         ACT: (15, 60, 2, "center"), SUBHEADING: (15, 60, 1, "center")},
                 caps=[SCENE, CHARACTER, TRANSITION, ACT],
                 style={ACT: BOLD | UNDERLINE, SCENE: BOLD, ACTION: ITALIC, PAREN: ITALIC, TRANSITION: ITALIC},
                 nxt=_STAGE_NEXT, starter=[[ACT, _S('CORE_TEXT', 'act_one')], [SCENE, _S('CORE_TEXT', 'scene_1')], [ACTION, ""]],
                 elements=_STAGE_ELEMENTS, labels=_STAGE_LABELS),
    _make_format(_S('CORE_TEXT', 'bbc_stage_play'),
                 _S('CORE_TEXT', 'names_in_a_left_column_dialogue_indented'),
                 layout={SCENE: (15, 60, 2, "center"), ACTION: (30, 45, 1, "left"),
                         CHARACTER: (15, 15, 1, "left"), PAREN: (30, 45, 0, "left"),
                         DIALOGUE: (30, 45, 0, "left"), TRANSITION: (15, 60, 1, "right"),
                         ACT: (15, 60, 2, "center"), SUBHEADING: (15, 60, 1, "left")},
                 caps=[SCENE, CHARACTER, TRANSITION, ACT],
                 style={ACT: BOLD | UNDERLINE, SCENE: BOLD, ACTION: ITALIC, PAREN: ITALIC},
                 nxt=_STAGE_NEXT, runin=True, twocol=True,
                 starter=[[ACT, _S('CORE_TEXT', 'act_one')], [SCENE, _S('CORE_TEXT', 'scene_1')], [ACTION, ""]],
                 elements=_STAGE_ELEMENTS, labels=_STAGE_LABELS),
    _make_format(_S('CORE_TEXT', 'a_v_script_two_column'),
                 _S('CORE_TEXT', 'formal_audio_visual_script_a_ruled_table'),
                 layout={SCENE: (15, 60, 2, "left"), VISUAL: (45, 30, 0, "left"), BROLL: (45, 30, 1, "left"),
                         SHOT: (45, 30, 0, "left"), ACTION: (45, 30, 0, "left"), SUPER: (45, 30, 1, "left"),
                         MONTAGE: (45, 30, 0, "left"), MONTAGE_ITEM: (45, 30, 0, "left"), INTERCUT: (45, 30, 0, "left"),
                         AUDIO: (15, 28, 0, "left"), NARRATION: (15, 28, 1, "left"), CHARACTER: (15, 28, 1, "left"),
                         PAREN: (15, 28, 0, "left"), DIALOGUE: (15, 28, 0, "left"), LYRICS: (15, 28, 0, "left"),
                         MUSIC: (15, 28, 1, "left"), SOUND: (15, 28, 1, "left"),
                         GENERAL: (15, 60, 1, "left"), TRANSITION: (15, 60, 1, "right"), ACT: (15, 60, 2, "center")},
                 caps=[SCENE, CHARACTER, SHOT, TRANSITION, ACT],
                 style={ACT: BOLD, SCENE: BOLD, SHOT: BOLD, SUPER: BOLD, BROLL: ITALIC, MUSIC: ITALIC, SOUND: ITALIC,
                        GENERAL: ITALIC},
                 nxt={SCENE: AUDIO, AUDIO: VISUAL, NARRATION: VISUAL, CHARACTER: DIALOGUE, PAREN: DIALOGUE,
                      DIALOGUE: VISUAL, MUSIC: VISUAL, SOUND: VISUAL,
                      VISUAL: AUDIO, BROLL: AUDIO, SHOT: AUDIO, SUPER: AUDIO, TRANSITION: AUDIO, GENERAL: AUDIO},
                 av=True, starter=[[SCENE, _S('CORE_TEXT', 'section_1')], [AUDIO, ""]],
                 elements=_AV_ELEMENTS, labels=_AV_LABELS,
                 av_video=[VISUAL, BROLL, SHOT, SUPER, ACTION, MONTAGE, MONTAGE_ITEM, INTERCUT],
                 av_audio=[AUDIO, NARRATION, CHARACTER, MUSIC, SOUND, LYRICS], av_titles=("AUDIO", "VIDEO")),
    _make_format(_S('CORE_TEXT', 'radio_audio_drama'),
                 _S('CORE_TEXT', 'segment_headings_directions_characters_dialogue'),
                 layout={SCENE: (15, 60, 2, "left"), SOUND: (15, 60, 1, "left"),
                         CHARACTER: (15, 60, 1, "left"), PAREN: (15, 60, 0, "left"),
                         DIALOGUE: (15, 60, 0, "left"), LYRICS: (15, 60, 0, "left"),
                         ACTION: (15, 60, 1, "left"), NARRATION: (15, 60, 0, "left"), MUSIC: (15, 60, 1, "left")},
                 caps=[SCENE, CHARACTER, TRANSITION, ACT],
                 style={ACT: BOLD, SOUND: UNDERLINE, MUSIC: UNDERLINE, ACTION: ITALIC},
                 spacing={DIALOGUE: 2, PAREN: 2, LYRICS: 2, NARRATION: 2},
                 nxt={SCENE: SOUND, SOUND: CHARACTER, MUSIC: CHARACTER, NARRATION: CHARACTER, DIALOGUE: CHARACTER,
                      ACTION: CHARACTER},
                 runin=True, starter=[[SCENE, _S('CORE_TEXT', 'segment_1')], [SOUND, ""]],
                 elements=_RADIO_ELEMENTS, labels=_RADIO_LABELS),
    _av_format(_S('CORE_TEXT', 'documentary_two_column'),
               _S('CORE_TEXT', 'documentary_script_narration_interview_soundbite'),
               _DOC_LABELS, [[SCENE, _S('CORE_TEXT', 'section_1_opening')], [NARRATION, ""]]),
    _av_format(_S('CORE_TEXT', 'technical_training_video_two_column'),
               _S('CORE_TEXT', 'training_how_to_and_technical_video_narration'),
               _TRAIN_LABELS, [[SCENE, _S('CORE_TEXT', 'module_1_introduction')], [NARRATION, ""]]),
    _make_format(_S('CORE_TEXT', 'narration_script_single_column'),
                 _S('CORE_TEXT', 'voice_over_narration_script_in_one_column'),
                 layout={SCENE: (15, 60, 2, "left"), NARRATION: (15, 60, 1, "left"), VISUAL: (15, 60, 1, "left"),
                         BROLL: (15, 60, 1, "left"), CHARACTER: (15, 60, 1, "left"), PAREN: (15, 60, 0, "left"),
                         DIALOGUE: (15, 60, 0, "left"), AUDIO: (15, 60, 1, "left"), MUSIC: (15, 60, 1, "left"),
                         SOUND: (15, 60, 1, "left"), SUPER: (15, 60, 1, "left"), SHOT: (15, 60, 1, "left"),
                         TRANSITION: (15, 60, 1, "right"), GENERAL: (15, 60, 1, "left")},
                 caps=[SCENE, CHARACTER, SHOT, TRANSITION],
                 style={SCENE: BOLD, SUPER: BOLD, SHOT: BOLD, VISUAL: ITALIC, BROLL: ITALIC, AUDIO: ITALIC,
                        MUSIC: ITALIC, SOUND: ITALIC, GENERAL: ITALIC},
                 spacing={NARRATION: 2, DIALOGUE: 2},
                 nxt=dict(_AVV_NEXT, VISUAL=NARRATION, DIALOGUE=NARRATION, AUDIO=NARRATION, MUSIC=NARRATION,
                          SOUND=NARRATION),
                 starter=[[SCENE, _S('CORE_TEXT', 'section_1')], [NARRATION, ""]],
                 elements=_AVV_ELEMENTS, labels=_DOC_LABELS),
]

_custom = {}


def av_element_order(fmt):
    els = list(fmt["elements"])
    if not fmt.get("av"):
        return els
    video, audio = set(fmt["av_video"]), set(fmt["av_audio"])
    speech = {PAREN, DIALOGUE, LYRICS} | {c["name"] for c in fmt.get("custom", []) if c.get("role") == "speech"}
    audio |= speech - video
    first, second = (video, audio) if av_video_left_fmt(fmt) else (audio, video)
    inside = [i for i, k in enumerate(els) if k in video or k in audio]
    start = min(inside) if inside else 0

    def rank(t):
        i, k = t
        return 1 if k in first else 2 if k in second else (0 if i < start else 3)
    return [k for _i, k in sorted(enumerate(els), key=lambda t: (rank(t), t[0]))]


def apply_format(fmt):
    global LINES_PER_PAGE, FORMAT_NAME, RUNIN, ENDACT_BREAK, AV_COLUMNS, TWO_COLUMNS, _FMT_LAYOUT, _FMT_LINES, AV_VIDEO, AV_AUDIO, AV_TITLES
    fmt = normalize_format(fmt)
    FORMAT_ELEMENTS[:] = av_element_order(fmt)
    TAB_ELEMENTS[:] = fmt["tab"]
    LABELS.clear()
    LABELS.update(fmt["labels"])
    SPEECH[:] = [PAREN, DIALOGUE, LYRICS] + [c["name"] for c in fmt["custom"] if c["role"] == "speech"]
    AV_VIDEO, AV_AUDIO, AV_TITLES = tuple(fmt["av_video"]), tuple(fmt["av_audio"]), tuple(fmt["av_titles"])
    _FMT_LAYOUT = {k: tuple(v) for k, v in fmt["layout"].items()}
    _FMT_LINES = fmt["lines"]
    CAPS.clear()
    CAPS.update(fmt["caps"])
    NEXT_ELEMENT.clear()
    NEXT_ELEMENT.update(fmt["next"])
    for k in ELEMENTS:
        NEXT_ELEMENT.setdefault(k, _BASE_NEXT.get(k, ACTION))
    ELEM_STYLE.clear()
    ELEM_STYLE.update(fmt["style"])
    SPACING.clear()
    SPACING.update(fmt["spacing"])
    PRE_TEXT.clear()
    PRE_TEXT.update(fmt["pre"])
    POST_TEXT.clear()
    POST_TEXT.update(fmt["post"])
    FORMAT_NAME = fmt["name"]
    RUNIN = fmt["runin"] or bool(fmt["twocol"] and not fmt["av"])
    ENDACT_BREAK = bool(fmt["endact_break"])
    AV_COLUMNS = fmt["av"]
    TWO_COLUMNS = fmt["twocol"]
    _fit_page()
    return fmt


def is_builtin_name(name):
    return any(f["name"] == name for f in BUILTIN_FORMATS)


def format_names():
    return [f["name"] for f in BUILTIN_FORMATS] + sorted(_custom, key=str.lower)


def get_format(name):
    for f in BUILTIN_FORMATS:
        if f["name"] == name:
            return copy.deepcopy(f)
    f = _custom.get(name)
    return copy.deepcopy(f) if f else None


def unique_format_name(name, keep=None):
    base = (name or "").strip()[:50] or _S('CORE_TEXT', 'my_format')
    taken = set(format_names()) - {keep}
    cand, n = base, 2
    while cand in taken:
        cand = f"{base} ({n})"
        n += 1
    return cand


def load_custom_formats():
    _custom.clear()
    try:
        if FORMATS_PATH and os.path.exists(FORMATS_PATH):
            with open(FORMATS_PATH, encoding="utf-8") as fh:
                data = json.load(fh)
            for f in (data.get("formats") or []):
                f = normalize_format(f, builtin=False)
                if not is_builtin_name(f["name"]):
                    _custom[f["name"]] = f
    except Exception:
        pass


def save_custom_formats():
    try:
        if FORMATS_PATH:
            os.makedirs(os.path.dirname(FORMATS_PATH), exist_ok=True)
            tmp = FORMATS_PATH + ".tmp"
            with open(tmp, "w", encoding="utf-8") as fh:
                json.dump({"v": 1, "formats": list(_custom.values())}, fh, indent=1)
            os.replace(tmp, FORMATS_PATH)
    except Exception:
        pass


def save_custom_format(fmt, old_name=None):
    fmt = normalize_format(fmt, builtin=False)
    fmt["name"] = unique_format_name(fmt["name"], keep=old_name)
    if old_name and old_name != fmt["name"]:
        _custom.pop(old_name, None)
    _custom[fmt["name"]] = fmt
    save_custom_formats()
    return copy.deepcopy(fmt)


def delete_custom_format(name):
    if _custom.pop(name, None) is not None:
        save_custom_formats()


def export_format_text(fmt):
    f = normalize_format(fmt, builtin=False)
    root = ET.Element("KinoWrightTemplate", {"Version": "1", "Template": "Yes", "Content": "No"})
    ET.SubElement(root, "Name").text = f["name"]
    ET.SubElement(root, "Description").text = f["description"]
    ET.SubElement(root, "Format").text = json.dumps(f, default=str)
    if hasattr(ET, "indent"):
        ET.indent(root)
    return ET.tostring(root, encoding="unicode", xml_declaration=False).join(
        ['<?xml version="1.0" encoding="utf-8"?>\n', "\n"])


def import_format_text(text):
    text = text.lstrip("\ufeff \t\r\n")
    if text.startswith("<"):
        root = ET.fromstring(text.encode("utf-8"))
        node = root.find("Format") if root.tag == "KinoWrightTemplate" else None
        if node is None or not (node.text or "").strip():
            raise ValueError(_S('CORE_TEXT', 'this_file_is_not_a_script_format'))
        data = json.loads(node.text)
        f = data if isinstance(data, dict) else None
    else:
        data = json.loads(text)
        f = data.get("format") if isinstance(data, dict) and isinstance(data.get("format"), dict) else data
    if not isinstance(f, dict) or not isinstance(f.get("layout"), dict):
        raise ValueError(_S('CORE_TEXT', 'this_file_is_not_a_script_format'))
    return normalize_format(f, builtin=False)


TEMPLATE_EXT = ".kwxt"
LEGACY_TEMPLATE_EXT = ".kinowright.template"
TEMPLATE_EXTS = (TEMPLATE_EXT, LEGACY_TEMPLATE_EXT)
TEMPLATES_DIR = None
KWXT_VERSION = 1

TEMPLATE_FORMAT_META = (
    "script_format", "format_def", "page_size", "page_w_in", "page_h_in", "header", "footer",
    "title_style", "font_family", "title_font_family", "runin", "rev_export", "scene_numbers",
    "scene_number_side", "omit_thru", "more_on", "contd_page_on", "contd_auto", "more_text", "contd_text",
    "scene_more_on", "scene_contd_on", "scene_more_text", "scene_contd_text", "scene_contd_style",
    "watermark", "page_first")


def is_template_path(path):
    return str(path).lower().endswith(TEMPLATE_EXTS)


def _template_stem(path):
    base, low = os.path.basename(path), os.path.basename(path).lower()
    for ext in TEMPLATE_EXTS:
        if low.endswith(ext):
            return base[:-len(ext)]
    return os.path.splitext(base)[0]


def template_file_name(name):
    s = re.sub(r'[\\/:*?"<>|\x00-\x1f]', "", (name or "").strip()).strip(" .")[:60]
    return (s or "Template") + TEMPLATE_EXT


def save_template(path, elements, meta, name, description="", content=True):
    meta = dict(meta)
    meta["revision_color"] = 1
    meta["revision_locked"] = 0
    name = (name or "").strip()[:60] or "Template"
    fmt = meta_format(meta)
    root = ET.Element("KinoWrightTemplate", {"Version": str(KWXT_VERSION), "Template": "Yes",
                                             "Content": "Yes" if content else "No"})
    ET.SubElement(root, "Name").text = name
    ET.SubElement(root, "Description").text = (description or "").strip()[:200]
    ET.SubElement(root, "Format").text = json.dumps(normalize_format(fmt, builtin=False), default=str)
    settings = {k: meta.get(k) for k in TEMPLATE_FORMAT_META if k in meta}
    ET.SubElement(root, "Settings").text = json.dumps(settings, default=str)
    if content:
        els = [e.clone() for e in elements]
        clear_revision_marks(els)
        meta.pop("versions", None)
        meta.pop("beatboard", None)
        keep = used_image_ids(els, meta)
        meta["images"] = {k: v for k, v in (meta.get("images") or {}).items() if k in keep}
        ET.SubElement(root, "Script").append(ET.fromstring(to_osf(els, meta)))
    if hasattr(ET, "indent"):
        ET.indent(root)
    if path.lower().endswith(LEGACY_TEMPLATE_EXT):
        old, path = path, path[:-len(LEGACY_TEMPLATE_EXT)] + TEMPLATE_EXT
    else:
        old = None
    tmp = path + ".tmp"
    ET.ElementTree(root).write(tmp, encoding="utf-8", xml_declaration=True)
    os.replace(tmp, path)
    if old and os.path.exists(old):
        try:
            os.remove(old)
        except OSError:
            pass
    return name


def _read_template(path):
    with open(path, "rb") as fh:
        raw = fh.read()
    if raw.lstrip(b"\xef\xbb\xbf \t\r\n")[:1] == b"{":
        data = json.loads(raw.decode("utf-8-sig"))
        if not isinstance(data, dict) or data.get("kinowright_template") != 1 or not isinstance(data.get("osf"), str):
            raise ValueError(_S('CORE_TEXT', 'this_file_is_not_a_kinowright_template'))
        elements, meta = from_osf(data["osf"].encode("utf-8"))
        return {"name": str(data.get("name") or ""), "description": str(data.get("description") or ""),
                "content": True, "elements": elements, "meta": meta}
    root = ET.fromstring(raw)
    if root.tag != "KinoWrightTemplate":
        raise ValueError(_S('CORE_TEXT', 'this_file_is_not_a_kinowright_template'))
    script = root.find("Script")
    inner = list(script)[0] if script is not None and len(script) else None
    if inner is not None:
        elements, meta = from_osf(ET.tostring(inner, encoding="utf-8"))
        content = True
    else:
        elements, content = [], False
        meta = dict(DEFAULT_META)
        for tag in ("Format", "Settings"):
            node = root.find(tag)
            try:
                d = json.loads(node.text) if node is not None and (node.text or "").strip() else {}
            except ValueError:
                d = {}
            if not isinstance(d, dict):
                continue
            if tag == "Format":
                f = normalize_format(d, builtin=False)
                meta["script_format"] = f["name"]
                meta["format_def"] = None if is_builtin_name(f["name"]) else f
                meta.update(f.get("meta") or {})
            else:
                meta.update({k: v for k, v in d.items() if k in TEMPLATE_FORMAT_META})
    return {"name": (root.findtext("Name") or "").strip(), "description": (root.findtext("Description") or "").strip(),
            "content": content, "elements": elements, "meta": meta}


def load_template(path):
    try:
        t = _read_template(path)
    except (OSError, ValueError, ET.ParseError) as ex:
        raise ValueError(str(ex) or _S('CORE_TEXT', 'this_file_is_not_a_kinowright_template'))
    t["name"] = t["name"] or _template_stem(path) or "Template"
    t["path"] = path
    return t


def list_templates():
    out = []
    try:
        for fn in os.listdir(TEMPLATES_DIR or ""):
            if is_template_path(fn):
                p = os.path.join(TEMPLATES_DIR, fn)
                try:
                    t = _read_template(p)
                except (OSError, ValueError, ET.ParseError):
                    continue
                out.append({"name": t["name"] or _template_stem(fn), "description": t["description"],
                            "content": t["content"], "path": p})
    except OSError:
        pass
    return sorted(out, key=lambda t: t["name"].lower())


def unique_template_path(name):
    base = template_file_name(name)[:-len(TEMPLATE_EXT)]
    cand, n = base, 2
    while any(os.path.exists(os.path.join(TEMPLATES_DIR, cand + e)) for e in TEMPLATE_EXTS):
        cand = f"{base} ({n})"
        n += 1
    return os.path.join(TEMPLATES_DIR, cand + TEMPLATE_EXT)


def import_template(src):
    t = load_template(src)
    os.makedirs(TEMPLATES_DIR, exist_ok=True)
    dest = src if os.path.dirname(os.path.abspath(src)) == os.path.abspath(TEMPLATES_DIR) else unique_template_path(t["name"])
    if dest != src:
        with open(src, "rb") as a, open(dest, "wb") as b:
            b.write(a.read())
    t["path"] = dest
    return t


def delete_template(path):
    try:
        os.remove(path)
    except OSError:
        pass


def meta_format(meta):
    meta = meta or {}
    name = str(meta.get("script_format") or DEFAULT_FORMAT)
    emb = meta.get("format_def")
    if isinstance(emb, dict) and not is_builtin_name(name):
        return normalize_format(dict(emb, name=name), builtin=False)
    return get_format(name) or get_format(DEFAULT_FORMAT)


def apply_meta_format(meta, remember=True):
    set_page(meta)
    fmt = meta_format(meta)
    if remember and not fmt["builtin"] and fmt["name"] not in _custom:
        _custom[fmt["name"]] = copy.deepcopy(fmt)
        save_custom_formats()
    apply_format(fmt)
    meta["script_format"] = fmt["name"]
    meta["format_def"] = None if fmt["builtin"] else copy.deepcopy(fmt)
    return fmt


_REV_BASE = [(_S('CORE_TEXT', 'blue'), "#CFE2F3", "#1F5FBF"), (_S('CORE_TEXT', 'pink'), "#F9D0DC", "#D6336C"),
             (_S('CORE_TEXT', 'yellow'), "#FFF7B0", "#A68A00"), (_S('CORE_TEXT', 'green'), "#D2EBC8", "#2E8B2E"),
             (_S('CORE_TEXT', 'goldenrod'), "#E9D18B", "#9A6B00"), (_S('CORE_TEXT', 'buff'), "#EBDDB5", "#7A6A3A"),
             (_S('CORE_TEXT', 'salmon'), "#F7C5B3", "#D9531E"), (_S('CORE_TEXT', 'cherry'), "#E9A9B1", "#B0203A")]
_REV_ROUNDS = ["", _S('CORE_TEXT', 'second'), _S('CORE_TEXT', 'third'), _S('CORE_TEXT', 'fourth'), _S('CORE_TEXT', 'fifth'), _S('CORE_TEXT', 'sixth'), _S('CORE_TEXT', 'seventh'), _S('CORE_TEXT', 'eighth')]
REVISION_COLORS = [_S('CORE_TEXT', 'white_original')] + [r + n for r in _REV_ROUNDS for n, _t, _i in _REV_BASE]
REVISION_TINTS = ["#FFFFFF"] + [t for _r in _REV_ROUNDS for _n, t, _i in _REV_BASE]
REVISION_INK = ["#000000"] + [i for _r in _REV_ROUNDS for _n, _t, i in _REV_BASE]

REV_EXPORT_MODES = [("tint", _S('CORE_TEXT', 'coloured_revision_pages_with_asterisks_standard')),
                    ("stars", _S('CORE_TEXT', 'asterisks_only_white_pages_no_background_colour')),
                    ("color", _S('CORE_TEXT', 'revised_text_and_asterisks_in_the_revision')),
                    ("tintcolor", _S('CORE_TEXT', 'coloured_revision_pages_and_revised_text_asteris'))]


def _rev_i(rev):
    return max(0, min(int(rev or 0), len(REVISION_COLORS) - 1))


def rev_name(rev):
    return REVISION_COLORS[_rev_i(rev)]


def rev_tint(rev):
    return REVISION_TINTS[_rev_i(rev)]


def rev_ink(rev):
    return REVISION_INK[_rev_i(rev)]


def rev_active(meta):
    last = len(REVISION_COLORS) - 1
    locked = max(0, min(int(meta.get("revision_locked") or 0), last))
    cur = int(meta.get("revision_color") or 1)
    return max(1, min(max(cur, locked + 1), last))


def rev_lock_and_advance(meta):
    last = len(REVISION_COLORS) - 1
    cur = rev_active(meta)
    meta["revision_locked"] = cur
    if cur >= last:
        meta["revision_color"] = last
        return cur, None
    meta["revision_color"] = cur + 1
    return cur, cur + 1

TIMES_OF_DAY = ["DAY", "NIGHT", "MORNING", "AFTERNOON", "EVENING", "DAWN", "DUSK",
                "LATER", "CONTINUOUS", _S('CORE_TEXT', 'moments_later'), "SAME", "SUNSET", "SUNRISE"]

DEFAULT_META = {
    "title": "", "written_by": _S('CORE_TEXT', 'written_by'), "author": "", "based_on": "",
    "contact": "", "draft_date": "", "copyright": "",
    "title_style": "film",
    "episode_title": "", "season_episode": "", "network": "", "production_company": "", "production_no": "",
    "header": "", "footer": "", "revision_color": 1, "revision_locked": 0,
    "rev_export": "tint",
    "scene_numbers": False, "scene_number_side": "both",
    "omit_thru": True,
    "more_on": True,
    "contd_page_on": True,
    "contd_auto": False,
    "more_text": "(MORE)", "contd_text": "(CONT'D)",
    "scene_more_on": False,
    "scene_contd_on": False,
    "scene_more_text": "(CONTINUED)", "scene_contd_text": "CONTINUED:",
    "scene_contd_style": "side",
    "pdf_title": "", "pdf_author": "", "pdf_subject": "", "pdf_keywords": "",
    "font_family": "",
    "title_font_family": None,
    "script_format": "Screenplay", "format_def": None,
    "runin": None,
    "page_size": DEFAULT_PAGE, "page_w_in": 8.5, "page_h_in": 11.0,
    "watermark": None,
    "page_start": 1,
    "page_first": False,
    "scenes_locked": False, "pages_locked": False, "lock_first": "",
}

SCENE_NUMBER_SIDES = [("both", _S('CORE_TEXT', 'both_sides')), ("left", _S('CORE_TEXT', 'left_margin_only')), ("right", _S('CORE_TEXT', 'right_margin_only'))]
OMITTED = "OMITTED"

PDF_APP = "Kinowright"
PDF_PRODUCER = "Lethbridge PDFperfect"


@dataclass
class Element:
    kind: str = ACTION
    text: str = ""
    rev: int = 0
    fmt: list = field(default_factory=list)
    omit: bool = False
    dual: bool = False
    align: str = ""
    revmap: list = field(default_factory=list)
    snap: object = field(default=None, repr=False, compare=False)
    note: str = ""
    synopsis: str = ""
    card: str = ""
    pbreak: bool = False
    img: object = None
    snum: str = ""
    plock: str = ""
    plock_c: int = 0
    sub: bool = False
    autobreak: bool = field(default=False, repr=False, compare=False)
    uid: str = field(default="", repr=False, compare=False)
    tags: list = field(default_factory=list)
    tsnap: object = field(default=None, repr=False, compare=False)
    alts: list = field(default_factory=list)

    def clone(self):
        e = Element(self.kind, self.text, self.rev, list(self.fmt), self.omit, self.dual,
                    self.align, list(self.revmap))
        e.note, e.synopsis, e.card, e.pbreak = self.note, self.synopsis, self.card, self.pbreak
        e.snum, e.plock, e.plock_c = self.snum, self.plock, self.plock_c
        e.sub = self.sub
        e.uid = self.uid
        e.tags = [list(t) for t in self.tags]
        e.alts = list(self.alts)
        e.tsnap = self.text if e.tags else None
        e.img = dict(self.img) if isinstance(self.img, dict) else None
        return e


def new_uid():
    import uuid
    return uuid.uuid4().hex[:12]


def ensure_uids(elements):
    seen = set()
    for e in elements:
        if not e.uid or e.uid in seen:
            e.uid = new_uid()
            while e.uid in seen:
                e.uid = new_uid()
        seen.add(e.uid)
    return elements


PLAIN = (0, "", "")

CARD_COLORS = ["", "#FFF7B0", "#F9D0DC", "#CFE2F3", "#D2EBC8", "#F7C5B3", "#E1D3F0", "#D9D9D9"]
CARD_COLOR_NAMES = [_S('CORE_TEXT', 'none'), _S('CORE_TEXT', 'yellow'), _S('CORE_TEXT', 'pink'), _S('CORE_TEXT', 'blue'), _S('CORE_TEXT', 'green'), _S('CORE_TEXT', 'orange'), _S('CORE_TEXT', 'purple'), _S('CORE_TEXT', 'grey')]

ALIGN_KEYS = ("left", "center", "right", "justify")


def default_align(kind):
    return LAYOUT[kind][3]


def eff_align(el):
    return el.align if el.align in ALIGN_KEYS else LAYOUT[el.kind][3]


def fmt_active(fmt, n):
    return len(fmt) == n and n > 0 and any(tuple(st) != PLAIN for st in fmt)


def encode_fmt(fmt, n):
    if not fmt_active(fmt, n):
        return []
    runs = []
    for st in fmt:
        st = tuple(st)
        if runs and tuple(runs[-1][1:]) == st:
            runs[-1][0] += 1
        else:
            runs.append([1, *st])
    return runs


def decode_fmt(data, n):
    if not data:
        return []
    try:
        if isinstance(data, str):
            out = [(int(ch) if ch.isdigit() else 0, "", "") for ch in data]
        else:
            out = []
            for cnt, fl, fg, bg in data:
                out.extend([(int(fl), fg or "", bg or "")] * int(cnt))
    except (TypeError, ValueError):
        return []
    return out if len(out) == n else []


def rev_chars(el):
    n = len(el.text)
    if len(el.revmap) == n:
        return list(el.revmap)
    return [el.rev] * n


def encode_revmap(el):
    rm = el.revmap if len(el.revmap) == len(el.text) else []
    if not any(rm):
        return []
    runs = []
    for r in rm:
        if runs and runs[-1][1] == r:
            runs[-1][0] += 1
        else:
            runs.append([1, int(r)])
    return runs


def decode_revmap(data, n):
    out = []
    try:
        for cnt, r in (data or []):
            out.extend([int(r)] * int(cnt))
    except (TypeError, ValueError):
        return []
    return out if len(out) == n else []


def set_revmap(el, rm):
    el.revmap = list(rm)
    el.rev = max(el.revmap) if el.revmap else el.rev
    el.snap = (el.text, el.rev)


def mark_chars(el, a, z, rev):
    rm = rev_chars(el)
    for k in range(max(0, a), min(z, len(rm))):
        rm[k] = rev
    set_revmap(el, rm)


def settle_revisions(elements):
    for el in elements:
        n = len(el.text)
        if len(el.revmap) != n:
            el.revmap = [el.rev] * n
        elif el.revmap:
            el.rev = max(el.revmap)
        el.snap = (el.text, el.rev)


TAG_DEFAULT_CATS = ((_S('CORE_TEXT', 'cast_members'), "#FFB3B3"), (_S('CORE_TEXT', 'props'), "#FFD27F"), (_S('CORE_TEXT', 'wardrobe'), "#C9B3FF"),
                    (_S('CORE_TEXT', 'vehicles'), "#9FD3FF"), (_S('CORE_TEXT', 'special_effects'), "#FFA3E0"), (_S('CORE_TEXT', 'makeup_hair'), "#FFC9DE"),
                    (_S('CORE_TEXT', 'set_dressing'), "#BDE8A5"), (_S('CORE_TEXT', 'sound'), "#A8EBE0"), (_S('CORE_TEXT', 'animals'), "#E6D3A3"),
                    (_S('CORE_TEXT', 'stunts'), "#FF9F80"), (_S('CORE_TEXT', 'extras'), "#D5D5D5"))
TAG_COLORS = ("#FFB3B3", "#FFD27F", "#FFF08A", "#BDE8A5", "#A8EBE0", "#9FD3FF", "#C9B3FF", "#FFA3E0",
              "#E6D3A3", "#FF9F80", "#D5D5D5", "#B8C4FF")


def tag_book(meta):
    tb = meta.get("tags")
    if not isinstance(tb, dict) or not isinstance(tb.get("cats"), list) or not isinstance(tb.get("items"), list):
        tb = {"cats": [{"id": "c%d" % i, "name": n, "color": c} for i, (n, c) in enumerate(TAG_DEFAULT_CATS, 1)],
              "items": [], "show": True}
        meta["tags"] = tb
    tb.setdefault("show", True)
    return tb


def tags_shown(meta):
    tb = (meta or {}).get("tags")
    return isinstance(tb, dict) and bool(tb.get("items")) and bool(tb.get("show", True))


def tag_cat(tb, cid):
    return next((c for c in tb["cats"] if c.get("id") == cid), None)


def tag_item(tb, tid):
    return next((t for t in tb["items"] if t.get("id") == tid), None)


def tag_colors(meta):
    tb = (meta or {}).get("tags")
    if not isinstance(tb, dict):
        return {}
    cols = {c.get("id"): c.get("color") or "#FFF08A" for c in tb.get("cats", [])}
    return {t.get("id"): cols[t.get("cat")] for t in tb.get("items", []) if t.get("cat") in cols}


def tag_new_cat(tb, name, color=""):
    name = " ".join((name or "").split())
    for c in tb["cats"]:
        if c["name"].casefold() == name.casefold():
            return c
    used = {c.get("color") for c in tb["cats"]}
    color = color or next((c for c in TAG_COLORS if c not in used), TAG_COLORS[len(tb["cats"]) % len(TAG_COLORS)])
    cat = {"id": "c" + new_uid()[:8], "name": name, "color": color}
    tb["cats"].append(cat)
    return cat


def tag_new_item(tb, name, cat_id):
    name = " ".join((name or "").split())
    for t in tb["items"]:
        if t["cat"] == cat_id and t["name"].casefold() == name.casefold():
            return t
    item = {"id": "t" + new_uid()[:8], "name": name, "cat": cat_id}
    tb["items"].append(item)
    return item


def tag_delete_items(elements, tb, ids):
    ids = set(ids)
    tb["items"] = [t for t in tb["items"] if t.get("id") not in ids]
    for el in elements:
        if any(sp[2] in ids for sp in el.tags):
            tags_set(el, [sp for sp in el.tags if sp[2] not in ids])


def tag_delete_cat(elements, tb, cid):
    tag_delete_items(elements, tb, [t["id"] for t in tb["items"] if t.get("cat") == cid])
    tb["cats"] = [c for c in tb["cats"] if c.get("id") != cid]


def tag_merge_items(elements, tb, src, dst):
    for el in elements:
        if any(sp[2] == src for sp in el.tags):
            tags_set(el, [[a, z, dst if t == src else t] for a, z, t in el.tags])
            _merge_same_tag(el)
    tb["items"] = [t for t in tb["items"] if t.get("id") != src]


def _merge_same_tag(el):
    out = []
    for a, z, t in sorted(el.tags, key=lambda sp: (sp[2], sp[0])):
        if out and out[-1][2] == t and a <= out[-1][1]:
            out[-1][1] = max(out[-1][1], z)
        else:
            out.append([a, z, t])
    tags_set(el, out)


def _clean_tag_spans(spans, n):
    out = []
    for sp in spans or []:
        try:
            a, z, t = int(sp[0]), int(sp[1]), str(sp[2])
        except (TypeError, ValueError, IndexError):
            continue
        a, z = max(0, a), min(n, z)
        if z > a and [a, z, t] not in out:
            out.append([a, z, t])
    out.sort(key=lambda sp: (sp[0], sp[1]))
    return out


def tags_set(el, spans):
    el.tags = _clean_tag_spans(spans, len(el.text))
    el.tsnap = el.text if el.tags else None


def settle_tags(elements):
    for el in elements:
        tags_set(el, el.tags)


def _map_tag_spans(spans, old, new):
    if len(old) == len(new) and old.lower() == new.lower():
        return spans
    idx = [None] * len(old)
    for tag, i1, i2, j1, _j2 in _edit_span(old, new):
        if tag == "equal":
            for k in range(i2 - i1):
                idx[i1 + k] = j1 + k
    out = []
    for a, z, t in spans:
        live = [idx[k] for k in range(max(0, a), min(len(old), z)) if idx[k] is not None]
        if live:
            out.append([min(live), max(live) + 1, t])
    return out


def track_tags(elements):
    for el in elements:
        if not el.tags:
            el.tsnap = None
            continue
        spans = el.tags
        if el.tsnap is not None and el.tsnap != el.text:
            spans = _map_tag_spans(spans, el.tsnap, el.text)
        tags_set(el, spans)


def tags_head(el, off):
    return [[a, min(z, off), t] for a, z, t in el.tags if a < off]


def tags_tail(el, off):
    return [[max(a, off) - off, z - off, t] for a, z, t in el.tags if z > off]


def tags_slice(el, a, z):
    return [[max(s, a) - a, min(e, z) - a, t] for s, e, t in el.tags if e > a and s < z]


def tag_apply(el, a, z, tid):
    seg = el.text[a:z]
    a += len(seg) - len(seg.lstrip())
    z -= len(seg) - len(seg.rstrip())
    if z <= a:
        return False
    keep = []
    for sp in el.tags:
        if sp[2] == tid and sp[0] <= z and sp[1] >= a:
            a, z = min(a, sp[0]), max(z, sp[1])
        else:
            keep.append(sp)
    keep.append([a, z, tid])
    tags_set(el, keep)
    return True


def tag_remove(el, a, z, tid=None):
    out, changed = [], False
    for sp in el.tags:
        if (tid is not None and sp[2] != tid) or sp[1] <= a or sp[0] >= z:
            out.append(sp)
            continue
        changed = True
        if sp[0] < a:
            out.append([sp[0], a, sp[2]])
        if sp[1] > z:
            out.append([z, sp[1], sp[2]])
    tags_set(el, out)
    return changed


def tags_at(el, off):
    return [sp for sp in el.tags if sp[0] <= off <= sp[1]]


def tag_find_text(elements, text, skip=None, whole_word=True):
    text = " ".join((text or "").split())
    if not text:
        return []
    pat = re.compile((r"(?<!\w)" if whole_word else "") + r"\s+".join(map(re.escape, text.split()))
                     + (r"(?!\w)" if whole_word else ""), re.I)
    out = []
    for i, el in enumerate(elements):
        if el.kind == IMAGE or (skip and skip[i]):
            continue
        out.extend((i, m.start(), m.end()) for m in pat.finditer(el.text))
    return out


def tag_occurrences(elements, tb):
    n = collections.Counter()
    for el in elements:
        for sp in el.tags:
            n[sp[2]] += 1
    return n


def tag_report_text(elements, meta):
    tb = (meta or {}).get("tags")
    title = (meta.get("title") or "Untitled") if meta else "Untitled"
    out = [_S('CORE_TEXT', 'tag_report_2') + title, "=" * 70]
    if not isinstance(tb, dict) or not any(sp for el in elements for sp in el.tags):
        return "\n".join(out + ["", _S('CORE_TEXT', 'nothing_in_this_script_has_been_tagged')]) + "\n"
    nums, omitted, _r = analyze(elements, omit_thru(meta))
    lay = paginate(elements, meta=meta, include_empty=False)
    page_of = {}
    for pi, page in enumerate(lay.pages):
        for ln in page:
            if ln.src is not None and ln.src not in page_of:
                page_of[ln.src] = lay.page_labels[pi] if pi < len(lay.page_labels) else str(pi + 1)
    where, scene_label, scene_head, scene_page = {}, "", "", ""
    for i, el in enumerate(elements):
        if nums[i] is not None:
            scene_label, scene_head = el.snum or str(nums[i]), el.text.strip().upper()
            scene_page = page_of.get(i, "")
        where[i] = (scene_label, scene_head, scene_page)
    items = {t["id"]: t for t in tb["items"]}
    cats = {c["id"]: c for c in tb["cats"]}
    hits = collections.defaultdict(list)
    for i, el in enumerate(elements):
        if omitted[i]:
            continue
        for a, z, tid in el.tags:
            if tid in items:
                hits[tid].append((i, el.text[a:z]))

    def scene_refs(lst):
        seen, refs = set(), []
        for i, _txt in lst:
            lab, _h, _pg = where[i]
            pg = page_of.get(i, "")
            key = (lab, pg)
            if key not in seen:
                seen.add(key)
                refs.append(("Sc " + lab if lab else _S('CORE_TEXT', 'before_1st_scene')) + (f" p.{pg}" if pg else ""))
        return refs

    out += ["", _S('CORE_TEXT', 'by_category'), "-" * 70]
    for cat in tb["cats"]:
        mine = [t for t in tb["items"] if t["cat"] == cat["id"] and hits.get(t["id"])]
        if not mine:
            continue
        out += ["", cat["name"].upper()]
        for t in sorted(mine, key=lambda t: t["name"].casefold()):
            lst = hits[t["id"]]
            out.append(f"  {t['name']}  ({len(lst)})")
            out.extend(textwrap.wrap("; ".join(scene_refs(lst)), 64, initial_indent="      ",
                                     subsequent_indent="      "))
    out += ["", "", _S('CORE_TEXT', 'by_scene'), "-" * 70]
    by_scene = collections.OrderedDict()
    for i in sorted({i for lst in hits.values() for i, _t in lst}):
        by_scene.setdefault(where[i][:3], set()).add(i)
    for (lab, head, pg), idxs in by_scene.items():
        out += ["", (f"Scene {lab}  {head}" if lab else _S('CORE_TEXT', 'before_the_first_scene')) + (f"  (p. {pg})" if pg else "")]
        per_cat = collections.defaultdict(list)
        for tid, lst in hits.items():
            if any(i in idxs for i, _t in lst):
                n = sum(1 for i, _t in lst if i in idxs)
                nm = items[tid]["name"] + (f" x{n}" if n > 1 else "")
                per_cat[items[tid]["cat"]].append(nm)
        for cat in tb["cats"]:
            if per_cat.get(cat["id"]):
                out.extend(textwrap.wrap(", ".join(sorted(per_cat[cat["id"]], key=str.casefold)), 62,
                                         initial_indent=f"  {cat['name']}: ", subsequent_indent="      "))
    return "\n".join(out) + "\n"


def clear_revision_marks(elements):
    for el in elements:
        el.rev = 0
        el.revmap = [0] * len(el.text)
        el.snap = (el.text, 0)


def _edit_span(old, new):
    p = 0
    lim = min(len(old), len(new))
    while p < lim and old[p] == new[p]:
        p += 1
    q = 0
    while q < lim - p and old[len(old) - 1 - q] == new[len(new) - 1 - q]:
        q += 1
    ops = []
    if p:
        ops.append(("equal", 0, p, 0, p))
    mo, mn = old[p:len(old) - q], new[p:len(new) - q]
    if mo or mn:
        if mo and mn and len(mo) * len(mn) <= 250000:
            for tag, i1, i2, j1, j2 in difflib.SequenceMatcher(None, mo, mn, autojunk=False).get_opcodes():
                ops.append((tag, p + i1, p + i2, p + j1, p + j2))
        elif not mo:
            ops.append(("insert", p, p, p, p + len(mn)))
        elif not mn:
            ops.append(("delete", p, p + len(mo), p, p))
        else:
            ops.append(("replace", p, p + len(mo), p, p + len(mn)))
    if q:
        ops.append(("equal", len(old) - q, len(old), len(new) - q, len(new)))
    return ops


def track_revisions(elements, target):
    for el in elements:
        text, n = el.text, len(el.text)
        snap = el.snap
        if snap is None:
            rm = list(el.revmap) if len(el.revmap) == n else [el.rev] * n
        elif snap[0] == text:
            rm = list(el.revmap) if len(el.revmap) == n else [el.rev] * n
            mx = max(rm) if rm else 0
            if n and el.rev > mx:
                rm = [el.rev] * n
            elif n and el.rev == 0 and mx > 0:
                rm = [0] * n
        else:
            old = snap[0]
            old_rm = list(el.revmap) if len(el.revmap) == len(old) else [snap[1]] * len(old)
            rm, deleted_at, spans = [], [], []
            for tag, i1, i2, j1, j2 in _edit_span(old, text):
                if tag == "equal":
                    rm.extend(old_rm[i1:i2])
                elif tag == "delete":
                    deleted_at.append(len(rm))
                else:
                    rm.extend([target or 0] * (j2 - j1))
                    spans.append((j1, j2))
            if target:
                for j1, j2 in spans:
                    if not any(ch.isalnum() for ch in text[j1:j2]):
                        continue
                    while j1 > 0 and text[j1 - 1].isalnum():
                        j1 -= 1
                    while j2 < n and text[j2].isalnum():
                        j2 += 1
                    rm[j1:j2] = [target] * (j2 - j1)
                for pos in deleted_at:
                    if rm:
                        rm[min(pos, len(rm) - 1)] = target
        el.revmap = rm
        if rm:
            el.rev = max(rm)
        elif n == 0 and snap is not None and snap[0] != text:
            el.rev = 0 if not target else target
        el.snap = (text, el.rev)


def row_revs(el, c0, c1):
    if el is None or c1 <= c0 or not el.text:
        return []
    if len(el.revmap) == len(el.text):
        return el.revmap[c0:c1]
    return [el.rev] * (c1 - c0)


def revised_fmt(ln, ink=rev_ink):
    n = len(ln.text)
    rv = ln.rv
    if not rv or not any(rv):
        return ln.fmt
    fm = list(ln.fmt) if len(ln.fmt) == n else [PLAIN] * n
    for k, r in enumerate(rv[:n]):
        if r:
            fl, fg, bg = fm[k]
            if not fg:
                fm[k] = (fl, ink(r), bg)
    return fm


GAP = "PageGap"


def style_name(kind: str, rev: int = 0, omit: bool = False, gid: int = 0, cont: bool = False) -> str:
    name = kind if not rev else f"{kind}#{rev}"
    if omit and kind == SCENE:
        name += "!" + (str(gid) if gid else "")
    if cont:
        name += "~"
    return name


def is_gap_style(name: str) -> bool:
    return (name or "") == GAP


def parse_style_cont(name: str) -> bool:
    return (name or "").endswith("~")


def _parse_style(name: str):
    name = (name or "").rstrip("~")
    body, bang, gid = name.partition("!")
    base, _, r = body.partition("#")
    kind = base if base in ELEMENTS else ACTION
    omit = bool(bang) and kind == SCENE
    return kind, (int(r) if r.isdigit() else 0), omit, (int(gid) if (omit and gid.isdigit()) else 0)


def parse_style_full(name: str):
    return _parse_style(name)[:3]


def parse_style_gid(name: str) -> int:
    return _parse_style(name)[3]


def parse_style_name(name: str):
    return _parse_style(name)[:2]


def number_sides(meta):
    if not (meta or {}).get("scene_numbers"):
        return False, False
    side = (meta or {}).get("scene_number_side", "both")
    return side in ("both", "left"), side in ("both", "right")


def rev_star_col(meta):
    return PAGE_RIGHT + (5 if number_sides(meta)[1] else 3)


def omit_thru(meta):
    return bool((meta or {}).get("omit_thru", True))


def analyze(elements, thru=True):
    nums = [None] * len(elements)
    omitted = [False] * len(elements)
    runs, cur, n, in_omit = {}, None, 0, False
    for i, el in enumerate(elements):
        has_text = bool(el.text.strip())
        if el.kind == SCENE and has_text:
            n += 1
            nums[i] = n
            lab = el.snum or str(n)
            if el.omit:
                in_omit = True
                omitted[i] = True
                if cur is None or not thru:
                    cur = runs[i] = {"first": n, "last": n, "lfirst": lab, "llast": lab, "rev": el.rev, "heads": [i]}
                else:
                    cur["last"] = n
                    cur["llast"] = lab
                    cur["rev"] = max(cur["rev"], el.rev)
                    cur["heads"].append(i)
            else:
                in_omit, cur = False, None
        elif el.kind in (ACT, END_ACT):
            in_omit, cur = False, None
        elif in_omit:
            omitted[i] = True
            if cur is not None and has_text:
                cur["rev"] = max(cur["rev"], el.rev)
    return nums, omitted, runs


def dual_right_map(elements):
    out, last = {}, None
    for i, el in enumerate(elements):
        if not el.text.strip():
            continue
        if el.kind == CHARACTER:
            if el.dual and last is not None and not last[1]:
                out[i] = last[0]
                last = (i, True)
            else:
                last = (i, False)
        elif el.kind not in SPEECH:
            last = None
    return out


def run_label(run):
    a, b = run.get("lfirst", str(run["first"])), run.get("llast", str(run["last"]))
    return a if run["first"] == run["last"] else f"{a}-{b}"


def run_text(run):
    if run["first"] == run["last"]:
        return OMITTED
    return _S('CORE_TEXT', 'scenes_v0_thru_v1_omitted', v0=run.get('lfirst', run['first']), v1=run.get('llast', run['last']), OMITTED=OMITTED)


_LABEL_RE = re.compile(r"([A-Z]*)(\d+)([A-Z]*)")


def parse_label(s):
    m = _LABEL_RE.fullmatch(s or "")
    return (m.group(1), int(m.group(2)), m.group(3)) if m else None


def _bump(s):
    if not s:
        return "A"
    return s[:-1] + chr(ord(s[-1]) + 1) if s[-1] != "Z" else s + "A"


def _suffix_between(a, b):
    if b is None:
        return _bump(a)
    for c in (_bump(a), a + "A"):
        if a < c < b:
            return c
    return None


def label_between(prev, nxt, taken=()):
    pp, np_ = parse_label(prev), parse_label(nxt)
    if pp is None:
        return "1"
    pre, num, suf = pp
    if np_ is None or np_[1] != num or np_[0] != pre:
        cand = f"{pre}{num}{_bump(suf)}"
    else:
        s = _suffix_between(suf, np_[2])
        cand = f"{pre}{num}{s}" if s is not None else None
    cand = cand or f"{pre}{num}{suf}A"
    while cand in taken:
        cand += "A"
    return cand


def scene_labels(elements):
    nums, _om, _runs = analyze(elements)
    return [(el.snum or str(nums[i])) if nums[i] is not None else None for i, el in enumerate(elements)]


def lock_scenes(elements):
    n = 0
    for el in elements:
        el.snum = ""
        if el.kind == SCENE and el.text.strip():
            n += 1
            el.snum = str(n)


def unlock_scenes(elements):
    for el in elements:
        el.snum = ""


def _settle_scenes(elements):
    seen = set()
    for el in elements:
        if el.kind != SCENE:
            el.snum = ""
        elif el.text.strip() and el.snum:
            if el.snum in seen or parse_label(el.snum) is None:
                el.snum = ""
            else:
                seen.add(el.snum)
    idxs = [i for i, el in enumerate(elements) if el.kind == SCENE and el.text.strip()]
    maxnum = max([parse_label(elements[i].snum)[1] for i in idxs if elements[i].snum] or [0])
    for pos, i in enumerate(idxs):
        el = elements[i]
        if el.snum:
            continue
        prev = elements[idxs[pos - 1]].snum if pos else None
        nxt = next((elements[j].snum for j in idxs[pos + 1:] if elements[j].snum), None)
        if prev is None and nxt is None:
            lab = str(maxnum + 1)
        elif nxt is None:
            lab = str(maxnum + 1)
        elif prev is None:
            num = parse_label(nxt)[1]
            lab = next(f"{ch}{num}" for ch in "ABCDEFGHIJKLMNOPQRSTUVWXYZ" if f"{ch}{num}" not in seen)
        else:
            lab = label_between(prev, nxt, seen)
        el.snum = lab
        seen.add(lab)
        maxnum = max(maxnum, parse_label(lab)[1])


def lock_pages(elements, meta):
    for el in elements:
        el.plock, el.plock_c = "", 0
    lay = paginate(elements, meta=meta, include_empty=False)
    meta["lock_first"] = lay.page_labels[0] if lay.page_labels else str(page_number(meta, 1))
    for pi in range(1, len(lay.pages)):
        ln = next((l for l in lay.pages[pi] if l.src is not None), None)
        if ln is None:
            continue
        el = elements[ln.src]
        if not el.plock:
            el.plock, el.plock_c = lay.page_labels[pi], (0 if ln.omit else ln.c0)
    meta["pages_locked"] = True


def unlock_pages(elements, meta):
    for el in elements:
        el.plock, el.plock_c = "", 0
    meta["pages_locked"] = False
    meta["lock_first"] = ""


def settle_locks(elements, meta):
    m = meta or {}
    if m.get("scenes_locked"):
        _settle_scenes(elements)
    elif any(el.snum for el in elements):
        unlock_scenes(elements)
    seen = set()
    for el in elements:
        if not el.plock:
            continue
        if not m.get("pages_locked") or el.plock in seen or not el.text.strip() and el.kind != IMAGE:
            el.plock, el.plock_c = "", 0
        else:
            seen.add(el.plock)


def _opts(meta):
    m = meta or {}
    return {"more": bool(m.get("more_on", True)),
            "contd_page": bool(m.get("contd_page_on", True)),
            "contd_auto": bool(m.get("contd_auto", False)),
            "more_text": (m.get("more_text") or "(MORE)").strip() or "(MORE)",
            "contd_text": (m.get("contd_text") or "(CONT'D)").strip() or "(CONT'D)",
            "scene_more": bool(m.get("scene_more_on", False)),
            "scene_contd": bool(m.get("scene_contd_on", False)),
            "scene_more_text": (m.get("scene_more_text") or "(CONTINUED)").strip() or "(CONTINUED)",
            "scene_contd_text": (m.get("scene_contd_text") or "CONTINUED:").strip() or "CONTINUED:",
            "scene_contd_inline": m.get("scene_contd_style", "side") == "inline",
            "runin": runin_on(m),
            "av": AV_COLUMNS, "twocol": TWO_COLUMNS}


def _strip_contd(text, contd_text):
    t = text.rstrip()
    for tail in (contd_text, "(CONT'D)", "(CONT\u2019D)", "(CONT.)"):
        if t.upper().endswith(tail.upper()):
            return t[:len(t) - len(tail)].rstrip(), True
    return t, False


def auto_contd(elements, omitted, meta):
    out = set()
    o = _opts(meta)
    if not o["contd_auto"]:
        return out
    speaker = None
    for i, el in enumerate(elements):
        if not el.text.strip() or omitted[i]:
            if omitted[i] and el.kind == SCENE:
                speaker = None
            continue
        if el.kind == CHARACTER:
            name = clean_name(el.text)
            if name and name == speaker and not _strip_contd(el.text, o["contd_text"])[1]:
                out.add(i)
            speaker = name or None
        elif el.kind in (SCENE, TRANSITION, ACT, END_ACT, MONTAGE):
            speaker = None
    return out


def contd_cue(text, fmt, meta):
    suffix = " " + _opts(meta)["contd_text"]
    if text and fmt_active(fmt, len(text)):
        fmt = list(fmt) + [fmt[-1]] * len(suffix)
    return text + suffix, fmt


def affixed(kind, text, fmt):
    pre, post = PRE_TEXT.get(kind, ""), POST_TEXT.get(kind, "")
    if kind == IMAGE or not text or not (pre or post):
        return text, fmt
    if fmt_active(fmt, len(text)):
        fmt = [fmt[0]] * len(pre) + list(fmt) + [fmt[-1]] * len(post)
    return pre + text + post, fmt


def wrap_text_spans(text: str, fmt: list, width: int, suffix: str = "", force_upper: bool = False,
                    pre: str = "", post: str = ""):
    n = len(text)
    has_fmt = fmt_active(fmt, n)
    disp = text.upper() if force_upper else text
    if force_upper and len(disp) != n:
        disp = text
        has_fmt = False
    lp, lq = len(pre), len(post)
    if lp or lq:
        if has_fmt:
            fmt = [fmt[0]] * lp + list(fmt) + [fmt[-1]] * lq
        disp = pre + disp + post

    out = []
    pos = 0
    for seg in disp.split("\n"):
        seg_len = len(seg)
        if seg_len == 0:
            out.append(("", [], pos, pos))
        else:
            i = 0
            while i < seg_len:
                if seg_len - i <= width:
                    s, e = pos + i, pos + seg_len
                    lf = list(fmt[s:e]) if has_fmt else []
                    out.append((seg[i:], lf, s, e))
                    break
                sp = seg.rfind(" ", i, i + width + 1)
                if sp >= i:
                    end = sp + 1
                else:
                    end = i + width
                s, e = pos + i, pos + end
                lf = list(fmt[s:e]) if has_fmt else []
                out.append((seg[i:end], lf, s, e))
                i = end
        pos += seg_len + 1

    if not out:
        out.append(("", [], 0, 0))
    if lp or lq:
        out = [(ln, lf, min(max(s - lp, 0), n), min(max(e - lp, 0), n)) for ln, lf, s, e in out]
    if suffix:
        ln, lf, s, e = out[-1]
        body = ln[:len(ln) - lq] if lq and ln.endswith(post) else ln
        sep = " " if body and not body.endswith(" ") else ""
        vis = body + sep + suffix + ln[len(body):]
        if has_fmt:
            k = len(body)
            lf = list(lf[:k]) + [PLAIN] * (len(sep) + len(suffix)) + list(lf[k:])
        out[-1] = (vis, lf, s, e)
    return out


def row_offsets(el):
    width = LAYOUT[el.kind][1]
    pre = PRE_TEXT.get(el.kind, "") if (el.text and el.kind != IMAGE) else ""
    post = POST_TEXT.get(el.kind, "") if (el.text and el.kind != IMAGE) else ""
    return [s for _ln, _lf, s, _e in wrap_text_spans(el.text, el.fmt, width, force_upper=el.kind in CAPS,
                                                     pre=pre, post=post)]


class PLine:
    __slots__ = ("row", "col", "text", "bold", "rev", "num", "fmt", "src", "sub", "omit",
                 "c0", "c1", "align", "is_more", "is_contd", "side", "pad", "rv", "pre")

    def __init__(self, row, col, text, bold=False, rev=0, num=None, fmt=None,
                 src=None, sub=0, omit=False, c0=0, c1=0, align="left",
                 is_more=False, is_contd=False, side=None, pad=None, rv=None, pre=0):
        self.row = row
        self.col = col
        self.text = text
        self.bold = bold
        self.rev = rev
        self.num = num
        self.fmt = fmt or []
        self.src = src
        self.sub = sub
        self.omit = omit
        self.c0 = c0
        self.c1 = c1
        self.align = align
        self.pad = pad
        self.is_more = is_more
        self.is_contd = is_contd
        self.side = side
        self.rv = rv or []
        self.pre = pre


def _pline_off_at(self, k):
    return min(self.c1, self.c0 + max(0, k - self.pre))


def _pline_justified(self):
    if not self.pad:
        return self.text, self.fmt
    has_fmt = len(self.text) > 0 and len(self.fmt) == len(self.text)
    out, fm, prev = [], [], 0
    for k, ch in enumerate(self.text):
        add = self.pad[k] - prev
        if add > 0:
            out.append(" " * add)
            if has_fmt:
                fm.extend([self.fmt[k - 1]] * add)
            prev = self.pad[k]
        out.append(ch)
        if has_fmt:
            fm.append(self.fmt[k])
    return "".join(out), (fm if has_fmt else self.fmt)


PLine.justified = _pline_justified
PLine.off_at = _pline_off_at


class Layout:
    def __init__(self):
        self.pages = []
        self.page_labels = []
        self.scene_pages = {}
        self.scene_count = 0
        self.omitted_count = 0
        self.breaks = []
        self.auto_contd = set()
        self.tables = []
        self.av = False


def _wrap(text, width):
    out = []
    for part in text.split("\n"):
        out.extend(textwrap.wrap(part, width, break_long_words=True) or [""])
    return out


def _aligned_col(col, width, align, ln_text):
    vis_len = len(ln_text.rstrip())
    if align == "right":
        return col + width - vis_len
    if align == "center":
        return col + max(0, (width - vis_len) // 2)
    return col


def _justify_pad(text, width):
    vis = text.rstrip()
    extra = width - len(vis)
    if extra <= 0:
        return None
    gaps = [i for i in range(1, len(vis)) if vis[i] != " " and vis[i - 1] == " " and vis[:i].strip()]
    if not gaps:
        return None
    base, rem = divmod(extra, len(gaps))
    adds = {g: base + (1 if j < rem else 0) for j, g in enumerate(gaps)}
    pad, run = [], 0
    for k in range(len(text) + 1):
        run += adds.get(k, 0)
        pad.append(run)
    return pad


def _item_h(it):
    n = len(it["rows"])
    return 0 if n == 0 else (n - 1) * it.get("step", 1) + (0 if it.get("lead") else 1)


def _fit_rows(avail, step, lead=False):
    if lead:
        return 0 if avail < 0 else avail // step + 1
    return 0 if avail <= 0 else (avail - 1) // step + 1


def _runin_fits(cue_row, nxt):
    if not nxt["rows"]:
        return False
    return cue_row[0] + len(cue_row[1].rstrip()) + 1 <= nxt["rows"][0][0]


def _apply_runin(blk):
    if len(blk) < 2 or blk[0]["kind"] != CHARACTER or len(blk[0]["rows"]) != 1:
        return
    nxt = blk[1]
    if nxt["kind"] in SPEECH and _runin_fits(blk[0]["rows"][0], nxt):
        nxt["lead"] = True
        nxt["before"] = 0


def _col_split():
    ccol, cw = LAYOUT[CHARACTER][0], LAYOUT[CHARACTER][1]
    dcol = LAYOUT[DIALOGUE][0]
    return dcol if ccol + cw <= dcol else None


def _rows_of(items):
    return sum((it["before"] if k else 0) + _item_h(it) for k, it in enumerate(items))


def _col_dual(left, right, before, rdrop=0):
    return {"kind": "DUAL", "cols": True, "left": left, "right": right, "orig": (left, right), "rdrop": rdrop,
            "pbreak": bool(left[0].get("pbreak")), "before": before,
            "rows": [None] * max(_rows_of(left), rdrop + _rows_of(right)),
            "rev": 0, "label": None, "nums": [], "bold": False, "src": None, "sub0": 0,
            "omit": False, "is_more": False, "is_contd": False}


def _fit_left(it, dcol):
    col, width, _b, _a = LAYOUT[it["kind"]]
    el = it.get("el")
    if el is None or col + width <= dcol or dcol - col < 1:
        return it
    new = _make_item(el, it["src"], it["label"], it["nums"], it.get("suffix", ""),
                     layout=(col, dcol - col, it["before"], LAYOUT[it["kind"]][3]), step=it.get("step"))
    new["lead"] = False
    return new


def _col_speech(blk, dcol):
    left, right = [], []
    for it in blk:
        it = dict(it, lead=False)
        lc = LAYOUT[it["kind"]][0]
        if it["kind"] == CHARACTER or lc < dcol:
            left.append(_fit_left(it, dcol))
        else:
            right.append(it)
    if not right or not left or left[0]["kind"] != CHARACTER:
        return blk
    return [_col_dual(left, right, left[0]["before"])]


def _col_under(blk, dcol):
    if len(blk) < 3 or blk[0]["kind"] != CHARACTER or LAYOUT[blk[1]["kind"]][0] >= dcol:
        return blk
    left, right = [blk[0]], []
    for it in blk[1:]:
        it = dict(it, lead=False)
        (left if LAYOUT[it["kind"]][0] < dcol else right).append(it)
    if len(left) < 2 or not right:
        return blk
    left = [left[0]] + [_fit_left(it, dcol) for it in left[1:]]
    return [_col_dual(left, right, left[0]["before"], _item_h(left[0]) + left[1]["before"])]


def _split_cols(d, space, top, o):
    left, right = d["left"], d["right"]
    avail = space - (0 if top else d["before"])
    if avail < 2 or _rows_of(left) > avail:
        return None
    reserve = 1 if o["more"] else 0
    ccol, cw = LAYOUT[CHARACTER][0], LAYOUT[CHARACTER][1]
    pos = d.get("rdrop", 0)
    for idx, it in enumerate(right):
        start = pos + (it["before"] if idx else 0)
        n, step = len(it["rows"]), it.get("step", 1)
        end = start + (n - 1) * step + 1
        if end + reserve <= avail:
            pos = end
            continue
        if it["kind"] == PAREN:
            return None
        lo = 1 if top else 2
        j = 0 if avail - reserve - start < 1 else (avail - reserve - start - 1) // step + 1
        j = min(j, n - lo)
        if j < lo:
            return None
        head = dict(it, rows=it["rows"][:j])
        tail = dict(it, rows=it["rows"][j:], before=0, label=None, nums=[], sub0=it["sub0"] + j, lead=False)
        first_right = list(right[:idx]) + [head]
        if o["more"]:
            first_right.append({"kind": CHARACTER, "rows": [(ccol, o["more_text"], [], 0, 0, "left")],
                                "before": 0, "rev": 0, "label": None, "nums": [], "bold": False,
                                "src": None, "sub0": 0, "omit": False, "is_more": True, "is_contd": False})
        if o["contd_page"]:
            crow = [(ccol, ln, [], 0, 0, "left") for ln in _wrap(_cue_contd(left[0], o), cw)]
        else:
            crow = left[0]["rows"]
        cont = dict(left[0], rows=crow, label=None, nums=[], src=None, is_contd=True, lead=False, pre=0, post=0)
        first = _col_dual(list(left), first_right, d["before"], d.get("rdrop", 0))
        rest = _col_dual([cont], [tail] + list(right[idx + 1:]), 0, _item_h(cont) if d.get("rdrop") else 0)
        return [first], [rest]
    return None


def _make_item(el: Element, src=None, label=None, nums=(), suffix="", layout=None, step=None):
    col, width, before, align = layout or LAYOUT[el.kind]
    flags = ELEM_STYLE.get(el.kind, 0)
    extra = flags & (ITALIC | UNDERLINE | STRIKE)
    if el.align in ALIGN_KEYS:
        align = el.align
    pre = PRE_TEXT.get(el.kind, "") if (el.text and el.kind != IMAGE) else ""
    post = POST_TEXT.get(el.kind, "") if (el.text and el.kind != IMAGE) else ""
    spans = wrap_text_spans(el.text, el.fmt, width, suffix=suffix, force_upper=(el.kind in CAPS), pre=pre, post=post)
    rows = []
    if el.kind == IMAGE:
        spans = []
        rows = [(col, "", [], 0, 0, "left") for _ in range(image_box(el)[3] if el.img else 1)]
    for ln, lf, c0, c1 in spans:
        row_align = align
        if align == "justify" and (c1 >= len(el.text) or el.text[c1:c1 + 1] == "\n"):
            row_align = "left"
        c = _aligned_col(col, width, row_align, ln)
        if extra and ln:
            base = lf if len(lf) == len(ln) else [PLAIN] * len(ln)
            lf = [(f | extra, fg, bg) for f, fg, bg in base]
        rows.append((c, ln, lf, c0, c1, row_align))
    return {"kind": el.kind, "rows": rows, "before": before, "rev": el.rev, "width": width,
            "step": step or SPACING.get(el.kind, 1),
            "label": label, "nums": list(nums), "bold": bool(flags & BOLD), "pbreak": bool(el.pbreak or el.autobreak),
            "src": src, "sub0": 0, "omit": False,
            "is_more": False, "is_contd": False, "el": el, "suffix": suffix, "pre": len(pre), "post": len(post)}


def _dual_item(left, right):
    sides = []
    for side, blk in enumerate((left, right)):
        sides.append([_make_item(it["el"], it["src"], it["label"], it["nums"], it["suffix"],
                                 layout=DUAL_LAYOUT[side][it["el"].kind], step=1) for it in blk])

    def rows_of(items):
        return sum((it["before"] if k else 0) + len(it["rows"]) for k, it in enumerate(items))

    h = max(rows_of(sides[0]), rows_of(sides[1]))
    return {"kind": "DUAL", "left": sides[0], "right": sides[1], "orig": (left, right),
            "pbreak": bool(left[0].get("pbreak")),
            "before": max(sides[0][0]["before"], sides[1][0]["before"]), "rows": [None] * h,
            "rev": 0, "label": None, "nums": [], "bold": False, "src": None, "sub0": 0,
            "omit": False, "is_more": False, "is_contd": False}


def _av_min_col(kinds):
    cols = [LAYOUT[k][0] for k in kinds if k in LAYOUT]
    return min(cols) if cols else None


def av_video_left():
    v, a = _av_min_col(AV_VIDEO), _av_min_col(AV_AUDIO)
    return v is None or a is None or v <= a


def av_edges():
    v, a = _av_min_col(AV_VIDEO), _av_min_col(AV_AUDIO)
    mid = (max(v, a) - 1) if (v is not None and a is not None) else (PAGE_LEFT + PAGE_RIGHT) // 2
    return PAGE_LEFT - 1, mid, PAGE_RIGHT + 1


def av_video_left_fmt(fmt):
    lay = fmt.get("layout") or {}
    v = [lay[k][0] for k in fmt.get("av_video", []) if k in lay]
    a = [lay[k][0] for k in fmt.get("av_audio", []) if k in lay]
    return not v or not a or min(v) <= min(a)


def av_flip(fmt):
    lay = fmt["layout"]
    vk = [k for k in fmt["av_video"] if k in lay]
    ak = [k for k in fmt["av_audio"] if k in lay]
    if not vk or not ak:
        return fmt
    vmin, amin = min(lay[k][0] for k in vk), min(lay[k][0] for k in ak)
    vw = next(lay[k][1] for k in vk if lay[k][0] == vmin)
    aw = next(lay[k][1] for k in ak if lay[k][0] == amin)
    for kinds, shift, width in ((vk, amin - vmin, aw), (ak, vmin - amin, vw)):
        for k in kinds:
            col = max(0, min(PAGE_COLS - 5, lay[k][0] + shift))
            lay[k][0], lay[k][1] = col, max(5, min(width, PAGE_COLS - col))
    fmt["av_titles"] = [fmt["av_titles"][1], fmt["av_titles"][0]]
    return fmt


def av_grid(rows):
    return [(-0.5, AV_HEAD_LINES - 0.5, True)] + [(a - 0.5, b + 0.5, False) for a, b in rows]


def _av_row(video, audio):
    sides = [video, audio]

    def rows_of(items):
        return sum((it["before"] if k else 0) + len(it["rows"]) for k, it in enumerate(items))

    first = (video or audio)[0]
    h = max(rows_of(video), rows_of(audio))
    return {"kind": "DUAL", "left": video, "right": audio, "orig": (video, audio), "av": True,
            "pbreak": bool(first.get("pbreak")),
            "before": 1, "rows": [None] * h,
            "rev": 0, "label": None, "nums": [], "bold": False, "src": None, "sub0": 0,
            "omit": False, "is_more": False, "is_contd": False}


def _av_blocks(blocks):
    out, k = [], 0
    while k < len(blocks):
        kind = blocks[k][0]["kind"]
        if kind not in AV_VIDEO and kind not in AV_AUDIO:
            out.append(blocks[k])
            k += 1
            continue
        vblocks, ablocks = [], []
        runs = (("a", AV_AUDIO), ("v", AV_VIDEO)) if kind in AV_AUDIO else (("v", AV_VIDEO), ("a", AV_AUDIO))
        for side, kinds in runs:
            while k < len(blocks) and blocks[k][0]["kind"] in kinds:
                (ablocks if side == "a" else vblocks).append(blocks[k])
                k += 1
        out.append([_av_row([it for b in vblocks for it in b], [it for b in ablocks for it in b])])
    return out


def _omit_item(run, src):
    col, _w, before, _a = LAYOUT[SCENE]
    text = run_text(run)
    return {"kind": SCENE, "rows": [(col, text, [], 0, 0, "left")], "before": before, "rev": run["rev"],
            "label": run_label(run), "nums": list(range(run["first"], run["last"] + 1)),
            "bold": False, "src": src, "sub0": 0, "omit": True,
            "is_more": False, "is_contd": False}


def _cue_name(item, o):
    k = item["kind"]
    pre, post = PRE_TEXT.get(k, ""), POST_TEXT.get(k, "")
    t = " ".join(r[1].rstrip() for r in item["rows"])
    if post and t.endswith(post):
        t = t[:-len(post)]
    t = _strip_contd(t, o["contd_text"])[0]
    if pre and t.startswith(pre):
        t = t[len(pre):]
    return t.strip()


def _cue_contd(item, o):
    k = item["kind"]
    return PRE_TEXT.get(k, "") + _cue_name(item, o) + " " + o["contd_text"] + POST_TEXT.get(k, "")


def _regroup(items):
    out, i = [], 0
    while i < len(items):
        j = i + 1
        if items[i]["kind"] == CHARACTER:
            while j < len(items) and items[j]["kind"] in SPEECH:
                j += 1
        out.append(items[i:j])
        i = j
    return out


def _try_split(blk, space, top, o):
    if blk[0]["kind"] == "DUAL":
        return _split_cols(blk[0], space, top, o) if blk[0].get("cols") else None
    if blk[0]["kind"] == CHARACTER:
        h = 0
        for idx, it in enumerate(blk):
            b = 0 if (top and idx == 0) else it["before"]
            n = len(it["rows"])
            hn = _item_h(it)
            if h + b + hn <= space:
                h += b + hn
                continue
            ccol = LAYOUT[CHARACTER][0]
            if it["kind"] == PAREN and idx >= 2 and blk[idx - 1]["kind"] in (DIALOGUE, LYRICS):
                more_cost = 1 if o["more"] else 0
                if h + more_cost <= space:
                    first = list(blk[:idx])
                    if o["more"]:
                        first.append({"kind": CHARACTER, "rows": [(ccol, o["more_text"], [], 0, 0, "left")],
                                      "before": 0, "rev": 0, "label": None, "nums": [], "bold": False,
                                      "src": None, "sub0": 0, "omit": False, "is_more": True, "is_contd": False})
                    crow = [(ccol, _cue_contd(blk[0], o), [], 0, 0, "left")] if o["contd_page"] else blk[0]["rows"][:1]
                    cont = dict(blk[0], rows=crow, label=None, nums=[], src=None, is_contd=True, pre=0, post=0)
                    rest = list(blk[idx:])
                    if o["runin"] and rest[0]["kind"] in SPEECH and _runin_fits(crow[0], rest[0]):
                        rest[0] = dict(rest[0], lead=True, before=0)
                    return first, [cont] + rest
                return None
            if it["kind"] not in (DIALOGUE, LYRICS):
                return None
            avail = _fit_rows(space - h - b - (1 if o["more"] else 0), it.get("step", 1), it.get("lead", False))
            min_first = 1 if (top and hn > space) else 2
            min_rest = 1 if (top and hn > space and n - avail == 1) else 2
            if avail >= min_first and n - avail >= min_rest:
                head = dict(it, rows=it["rows"][:avail])
                tail = dict(it, rows=it["rows"][avail:], before=0, label=None, nums=[],
                            sub0=it["sub0"] + avail, lead=False)
                first = list(blk[:idx]) + [head]
                if o["more"]:
                    first.append({"kind": CHARACTER, "rows": [(ccol, o["more_text"], [], 0, 0, "left")],
                                  "before": 0, "rev": 0, "label": None, "nums": [], "bold": False,
                                  "src": None, "sub0": 0, "omit": False, "is_more": True, "is_contd": False})
                if o["contd_page"]:
                    crow = [(ccol, _cue_contd(blk[0], o), [], 0, 0, "left")]
                else:
                    crow = blk[0]["rows"][:1]
                cont = dict(blk[0], rows=crow, label=None, nums=[], src=None, is_contd=True, pre=0, post=0)
                if o["runin"] and _runin_fits(crow[0], tail):
                    tail["lead"] = True
                return first, [cont, tail] + list(blk[idx + 1:])
            return None
        return None
    if len(blk) == 1 and blk[0]["kind"] != IMAGE and (blk[0]["kind"] not in (SCENE, SHOT, ACT, MONTAGE, END_ACT, SHOW_TITLE, SUBHEADING) or top):
        it = blk[0]
        b = 0 if top else it["before"]
        avail = _fit_rows(space - b, it.get("step", 1))
        n = len(it["rows"])
        if top and _item_h(it) > space and avail >= 1:
            split_at = min(avail, n - 2) if n >= 4 else avail
            if 1 <= split_at < n:
                return ([dict(it, rows=it["rows"][:split_at])],
                        [dict(it, rows=it["rows"][split_at:], before=0, label=None, nums=[],
                              sub0=it["sub0"] + split_at)])
        elif avail >= 2 and n - avail >= 2:
            return ([dict(it, rows=it["rows"][:avail])],
                    [dict(it, rows=it["rows"][avail:], before=0, label=None, nums=[],
                          sub0=it["sub0"] + avail)])
    return None


def _min_follow_rows(nxt, o):
    first = nxt[0]
    if first["kind"] == "DUAL":
        return first["before"] + min(len(first["rows"]), 4)
    if first["kind"] == CHARACTER:
        need = first["before"] + _item_h(first)
        if len(nxt) > 1:
            sec = nxt[1]
            if sec["kind"] in (DIALOGUE, LYRICS):
                min_d = min(len(sec["rows"]), 2)
                need += sec["before"] + (min_d - 1) * sec.get("step", 1) + (0 if sec.get("lead") else 1) \
                    + (1 if (len(sec["rows"]) > min_d and o["more"]) else 0)
            else:
                need += sec["before"] + _item_h(sec)
        return need
    n = len(first["rows"])
    if n <= 3:
        return first["before"] + _item_h(first)
    return first["before"] + (first.get("step", 1) + 1)


def _pad_rv(rv, it, text, first):
    if not rv or not (it.get("pre") or it.get("post")) or len(rv) >= len(text):
        return rv
    rv = [rv[0]] * (it.get("pre", 0) if first else 0) + list(rv)
    return rv + [rv[-1]] * (len(text) - len(rv))


def _item_rev(it, c0, c1):
    el = it.get("el")
    if el is None or it.get("omit") or it.get("is_more"):
        return [], it["rev"]
    if it.get("is_contd") and c1 <= c0:
        return [], 0
    rv = row_revs(el, c0, c1)
    return rv, (max(rv) if rv else 0)


def _scene_marks(lay, elements, omitted, o, rows):
    scene_of, cur = [], None
    for i, el in enumerate(elements):
        if el.kind == SCENE and not omitted[i] and el.text.strip():
            cur = i
        scene_of.append(cur)
    col, width = LAYOUT[SCENE][0], LAYOUT[SCENE][1]
    flags = ELEM_STYLE.get(SCENE, 0)
    heading = {}
    for pg in lay.pages:
        for ln in pg:
            if ln.src is not None and ln.sub == 0 and ln.num is not None and 0 <= ln.src < len(elements) \
                    and elements[ln.src].kind == SCENE:
                heading.setdefault(ln.src, ln.num)

    def real(pg, rev=False):
        return next((ln for ln in (reversed(pg) if rev else pg)
                     if ln.src is not None and not ln.omit and 0 <= ln.src < len(elements)), None)

    for pi in range(len(lay.pages) - 1):
        last, first = real(lay.pages[pi], True), real(lay.pages[pi + 1])
        if last is None or first is None:
            continue
        sc_i = scene_of[last.src]
        if sc_i is None or scene_of[first.src] != sc_i:
            continue
        if o["scene_more"]:
            t = o["scene_more_text"]
            lay.pages[pi].append(PLine(rows, _aligned_col(col, width, "right", t), t, align="right"))
        if o["scene_contd"]:
            t, num = o["scene_contd_text"].upper(), heading.get(sc_i)
            if num is not None and o["scene_contd_inline"]:
                t = (t[:-1] + " (%s):" % num) if t.endswith(":") else "%s (%s)" % (t, num)
                num = None
            ex = flags & (ITALIC | UNDERLINE | STRIKE)
            lay.pages[pi + 1].append(PLine(-2, col, t, bold=bool(flags & BOLD), num=num,
                                           fmt=[(ex, None, None)] * len(t) if ex else None))


def paginate(elements, lpp=None, meta=None, include_empty=False) -> Layout:
    lpp = lpp or LINES_PER_PAGE
    settle_act_breaks(elements)
    lay = Layout()
    off = AV_HEAD_LINES if AV_COLUMNS else 0
    lpp -= off
    lay.av = bool(AV_COLUMNS)
    rights = dual_right_map(elements)
    o = _opts(meta)
    nums, omitted, runs = analyze(elements, omit_thru(meta))
    lay.auto_contd = auto_contd(elements, omitted, meta)
    lay.scene_count = sum(1 for x in nums if x is not None)
    lay.omitted_count = sum(r["last"] - r["first"] + 1 for r in runs.values())

    items = []
    for i, el in enumerate(elements):
        if i in runs:
            it = _omit_item(runs[i], i)
            it["el"] = el
            items.append(it)
        elif omitted[i]:
            continue
        elif not el.text.strip() and not (el.kind == IMAGE and el.img):
            if include_empty:
                items.append(_make_item(el, i, None, [], ""))
            continue
        else:
            items.append(_make_item(el, i, (el.snum or str(nums[i])) if nums[i] is not None else None,
                                    [nums[i]] if nums[i] is not None else [],
                                    o["contd_text"] if i in lay.auto_contd else ""))

    blocks = []
    i = 0
    while i < len(items):
        if items[i]["kind"] == CHARACTER:
            j = i + 1
            while j < len(items) and items[j]["kind"] in SPEECH:
                j += 1
            blocks.append(items[i:j])
            i = j
        else:
            blocks.append([items[i]])
            i += 1

    cols_on = bool(o["runin"] and o["twocol"] and not o["av"])
    split = _col_split() if cols_on else None
    under = LAYOUT[DIALOGUE][0] if (cols_on and split is None) else None
    if o["runin"]:
        for blk in blocks:
            if split and blk[0]["kind"] == CHARACTER:
                continue
            if under is not None and blk[0]["kind"] == CHARACTER and _col_under(blk, under) is not blk:
                continue
            _apply_runin(blk)

    if o["av"]:
        blocks = _av_blocks(blocks)

    queue = collections.deque()
    k = 0
    while k < len(blocks):
        blk = blocks[k]
        if (k + 1 < len(blocks) and blk[0]["kind"] == CHARACTER and blocks[k + 1][0]["kind"] == CHARACTER
                and rights.get(blocks[k + 1][0]["src"]) == blk[0]["src"]):
            queue.append([_dual_item(blk, blocks[k + 1])])
            k += 2
        else:
            if blk[0]["kind"] == CHARACTER and split:
                blk = _col_speech(blk, split)
            elif blk[0]["kind"] == CHARACTER and under is not None:
                blk = _col_under(blk, under)
            queue.append(blk)
            k += 1

    locked = bool((meta or {}).get("pages_locked"))
    alist = [(it["src"], it["el"].plock) for it in items
             if locked and it.get("el") is not None and it["el"].plock and it.get("src") is not None]
    first_label = str((meta or {}).get("lock_first") or page_number(meta, 1))
    st = {"cur": [], "used": 0, "tbl": [], "label": first_label, "ai": 0,
          "taken": {l for _s, l in alist} | {first_label}}
    consumed = set()

    def emit_dual(it):
        st["used"] += 0 if st["used"] == 0 else it["before"]
        base = st["used"]
        if it.get("av"):
            st["tbl"].append((base + off, base + off + len(it["rows"])))
        order = ((1, it["right"]), (0, it["left"])) if it.get("av") else ((0, it["left"]), (1, it["right"]))
        for si, side in order:
            r = base + (it.get("rdrop", 0) if (it.get("cols") and si == 1) else 0)
            for k, sub in enumerate(side):
                if k:
                    r += sub["before"]
                for kk, (c, t, f, c0, c1, align) in enumerate(sub["rows"]):
                    rv, rr = _item_rev(sub, c0, c1)
                    st["cur"].append(PLine(r + off, c, t, sub["bold"], rr,
                                           sub["label"] if kk == 0 else None, f, sub["src"],
                                           sub["sub0"] + kk, sub["omit"], c0, c1, align,
                                           is_more=sub.get("is_more", False), is_contd=sub.get("is_contd", False),
                                           side=None if it.get("cols") else si,
                                           pad=_justify_pad(t, sub.get("width", 0)) if align == "justify" else None,
                                           rv=_pad_rv(rv, sub, t, sub["sub0"] + kk == 0),
                                           pre=sub.get("pre", 0) if sub["sub0"] + kk == 0 else 0))
                    r += sub.get("step", 1) if (it.get("cols") and kk < len(sub["rows"]) - 1) else 1
        st["used"] = base + len(it["rows"])

    def emit(it):
        if it["kind"] == "DUAL":
            emit_dual(it)
            return
        st["used"] += 0 if st["used"] == 0 else it["before"]
        if it.get("lead") and st["used"] > 0:
            st["used"] -= 1
        for k, (c, t, f, c0, c1, align) in enumerate(it["rows"]):
            first = k == 0
            sub = it["sub0"] + k
            rv, rr = _item_rev(it, c0, c1)
            st["cur"].append(PLine(st["used"] + off, c, t, it["bold"], rr,
                                   it["label"] if first else None, f,
                                   it["src"], sub, it["omit"], c0, c1, align,
                                   it.get("is_more", False), it.get("is_contd", False),
                                   pad=_justify_pad(t, it.get("width", 0)) if align == "justify" else None,
                                   rv=_pad_rv(rv, it, t, sub == 0),
                                   pre=it.get("pre", 0) if sub == 0 else 0))
            if first:
                for n in it["nums"]:
                    lay.scene_pages[n] = len(lay.pages) + 1
            st["used"] += it.get("step", 1) if k < len(it["rows"]) - 1 else 1

    def flush():
        lay.pages.append(st["cur"])
        lay.tables.append(st["tbl"])
        lay.page_labels.append(st["label"])
        st["cur"], st["used"], st["tbl"] = [], 0, []
        if locked:
            nxt = alist[st["ai"]][1] if st["ai"] < len(alist) else None
            st["label"] = label_between(st["label"], nxt, st["taken"])
            st["taken"].add(st["label"])

    def start_locked_page(label):
        if st["used"] > 0:
            flush()
        st["label"] = label
        st["taken"].add(label)
        for k, (_s, l) in enumerate(alist):
            if l == label:
                st["ai"] = max(st["ai"], k + 1)

    def find_anchor(blk):
        for idx, it in enumerate(blk):
            if it["kind"] == "DUAL":
                first = (it["orig"][0] or it["orig"][1])[0] if idx == 0 else None
                el = first.get("el") if first else None
                if el is not None and el.plock and id(el) not in consumed:
                    return 0, 0, el
                continue
            el = it.get("el")
            if el is None or not el.plock or it.get("is_contd") or it.get("is_more") or id(el) in consumed:
                continue
            row = 0
            if el.plock_c > 0:
                for j, r in enumerate(it["rows"]):
                    if r[3] <= el.plock_c:
                        row = j
            return idx, row, el
        return None

    def split_at(blk, idx, row):
        it = blk[idx]
        if row > 0:
            head = dict(it, rows=it["rows"][:row])
            tail = dict(it, rows=it["rows"][row:], before=0, label=None, nums=[], sub0=it["sub0"] + row, lead=False)
            first, rest = list(blk[:idx]) + [head], [tail] + list(blk[idx + 1:])
        else:
            first, rest = list(blk[:idx]), list(blk[idx:])
        if not first:
            return None
        if blk[0]["kind"] != CHARACTER:
            return first, rest
        if len(first) < 2:
            return None
        ccol = LAYOUT[CHARACTER][0]
        if o["more"]:
            first.append({"kind": CHARACTER, "rows": [(ccol, o["more_text"], [], 0, 0, "left")],
                          "before": 0, "rev": 0, "label": None, "nums": [], "bold": False,
                          "src": None, "sub0": 0, "omit": False, "is_more": True, "is_contd": False})
        crow = [(ccol, _cue_contd(blk[0], o), [], 0, 0, "left")] if o["contd_page"] else blk[0]["rows"][:1]
        cont = dict(blk[0], rows=crow, label=None, nums=[], src=None, is_contd=True, pre=0, post=0)
        if o["runin"] and rest[0]["kind"] in SPEECH and _runin_fits(crow[0], rest[0]):
            rest[0] = dict(rest[0], lead=True, before=0)
        return first, [cont] + rest

    def height(blk, top):
        return sum((0 if (top and k == 0) else it["before"]) + _item_h(it)
                   for k, it in enumerate(blk))

    while queue:
        blk = queue.popleft()
        if locked:
            pending = blk[0].get("page_label")
            if pending is None:
                a = find_anchor(blk)
                if a:
                    idx, row, el = a
                    consumed.add(id(el))
                    sp = split_at(blk, idx, row) if (idx or row) else None
                    if sp:
                        first, rest = sp
                        rest[0] = dict(rest[0], page_label=el.plock)
                        queue.appendleft(rest)
                        queue.appendleft(first)
                        continue
                    pending = el.plock
            if pending is not None:
                blk[0] = {k: v for k, v in blk[0].items() if k != "page_label"}
                start_locked_page(pending)
        if blk[0].get("pbreak") and st["used"] > 0:
            flush()
        top = st["used"] == 0
        keep = 0
        if not top and blk[0]["kind"] in (SCENE, SHOT, MONTAGE):
            keep = _min_follow_rows(queue[0], o) if queue else 2
        if blk[0]["kind"] == "DUAL" and not blk[0].get("cols") and top and height(blk, top) > lpp:
            left, right = blk[0]["orig"]
            for part in reversed(_regroup(left) + _regroup(right)):
                queue.appendleft(part)
            continue
        if st["used"] + height(blk, top) + keep <= lpp:
            for it in blk:
                emit(it)
            continue
        split = _try_split(blk, lpp - st["used"], top, o)
        if split:
            for it in split[0]:
                emit(it)
            flush()
            queue.appendleft(split[1])
        elif not top:
            flush()
            queue.appendleft(blk)
        else:
            for it in blk:
                emit(it)
            flush()
    if st["cur"] or not lay.pages:
        lay.pages.append(st["cur"])
        lay.tables.append(st["tbl"])
        lay.page_labels.append(st["label"])
    if not locked:
        lay.page_labels = [str(page_number(meta, k + 1)) for k in range(len(lay.pages))]

    for pi in range(1, len(lay.pages)):
        pg, prev = lay.pages[pi], lay.pages[pi - 1]
        real = next((ln for ln in pg if ln.src is not None), None)
        if real is None:
            continue
        lay.breaks.append({"page": pi + 1, "src": real.src, "sub": real.sub,
                           "more": bool(prev) and prev[-1].src is None and prev[-1].is_more,
                           "contd": bool(pg) and pg[0].src is None and pg[0].is_contd,
                           "cue": pg[0].text if (pg and pg[0].src is None) else "",
                           "rev": max([ln.rev for ln in pg] or [0])})
    if not lay.av and (o["scene_more"] or o["scene_contd"]):
        _scene_marks(lay, elements, omitted, o, lpp)
    return lay


def page_number(meta, pn, lay=None):
    if lay is not None and 0 < pn <= len(getattr(lay, "page_labels", ())):
        return lay.page_labels[pn - 1]
    try:
        start = int((meta or {}).get("page_start", 1))
    except (TypeError, ValueError):
        start = 1
    return pn - 1 + start


def show_page_no(meta, pn):
    return pn > 1 or bool((meta or {}).get("page_first"))


MARGIN_TOKENS = ("n", "page", "pages", "title", "season", "episode", "eptitle", "author", "date", "today",
                 "draft", "revision", "network", "company", "prodno", "contact", "copyright")
_TOKEN_RE = re.compile(r"\{([A-Za-z_]+)\}")


def margin_zones(text):
    parts = (text or "").split("\t", 2)
    return parts + [""] * (3 - len(parts))


def margin_place(text, x0, x1, measure, xc=None):
    z = margin_zones(text)
    if xc is None:
        xc = (x0 + x1) / 2.0
    return [(x0, z[0]),
            (max(x0, xc - measure(z[1]) / 2.0), z[1]),
            (max(x0, x1 - measure(z[2])), z[2])]


def margin_text_line(text, left, right, center=None):
    cur = ""
    for x, t in margin_place(text, left, right, len, center):
        t = t.strip()
        if t:
            cur += " " * max(1 if cur else int(round(x)), int(round(x)) - len(cur)) + t
    return cur


def page_rev(pg) -> int:
    return max([getattr(ln, "rev", 0) or 0 for ln in pg] or [0])


def _one_line(v) -> str:
    return ", ".join(p.strip() for p in str(v or "").splitlines() if p.strip())


def format_margin_text(text: str, page_num: int, meta=None, total=None, rev=None, label=None) -> str:
    if not text:
        return ""
    m = meta or {}
    nums = re.findall(r"\d+", str(m.get("season_episode") or ""))
    today = datetime.date.today()
    today_s = f"{today:%B} {today.day}, {today.year}"
    pn = str(label) if label else str(page_number(meta, page_num) if meta is not None else page_num)
    vals = {
        "n": pn, "page": pn,
        "pages": str(total) if total is not None else "",
        "title": _one_line(m.get("title")),
        "season": nums[0].lstrip("0") or "0" if nums else "",
        "episode": nums[1].lstrip("0") or "0" if len(nums) > 1 else "",
        "eptitle": _one_line(m.get("episode_title")),
        "author": _one_line(m.get("author")),
        "date": _one_line(m.get("draft_date")) or today_s,
        "today": today_s,
        "draft": _one_line(m.get("draft_date")),
        "revision": rev_name(rev) if rev else "",
        "network": _one_line(m.get("network")),
        "company": _one_line(m.get("production_company")),
        "prodno": _one_line(m.get("production_no")),
        "contact": _one_line(m.get("contact")),
        "copyright": _one_line(m.get("copyright")),
    }
    return _TOKEN_RE.sub(lambda mo: vals.get(mo.group(1).lower(), mo.group(0)), text)


logging.getLogger("fontTools").setLevel(logging.ERROR)
try:
    from fontTools import ttLib as _ttlib
    from fontTools import subset as _subset
    HAVE_FONTTOOLS = True
except Exception:
    _ttlib = _subset = None
    HAVE_FONTTOOLS = False

CW = 7.2
FONT_CACHE_PATH = None
_FONT_EXTS = (".ttf", ".otf", ".ttc", ".otc")
_FIT_SAMPLE = "the quick brown fox jumps over a lazy dog INT. HOUSE - DAY"
_FIT_MIN, _FIT_MAX = 9.5, 13.5
_font_index = None
_fit_cache = {}

FONT_DIR = None
BUNDLED_FONT_FILES = {(False, False): "CourierKinowright-Regular.ttf",
                      (True, False): "CourierKinowright-Bold.ttf",
                      (False, True): "CourierKinowright-Italic.ttf",
                      (True, True): "CourierKinowright-BoldItalic.ttf"}
_bundled = None


class FontError(Exception):
    pass


def _font_dirs():
    home = os.path.expanduser("~")
    dirs = []
    if sys.platform.startswith("win"):
        dirs += [os.path.join(os.environ.get("WINDIR", r"C:\Windows"), "Fonts"),
                 os.path.join(os.environ.get("LOCALAPPDATA", ""), "Microsoft", "Windows", "Fonts")]
    elif sys.platform == "darwin":
        dirs += ["/System/Library/Fonts", "/System/Library/Fonts/Supplemental", "/Library/Fonts",
                 os.path.join(home, "Library", "Fonts")]
    else:
        dirs += ["/usr/share/fonts", "/usr/local/share/fonts",
                 os.path.join(home, ".fonts"), os.path.join(home, ".local", "share", "fonts")]
        for d in os.environ.get("XDG_DATA_DIRS", "").split(os.pathsep):
            if d:
                dirs.append(os.path.join(d, "fonts"))
        if os.environ.get("XDG_DATA_HOME"):
            dirs.append(os.path.join(os.environ["XDG_DATA_HOME"], "fonts"))
    seen, out = set(), []
    for d in dirs:
        d = os.path.normpath(d)
        if d and d not in seen and os.path.isdir(d):
            seen.add(d)
            out.append(d)
    return out


def _face_info(f):
    name = f["name"]
    fam1, fam16 = name.getDebugName(1), name.getDebugName(16)
    names = []
    for n in (fam1, fam16):
        if n and n.strip() and n.strip() not in names:
            names.append(n.strip())
    if not names:
        return None
    cmap = f.getBestCmap()
    if not cmap or len(cmap) < 2:
        return None
    latin = 65 in cmap and 32 in cmap
    head = f["head"]
    os2 = f["OS/2"] if "OS/2" in f else None
    mac = head.macStyle
    weight = os2.usWeightClass if os2 else (700 if mac & 1 else 400)
    sub = (name.getDebugName(17) or name.getDebugName(2) or "").lower()
    if weight < 600 and (mac & 1 or (os2 and os2.fsSelection & 32) or re.search(r"\b(bold|black|heavy)\b", sub)):
        weight = 700
    angle = float(getattr(f["post"], "italicAngle", 0) or 0) if "post" in f else 0.0
    italic = bool(mac & 2 or (os2 and os2.fsSelection & (1 | 512)) or angle or re.search(r"italic|oblique", sub))
    mono = False
    if "post" in f and getattr(f["post"], "isFixedPitch", 0):
        mono = True
    elif os2 is not None and getattr(getattr(os2, "panose", None), "bProportion", 0) == 9:
        mono = True
    upem = float(head.unitsPerEm or 1000)
    asc = desc = 0.0
    try:
        if "hhea" in f:
            asc, desc = f["hhea"].ascent / upem, -f["hhea"].descent / upem
        if (asc + desc) <= 0.05 and os2 is not None:
            asc, desc = os2.sTypoAscender / upem, -os2.sTypoDescender / upem
        if (asc + desc) <= 0.05 and os2 is not None:
            asc, desc = os2.usWinAscent / upem, os2.usWinDescent / upem
    except Exception:
        asc = desc = 0.0
    return {"names": names, "weight": int(weight), "italic": italic, "mono": mono, "latin": latin,
            "asc": float(asc), "desc": float(desc),
            "fstype": int(os2.fsType) if os2 else 0, "variable": "fvar" in f}


def _read_faces(path):
    out, coll = [], None
    try:
        if path.lower().endswith((".ttc", ".otc")):
            coll = _ttlib.TTCollection(path, lazy=True)
            fonts = list(coll.fonts)
        else:
            fonts = [_ttlib.TTFont(path, lazy=True)]
    except Exception:
        return out
    try:
        for i, f in enumerate(fonts):
            try:
                info = _face_info(f)
            except Exception:
                info = None
            if info:
                info["path"], info["index"] = path, i
                out.append(info)
    finally:
        for f in fonts:
            try:
                f.close()
            except Exception:
                pass
    return out


def _load_font_cache():
    try:
        if FONT_CACHE_PATH and os.path.exists(FONT_CACHE_PATH):
            with open(FONT_CACHE_PATH, encoding="utf-8") as fh:
                data = json.load(fh)
            if data.get("v") == 3:
                return data.get("files", {})
    except Exception:
        pass
    return {}


def _save_font_cache(files):
    try:
        if FONT_CACHE_PATH:
            os.makedirs(os.path.dirname(FONT_CACHE_PATH), exist_ok=True)
            tmp = FONT_CACHE_PATH + ".tmp"
            with open(tmp, "w", encoding="utf-8") as fh:
                json.dump({"v": 3, "files": files}, fh)
            os.replace(tmp, FONT_CACHE_PATH)
    except Exception:
        pass


def extra_font_files():
    out = []
    if not FONT_DIR or not os.path.isdir(FONT_DIR):
        return out
    default = {n.lower() for n in BUNDLED_FONT_FILES.values()}
    for root, _dirs, names in os.walk(FONT_DIR):
        for n in sorted(names):
            if n.lower().endswith(_FONT_EXTS) and n.lower() not in default:
                out.append(os.path.join(root, n))
    return out


def extra_font_families():
    names = set()
    if HAVE_FONTTOOLS:
        for p in extra_font_files():
            for face in _read_faces(p):
                names.update(n.lower() for n in face["names"])
    return names


def included_family_names():
    names = set(extra_font_families())
    for slot in (bundled_font() or {}).values():
        names.update(n.lower() for n in slot[0]["names"])
    return names


def font_index_loaded():
    return _font_index is not None


def scan_fonts(progress=None):
    global _font_index
    _fit_cache.clear()
    if not HAVE_FONTTOOLS:
        _font_index = {}
        return _font_index
    cache, files = _load_font_cache(), []
    for d in _font_dirs():
        for root, _dirs, names in os.walk(d, followlinks=True):
            files.extend(os.path.join(root, n) for n in names if n.lower().endswith(_FONT_EXTS))
    kept = {}
    for n, p in enumerate(files):
        try:
            st = os.stat(p)
        except OSError:
            continue
        key = [int(st.st_mtime), st.st_size]
        ent = cache.get(p)
        faces = ent["faces"] if ent and ent.get("key") == key else _read_faces(p)
        kept[p] = {"key": key, "faces": faces}
        if progress and n % 6 == 0 and progress(n, len(files)) is False:
            break
    _save_font_cache(kept)
    for p in extra_font_files():
        kept[p] = {"key": None, "faces": _read_faces(p)}
    idx = {}
    for ent in kept.values():
        for face in ent["faces"]:
            for nm in face["names"]:
                idx.setdefault(nm.lower(), {"name": nm, "faces": []})["faces"].append(face)
    _font_index = idx
    return idx


def font_index():
    return _font_index if _font_index is not None else scan_fonts()


def font_families():
    return sorted(((e["name"], any(f["mono"] for f in e["faces"])) for e in font_index().values()),
                  key=lambda t: t[0].lower())


def _pick(faces, bold, italic):
    cands = [f for f in faces if bool(f["italic"]) == bool(italic)]
    if not cands:
        return None
    want = 700 if bold else 400
    return min(cands, key=lambda f: (abs(f["weight"] - want), f["variable"]))


def bundled_font():
    global _bundled
    if _bundled is None:
        _bundled = False
        if HAVE_FONTTOOLS and FONT_DIR:
            found = {}
            for style, fn in BUNDLED_FONT_FILES.items():
                path = os.path.join(FONT_DIR, fn)
                faces = _read_faces(path) if os.path.isfile(path) else []
                if faces:
                    face = dict(faces[0])
                    face["weight"], face["italic"] = (700 if style[0] else 400), bool(style[1])
                    found[style] = face
            if len(found) < 4 and os.path.isdir(FONT_DIR):
                for fn in sorted(os.listdir(FONT_DIR)):
                    path = os.path.join(FONT_DIR, fn)
                    if not fn.lower().endswith(_FONT_EXTS) or any(f["path"] == path for f in found.values()):
                        continue
                    for face in _read_faces(path):
                        style = (face["weight"] >= 600, bool(face["italic"]))
                        if style not in found:
                            found[style] = dict(face)
            if (False, False) in found:
                base, slots = found[(False, False)], {}
                for style in found:
                    slots[style] = (found[style], False, False)
                for bold, italic in BUNDLED_FONT_FILES:
                    if (bold, italic) in found:
                        continue
                    src = (found.get((bold, False)) if italic else None) or \
                          (found.get((False, italic)) if bold else None) or base
                    slots[(bold, italic)] = (src, bool(bold and not src["weight"] >= 600),
                                             bool(italic and not src["italic"]))
                _bundled = slots
    return _bundled or None


def bundled_family():
    slots = bundled_font()
    return slots[(False, False)][0]["names"][0] if slots else ""


def resolve_font(family):
    if not (family or "").strip():
        return bundled_font()
    ent = font_index().get((family or "").strip().lower())
    if not ent:
        return None
    faces = ent["faces"]
    base = _pick(faces, False, False) or min(faces, key=lambda f: abs(f["weight"] - 400))
    out = {}
    for bold in (False, True):
        for italic in (False, True):
            f = _pick(faces, bold, italic) or _pick(faces, bold, not italic) or base
            out[(bold, italic)] = (f, bool(bold and f["weight"] < 600), bool(italic and not f["italic"]))
    return out


class _Face:

    def __init__(self, face):
        self.info = face
        self.tt = _ttlib.TTFont(face["path"], fontNumber=face["index"])
        tt = self.tt
        fs = face["fstype"]
        if (fs & 0x0002) and not (fs & (0x0004 | 0x0008)):
            raise FontError(_S('CORE_TEXT', 'its_licence_does_not_allow_embedding_in'))
        if "CFF " in tt and hasattr(tt["CFF "].cff.topDictIndex[0], "ROS"):
            raise FontError(_S('CORE_TEXT', 'cid_keyed_cff_fonts_are_not_supported'))
        self.upem = tt["head"].unitsPerEm or 1000
        self.cmap = tt.getBestCmap()
        self.order = tt.getGlyphOrder()
        self.metrics = tt["hmtx"].metrics
        self._g = {n: i for i, n in enumerate(self.order)}
        self.used = {}
        self.missing = set()

    def gid(self, ch):
        cp = ord(ch)
        name = self.cmap.get(cp)
        if name is None and ch in "\u00a0\u2007\u202f\u3000":
            name = self.cmap.get(32)
        if name is None:
            self.missing.add(ch)
            return 0
        return self._g[name]

    def adv(self, gid):
        return self.metrics[self.order[gid]][0] / self.upem


def _sample_advs(face):
    advs = [face.adv(face.gid(ch)) for ch in _FIT_SAMPLE if ord(ch) in face.cmap]
    face.missing.clear()
    if len(advs) < len(_FIT_SAMPLE) // 2:
        advs = []
        for cp, name in list(face.cmap.items())[:400]:
            if cp < 0x21 or 0x300 <= cp <= 0x36F or name not in face._g:
                continue
            a = face.metrics[name][0] / face.upem
            if a > 0:
                advs.append(a)
    return [a for a in advs if a > 0]


def _fit_size(face):
    advs = _sample_advs(face)
    if not advs:
        return 12.0
    avg = sum(advs) / len(advs)
    return max(_FIT_MIN, min(_FIT_MAX, CW / avg)) if avg > 0 else 12.0


def font_fit(family):
    key = (family or "").strip().lower()
    if key in _fit_cache:
        return _fit_cache[key]
    res = None
    try:
        slots = resolve_font(family) if HAVE_FONTTOOLS else None
        if slots:
            fc = _Face(slots[(False, False)][0])
            if 105 in fc.cmap and 77 in fc.cmap:
                wi, wm = fc.adv(fc.gid("i")), fc.adv(fc.gid("M"))
                mono = abs(wi - wm) < 0.005
            else:
                advs = _sample_advs(fc)
                mono = bool(advs) and (max(advs) - min(advs)) < 0.005
            fc.missing.clear()
            info = slots[(False, False)][0]
            asc, desc = info.get("asc", 0.0), info.get("desc", 0.0)
            if asc + desc <= 0.05:
                asc, desc = 0.8, 0.2
            res = {"size": _fit_size(fc), "mono": mono, "asc": asc, "desc": desc,
                   "latin": bool(info.get("latin", True))}
    except Exception:
        res = None
    _fit_cache[key] = res
    return res


def font_status(family):
    if not family:
        return True, ""
    if not HAVE_FONTTOOLS:
        return False, _S('CORE_TEXT', 'install_the_fonttools_package_pip_install_fontto')
    slots = resolve_font(family)
    if not slots:
        return False, _S('CORE_TEXT', 'the_font_family_is_not_installed_on', family=family)
    try:
        _Face(slots[(False, False)][0])
    except FontError as ex:
        return False, _S('CORE_TEXT', 'this_font_cannot_be_used_in_pdfs', ex=ex)
    except Exception as ex:
        return False, _S('CORE_TEXT', 'this_font_could_not_be_read_ex', ex=ex)
    return True, ""


def _esc(s):
    return s.replace("\\", "\\\\").replace("(", "\\(").replace(")", "\\)")


def _rgb(colour):
    c = (colour or "").lstrip("#")
    try:
        r, g, b = (int(c[i:i + 2], 16) / 255 for i in (0, 2, 4))
    except ValueError:
        r = g = b = 0
    return f"{r:.3f} {g:.3f} {b:.3f}"


def _ps_name(s):
    return re.sub(r"[^A-Za-z0-9-]", "", s) or "Font"


class _PdfFonts:

    def __init__(self, family="", warnings=None, prefix="F"):
        self.prefix = prefix
        self.warnings = warnings if warnings is not None else []
        self.family = (family or "").strip()
        self.faces = {}
        self.images = _PdfImages()
        self.slots = None
        self.size = 12.0
        self.used = set()
        self.why = {}
        if self.family or bundled_font():
            try:
                self._open()
            except Exception as ex:
                self.slots = None
                self.warnings.append(_S('CORE_TEXT', 'the_font_v0_could_not_be_embedded', v0=self.family or 'Courier Kinowright', ex=ex))

    @property
    def custom(self):
        return self.slots is not None

    def _open(self):
        if not HAVE_FONTTOOLS:
            raise FontError(_S('CORE_TEXT', 'the_fonttools_package_is_not_installed'))
        found = resolve_font(self.family)
        if not found:
            raise FontError(_S('CORE_TEXT', 'not_installed_on_this_computer'))
        if not self.family:
            self.family = bundled_family()
        self.slots = {}
        base = None
        for style in ((False, False), (True, False), (False, True), (True, True)):
            face, fb, fi = found[style]
            fk = (face["path"], face["index"])
            try:
                if fk not in self.faces:
                    self.faces[fk] = _Face(face)
            except FontError as ex:
                if style == (False, False):
                    raise
                self.why[style] = str(ex)
                face, fb, fi = found[(False, False)]
                fk = (face["path"], face["index"])
                fb, fi = style[0], style[1]
            self.slots[style] = (self.faces[fk], fb, fi)
        self.size = _fit_size(self.slots[(False, False)][0])

    def width(self, text, bold=False, italic=False):
        if not self.custom:
            return len(text) * CW
        f = self.slots[(bool(bold), bool(italic))][0]
        return sum(f.adv(f.gid(ch)) for ch in text) * self.size

    def text(self, x, y, text, bold=False, italic=False, colour=None, tm=None):
        if text == "":
            return ""
        bold, italic = bool(bold), bool(italic)
        name = self.prefix + str(1 + bold + 2 * italic)
        mx = "{:.5f} {:.5f} {:.5f} {:.5f}".format(*tm) if tm else None
        if not self.custom:
            body = f"BT /{name} 12 Tf {mx or '1 0 0 1'} {x:.2f} {y:.2f} Tm ({_esc(text)}) Tj ET\n"
            return f"q {_rgb(colour)} rg {body}Q\n" if colour else body
        f, fake_b, fake_i = self.slots[(bold, italic)]
        gids = [f.gid(ch) for ch in text]
        for ch, g in zip(text, gids):
            f.used.setdefault(g, ord(ch))
        self.used.add((bold, italic))
        hexs = "".join(f"{g:04X}" for g in gids)
        slant = 0.2126 if fake_i else 0
        rgb = _rgb(colour)
        pre = f"q {rgb} rg " + (f"{rgb} RG {self.size * 0.03:.2f} w " if fake_b else "")
        body = (f"BT /{name} {self.size:.3f} Tf " + ("2 Tr " if fake_b else "")
                + f"{mx or f'1 0 {slant} 1'} {x:.2f} {y:.2f} Tm <{hexs}> Tj ET\n")
        return pre + body + "Q\n"

    def write_objects(self, add):
        res = {}
        if not self.custom:
            for i, base in enumerate(("Courier", "Courier-Bold", "Courier-Oblique", "Courier-BoldOblique")):
                res[f"{self.prefix}{i + 1}"] = add(f"<< /Type /Font /Subtype /Type1 /BaseFont /{base} "
                                       "/Encoding /WinAnsiEncoding >>".encode())
            return res
        done = {}
        for style in sorted(self.used, key=lambda s: (s[1], s[0])):
            face, fake_b, fake_i = self.slots[style]
            if fake_b or fake_i:
                nm = {(True, False): "Bold", (False, True): "Italic", (True, True): "Bold Italic"}.get(style, "")
                why = self.why.get(style) or _S('CORE_TEXT', 'no_matching_font_file_was_found')
                self.warnings.append(_S('CORE_TEXT', 'the_font_v0_has_no_usable_nm', v0=self.family, nm=nm, why=why, v3=nm.lower()))
            if id(face) not in done:
                done[id(face)] = self._write_face(face, style, add)
            res[self.prefix + str(1 + style[0] + 2 * style[1])] = done[id(face)]
        gone = set()
        for f in self.faces.values():
            gone |= f.missing
        if gone:
            shown = " ".join(sorted(gone))[:40]
            self.warnings.append(_S('CORE_TEXT', 'the_font_v0_has_no_glyph_for', v0=self.family, shown=shown))
        return res

    def _write_face(self, f, style, add):
        tt, em = f.tt, f.upem
        gids = sorted(set(f.used) | {0})

        def w1000(g):
            return int(round(f.metrics[f.order[g]][0] * 1000.0 / em))
        widths = " ".join(f"{g} [{w1000(g)}]" for g in gids)
        cff = tt.sfntVersion == "OTTO"
        os2 = tt["OS/2"] if "OS/2" in tt else None
        hhea, head, post = tt["hhea"], tt["head"], tt["post"] if "post" in tt else None

        def sc1000(v):
            return int(round(v * 1000.0 / em))
        asc = sc1000(getattr(os2, "sTypoAscender", 0) or hhea.ascent)
        desc = sc1000(getattr(os2, "sTypoDescender", 0) or hhea.descent)
        cap = sc1000(getattr(os2, "sCapHeight", 0) or 0.7 * (asc))
        bbox = [sc1000(head.xMin), sc1000(head.yMin), sc1000(head.xMax), sc1000(head.yMax)]
        angle = float(getattr(post, "italicAngle", 0) or 0)
        flags = 32 | (1 if f.info["mono"] else 0) | (64 if f.info["italic"] else 0)
        stem = 140 if f.info["weight"] >= 600 else 80

        if f.info["fstype"] & 0x0100:
            subset = False
        else:
            subset = True
        if subset:
            opts = _subset.Options()
            opts.retain_gids = True
            opts.layout_features = []
            opts.layout_closure = False
            opts.glyph_names = False
            opts.notdef_outline = True
            opts.name_IDs = [1, 2, 4, 6]
            opts.drop_tables = list(opts.drop_tables) + [
                "GSUB", "GPOS", "GDEF", "BASE", "JSTF", "MATH", "kern", "COLR", "CPAL", "SVG ",
                "sbix", "CBDT", "CBLC", "fvar", "gvar", "avar", "STAT", "HVAR", "MVAR", "VVAR",
                "morx", "mort", "feat", "trak", "DSIG", "vhea", "vmtx"]
            ss = _subset.Subsetter(opts)
            ss.populate(gids=gids)
            ss.subset(tt)
        buf = io.BytesIO()
        tt.save(buf)
        raw = buf.getvalue()
        comp = zlib.compress(raw, 9)
        tag = "".join(chr(65 + b % 26) for b in hashlib.md5(
            (f.info["path"] + str(f.info["index"]) + "".join(map(str, gids))).encode()).digest()[:6])
        psname = tag + "+" + _ps_name(tt["name"].getDebugName(6) or self.family)

        if cff:
            ff = add((f"<< /Subtype /OpenType /Filter /FlateDecode /Length {len(comp)} >>\nstream\n").encode()
                     + comp + b"\nendstream")
            ffkey = f"/FontFile3 {ff} 0 R"
        else:
            ff = add((f"<< /Length1 {len(raw)} /Filter /FlateDecode /Length {len(comp)} >>\nstream\n").encode()
                     + comp + b"\nendstream")
            ffkey = f"/FontFile2 {ff} 0 R"
        desc_id = add((f"<< /Type /FontDescriptor /FontName /{psname} /Flags {flags} "
                       f"/FontBBox [{bbox[0]} {bbox[1]} {bbox[2]} {bbox[3]}] /ItalicAngle {angle:g} "
                       f"/Ascent {asc} /Descent {desc} /CapHeight {cap} /StemV {stem} {ffkey} >>").encode())
        cid_id = add((f"<< /Type /Font /Subtype /{'CIDFontType0' if cff else 'CIDFontType2'} /BaseFont /{psname} "
                      "/CIDSystemInfo << /Registry (Adobe) /Ordering (Identity) /Supplement 0 >> "
                      f"/FontDescriptor {desc_id} 0 R /DW 1000 /W [{widths}]"
                      + ("" if cff else " /CIDToGIDMap /Identity") + " >>").encode())
        rows = []
        for g in gids:
            cp = f.used.get(g)
            if cp is not None and 0 <= cp <= 0x10FFFF and not 0xD800 <= cp <= 0xDFFF:
                rows.append(f"<{g:04X}> <{chr(cp).encode('utf-16-be').hex().upper()}>")
        chunks = ["%d beginbfchar\n%s\nendbfchar" % (len(rows[i:i + 100]), "\n".join(rows[i:i + 100]))
                  for i in range(0, len(rows), 100)]
        cmap = ("/CIDInit /ProcSet findresource begin\n12 dict begin\nbegincmap\n"
                "/CIDSystemInfo << /Registry (Adobe) /Ordering (UCS) /Supplement 0 >> def\n"
                "/CMapName /Adobe-Identity-UCS def\n/CMapType 2 def\n"
                "1 begincodespacerange\n<0000> <FFFF>\nendcodespacerange\n"
                + "\n".join(chunks) + "\nendcmap\nCMapName currentdict /CMap defineresource pop\nend\nend\n").encode()
        tu_id = add(f"<< /Length {len(cmap)} >>\nstream\n".encode() + cmap + b"\nendstream")
        return add((f"<< /Type /Font /Subtype /Type0 /BaseFont /{psname} /Encoding /Identity-H "
                    f"/DescendantFonts [{cid_id} 0 R] /ToUnicode {tu_id} 0 R >>").encode())


def _styled_text(F, x, y, text, fmt=(), base_bold=False):
    if not fmt_active(fmt, len(text)):
        return F.text(x, y, text, base_bold, False)
    back, front, i, x0 = [], [], 0, x
    while i < len(text):
        st = tuple(fmt[i])
        j = i
        while j < len(text) and tuple(fmt[j]) == st:
            j += 1
        flags, fg, bg = st
        bold, italic = base_bold or bool(flags & 1), bool(flags & 2)
        x1 = x0 + F.width(text[i:j], bold, italic)
        if bg:
            back.append(f"q {_rgb(bg)} rg {x0:.2f} {y - 2.6:.2f} {x1 - x0:.2f} 11.6 re f Q\n")
        front.append(F.text(x0, y, text[i:j], bold, italic, fg or None))
        if flags & (4 | STRIKE):
            line_rgb = _rgb(fg) if fg else "0 0 0"
            if flags & 4:
                yu = y - 1.6
                front.append(f"q {line_rgb} RG 0.6 w {x0:.2f} {yu:.2f} m {x1:.2f} {yu:.2f} l S Q\n")
            if flags & STRIKE:
                ys = y + 3.4
                front.append(f"q {line_rgb} RG 0.6 w {x0:.2f} {ys:.2f} m {x1:.2f} {ys:.2f} l S Q\n")
        x0 = x1
        i = j
    return "".join(back + front)


def _row_y(row):
    return PAGE_H - 72 - 9 - 12 * row


def _av_pdf_grid(F, rows):
    l, m, r = (e * CW for e in av_edges())
    out = ["q 0.6 w 0 G\n"]
    for k, (t, b, head) in enumerate(av_grid(rows)):
        yt, yb = PAGE_H - 72 - 12 * t, PAGE_H - 72 - 12 * b
        if head:
            out.append(f"q 0.90 g {l:.2f} {yb:.2f} {r - l:.2f} {yt - yb:.2f} re f Q\n")
        out.append(f"{l:.2f} {yb:.2f} {r - l:.2f} {yt - yb:.2f} re S\n{m:.2f} {yb:.2f} m {m:.2f} {yt:.2f} l S\n")
        if head:
            for x0, x1, title in ((l, m, AV_TITLES[0]), (m, r, AV_TITLES[1])):
                out.append(F.text((x0 + x1) / 2 - F.width(title, True) / 2, _row_y(0), title, True))
    out.append("Q\n")
    return "".join(out)


IMG_MAX_PX = 1400
ROW_PT = 12.0


def make_image_record(w, h, rgb, alpha=None, name=""):
    rec = {"w": int(w), "h": int(h), "name": str(name or "")[:120],
           "rgb": base64.b64encode(zlib.compress(bytes(rgb), 6)).decode("ascii"), "alpha": ""}
    if alpha and any(a != 255 for a in alpha):
        rec["alpha"] = base64.b64encode(zlib.compress(bytes(alpha), 6)).decode("ascii")
    return rec


def image_raw(rec):
    rgb = zlib.decompress(base64.b64decode(rec["rgb"]))
    alpha = zlib.decompress(base64.b64decode(rec["alpha"])) if rec.get("alpha") else None
    return int(rec["w"]), int(rec["h"]), rgb, alpha


def add_image(meta, rec):
    pool = meta.get("images")
    if not isinstance(pool, dict):
        pool = meta["images"] = {}
    key = hashlib.md5((rec["rgb"] + rec.get("alpha", "")).encode("ascii")).hexdigest()[:12]
    pool.setdefault(key, rec)
    return key


def used_image_ids(elements, meta):
    ids = {e.img.get("id") for e in elements if e.kind == IMAGE and isinstance(e.img, dict)}
    ids |= {it.get("id") for it in (meta.get("title_images") or []) if isinstance(it, dict)}
    return ids


def image_box(el):
    col, width, _b, align = LAYOUT[IMAGE]
    area = width * CW
    img = el.img if isinstance(el.img, dict) else {}
    try:
        ar = max(0.02, min(50.0, float(img.get("ar", 0.75))))
        w = float(img.get("w_in", 3.0)) * 72.0
    except (TypeError, ValueError):
        ar, w = 0.75, 216.0
    w = max(18.0, min(w, area))
    h = w * ar
    cap = max(1, LINES_PER_PAGE - 2) * ROW_PT
    if h > cap:
        h = cap
        w = h / ar
    rows = max(1, int(math.ceil(h / ROW_PT - 1e-6)))
    a = el.align if el.align in ("left", "center", "right") else (align if align in ("left", "center", "right") else "center")
    x = col * CW + (0.0 if a == "left" else (area - w) / 2.0 if a == "center" else area - w)
    return x, w, h, rows


class _PdfImages:

    def __init__(self):
        self.recs = {}

    def use(self, key, rec):
        name = "Im" + re.sub(r"[^A-Za-z0-9]", "", str(key))
        self.recs[name] = rec
        return name

    def write_objects(self, add):
        res = {}
        for name, rec in self.recs.items():
            w, h = int(rec["w"]), int(rec["h"])
            smask = ""
            if rec.get("alpha"):
                a = base64.b64decode(rec["alpha"])
                aid = add((f"<< /Type /XObject /Subtype /Image /Width {w} /Height {h} /ColorSpace /DeviceGray "
                           f"/BitsPerComponent 8 /Filter /FlateDecode /Length {len(a)} >>\nstream\n").encode()
                          + a + b"\nendstream")
                smask = _S('CORE_TEXT', 'smask_aid_0_r', aid=aid)
            d = base64.b64decode(rec["rgb"])
            res[name] = add((f"<< /Type /XObject /Subtype /Image /Width {w} /Height {h} /ColorSpace /DeviceRGB "
                             f"/BitsPerComponent 8 /Filter /FlateDecode /Length {len(d)}{smask} >>\nstream\n").encode()
                            + d + b"\nendstream")
        return res


def _image_draw(F, name, x, y_top, w, h):
    return f"q {w:.2f} 0 0 {h:.2f} {x:.2f} {PAGE_H - y_top - h:.2f} cm /{name} Do Q\n"


SERIES_FIELDS = ("episode_title", "season_episode", "network", "production_company", "production_no")
TITLE_FIELDS = ("title", "written_by", "author", "based_on", "contact", "copyright", "draft_date") + SERIES_FIELDS
TITLE_META_KEYS = TITLE_FIELDS + ("title_style", "title_images")
TITLE_SINGLE = ("written_by", "draft_date", "season_episode", "production_no")
TITLE_HINTS = {"title": "UNTITLED", "written_by": _S('CORE_TEXT', 'written_by'), "author": "Author",
               "based_on": _S('CORE_TEXT', 'based_on_source'), "contact": "Contact", "copyright": "Copyright",
               "draft_date": _S('CORE_TEXT', 'draft_date'), "episode_title": _S('CORE_TEXT', 'episode_title'),
               "season_episode": _S('CORE_TEXT', 'season_1_episode_1'), "network": _S('CORE_TEXT', 'network_platform'),
               "production_company": _S('CORE_TEXT', 'production_company'), "production_no": _S('CORE_TEXT', 'production')}
TITLE_STYLES = [("film", _S('CORE_TEXT', 'feature_single_script')), ("series", _S('CORE_TEXT', 'tv_series_episode'))]
_FILM_ORDER = ("title", "written_by", "author", "based_on", "contact", "copyright", "draft_date")
_SERIES_ORDER = ("title", "season_episode", "episode_title", "written_by", "author", "based_on",
                 "network", "production_company", "contact", "copyright", "production_no", "draft_date")
TITLE_IMAGE_SLOTS = [("top", _S('CORE_TEXT', 'top_centred_above_the_title')), ("bottom_left", _S('CORE_TEXT', 'bottom_left')),
                     ("bottom_center", _S('CORE_TEXT', 'bottom_centre')), ("bottom_right", _S('CORE_TEXT', 'bottom_right'))]
SEASON_EPISODE_FORMATS = [_S('CORE_TEXT', 'season_s_episode_e'), _S('CORE_TEXT', 'season_s_episode_e_2'), "S{s:02d}E{e:02d}",
                          "{s}x{e:02d}", _S('CORE_TEXT', 'episode_s_e_02d'), _S('CORE_TEXT', 'episode_e')]


def title_style(meta):
    return "series" if (meta or {}).get("title_style") == "series" else "film"


def title_visible(meta):
    return _SERIES_ORDER if title_style(meta) == "series" else _FILM_ORDER


def title_hint(meta, field):
    if field == "title" and title_style(meta) == "series":
        return _S('CORE_TEXT', 'series_title')
    return TITLE_HINTS[field]


def season_episode_text(fmt_index, season, episode):
    try:
        return SEASON_EPISODE_FORMATS[fmt_index].format(s=int(season), e=int(episode))
    except (IndexError, ValueError, KeyError):
        return ""
TITLE_CENTER_WRAP = 50
TITLE_LEFT_WRAP = 42
TITLE_LEFT_X = 108.0
TITLE_RIGHT_X = 540.0
TITLE_FIRST_BASE = 72 + 9 + 12 * 16
TITLE_BOTTOM_BASE = 792 - 150
TITLE_CENTER_LIMIT = 618
TITLE_PAGE_LIMIT = 756


@dataclass
class TLine:
    field: str
    text: str
    start: int
    align: str
    base: float
    bold: bool = False
    hint: str = ""
    dim: bool = False


def wrap_spans(text, width):
    spans = []
    n = len(text)
    pos = 0
    while True:
        nl = text.find("\n", pos)
        end = n if nl < 0 else nl
        a = pos
        if a == end:
            spans.append((a, a))
        while a < end:
            if end - a <= width:
                spans.append((a, end))
                break
            cut = text.rfind(" ", a, a + width + 1)
            if cut > a:
                spans.append((a, cut))
                a = cut + 1
                while a < end and text[a] == " ":
                    a += 1
            else:
                spans.append((a, a + width))
                a += width
        if nl < 0:
            break
        pos = nl + 1
    return spans


def title_display(field, text):
    if field == "title":
        up = text.upper()
        if len(up) == len(text):
            return up
    return text


def _tl_block(out, meta, field, align, base, width, bold=False, ghosts=False, dim=False):
    text = title_display(field, meta.get(field) or "")
    for a, e in wrap_spans(text, 10 ** 6 if field in TITLE_SINGLE else width):
        hint = title_hint(meta, field) if (ghosts and not text) else ""
        out.append(TLine(field, text[a:e], a, align, base, bold, hint, dim and bool(text)))
        base += 12
    return base


def title_images_layout(meta):
    imgs = (meta or {}).get("images") or {}
    groups = {k: [] for k, _l in TITLE_IMAGE_SLOTS}
    for it in (meta or {}).get("title_images") or []:
        if not isinstance(it, dict):
            continue
        rec, slot = imgs.get(it.get("id")), it.get("slot")
        if not rec or slot not in groups:
            continue
        try:
            w = float(it.get("w_in", 2.0)) * 72.0
        except (TypeError, ValueError):
            w = 144.0
        ar = int(rec["h"]) / float(int(rec["w"]) or 1)
        w = max(18.0, min(w, TITLE_RIGHT_X - TITLE_LEFT_X))
        h = w * ar
        cap = 150.0 if slot == "top" else 90.0
        if h > cap:
            h = cap
            w = h / ar
        groups[slot].append((it["id"], w, h))
    out, gap = [], 18.0
    for slot, items in groups.items():
        if not items:
            continue
        total = sum(w for _i, w, _h in items) + gap * (len(items) - 1)
        if slot.endswith("left"):
            x = TITLE_LEFT_X
        elif slot.endswith("right"):
            x = TITLE_RIGHT_X - total
        else:
            x = (PAGE_W - total) / 2.0
        for key, w, h in items:
            out.append({"id": key, "slot": slot, "x": x, "y": 72.0 if slot == "top" else PAGE_H - 36.0 - h,
                        "w": w, "h": h})
            x += w + gap
    return out


def _title_bands(meta):
    top = bot = 0.0
    for im in title_images_layout(meta):
        if im["slot"] == "top":
            top = max(top, im["h"])
        else:
            bot = max(bot, im["h"])
    return top, bot


def title_layout(meta, ghosts=False):
    series = title_style(meta) == "series"
    top_h, bot_h = _title_bands(meta)
    out = []
    b = float(TITLE_FIRST_BASE) - (48.0 if series else 0.0)
    if top_h:
        b = max(b, 72.0 + top_h + 36.0)
    if (meta.get("title") or "") or ghosts:
        b = _tl_block(out, meta, "title", "center", b, TITLE_CENTER_WRAP, True, ghosts)
    else:
        out.append(TLine("title", "UNTITLED", 0, "center", b, True))
        b += 12
    if series:
        if meta.get("season_episode") or ghosts:
            b += 12
            b = _tl_block(out, meta, "season_episode", "center", b, 10 ** 6, ghosts=ghosts)
        if meta.get("episode_title") or ghosts:
            b += 12
            b = _tl_block(out, meta, "episode_title", "center", b, TITLE_CENTER_WRAP, ghosts=ghosts)
    b += 24
    has_author = bool(meta.get("author"))
    if has_author or ghosts:
        b = _tl_block(out, meta, "written_by", "center", b, 10 ** 6, ghosts=ghosts, dim=not has_author)
        b += 24
        b = _tl_block(out, meta, "author", "center", b, TITLE_CENTER_WRAP, ghosts=ghosts)
    if meta.get("based_on") or ghosts:
        b += 24
        b = _tl_block(out, meta, "based_on", "center", b, TITLE_CENTER_WRAP, ghosts=ghosts)
    if series:
        for f in ("network", "production_company"):
            if meta.get(f) or ghosts:
                b += 24 if f == "network" else 12
                b = _tl_block(out, meta, f, "center", b, TITLE_CENTER_WRAP, ghosts=ghosts)
    cb = float(TITLE_BOTTOM_BASE) - ((bot_h + 12.0) if bot_h else 0.0)
    nb = _tl_block(out, meta, "contact", "left", cb, TITLE_LEFT_WRAP, ghosts=ghosts)
    nb += 12
    if meta.get("copyright") or ghosts:
        _tl_block(out, meta, "copyright", "left", nb, TITLE_LEFT_WRAP, ghosts=ghosts)
    rb = cb
    if series and (meta.get("production_no") or ghosts):
        rb = _tl_block(out, meta, "production_no", "right", rb, 10 ** 6, ghosts=ghosts)
    if meta.get("draft_date") or ghosts:
        _tl_block(out, meta, "draft_date", "right", rb, 10 ** 6, ghosts=ghosts)
    return out


def title_fits(meta):
    _top, bot = _title_bands(meta)
    shift = (bot + 12.0) if bot else 0.0
    for ln in title_layout(meta, ghosts=True):
        if ln.base > (TITLE_CENTER_LIMIT if ln.align == "center" else TITLE_PAGE_LIMIT) - shift:
            return False
    return True


def _title_stream(meta, F):
    s = []
    for im in title_images_layout(meta):
        rec = (meta.get("images") or {}).get(im["id"])
        if rec:
            s.append(_image_draw(F, F.images.use(im["id"], rec), im["x"], im["y"], im["w"], im["h"]))
    for ln in title_layout(meta):
        t = ln.text.rstrip()
        if not t.strip():
            continue
        w = F.width(t, ln.bold)
        if ln.align == "center":
            x = (PAGE_W - w) / 2
        elif ln.align == "right":
            x = TITLE_RIGHT_X - w
        else:
            x = TITLE_LEFT_X
        s.append(F.text(x, PAGE_H - ln.base, t, ln.bold))
    return "".join(s)


def _pdf_text(s):
    s = " ".join(str(s).split())
    if all(32 <= ord(ch) < 127 for ch in s):
        return "(" + _esc(s) + ")"
    return "<" + b"\xfe\xff".hex() + s.encode("utf-16-be").hex() + ">"


def _info_dict(meta) -> bytes:
    title = (meta.get("pdf_title") or meta.get("title") or "").strip()
    author = (meta.get("pdf_author") or meta.get("author") or "").strip()
    fields = [("Title", title), ("Author", author),
              ("Subject", (meta.get("pdf_subject") or "").strip()),
              ("Keywords", (meta.get("pdf_keywords") or "").strip())]
    parts = [f"/{k} {_pdf_text(v)}" for k, v in fields if v]
    parts.append(f"/Creator {_pdf_text(PDF_APP)} /Producer {_pdf_text(PDF_PRODUCER)}")
    parts.append("/CreationDate (D:" + datetime.datetime.now().strftime("%Y%m%d%H%M%S") + ")")
    return ("<< " + " ".join(parts) + " >>").encode("ascii")


WM_PAGES = [("all", _S('CORE_TEXT', 'every_page_including_the_title_page')), ("script", _S('CORE_TEXT', 'script_pages_only')),
            ("first", _S('CORE_TEXT', 'first_page_only'))]
WM_LAYERS = [("behind", _S('CORE_TEXT', 'behind_the_text')), ("over", _S('CORE_TEXT', 'on_top_of_the_text'))]


def watermark_settings(w):
    if not isinstance(w, dict):
        return None
    text = " ".join(str(w.get("text") or "").split())[:60]
    if not text:
        return None
    col = str(w.get("color") or "#808080")
    if not re.fullmatch(r"#[0-9A-Fa-f]{6}", col):
        col = "#808080"
    try:
        op = float(w.get("opacity", 0.25))
    except (TypeError, ValueError):
        op = 0.25
    try:
        ang = float(w.get("angle", 45))
    except (TypeError, ValueError):
        ang = 45.0
    try:
        size = float(w.get("size", 0) or 0)
    except (TypeError, ValueError):
        size = 0.0
    fnt = w.get("font")
    fnt = None if fnt is None else str(fnt).strip()
    return {"text": text, "font": fnt, "color": col, "opacity": max(0.05, min(1.0, op)),
            "angle": max(-90.0, min(90.0, ang)), "size": max(0.0, min(500.0, size)),
            "bold": bool(w.get("bold", True)),
            "pages": w.get("pages") if w.get("pages") in ("all", "script", "first") else "all",
            "layer": w.get("layer") if w.get("layer") in ("behind", "over") else "behind"}


def parse_page_range(spec, total):
    out = set()
    for part in re.split(r"[,;\s]+", (spec or "").strip()):
        if not part:
            continue
        m = re.fullmatch(r"(\d*)-(\d*)", part)
        if m and (m.group(1) or m.group(2)):
            a = int(m.group(1)) if m.group(1) else 1
            b = int(m.group(2)) if m.group(2) else total
            if a > b:
                a, b = b, a
            out.update(range(max(1, a), min(total, b) + 1))
        elif part.isdigit():
            if 1 <= int(part) <= total:
                out.add(int(part))
        else:
            raise ValueError(_S('CORE_TEXT', 'cannot_read_part_as_a_page_range', part=part))
    return sorted(out)


def _watermark_stream(F, wm):
    text, ang = wm["text"], math.radians(wm["angle"])
    base = F.size if F.custom else 12.0
    unit = max(0.01, F.width(text, wm["bold"], False) / base)
    size = wm["size"]
    if not size:
        c, sn = abs(math.cos(ang)), abs(math.sin(ang))
        run = min(PAGE_W / c if c > 1e-6 else 1e9, PAGE_H / sn if sn > 1e-6 else 1e9)
        size = max(14.0, min(0.78 * run / unit, 0.3 * PAGE_W))
    s = size / base
    w2 = F.width(text, wm["bold"], False) * s / 2.0
    v = 0.34 * size
    cx, cy = PAGE_W / 2.0, PAGE_H / 2.0
    x0 = cx - (w2 * math.cos(ang) - v * math.sin(ang))
    y0 = cy - (w2 * math.sin(ang) + v * math.cos(ang))
    tm = (s * math.cos(ang), s * math.sin(ang), -s * math.sin(ang), s * math.cos(ang))
    return "q /GSw gs " + F.text(x0, y0, text, wm["bold"], False, wm["color"], tm=tm) + "Q\n"


def build_pdf(elements, meta, title_page=True, warnings=None, rev_mode=None,
              watermark=None, security=None, pages=None, revised_only=False,
              reports=None, reports_only=False, duplex=False) -> bytes:
    set_page(meta)
    F = _PdfFonts(meta.get("font_family", ""), warnings)
    lay = paginate(elements, meta=meta, include_empty=True)
    extra_fonts = []

    def own_fonts(family, prefix):
        if family is None or str(family).strip() == (meta.get("font_family") or "").strip():
            return F
        X = _PdfFonts(str(family), warnings, prefix)
        X.images = F.images
        extra_fonts.append(X)
        return X
    Ft = own_fonts(meta.get("title_font_family"), "T")
    while len(lay.pages) > 1 and all(not ln.text.strip() for ln in lay.pages[-1]):
        lay.pages.pop()
        lay.page_labels.pop()

    mode = rev_mode or meta.get("rev_export") or "tint"
    if mode not in ("tint", "stars", "color", "tintcolor"):
        mode = "tint"
    tint_pages = mode in ("tint", "tintcolor")
    ink_revisions = mode in ("color", "tintcolor")
    wm = watermark_settings(meta.get("watermark")) if watermark is None else \
        (watermark_settings(watermark) if watermark else None)
    Fw = own_fonts(wm["font"], "W") if wm else F
    total = len(lay.pages)
    chosen = list(range(total))
    reports = [k for k in (reports or []) if k in dict(REPORT_KINDS)]
    if reports_only:
        chosen, title_page = [], False
    if pages and str(pages).strip():
        chosen = [n - 1 for n in parse_page_range(pages, total)]
    if revised_only:
        chosen = [i for i in chosen if max([ln.rev for ln in lay.pages[i]] or [0]) > 0]
    if not chosen and not (reports_only and reports):
        raise ValueError(_S('CORE_TEXT', 'there_are_no_pages_to_print_with'))
    filtered = bool(pages and str(pages).strip()) or revised_only

    streams = []
    first_out = True

    def wm_here(is_title, is_first):
        if not wm:
            return False
        if wm["pages"] == "script":
            return not is_title
        if wm["pages"] == "first":
            return is_first
        return True

    if (title_page and not filtered
            and (any(meta.get(k) for k in ("title", "author", "contact", "draft_date", "copyright", "based_on")
                     + SERIES_FIELDS) or title_images_layout(meta))):
        ts = _title_stream(meta, Ft)
        if wm_here(True, True):
            ts = (_watermark_stream(Fw, wm) + ts) if wm["layer"] == "behind" else (ts + _watermark_stream(Fw, wm))
        streams.append(ts)
        if duplex:
            streams.append("\n")
        first_out = False
    if reports:
        streams.extend(report_streams(F, reports, elements, meta,
                                      wm if (wm and wm["pages"] in ("all", "script")) else None, wm_F=Fw))
        if duplex and chosen and len(streams) % 2 == 1:
            streams.append("\n")
    left_on, right_on = number_sides(meta)
    star_x = rev_star_col(meta) * CW
    mc = margin_cols()
    header = meta.get("header", "")
    footer = meta.get("footer", "")
    for i in chosen:
        pg = lay.pages[i]
        s = []
        wm_base = 0
        hy = PAGE_H - 43
        fy = 36
        page_rev = max([ln.rev for ln in pg] or [0])
        if page_rev and tint_pages:
            s.append(f"q {_rgb(rev_tint(page_rev))} rg 0 0 {PAGE_W:.2f} {PAGE_H:.2f} re f Q\n")
        put_wm = wm_here(False, first_out)
        if put_wm and wm["layer"] == "behind":
            s.append(_watermark_stream(Fw, wm))
        wm_base = len(s)
        first_out = False
        pn = f"{page_number(meta, i + 1, lay)}." if show_page_no(meta, i + 1) else ""
        if pn:
            s.append(F.text(mc["page_no"] * CW - F.width(pn), hy, pn))
        if header:
            hx1 = mc["page_no"] * CW - ((F.width(pn) + 2 * CW) if pn else 0)
            for hx, ht in margin_place(format_margin_text(header, i + 1, meta, len(lay.pages), page_rev, lay.page_labels[i]),
                                       mc["left"] * CW, hx1, F.width, (mc["left"] + mc["page_no"]) * CW / 2.0):
                if ht.strip():
                    s.append(F.text(hx, hy, ht.strip()))
        if page_rev:
            tag = f"{rev_name(page_rev)} Revisions"
            s.append(F.text(mc["left"] * CW, hy - 12, tag))
        if footer:
            for fx, ft in margin_place(format_margin_text(footer, i + 1, meta, len(lay.pages), page_rev, lay.page_labels[i]),
                                       mc["left"] * CW, mc["page_no"] * CW, F.width):
                if ft.strip():
                    s.append(F.text(fx, fy, ft.strip()))
        if lay.av:
            s.append(_av_pdf_grid(F, lay.tables[i] if i < len(lay.tables) else []))
        for ln in pg:
            y = _row_y(ln.row)
            if ln.text:
                if ink_revisions and ln.rev:
                    ln.fmt = revised_fmt(ln)
                jt, jf = ln.justified()
                s.append(_styled_text(F, ln.col * CW, y, jt, jf, ln.bold))
            if ln.num is not None:
                if left_on:
                    s.append(F.text(mc["num_left"] * CW - F.width(ln.num), y, ln.num))
                if right_on:
                    s.append(F.text(mc["num_right"] * CW, y, ln.num))
            if ln.rev:
                s.append(F.text(star_x, y, "*", colour=rev_ink(ln.rev) if ink_revisions else None))
            if ln.src is not None and ln.sub == 0 and not ln.omit and elements[ln.src].kind == IMAGE:
                el = elements[ln.src]
                rec = (meta.get("images") or {}).get((el.img or {}).get("id")) if isinstance(el.img, dict) else None
                if rec:
                    bx, bw, bh, _rows = image_box(el)
                    s.append(_image_draw(F, F.images.use(el.img["id"], rec), bx, 72.0 + ROW_PT * ln.row, bw, bh))
        if duplex:
            if len(streams) % 2 == 1:
                dx = (PAGE_W - PAGE_RIGHT * CW) - PAGE_LEFT * CW
                s[wm_base:] = [f"q 1 0 0 1 {dx:.2f} 0 cm\n"] + s[wm_base:] + ["Q\n"]
        if put_wm and wm["layer"] == "over":
            s.append(_watermark_stream(Fw, wm))
        streams.append("".join(s))
    if duplex and len(streams) % 2 == 1:
        streams.append("\n")
    return _finish_pdf(streams, F, meta, gstates={"GSw": wm["opacity"]} if wm else None, security=security,
                       extra_fonts=extra_fonts)


try:
    from cryptography.hazmat.primitives.ciphers import Cipher as _Cipher, algorithms as _algs, modes as _modes
    HAVE_CRYPTOGRAPHY = True
except Exception:
    _Cipher = _algs = _modes = None
    HAVE_CRYPTOGRAPHY = False

_AES = {}


def _aes_tables():
    if _AES:
        return _AES
    sbox = [0] * 256
    p = q = 1
    while True:
        p = (p ^ ((p << 1) & 0xFF) ^ (0x1B if p & 0x80 else 0)) & 0xFF
        q = (q ^ (q << 1)) & 0xFF
        q = (q ^ (q << 2)) & 0xFF
        q = (q ^ (q << 4)) & 0xFF
        if q & 0x80:
            q ^= 0x09
        rot = lambda v, n: ((v << n) | (v >> (8 - n))) & 0xFF
        sbox[p] = (q ^ rot(q, 1) ^ rot(q, 2) ^ rot(q, 3) ^ rot(q, 4) ^ 0x63) & 0xFF
        if p == 1:
            break
    sbox[0] = 0x63
    _AES["sbox"] = sbox
    _AES["m2"] = [((b << 1) ^ (0x1B if b & 0x80 else 0)) & 0xFF for b in range(256)]
    _AES["m3"] = [_AES["m2"][b] ^ b for b in range(256)]
    return _AES


class _PureAes:

    def __init__(self, key):
        t = _aes_tables()
        self.sbox, self.m2, self.m3 = t["sbox"], t["m2"], t["m3"]
        nk = len(key) // 4
        nr = nk + 6
        w = [list(key[4 * i:4 * i + 4]) for i in range(nk)]
        rcon = 1
        for i in range(nk, 4 * (nr + 1)):
            tmp = list(w[i - 1])
            if i % nk == 0:
                tmp = [self.sbox[b] for b in tmp[1:] + tmp[:1]]
                tmp[0] ^= rcon
                rcon = self.m2[rcon]
            elif nk > 6 and i % nk == 4:
                tmp = [self.sbox[b] for b in tmp]
            w.append([a ^ b for a, b in zip(w[i - nk], tmp)])
        self.rk = [sum(w[4 * r:4 * r + 4], []) for r in range(nr + 1)]

    def block(self, data):
        sb, m2, m3, rk = self.sbox, self.m2, self.m3, self.rk
        s = [b ^ k for b, k in zip(data, rk[0])]
        last = len(rk) - 1
        for r in range(1, last + 1):
            s = [sb[b] for b in s]
            s = [s[((c + row) % 4) * 4 + row] for c in range(4) for row in range(4)]
            if r != last:
                o = []
                for c in range(4):
                    a0, a1, a2, a3 = s[4 * c:4 * c + 4]
                    o += [m2[a0] ^ m3[a1] ^ a2 ^ a3, a0 ^ m2[a1] ^ m3[a2] ^ a3,
                          a0 ^ a1 ^ m2[a2] ^ m3[a3], m3[a0] ^ a1 ^ a2 ^ m2[a3]]
                s = o
            s = [b ^ k for b, k in zip(s, rk[r])]
        return bytes(s)


def aes_cbc_encrypt(key, iv, data):
    if HAVE_CRYPTOGRAPHY:
        e = _Cipher(_algs.AES(bytes(key)), _modes.CBC(bytes(iv))).encryptor()
        return e.update(bytes(data)) + e.finalize()
    a, prev, out = _PureAes(key), bytes(iv), bytearray()
    for i in range(0, len(data), 16):
        prev = a.block(bytes(x ^ y for x, y in zip(data[i:i + 16], prev)))
        out += prev
    return bytes(out)


def aes_ecb_encrypt(key, data):
    if HAVE_CRYPTOGRAPHY:
        e = _Cipher(_algs.AES(bytes(key)), _modes.ECB()).encryptor()
        return e.update(bytes(data)) + e.finalize()
    a = _PureAes(key)
    return b"".join(a.block(bytes(data[i:i + 16])) for i in range(0, len(data), 16))


def aes_ctr(key, nonce, data):
    if HAVE_CRYPTOGRAPHY:
        e = _Cipher(_algs.AES(bytes(key)), _modes.CTR(bytes(nonce))).encryptor()
        return e.update(bytes(data)) + e.finalize()
    a, ctr, out = _PureAes(key), int.from_bytes(nonce, "big"), bytearray()
    for i in range(0, len(data), 16):
        ks = a.block(((ctr + i // 16) % (1 << 128)).to_bytes(16, "big"))
        out += bytes(x ^ y for x, y in zip(data[i:i + 16], ks))
    return bytes(out)


def _rc4(key, data):
    S = list(range(256))
    j = 0
    kl = len(key)
    for i in range(256):
        j = (j + S[i] + key[i % kl]) & 255
        S[i], S[j] = S[j], S[i]
    out = bytearray(len(data))
    i = j = 0
    for n, b in enumerate(data):
        i = (i + 1) & 255
        j = (j + S[i]) & 255
        S[i], S[j] = S[j], S[i]
        out[n] = b ^ S[(S[i] + S[j]) & 255]
    return bytes(out)


_PW_PAD = bytes.fromhex("28BF4E5E4E758A4164004E56FFFA01082E2E00B6D0683E802F0CA9FE6453697A")


def _pad_pw(pw):
    return ((pw or "").encode("latin-1", "replace")[:32] + _PW_PAD)[:32]


def _hash_r6(pw, salt, udata):
    k = hashlib.sha256(pw + salt + udata).digest()
    i = 0
    while True:
        k1 = (pw + k + udata) * 64
        e = aes_cbc_encrypt(k[:16], k[16:32], k1)
        k = (hashlib.sha256, hashlib.sha384, hashlib.sha512)[sum(e[:16]) % 3](e).digest()
        i += 1
        if i >= 64 and e[-1] <= i - 32:
            break
    return k[:32]


PDF_PERMISSIONS = [("print", _S('CORE_TEXT', 'printing')), ("hq_print", _S('CORE_TEXT', 'high_quality_printing')),
                   ("copy", _S('CORE_TEXT', 'copying_text_and_images')), ("modify", _S('CORE_TEXT', 'editing_the_document')),
                   ("annotate", _S('CORE_TEXT', 'adding_comments_notes')), ("forms", _S('CORE_TEXT', 'filling_in_form_fields')),
                   ("assemble", _S('CORE_TEXT', 'inserting_removing_pages')), ("accessibility", _S('CORE_TEXT', 'reading_with_screen_readers'))]
PDF_ENCRYPTION = [("AES-256", _S('CORE_TEXT', 'aes_256_bit_recommended')), ("AES-128", _S('CORE_TEXT', 'aes_128_bit_older_readers')),
                  ("RC4-128", _S('CORE_TEXT', 'rc4_128_bit_very_old_readers'))]
_PERM_BITS = {"print": 4, "modify": 8, "copy": 16, "annotate": 32, "forms": 256,
              "accessibility": 512, "assemble": 1024, "hq_print": 2048}


class PdfSecurity:

    def __init__(self, user="", owner="", method="AES-256", allow=None):
        self.user, self.owner = user or "", owner or ""
        self.method = method if method in dict(PDF_ENCRYPTION) else "AES-256"
        self.allow = {k: True for k, _l in PDF_PERMISSIONS}
        self.allow.update({k: bool(v) for k, v in (allow or {}).items() if k in self.allow})
        self.key = b""
        self.aes = self.method != "RC4-128"

    @property
    def active(self):
        return bool(self.user or self.owner)

    def _p(self):
        p = 0xFFFFF0C0
        for k, bit in _PERM_BITS.items():
            if self.allow.get(k):
                p |= bit
        if not self.allow.get("print"):
            p &= ~_PERM_BITS["hq_print"]
        return p - (1 << 32) if p >= (1 << 31) else p

    def setup(self, file_id):
        p = self._p()
        hx = lambda b: "<" + bytes(b).hex().upper() + ">"
        owner = self.owner or os.urandom(12).hex()
        if self.method == "AES-256":
            fk = os.urandom(32)
            up, op = self.user.encode("utf-8")[:127], owner.encode("utf-8")[:127]
            vs, ks = os.urandom(8), os.urandom(8)
            u = _hash_r6(up, vs, b"") + vs + ks
            ue = aes_cbc_encrypt(_hash_r6(up, ks, b""), bytes(16), fk)
            vs2, ks2 = os.urandom(8), os.urandom(8)
            o = _hash_r6(op, vs2, u) + vs2 + ks2
            oe = aes_cbc_encrypt(_hash_r6(op, ks2, u), bytes(16), fk)
            perms = aes_ecb_encrypt(fk, struct.pack("<I", p & 0xFFFFFFFF) + b"\xff\xff\xff\xff" + b"Tadb" + os.urandom(4))
            self.key = fk
            return (f"<< /Filter /Standard /V 5 /R 6 /Length 256 /P {p} /O {hx(o)} /U {hx(u)} /OE {hx(oe)} "
                    f"/UE {hx(ue)} /Perms {hx(perms)} /CF << /StdCF << /AuthEvent /DocOpen /CFM /AESV3 "
                    "/Length 32 >> >> /StmF /StdCF /StrF /StdCF >>").encode()
        h = hashlib.md5(_pad_pw(owner)).digest()
        for _ in range(50):
            h = hashlib.md5(h).digest()
        okey = h[:16]
        o = _rc4(okey, _pad_pw(self.user))
        for i in range(1, 20):
            o = _rc4(bytes(b ^ i for b in okey), o)
        h = hashlib.md5(_pad_pw(self.user) + o + struct.pack("<i", p) + file_id).digest()
        for _ in range(50):
            h = hashlib.md5(h[:16]).digest()
        key = h[:16]
        u = _rc4(key, hashlib.md5(_PW_PAD + file_id).digest())
        for i in range(1, 20):
            u = _rc4(bytes(b ^ i for b in key), u)
        u += bytes(16)
        self.key = key
        if self.method == "AES-128":
            return (f"<< /Filter /Standard /V 4 /R 4 /Length 128 /P {p} /O {hx(o)} /U {hx(u)} "
                    "/CF << /StdCF << /AuthEvent /DocOpen /CFM /AESV2 /Length 16 >> >> "
                    "/StmF /StdCF /StrF /StdCF >>").encode()
        return f"<< /Filter /Standard /V 2 /R 3 /Length 128 /P {p} /O {hx(o)} /U {hx(u)} >>".encode()

    def encrypt(self, objnum, data):
        if self.method == "AES-256":
            key = self.key
        else:
            key = hashlib.md5(self.key + objnum.to_bytes(3, "little") + b"\0\0"
                              + (b"sAlT" if self.aes else b"")).digest()[:16]
        if not self.aes:
            return _rc4(key, data)
        pad = 16 - len(data) % 16
        iv = os.urandom(16)
        return iv + aes_cbc_encrypt(key, iv, bytes(data) + bytes([pad]) * pad)

    def encrypt_object(self, objnum, body):
        m = re.match(rb"<<([^>]*)>>\nstream\n", body)
        if m and body.endswith(b"\nendstream"):
            data = self.encrypt(objnum, body[m.end():-len(b"\nendstream")])
            head = re.sub(rb"/Length \d+", b"/Length %d" % len(data), body[:m.end()], count=1)
            return head + data + b"\nendstream"

        def strings(mm):
            tok = mm.group(0)
            if tok[:1] == b"(":
                raw = re.sub(rb"\\(.)", rb"\1", tok[1:-1], flags=re.S)
            else:
                raw = bytes.fromhex(tok[1:-1].decode())
            return b"<" + self.encrypt(objnum, raw).hex().upper().encode() + b">"
        return re.sub(rb"\((?:\\.|[^()\\])*\)|(?<!<)<(?:[0-9A-Fa-f]{2})+>(?!>)", strings, body, flags=re.S)


def _finish_pdf(streams, F, meta, page=None, gstates=None, security=None, extra_fonts=()) -> bytes:
    pw, ph = page or (PAGE_W, PAGE_H)
    objs = [None, None]

    def add(body: bytes) -> int:
        objs.append(body)
        return len(objs)

    font_ids = F.write_objects(add)
    for xf in extra_fonts:
        font_ids.update(xf.write_objects(add))
    resources = "/Font << " + " ".join(f"/{k} {v} 0 R" for k, v in font_ids.items()) + " >>"
    img_ids = F.images.write_objects(add) if getattr(F, "images", None) is not None else {}
    if img_ids:
        resources += " /XObject << " + " ".join(f"/{k} {v} 0 R" for k, v in img_ids.items()) + " >>"
    if gstates:
        resources += " /ExtGState << " + " ".join(
            f"/{k} << /Type /ExtGState /ca {a:.3f} /CA {a:.3f} >>" for k, a in gstates.items()) + " >>"
    page_ids = []
    for st in streams:
        data = st.encode("cp1252", "replace")
        cid = add(b"<< /Length " + str(len(data)).encode() + b" >>\nstream\n" + data + b"\nendstream")
        page_ids.append(add((f"<< /Type /Page /Parent 2 0 R /MediaBox [0 0 {pw:.2f} {ph:.2f}] /Contents {cid} 0 R "
                             f"/Resources << {resources} >> >>").encode()))
    r6 = bool(security and security.active and security.method == "AES-256")
    objs[0] = b"<< /Type /Catalog /Pages 2 0 R" + (b" /Extensions << /ADBE << /BaseVersion /1.7 /ExtensionLevel 8 >> >>" if r6 else b"") + b" >>"
    kids = " ".join(f"{p} 0 R" for p in page_ids)
    objs[1] = f"<< /Type /Pages /Kids [{kids}] /Count {len(page_ids)} >>".encode()
    info_id = add(_info_dict(meta))

    trailer_extra = ""
    enc_id = None
    if security and security.active:
        file_id = hashlib.md5(os.urandom(16) + str(datetime.datetime.now()).encode()).digest()
        enc_body = security.setup(file_id)
        for n in range(1, len(objs) + 1):
            objs[n - 1] = security.encrypt_object(n, objs[n - 1])
        enc_id = add(enc_body)
        trailer_extra = f" /Encrypt {enc_id} 0 R /ID [<{file_id.hex().upper()}> <{file_id.hex().upper()}>]"

    version = b"1.7" if r6 else (b"1.6" if (security and security.active) else b"1.4")
    out = bytearray(b"%PDF-" + version + b"\n%\xe2\xe3\xcf\xd3\n")
    offs = []
    for n, body in enumerate(objs, 1):
        offs.append(len(out))
        out.extend(_S('CORE_TEXT', 'n_0_obj', n=n).encode())
        out.extend(body)
        out.extend(b"\nendobj\n")
    start = len(out)
    out.extend(f"xref\n0 {len(offs) + 1}\n0000000000 65535 f \n".encode())
    for o in offs:
        out.extend(f"{o:010d} 00000 n \n".encode())
    out.extend(f"trailer\n<< /Size {len(offs) + 1} /Root 1 0 R /Info {info_id} 0 R{trailer_extra} >>\nstartxref\n{start}\n%%EOF\n".encode())
    return bytes(out)


def to_text(elements, meta, mark_kind=None, marks=None, line_kinds=None, spans=None) -> str:
    lay = paginate(elements, meta=meta, include_empty=False)
    base = 0
    first_marked = next((i for i, e in enumerate(elements) if e.kind == mark_kind), None)
    left_on, right_on = number_sides(meta)
    header = meta.get("header", "")
    footer = meta.get("footer", "")
    pages = []
    for pn, pg in enumerate(lay.pages, 1):
        segs = collections.defaultdict(list)
        neg = collections.defaultdict(list)
        kmap = {}
        for ln in pg:
            if ln.row < 0:
                neg[ln.row].append((ln.col, ln.text))
                if ln.num is not None:
                    if left_on:
                        neg[ln.row].append((PAGE_LEFT - 2 - len(ln.num), ln.num))
                    if right_on:
                        neg[ln.row].append((PAGE_RIGHT + 1, ln.num))
                continue
            _t = ln.justified()[0].rstrip()
            segs[ln.row].append((ln.col, _t))
            if ln.src is not None and 0 <= ln.src < len(elements):
                kmap[(ln.row, ln.col, _t)] = (elements[ln.src].kind, ln.src == first_marked)
            if ln.num is not None:
                if left_on:
                    segs[ln.row].append((PAGE_LEFT - 2 - len(ln.num), ln.num))
                if right_on:
                    segs[ln.row].append((PAGE_RIGHT + 1, ln.num))
        top_extra = []
        for r in range(min(neg), 0) if neg else ():
            cur = ""
            for c, t in sorted(neg.get(r, [])):
                cur += " " * max(0, c - len(cur)) + t
            top_extra.append(cur)
        lines = []
        if lay.av:
            tb = lay.tables[pn - 1] if pn - 1 < len(lay.tables) else []
            L, M, R = av_edges()
            hd = AV_TITLES
            segs[0] += [(L + (M - L - len(hd[0])) // 2, hd[0]), (M + (R - M - len(hd[1])) // 2, hd[1])]
            borders = {1} | {a - 1 for a, _b in tb} | {b for _a, b in tb}
            inside = {1: False}
            for a, b in tb:
                for rr in range(a, b):
                    inside[rr] = True
            inside[0] = True
            for rr in borders:
                segs.pop(rr, None) if rr == 1 or not segs.get(rr) else None
            for rr in inside:
                if inside[rr] and rr not in borders:
                    segs[rr] += [(L, "|"), (M, "|"), (R, "|")]
            for rr in borders:
                if rr not in segs or not segs[rr]:
                    segs[rr] = [(L, "+" + "-" * (M - L - 1) + "+" + "-" * (R - M - 1) + "+")]
        row_spans = {}
        for r in range((max(segs) + 1) if segs else 0):
            cur = ""
            for c, t in sorted(segs.get(r, [])):
                cur += " " * max(0, c - len(cur))
                km = kmap.get((r, c, t))
                if km is not None and t:
                    row_spans.setdefault(r, []).append((len(cur), len(cur) + len(t), km[0], km[1]))
                cur += t
            lines.append(cur)
        lines[0:0] = top_extra
        if lay.av:
            L, M, R = av_edges()
            lines.insert(0, " " * L + "+" + "-" * (M - L - 1) + "+" + "-" * (R - M - 1) + "+")
        top_line = ""
        if header:
            hr = PAGE_RIGHT - ((len(f"{page_number(meta, pn, lay)}.") + 1) if show_page_no(meta, pn) else 0)
            top_line = margin_text_line(format_margin_text(header, pn, meta, len(lay.pages), page_rev(pg), lay.page_labels[pn - 1]),
                                        PAGE_LEFT, hr, (PAGE_LEFT + PAGE_RIGHT) / 2.0)
        if show_page_no(meta, pn):
            pstr = f"{page_number(meta, pn, lay)}."
            pad = max(1, PAGE_RIGHT - len(top_line) - len(pstr))
            top_line = (top_line + " " * pad + pstr) if top_line else pstr.rjust(PAGE_RIGHT)
        if top_line:
            lines.insert(0, top_line)
        if footer:
            lines.append("")
            lines.append(margin_text_line(format_margin_text(footer, pn, meta, len(lay.pages), page_rev(pg), lay.page_labels[pn - 1]),
                                          PAGE_LEFT, PAGE_RIGHT))
        if marks is not None and mark_kind is not None:
            off = (1 if lay.av else 0) + (1 if top_line else 0) + len(top_extra)
            rows = {ln.row for ln in pg if ln.src is not None and ln.src == first_marked}
            marks.extend(base + off + r for r in sorted(rows))
        if spans is not None:
            off = (1 if lay.av else 0) + (1 if top_line else 0) + len(top_extra)
            for r, lst in row_spans.items():
                if len(lst) == 1:
                    lst = [(0, lst[0][1], lst[0][2], lst[0][3])]
                spans[base + off + r] = lst
        if line_kinds is not None:
            off = (1 if lay.av else 0) + (1 if top_line else 0) + len(top_extra)
            for ln in pg:
                if ln.src is not None and 0 <= ln.src < len(elements):
                    line_kinds.setdefault(base + off + ln.row, elements[ln.src].kind)
        base += len(lines) + 1
        pages.append("\n".join(lines))
    return "\n\f\n".join(pages) + "\n"


def _html_runs(text, fmt, flags=0):
    n = len(text)
    if not fmt_active(fmt, n):
        fmt = [(0, "", "")] * n
    out, i = [], 0
    while i < n:
        st = tuple(fmt[i])
        j = i
        while j < n and tuple(fmt[j]) == st:
            j += 1
        fl, fg, bg = st
        fl |= flags
        css = []
        if fg:
            css.append("color:" + fg)
        if bg:
            css.append("background:" + bg)
        deco = [d for bit, d in ((UNDERLINE, "underline"), (STRIKE, "line-through")) if fl & bit]
        if deco:
            css.append("text-decoration:" + " ".join(deco))
        if fl & BOLD:
            css.append("font-weight:bold")
        if fl & ITALIC:
            css.append("font-style:italic")
        seg = _html.escape(text[i:j])
        out.append(f'<span style="{";".join(css)}">{seg}</span>' if css else seg)
        i = j
    return "".join(out)


def _to_html_av(elements, meta) -> str:
    _nums, omitted, _runs = analyze(elements, omit_thru(meta))
    out, rows, vid, aud = [], [], [], []
    st = [None, 0]

    def para(el, style=""):
        t = el.text.upper() if el.kind in CAPS else el.text
        if len(t) != len(el.text):
            t = el.text
        return '<p style="%s">%s</p>' % (style, _html_runs(t, el.fmt, ELEM_STYLE.get(el.kind, 0)))

    def row():
        st[0], st[1] = None, 0
        if vid or aud:
            rows.append("<tr><td>%s</td><td>%s</td></tr>" % (("".join(vid), "".join(aud)) if av_video_left()
                                                              else ("".join(aud), "".join(vid))))
        vid.clear()
        aud.clear()

    def table():
        row()
        if rows:
            out.append("<table><thead><tr><th>%s</th><th>%s</th></tr></thead><tbody>%s</tbody></table>"
                       % (_html.escape(AV_TITLES[0]), _html.escape(AV_TITLES[1]), "".join(rows)))
            rows.clear()
    last = None
    for i, el in enumerate(elements):
        if not el.text.strip() or omitted[i]:
            continue
        k = el.kind
        side = "v" if k in AV_VIDEO else ("a" if (k in AV_AUDIO or (k in SPEECH and last == "a")) else None)
        if side is None:
            table()
            _c, _w, before, align = LAYOUT[k]
            out.append(para(el, "margin:%dem 0 0;text-align:%s" % (before, el.align if el.align in ALIGN_KEYS else align)))
        else:
            if st[0] is not None and st[1] == 1 and side == st[0]:
                row()
            if st[0] is None:
                st[0] = side
            elif side != st[0]:
                st[1] = 1
            (vid if side == "v" else aud).append(para(el, "margin:0.5em 0 0"))
        last = side
    table()
    title = _html.escape(meta.get("title") or _S('CORE_TEXT', 'a_v_script'))
    return ("<!DOCTYPE html><html><head><meta charset='utf-8'><title>%s</title><style>body{background:#ddd}"
            ".page{font-family:'Courier New',Courier,monospace;font-size:12pt;background:#fff;max-width:7in;"
            "margin:2em auto;padding:1in}p{margin:0;white-space:pre-wrap}table{border-collapse:collapse;width:100%%;"
            "margin-top:1em}td,th{border:1px solid #000;vertical-align:top;padding:4px 8px;width:50%%}"
            "th{background:#e6e6e6;text-align:center}</style></head><body><div class='page'>%s</div></body></html>"
            ) % (title, "\n".join(out))


def to_html(elements, meta) -> str:
    if AV_COLUMNS:
        return _to_html_av(elements, meta)
    left_on, right_on = number_sides(meta)
    nums, omitted, runs = analyze(elements, omit_thru(meta))
    auto = auto_contd(elements, omitted, meta)
    body = []
    for i, el in enumerate(elements):
        if not el.text.strip():
            continue
        if i in runs:
            col, width, before, align = LAYOUT[SCENE]
            t, label = run_text(runs[i]), run_label(runs[i])
        elif omitted[i]:
            continue
        else:
            col, width, before, align = LAYOUT[el.kind]
            if el.align in ALIGN_KEYS:
                align = el.align
            t = el.text.upper() if el.kind in CAPS else el.text
            if len(t) != len(el.text):
                t = el.text
            label = str(nums[i]) if nums[i] is not None else None
        margin = ""
        if label and left_on:
            margin += (f'<span class="n" style="left:{PAGE_LEFT - col - 2}ch;transform:translateX(-100%)">'
                       f'{_html.escape(label)}</span>')
        if label and right_on:
            margin += f'<span class="n" style="left:{PAGE_RIGHT + 1 - col}ch">{_html.escape(label)}</span>'
        flags = 0 if i in runs else ELEM_STYLE.get(el.kind, 0)
        fmt = el.fmt
        if i in auto and el.kind == CHARACTER and i not in runs:
            t, fmt = contd_cue(t, fmt, meta)
        inner = _html.escape(t) if i in runs else _html_runs(t, fmt, flags)
        body.append(f'<p style="position:relative;margin:{before}em 0 0 {col - PAGE_LEFT}ch;width:{width}ch;'
                    f'text-align:{align}">{margin}{inner}</p>')
    title = _html.escape(meta.get("title") or "Screenplay")
    fam = (meta.get("font_family") or "").replace("\\", "").replace("'", "").replace(";", "").replace("<", "").strip()
    css_font = (f"'{fam}',monospace" if fam else "'Courier New',Courier,monospace")
    return ("<!DOCTYPE html><html><head><meta charset='utf-8'><title>%s</title>"
            "<style>body{background:#ddd}.page{font-family:%s;"
            "font-size:12pt;line-height:1;background:#fff;width:%dch;margin:2em auto;"
            "padding:1in 1in 1in %.1fin;box-sizing:content-box}p{margin:0;white-space:pre-wrap}"
            ".n{position:absolute;white-space:nowrap}"
            "</style></head><body><div class='page'>%s</div></body></html>") % (
                title, css_font, PAGE_RIGHT - PAGE_LEFT, PAGE_LEFT / 10.0, "\n".join(body))


_SCENE_RE = re.compile(r"^\s*(INT|EXT|EST|INT\.?\s*/\s*EXT|EXT\.?\s*/\s*INT|I\s*/\s*E)[\. ]", re.I)


def to_fountain(elements, meta) -> str:
    out = []
    keys = [("Title", "title"), ("Credit", "written_by"), ("Author", "author"),
            ("Source", "based_on"), (_S('CORE_TEXT', 'draft_date'), "draft_date"),
            ("Contact", "contact"), ("Copyright", "copyright"),
            (_S('CORE_TEXT', 'episode_title'), "episode_title"), (_S('CORE_TEXT', 'season_episode'), "season_episode"), ("Network", "network"),
            (_S('CORE_TEXT', 'production_company'), "production_company"), (_S('CORE_TEXT', 'production_number'), "production_no")]
    has_title = False
    for label, k in keys:
        v = (meta.get(k) or "").strip()
        if v and (k != "written_by" or meta.get("author")):
            lines = v.split("\n")
            out.append(f"{label}: {lines[0]}")
            out.extend("    " + ln for ln in lines[1:])
            has_title = True
    if has_title:
        out.append("")
    prev, scene_no = None, 0
    rights = dual_right_map(elements)
    for i, el in enumerate(elements):
        t = el.text.strip()
        if not t:
            continue
        k = el.kind
        if k == SCENE:
            scene_no += 1
            t = t.upper()
            if not _SCENE_RE.match(t):
                t = "." + t
            if meta.get("scene_numbers"):
                t += f" #{el.snum or scene_no}#"
        elif k == CHARACTER:
            t = t if t == t.upper() else "@" + t
            if i in rights:
                t += " ^"
        elif k == PAREN:
            t = t if t.startswith("(") else f"({t})"
        elif k == TRANSITION:
            t = t.upper()
            if not t.endswith("TO:"):
                t = "> " + t
        elif k == ACT:
            t = f">{t.upper()}<"
        elif k == LYRICS:
            t = "\n".join("~" + ln.strip() for ln in t.split("\n") if ln.strip())
        else:
            if k in (SHOT, MONTAGE, INTERCUT, SUPER, SOUND, END_ACT, SHOW_TITLE, MUSIC) or k in CAPS:
                t = t.upper()
            if t.startswith(("@", ".", ">", "~", "=", "#", "!")) or (t == t.upper() and re.search("[A-Z]", t)):
                t = "!" + t
        in_dialogue = k in SPEECH and prev in (CHARACTER,) + SPEECH
        if out and not in_dialogue:
            out.append("")
        if k != LYRICS:
            t = t.replace("\n", " ")
        if el.note.strip():
            t += " [[" + "\n".join(ln.strip() for ln in clean_note(el.note).split("\n") if ln.strip()) + "]]"
        out.append(t)
        if k == SCENE and el.synopsis.strip():
            out.append("")
            out.extend("= " + ln.strip() for ln in clean_note(el.synopsis).split("\n") if ln.strip())
        prev = k
    return "\n".join(out) + "\n"


def _strip_emphasis(t):
    t = re.sub(r"(\*{1,3}|_)(.+?)\1", r"\2", t)
    return t.replace("\\*", "*")


def _looks_like_cue(line):
    bare = re.sub(r"\(.*?\)|\^", "", line).strip()
    return bool(bare) and bare == bare.upper() and bool(re.search("[A-Z]", bare))


def from_fountain(text):
    text = text.replace("\r\n", "\n").replace("\r", "\n")
    text = re.sub(r"/\*.*?\*/", "", text, flags=re.S)
    stash = []

    def _stash(m):
        stash.append(clean_note(m.group(1)))
        return "\x01%d\x01" % (len(stash) - 1)
    text = re.sub(r"\[\[(.*?)\]\]", _stash, text, flags=re.S)
    tok = re.compile(r"\x01(\d+)\x01")
    lines = text.split("\n")
    meta, i = {}, 0
    tp_re = re.compile(r"^(title|credit|author|authors|source|draft date|date|contact|copyright)\s*:\s*(.*)$", re.I)
    if lines and tp_re.match(lines[0].strip()):
        key = None
        while i < len(lines) and lines[i].strip():
            ln = tok.sub("", lines[i])
            m = re.match(r"^(\S[^:]*):\s*(.*)$", ln)
            if m and not ln.startswith((" ", "\t")):
                key = m.group(1).strip().lower()
                meta.setdefault(key, [])
                if m.group(2):
                    meta[key].append(m.group(2).strip())
            elif key:
                meta[key].append(ln.strip())
            i += 1
    blocks, cur = [], []
    for ln in lines[i:]:
        if ln.strip() == "":
            if cur:
                blocks.append(cur)
                cur = []
        else:
            cur.append(ln)
    if cur:
        blocks.append(cur)

    els = []

    def attach(notes):
        if notes and els:
            els[-1].note = "\n".join(([els[-1].note] if els[-1].note else []) + notes)

    for blk in blocks:
        clean, line_notes, lead = [], [], []
        for ln in blk:
            found = [stash[int(m.group(1))] for m in tok.finditer(ln)]
            text_ln = tok.sub("", ln).rstrip()
            if text_ln.strip():
                clean.append(text_ln)
                line_notes.append(lead + found)
                lead = []
            elif clean:
                line_notes[-1].extend(found)
            else:
                lead.extend(found)
        blk = clean
        if not blk:
            attach([n for n in lead if n])
            continue
        notes = [n for ns in line_notes for n in ns if n]
        first = blk[0].strip()
        if first.startswith("#") or first.startswith("==="):
            attach(notes)
            continue
        if first.startswith("="):
            syn = "\n".join(ln.strip().lstrip("=").strip() for ln in blk if ln.strip().startswith("="))
            prev_scene = next((e for e in reversed(els) if e.kind == SCENE), None)
            if prev_scene is not None:
                prev_scene.synopsis = (prev_scene.synopsis + "\n" + syn).strip()
            attach(notes)
            continue
        n_before = len(els)
        owner = {}
        joined = _strip_emphasis(" ".join(b.strip() for b in blk))
        if first.startswith("!"):
            els.append(Element(ACTION, _strip_emphasis(" ".join(b.strip() for b in blk)).lstrip("!").strip()))
        elif (first.startswith(".") and not first.startswith("..")) or _SCENE_RE.match(first):
            h = re.sub(r"\s*#[^#]+#\s*$", "", first.lstrip("."))
            els.append(Element(SCENE, _strip_emphasis(h).strip().upper()))
            if len(blk) > 1:
                els.append(Element(ACTION, _strip_emphasis(" ".join(b.strip() for b in blk[1:]))))
        elif first.startswith(">") and first.endswith("<"):
            els.append(Element(ACT, first.strip("<> ").upper()))
        elif first.startswith(">"):
            els.append(Element(TRANSITION, first[1:].strip().upper()))
        elif len(blk) == 1 and first == first.upper() and first.endswith("TO:"):
            els.append(Element(TRANSITION, first))
        elif first.startswith("~"):
            els.append(Element(LYRICS, "\n".join(_strip_emphasis(b.strip()).lstrip("~").strip() for b in blk)))
        elif first.startswith("@") or (len(blk) > 1 and _looks_like_cue(first)):
            is_dual = first.rstrip().endswith("^")
            name = first.lstrip("@").replace("^", "").strip()
            els.append(Element(CHARACTER, name.upper(), dual=is_dual))
            owner[0] = len(els) - 1
            buf, buf_lines = [], []
            for k, ln in enumerate(blk[1:], 1):
                s = _strip_emphasis(ln.strip())
                if ln.strip().startswith("~"):
                    if buf:
                        els.append(Element(DIALOGUE, " ".join(buf)))
                        owner.update({b: len(els) - 1 for b in buf_lines})
                        buf, buf_lines = [], []
                    ly = s.lstrip("~").strip()
                    if els and els[-1].kind == LYRICS and owner.get(k - 1) == len(els) - 1:
                        els[-1].text += "\n" + ly
                    else:
                        els.append(Element(LYRICS, ly))
                    owner[k] = len(els) - 1
                elif s.startswith("(") and s.endswith(")") and not buf:
                    els.append(Element(PAREN, s))
                    owner[k] = len(els) - 1
                elif s.startswith("(") and s.endswith(")"):
                    els.append(Element(DIALOGUE, " ".join(buf)))
                    owner.update({b: len(els) - 1 for b in buf_lines})
                    buf, buf_lines = [], []
                    els.append(Element(PAREN, s))
                    owner[k] = len(els) - 1
                else:
                    buf.append(s)
                    buf_lines.append(k)
            if buf:
                els.append(Element(DIALOGUE, " ".join(buf)))
                owner.update({b: len(els) - 1 for b in buf_lines})
        else:
            els.append(Element(ACTION, joined))
        for k, ns in enumerate(line_notes):
            ns = [n for n in ns if n]
            if not ns:
                continue
            target = els[owner[k]] if k in owner else (els[n_before] if k == 0 and n_before < len(els) else els[-1])
            target.note = "\n".join(([target.note] if target.note else []) + ns)
    m = dict(DEFAULT_META)
    pick = lambda *ks: next((" ".join(meta[k]) if k != "contact" else "\n".join(meta[k]) for k in ks if k in meta), "")
    m.update(title=pick("title"), author="\n".join(meta.get("author", meta.get("authors", []))),
             based_on=pick("source"), contact=pick("contact"),
             draft_date=pick("draft date", "date"), copyright=pick("copyright"),
             episode_title=pick("episode title"), season_episode=pick("season episode"), network=pick("network"),
             production_company=pick("production company"), production_no=pick("production number"))
    if any(m[k] for k in SERIES_FIELDS):
        m["title_style"] = "series"
    if "credit" in meta:
        m["written_by"] = " ".join(meta["credit"])
    return els, m


_FDX_OUT = {SCENE: "Scene Heading", ACTION: "Action", CHARACTER: "Character", PAREN: "Parenthetical",
            DIALOGUE: "Dialogue", TRANSITION: "Transition", SHOT: "Shot", GENERAL: "General", ACT: "New Act",
            CAST: "Cast List", END_ACT: "End of Act", SHOW_TITLE: "Show/Ep. Title", SUBHEADING: "General",
            IMAGE: "General", VISUAL: "Shot", BROLL: "Shot", AUDIO: "General", NARRATION: "Dialogue", MUSIC: "General",
            MONTAGE: "Shot", MONTAGE_ITEM: "Action", LYRICS: "Dialogue", INTERCUT: "Shot",
            SUPER: "Action", SOUND: "General"}
_FDX_IN = {"Scene Heading": SCENE, "Action": ACTION, "Character": CHARACTER, "Parenthetical": PAREN,
           "Dialogue": DIALOGUE, "Transition": TRANSITION, "Shot": SHOT, "General": GENERAL,
           "New Act": ACT, "Cast List": CAST, "End of Act": END_ACT, "Show/Ep. Title": SHOW_TITLE}
_FDX_STYLES = ((BOLD, "Bold"), (ITALIC, "Italic"), (UNDERLINE, "Underline"), (STRIKE, "Strikeout"))


def _fdx_runs(text, fmt):
    if not fmt_active(fmt, len(text)):
        return [(text, "")]
    out, i = [], 0
    while i < len(text):
        fl = fmt[i][0]
        j = i
        while j < len(text) and fmt[j][0] == fl:
            j += 1
        out.append((text[i:j], "+".join(n for bit, n in _FDX_STYLES if fl & bit)))
        i = j
    return out


def to_fdx(elements, meta) -> bytes:
    root = ET.Element("FinalDraft", DocumentType="Script", Template="No", Version="2")
    content = ET.SubElement(root, "Content")
    rights = dual_right_map(elements)
    lefts, right_set = set(rights.values()), set(rights)
    dual_parent = None
    for i, el in enumerate(elements):
        if not el.text.strip():
            continue
        if el.kind == CHARACTER:
            if i in lefts:
                dual_parent = ET.SubElement(content, "DualDialogue")
            elif i not in right_set:
                dual_parent = None
        elif el.kind not in SPEECH:
            dual_parent = None
        p = ET.SubElement(dual_parent if dual_parent is not None else content, "Paragraph",
                          Type=_FDX_OUT.get(el.kind, "General"), Alignment=eff_align(el).capitalize())
        if _FDX_IN.get(_FDX_OUT.get(el.kind, "General")) != el.kind:
            p.set("PPElement", el.kind)
        if el.kind == SCENE and el.snum:
            p.set("Number", el.snum)
        if el.pbreak:
            p.set("StartsNewPage", "Yes")
        shown = el.text.upper() if el.kind in CAPS else el.text
        for run, style in _fdx_runs(shown, el.fmt if len(shown) == len(el.text) else []):
            t = ET.SubElement(p, "Text")
            if style:
                t.set("Style", style)
            t.text = run
    tp = ET.SubElement(ET.SubElement(root, "TitlePage"), "Content")

    def para(text, align="Center"):
        p = ET.SubElement(tp, "Paragraph", Alignment=align)
        ET.SubElement(p, "Text").text = text

    for _ in range(10):
        para("")
    para((meta.get("title") or "").upper())
    para("")
    for k in ("season_episode", "episode_title"):
        if meta.get(k):
            para(meta[k])
            para("")
    if meta.get("author"):
        para(meta.get("written_by") or _S('CORE_TEXT', 'written_by'))
        para("")
        for ln in meta["author"].split("\n"):
            para(ln)
    for ln in (meta.get("contact") or "").split("\n"):
        if ln:
            para(ln, "Left")
    for k in ("network", "production_company"):
        if meta.get(k):
            para(meta[k])
    if meta.get("production_no"):
        para(meta["production_no"], "Right")
    if meta.get("draft_date"):
        para(meta["draft_date"], "Right")
    return b'<?xml version="1.0" encoding="UTF-8" standalone="no" ?>\n' + ET.tostring(root, encoding="utf-8")


def from_fdx(data: bytes):
    root = ET.fromstring(data)
    els = []
    content = root.find("Content")
    def read(p, dual=False):
        if p.get("Type") == "Notation":
            return
        kind = _FDX_IN.get(p.get("Type", "Action"), ACTION)
        if p.get("PPElement") in ELEMENTS:
            kind = p.get("PPElement")
        text, fmt, rev = "", [], 0
        for t in p.findall("Text"):
            seg = (t.text or "").replace("\n", " ")
            st = (t.get("Style") or "").lower()
            fl = sum(bit for bit, name in _FDX_STYLES if name.lower() in st or (bit == STRIKE and "strikethrough" in st))
            text += seg
            fmt.extend([(fl, "", "")] * len(seg))
            try:
                rev = max(rev, int(t.get("RevisionID") or 0))
            except ValueError:
                pass
        if text.strip():
            al = (p.get("Alignment") or "").strip().lower()
            if al not in ALIGN_KEYS or al == default_align(kind):
                al = ""
            if kind in CAPS:
                up = text.upper()
                text = up if len(up) == len(text) else text
            e = Element(kind, text, dual=dual and kind == CHARACTER, align=al)
            e.pbreak = (p.get("StartsNewPage") or "").lower() == "yes"
            if fmt_active(fmt, len(text)):
                e.fmt = fmt
            if kind == SCENE:
                sp = p.find("SceneProperties")
                num = (p.get("Number") or (sp.get("Number") if sp is not None else "") or "").strip()
                if num:
                    e.snum = num
            if rev > 0:
                e.rev = min(rev, len(REVISION_COLORS) - 1)
            els.append(e)

    for child in (list(content) if content is not None else []):
        if child.tag == "Paragraph":
            read(child)
        elif child.tag == "DualDialogue":
            seen = 0
            for p in child.findall("Paragraph"):
                if p.get("Type") == "Character":
                    seen += 1
                read(p, dual=seen >= 2)
    meta = dict(DEFAULT_META)
    tp = root.find("TitlePage/Content")
    if tp is not None:
        texts = []
        for p in tp.findall("Paragraph"):
            t = "".join(x.text or "" for x in p.findall("Text")).strip()
            if t:
                texts.append(t)
        if texts:
            meta["title"] = texts[0].title() if texts[0].isupper() else texts[0]
            by = next((j for j, t in enumerate(texts) if j > 0 and t.lower().rstrip(":") in
                       ("written by", "by", "screenplay by", "story by", "teleplay by", "created by")), None)
            if by is not None:
                if by > 1:
                    joined = " ".join(texts[:by])
                    meta["title"] = joined.title() if joined.isupper() else joined
                if by + 1 < len(texts):
                    meta["written_by"] = texts[by]
                    meta["author"] = texts[by + 1]
                    rest = texts[by + 2:]
                    if rest:
                        meta["contact"] = "\n".join(rest)
    if any(e.snum for e in els if e.kind == SCENE):
        meta["scene_numbers"] = True
    return els, meta


def clean_note(text):
    return (text or "").replace("\r\n", "\n").replace("\r", "\n").strip()


def note_oneline(note, limit=80):
    t = " ".join((note or "").split())
    return t if len(t) <= limit else t[:limit - 3].rstrip() + "..."


def auto_synopsis(elements, head, limit=160):
    i = head + 1
    first_dlg = ""
    while i < len(elements) and elements[i].kind not in (SCENE, ACT, END_ACT):
        e = elements[i]
        t = " ".join(e.text.split())
        if t and e.kind == ACTION:
            return t if len(t) <= limit else t[:limit - 3].rstrip() + "..."
        if t and e.kind == DIALOGUE and not first_dlg:
            first_dlg = t
        i += 1
    if first_dlg:
        return first_dlg if len(first_dlg) <= limit else first_dlg[:limit - 3].rstrip() + "..."
    return ""


def scene_cards(elements, meta=None):
    nums, _om, _runs = analyze(elements, omit_thru(meta))
    try:
        _lay = paginate(elements, meta=meta)
        pages = {n: _lay.page_labels[p - 1] for n, p in _lay.scene_pages.items() if 0 < p <= len(_lay.page_labels)}
    except Exception:
        pages = {}
    out = []
    for i, e in enumerate(elements):
        if e.kind != SCENE:
            continue
        j = i + 1
        notes = 1 if e.note.strip() else 0
        words = 0
        while j < len(elements) and elements[j].kind not in (SCENE, ACT, END_ACT):
            if elements[j].note.strip():
                notes += 1
            words += len(elements[j].text.split())
            j += 1
        out.append({"head": i, "num": nums[i], "label": (e.snum or str(nums[i])) if nums[i] is not None else None,
                    "heading": e.text, "synopsis": e.synopsis,
                    "auto": auto_synopsis(elements, i), "color": e.card, "omit": bool(e.omit),
                    "page": pages.get(nums[i]) if nums[i] is not None else None,
                    "notes": notes, "words": words})
    return out


def apply_cards(elements, cards):
    starts = [i for i, e in enumerate(elements) if e.kind == SCENE]
    first = starts[0] if starts else len(elements)
    bounds = starts + [len(elements)]
    blocks = {st: elements[bounds[k]:bounds[k + 1]] for k, st in enumerate(starts)}
    out = [e.clone() for e in elements[:first]]
    for c in cards:
        head = c.get("head")
        if head in blocks:
            blk = [e.clone() for e in blocks[head]]
            h = blk[0]
            txt = (c.get("heading") or "")
            txt = txt.upper() if len(txt.upper()) == len(txt) else txt
            if txt != h.text:
                h.text, h.fmt = txt, []
            h.synopsis = (c.get("synopsis") or "").strip()
            h.card = c.get("color") or ""
        else:
            txt = (c.get("heading") or "").strip().upper() or _S('CORE_TEXT', 'new_scene')
            h = Element(SCENE, txt)
            h.synopsis = (c.get("synopsis") or "").strip()
            h.card = c.get("color") or ""
            blk = [h, Element(ACTION, "")]
        out.extend(blk)
    return out or [Element(SCENE, "")]


def collect_notes(elements):
    nums, _om, _runs = analyze(elements)
    out, scene = [], None
    for i, e in enumerate(elements):
        if nums[i] is not None:
            scene = nums[i]
        if e.note.strip():
            out.append((i, scene, e.kind, e.text, e.note.strip()))
    return out


def cards_pdf(elements, meta=None, warnings=None) -> bytes:
    F = _PdfFonts((meta or {}).get("font_family", ""), warnings)
    cards = [c for c in scene_cards(elements, meta) if c["heading"].strip() or c["synopsis"].strip()]
    CWD, CHT, PAD = 288.0, 216.0, 14.0
    left, top = (612 - 2 * CWD) / 2, (792 - 3 * CHT) / 2
    cols = int((CWD - 2 * PAD) // CW)
    streams = []
    per_page = 6
    for p0 in range(0, max(1, len(cards)), per_page):
        s = []
        for k, c in enumerate(cards[p0:p0 + per_page]):
            x = left + (k % 2) * CWD
            y_top = 792 - top - (k // 2) * CHT
            y0 = y_top - CHT
            if c["color"]:
                s.append(f"q {_rgb(c['color'])} rg {x:.2f} {y0:.2f} {CWD:.2f} {CHT:.2f} re f Q\n")
            s.append(f"q 0.6 w [3 3] 0 d 0.5 G {x:.2f} {y0:.2f} {CWD:.2f} {CHT:.2f} re S Q\n")
            ty = y_top - PAD - 9
            label = (f"{c['label']}  " if c.get("label") else "") + (c["heading"].strip().upper() or _S('CORE_TEXT', 'untitled_scene'))
            if c["omit"]:
                label += " [OMITTED]"
            for a, e in wrap_spans(label, cols)[:3]:
                s.append(F.text(x + PAD, ty, label[a:e], True))
                ty -= 12
            if c["page"]:
                pg = f"p. {c['page']}"
                s.append(F.text(x + CWD - PAD - F.width(pg), y0 + 8, pg))
            ty -= 6
            body = (c["synopsis"] or "").strip()
            text = body or c["auto"]
            rows = []
            for part in (text.split("\n") if text else []):
                rows.extend((part[a:e] for a, e in wrap_spans(part, cols)))
            room = max(1, int((ty - (y0 + 22)) // 12) + 1)
            if len(rows) > room:
                rows = rows[:room]
                rows[-1] = rows[-1][:max(0, cols - 3)].rstrip() + "..."
            for r in rows:
                s.append(F.text(x + PAD, ty, r, False, not body))
                ty -= 12
        streams.append("".join(s))
    return _finish_pdf(streams, F, meta or {}, page=(612.0, 792.0))


_HEADING_RE = re.compile(r"^\s*(INT\.?\s*/\s*EXT\.?|EXT\.?\s*/\s*INT\.?|INT\.?|EXT\.?|EST\.?|I\s*/\s*E\.?)\s*(.*)$", re.I)
_PAREN_RE = re.compile(r"\s*\(.*?\)\s*")


_SLUG_DASH_RE = re.compile(r"\s+(?:-{1,2}|\u2013|\u2014)\s+")


def parse_heading(t):
    m = _HEADING_RE.match(t)
    pre, rest = (m.group(1).upper(), m.group(2)) if m else ("", t)
    parts = [" ".join(p.split()).upper() for p in _SLUG_DASH_RE.split(rest.strip())]
    parts = [p.strip("-\u2013\u2014 ") for p in parts]
    parts = [p for p in parts if p]
    tod = parts.pop() if len(parts) > 1 else ""
    loc = " - ".join(parts).replace("\u2019", "'")
    return pre, loc, tod


def clean_name(t):
    return _PAREN_RE.sub(" ", t).strip().upper()


def collect_lists(elements):
    chars, heads = set(), set()
    for e in elements:
        if e.kind == CHARACTER and e.text.strip():
            n = clean_name(e.text)
            if n:
                chars.add(n)
        elif e.kind == SCENE and e.text.strip():
            pre, loc, _ = parse_heading(e.text)
            if loc:
                heads.add(f"{pre} {loc}".strip())
    return sorted(chars), sorted(heads)


def _words(t):
    return len(t.split())


def character_stats(elements):
    speak = collections.OrderedDict()
    scene_no, cur = 0, None
    for e in elements:
        if e.kind == SCENE:
            scene_no += 1
        elif e.kind == CHARACTER:
            cur = clean_name(e.text)
            if cur:
                rec = speak.setdefault(cur, [0, 0, set()])
                rec[0] += 1
                rec[2].add(scene_no)
        elif e.kind in (DIALOGUE, LYRICS) and cur:
            speak[cur][1] += _words(e.text)
        elif e.kind not in (PAREN,):
            if e.kind not in (DIALOGUE, LYRICS):
                cur = None
    return speak


def script_stats(elements, meta=None):
    meta = meta or {}
    lay = paginate(elements, meta=meta, include_empty=False)
    _n, om, _runs = analyze(elements)
    printed = [e for e, o in zip(elements, om) if not o]
    words, counts = collections.Counter(), collections.Counter()
    for e in printed:
        if e.text.strip():
            words[e.kind] += _words(e.text)
            counts[e.kind] += 1
    total_words = sum(words.values())
    chars, heads = collect_lists(printed)
    scenes = scene_breakdown(elements, meta)

    locs = collections.OrderedDict()
    for sn in scenes:
        d = locs.setdefault(sn["loc"], {"loc": sn["loc"], "scenes": 0, "eighths": 0, "ie": set()})
        d["scenes"] += 1
        d["eighths"] += sn["eighths"]
        if sn["ie"]:
            d["ie"].add(sn["ie"])
    speak = character_stats(printed)
    return {
        "title": meta.get("title") or "Untitled",
        "pages": len(lay.pages), "scenes": lay.scene_count, "omitted": lay.omitted_count,
        "total_words": total_words, "dialogue_words": words[DIALOGUE],
        "dialogue_share": 100.0 * words[DIALOGUE] / (total_words or 1),
        "speaking_characters": len(chars),
        "unique_locations": len({parse_heading(h)[1] for h in heads}),
        "length_eighths": sum(sn["eighths"] for sn in scenes),
        "elements": [(k, label(k), counts[k], words[k]) for k in ELEMENTS],
        "characters": [{"name": n, "speeches": r[0], "words": r[1], "scenes": len(r[2])}
                       for n, r in sorted(speak.items(), key=lambda kv: (-kv[1][1], -kv[1][0]))],
        "locations": sorted(locs.values(), key=lambda d: (-d["scenes"], -d["eighths"], d["loc"])),
        "int_ext": [(ie, sum(1 for sn in scenes if sn["ie"] == ie)) for ie in IE_GROUPS],
        "time_of_day": [(g, sum(1 for sn in scenes if sn["grp"] == g),
                         sum(sn["eighths"] for sn in scenes if sn["grp"] == g)) for g in TOD_GROUPS],
        "longest_scenes": [{"label": sn["label"], "heading": sn["heading"], "eighths": sn["eighths"], "page": sn["page"]}
                           for sn in sorted(scenes, key=lambda sn: -sn["eighths"])[:10]],
    }


def stats_text(st):
    total = sum(r[3] for r in st["elements"]) or 1
    out = [_S('CORE_TEXT', 'script_statistics_v0', v0=st['title']), "=" * 50,
           _S('CORE_TEXT', 'pages_approx_v0', v0=st['pages']),
           f"Scenes:               {st['scenes']}" + (_S('CORE_TEXT', 'v0_omitted', v0=st['omitted']) if st["omitted"] else ""),
           _S('CORE_TEXT', 'speaking_characters_v0', v0=st['speaking_characters']), _S('CORE_TEXT', 'unique_locations_v0', v0=st['unique_locations']),
           _S('CORE_TEXT', 'total_words_v0', v0=st['total_words']),
           _S('CORE_TEXT', 'dialogue_share_v0_1f_of_words', v0=st['dialogue_share']), "",
           f"{'Element':<16}{'Count':>8}{'Words':>9}"]
    for k, _lbl, n, w in st["elements"]:
        out.append(f"{k:<16}{n:>8}{w:>9}")
    return "\n".join(out) + "\n"


def report_text(kind, elements, meta) -> str:
    if kind in EXTRA_REPORTS:
        import scriptextras
        return scriptextras.blocks_text(*scriptextras.report_blocks(kind, elements, meta))
    if kind in ("cast", "sets", "daynight", "scenelist"):
        return report_plain(kind, elements, meta)
    if kind == "stats":
        return stats_text(script_stats(elements, meta))
    if kind == "tags":
        return tag_report_text(elements, meta)
    lay = paginate(elements, meta=meta, include_empty=False)
    all_elements = elements
    _n, _om, _runs = analyze(elements)
    if kind != "scenes":
        elements = [e for e, om in zip(elements, _om) if not om]
    out = []
    if kind == "characters":
        speak = character_stats(elements)
        out += [_S('CORE_TEXT', 'character_report_2'), "=" * 60, f"{'Character':<28}{'Speeches':>9}{'Words':>8}{'Scenes':>8}"]
        for name, (n, w, scn) in sorted(speak.items(), key=lambda kv: -kv[1][1]):
            out.append(f"{name[:27]:<28}{n:>9}{w:>8}{len(scn):>8}")
    elif kind == "scenes":
        out += [_S('CORE_TEXT', 'scene_report_2'), "=" * 70, f"{'#':>4}  {'Page':>4}  Heading"]
        n = 0
        for e in all_elements:
            if e.kind == SCENE and e.text.strip():
                n += 1
                tail = "   [OMITTED]" if e.omit else ""
                pg = lay.scene_pages.get(n)
                pg = lay.page_labels[pg - 1] if pg and pg <= len(lay.page_labels) else "?"
                out.append(f"{e.snum or n:>4}  {pg:>4}  {e.text.strip().upper()}{tail}")
    elif kind == "locations":
        locs = collections.defaultdict(lambda: [0, set()])
        for e in elements:
            if e.kind == SCENE and e.text.strip():
                pre, loc, tod = parse_heading(e.text)
                locs[loc][0] += 1
                if pre:
                    locs[loc][1].add(pre.replace(" ", ""))
        out += [_S('CORE_TEXT', 'location_report_2'), "=" * 60, f"{'Location':<36}{'Scenes':>7}  Int/Ext"]
        for loc, (n, pres) in sorted(locs.items(), key=lambda kv: -kv[1][0]):
            out.append(f"{loc[:35]:<36}{n:>7}  {', '.join(sorted(pres))}")
    elif kind == "notes":
        found = collect_notes(all_elements)
        out += [_S('CORE_TEXT', 'script_notes_2') + (meta.get("title") or "Untitled"), "=" * 70,
                _S('CORE_TEXT', 'script_notes_are_private_they_are_never'), ""]
        if not found:
            out.append(_S('CORE_TEXT', 'there_are_no_script_notes'))
        last_scene = object()
        for _i, scene, k, text, note in found:
            if scene != last_scene:
                last_scene = scene
                out.append("")
                out.append(f"Scene {scene}" if scene is not None else _S('CORE_TEXT', 'before_the_first_scene'))
            snippet = " ".join(text.split())
            snippet = (snippet[:50].rstrip() + "...") if len(snippet) > 50 else snippet
            out.append(f"  [{k}] {snippet}" if snippet else f"  [{k}]")
            out.extend(textwrap.wrap(note, 66, initial_indent="      > ", subsequent_indent="        ") or ["      >"])
    elif kind == "cards":
        out += [_S('CORE_TEXT', 'index_cards') + (meta.get("title") or "Untitled"), "=" * 70]
        for c in scene_cards(all_elements, meta):
            head = (f"{c['label']:>3}" if c.get("label") else "  -") + "  " + (c["heading"].strip().upper() or _S('CORE_TEXT', 'untitled_scene_2'))
            if c["omit"]:
                head += "   [OMITTED]"
            if c["page"]:
                head += f"   (p. {c['page']})"
            out.append(head)
            body = c["synopsis"].strip() or c["auto"]
            if body:
                for part in body.split("\n"):
                    out.extend(textwrap.wrap(part, 64, initial_indent="     ", subsequent_indent="     ") or [""])
            out.append("")
    return "\n".join(out) + "\n"


REPORT_KINDS = [("cast", "Cast List"), ("sets", _S('CORE_TEXT', 'set_list_int_ext_locations')),
                ("daynight", _S('CORE_TEXT', 'day_night_breakdown')), ("scenelist", _S('CORE_TEXT', 'scene_list')),
                ("stats", _S('CORE_TEXT', 'script_statistics')), ("notes", _S('CORE_TEXT', 'script_notes')), ("tags", _S('CORE_TEXT', 'tag_report')),
                ("dialogue", _S('CORE_TEXT', 'dialogue_by_character')), ("revisions", _S('CORE_TEXT', 'revision_report'))]
EXTRA_REPORTS = ("dialogue", "revisions")
REPORT_DEFAULT = ("cast", "sets", "daynight")
_TOD_MAP = {"DAY": "DAY", "MORNING": "DAY", "AFTERNOON": "DAY", "NOON": "DAY", "MIDDAY": "DAY", "DAYTIME": "DAY",
            "NIGHT": "NIGHT", "MIDNIGHT": "NIGHT", "NIGHTTIME": "NIGHT",
            "DAWN": "DAWN", "SUNRISE": "DAWN", "DAYBREAK": "DAWN",
            "DUSK": "DUSK", "SUNSET": "DUSK", "EVENING": "DUSK", "TWILIGHT": "DUSK"}
_TOD_CONT = {"CONTINUOUS", "CONTINUING", "LATER", "SAME", "MOMENTS", "CONT'D", "SIMULTANEOUS"}
TOD_GROUPS = ["DAY", "NIGHT", "DAWN", "DUSK", "OTHER"]
IE_GROUPS = ["INT", "EXT", "INT/EXT", ""]


def fmt_eighths(n):
    n = int(n)
    whole, rem = divmod(n, 8)
    if not rem:
        return str(whole)
    return f"{whole} {rem}/8" if whole else f"{rem}/8"


def _int_ext(pre):
    p = pre.replace(" ", "").replace(".", "").upper()
    if p in ("INT/EXT", "EXT/INT", "I/E", "IE"):
        return "INT/EXT"
    return {"INT": "INT", "EXT": "EXT", "EST": "EXT"}.get(p, "")


def _tod_group(tod, prev):
    t = re.sub(r"\(.*?\)", "", tod).strip().upper()
    words = t.split()
    if not words:
        return prev or "OTHER"
    if t in _TOD_CONT or words[0] in _TOD_CONT:
        return prev or "OTHER"
    return _TOD_MAP.get(words[0], "OTHER")


def _ranges(nums):
    out, nums = [], sorted(set(nums))
    i = 0
    while i < len(nums):
        j = i
        while j + 1 < len(nums) and nums[j + 1] == nums[j] + 1:
            j += 1
        out.append(str(nums[i]) if i == j else f"{nums[i]}-{nums[j]}")
        i = j + 1
    return ", ".join(out)


def scene_breakdown(elements, meta=None):
    lay = paginate(elements, meta=meta)
    nums, omitted, _runs = analyze(elements, omit_thru(meta))
    height = collections.defaultdict(float)
    for pg in lay.pages:
        rows = sorted({ln.row for ln in pg})
        last_src = None
        for k, r in enumerate(rows):
            at = [ln.src for ln in pg if ln.row == r and ln.src is not None]
            src = at[0] if at else last_src
            last_src = src
            if src is not None:
                height[src] += (rows[k + 1] - r) if k + 1 < len(rows) else 1
    lpp = float(LINES_PER_PAGE)
    scenes, cur, prev = [], None, None

    def close():
        if cur is not None:
            cur["eighths"] = max(1, int(round(cur.pop("lines") * 8 / lpp)))
    for i, e in enumerate(elements):
        if omitted[i]:
            close()
            cur = None
            continue
        if e.kind == SCENE and e.text.strip():
            close()
            pre, loc, tod = parse_heading(e.text)
            prev = _tod_group(tod, prev)
            cur = {"num": nums[i], "heading": " ".join(e.text.split()).upper(), "ie": _int_ext(pre), "loc": loc or _S('CORE_TEXT', 'no_location'),
                   "tod": tod, "grp": prev, "label": elements[i].snum or str(nums[i]),
                   "page": (lay.page_labels[lay.scene_pages[nums[i]] - 1] if lay.scene_pages.get(nums[i]) else None), "lines": height.get(i, 0.0), "chars": []}
            scenes.append(cur)
        elif cur is not None:
            cur["lines"] += height.get(i, 0.0)
            if e.kind == CHARACTER and e.text.strip():
                n = clean_name(e.text)
                if n and n not in cur["chars"]:
                    cur["chars"].append(n)
    close()
    return scenes


class _Report:

    def __init__(self, title, sub, width):
        self.title, self.sub, self.width = title, sub, width
        self.lines = []
        self.heads = {}
        self.blocks = []

    def blank(self):
        if self.lines and self.lines[-1][0]:
            self.lines.append(([], None))

    def text(self, text, col=0, bold=False, hid=None):
        self.blocks.append(("heading" if bold else "text", str(text)))
        for para in str(text).split("\n"):
            for ln in textwrap.wrap(para, max(8, self.width - col), subsequent_indent="   ") or [""]:
                self.lines.append(([(col, ln, bold)], hid))

    def table(self, cols, rows, total=None):
        def _flat(v):
            return "  \u00b7  ".join(p.strip() for p in str(v).split("\n") if p.strip())
        self.blocks.append(("table", [(c[0], c[2]) for c in cols],
                            [[_flat(v) for v in r] for r in rows], [_flat(v) for v in total] if total else None))
        gap = 2
        cols = [(i,) + tuple(c) for i, c in enumerate(cols)]

        def flex(cs):
            return self.width - sum(c[2] for c in cs if c[2]) - gap * (len(cs) - 1)
        while flex(cols) < 14 and any(c[4] for c in cols):
            k = max(j for j, c in enumerate(cols) if c[4])
            cols.pop(k)
        fw, xs, x = flex(cols), [], 0
        for c in cols:
            xs.append(x)
            x += (c[2] or fw) + gap
        head = [(xs[j], c[1], True) for j, c in enumerate(cols)]
        hid = len(self.heads)
        self.heads[hid] = [head, [(0, "", True, self.width)]]
        self.lines.extend((h, None) for h in self.heads[hid])
        for row in list(rows) + ([total] if total else []):
            cells = []
            height = 1
            wrapped = {}
            for j, c in enumerate(cols):
                val = str(row[c[0]])
                if c[2] is None:
                    ls = []
                    for para in val.split("\n"):
                        ls += textwrap.wrap(para, fw, subsequent_indent="   ") or [""]
                    wrapped[j] = ls
                    height = max(height, len(ls))
            for k in range(height):
                cells = []
                for j, c in enumerate(cols):
                    if c[2] is None:
                        t = wrapped[j][k] if k < len(wrapped[j]) else ""
                        cells.append((xs[j], t, bool(total) and row is total))
                    elif k == 0:
                        val = str(row[c[0]])
                        col = xs[j] + (c[2] - len(val) if c[3] == "r" else 0)
                        cells.append((max(0, col), val, bool(total) and row is total))
                self.lines.append((cells, hid))

    def plain(self):
        out = []
        for cells, _h in self.lines:
            s = ""
            for c in cells:
                if len(c) > 3:
                    s += " " * max(0, c[0] - len(s)) + "-" * c[3]
                else:
                    s += " " * max(0, c[0] - len(s)) + c[1]
            out.append(s.rstrip())
        return "\n".join(out)


def _report_width(page=True):
    cols = int(PAGE_W / CW)
    margin = 8 if PAGE_RIGHT >= 62 else 6
    return max(30, cols - 2 * margin), margin


def build_report(kind, elements, meta=None):
    meta = meta or {}
    width, _m = _report_width()
    label = dict(REPORT_KINDS).get(kind, kind)
    rpt = _Report(label, (meta.get("title") or "Untitled"), width)
    if kind in ("stats", "notes", "tags") + EXTRA_REPORTS:
        for ln in report_text(kind, elements, meta).split("\n"):
            rpt.text(ln) if len(ln) > width else rpt.lines.append(([(0, ln, False)] if ln else [], None))
        return rpt
    scenes = scene_breakdown(elements, meta)
    total_len = sum(s["eighths"] for s in scenes)
    if kind == "cast":
        stats, order = {}, []
        nums, omitted, _r = analyze(elements, omit_thru(meta))
        sn, cur = None, None
        pages = {s["num"]: s["page"] for s in scenes}
        for i, e in enumerate(elements):
            if omitted[i]:
                cur = None
                continue
            if nums[i] is not None:
                sn, cur = nums[i], None
            if e.kind == CHARACTER and e.text.strip():
                cur = clean_name(e.text)
                if cur:
                    if cur not in stats:
                        stats[cur] = {"speeches": 0, "words": 0, "scenes": set(), "first": sn}
                        order.append(cur)
                    stats[cur]["speeches"] += 1
                    if sn is not None:
                        stats[cur]["scenes"].add(sn)
            elif e.kind in (DIALOGUE, LYRICS) and cur:
                stats[cur]["words"] += _words(e.text)
            elif e.kind not in SPEECH:
                cur = None
        rows = [[str(k + 1), n, str(stats[n]["speeches"]), str(stats[n]["words"]), str(len(stats[n]["scenes"])),
                 (f"sc {stats[n]['first']}, p.{pages.get(stats[n]['first'], '?')}" if stats[n]["first"] is not None else "-")]
                for k, n in enumerate(order)]
        rpt.text(_S('CORE_TEXT', 'speaking_characters_in_order_of_first_appearance'))
        rpt.blank()
        rpt.table([("#", 3, "r", False), ("CHARACTER", None, "l", False), ("SPEECHES", 8, "r", True),
                   ("WORDS", 6, "r", True), ("SCENES", 6, "r", True), ("FIRST", 12, "l", True)], rows,
                  total=["", f"{len(order)} characters", str(sum(stats[n]["speeches"] for n in order)),
                         str(sum(stats[n]["words"] for n in order)), "", ""])
        rpt.blank()
        rpt.text(_S('CORE_TEXT', 'scenes_by_character'), bold=True)
        for n in order:
            rpt.text(f"{n}: {_ranges(stats[n]['scenes']) or '-'}")
    elif kind == "sets":
        rpt.text(_S('CORE_TEXT', 'v0_scenes_v1_pages', v0=len(scenes), v1=fmt_eighths(total_len)))
        for ie in IE_GROUPS:
            locs = collections.OrderedDict()
            for s in scenes:
                if s["ie"] == ie:
                    d = locs.setdefault(s["loc"], {"n": [], "len": 0})
                    d["n"].append(s["num"])
                    d["len"] += s["eighths"]
            if not locs:
                continue
            rpt.blank()
            rpt.text({"INT": "INTERIORS", "EXT": "EXTERIORS", "INT/EXT": _S('CORE_TEXT', 'interior_exterior'), "": _S('CORE_TEXT', 'no_int_ext_given')}[ie],
                     bold=True)
            rows = [[f"{loc}\n  Scenes: {_ranges(d['n'])}", str(len(d["n"])), fmt_eighths(d["len"])]
                    for loc, d in sorted(locs.items())]
            rpt.table([("LOCATION", None, "l", False), ("SCENES", 6, "r", False), ("LENGTH", 8, "r", False)], rows,
                      total=[f"{len(locs)} locations", str(sum(len(d["n"]) for d in locs.values())),
                             fmt_eighths(sum(d["len"] for d in locs.values()))])
    elif kind == "daynight":
        rows = []
        for g in TOD_GROUPS:
            sel = [s for s in scenes if s["grp"] == g]
            if sel:
                cnt = [str(sum(1 for s in sel if s["ie"] == ie)) for ie in ("INT", "EXT", "INT/EXT")]
                rows.append([g] + cnt + [str(len(sel)), fmt_eighths(sum(s["eighths"] for s in sel))])
        rpt.table([("TIME", 7, "l", False), ("INT", 5, "r", False), ("EXT", 5, "r", False), ("I/E", 5, "r", True),
                   ("SCENES", 6, "r", False), ("LENGTH", None, "r", False)], rows,
                  total=["TOTAL"] + [str(sum(1 for s in scenes if s["ie"] == ie)) for ie in ("INT", "EXT", "INT/EXT")]
                  + [str(len(scenes)), fmt_eighths(total_len)])
        for g in TOD_GROUPS:
            sel = [s for s in scenes if s["grp"] == g]
            if not sel:
                continue
            rpt.blank()
            rpt.text(_S('CORE_TEXT', 'g_v1_scenes_v2_pages', g=g, v1=len(sel), v2=fmt_eighths(sum(s['eighths'] for s in sel))), bold=True)
            rpt.table([("SC", 4, "r", False), ("PG", 4, "r", False), ("LENGTH", 6, "r", False), (_S('CORE_TEXT', 'scene_heading'), None, "l", False)],
                      [[s["label"], str(s["page"] or ""), fmt_eighths(s["eighths"]), s["heading"]] for s in sel])
    elif kind == "scenelist":
        rows = [[s["label"], str(s["page"] or ""), fmt_eighths(s["eighths"]),
                 s["heading"] + ("\n  Cast: " + ", ".join(s["chars"]) if s["chars"] else "")] for s in scenes]
        rpt.table([("SC", 4, "r", False), ("PG", 4, "r", False), ("LENGTH", 6, "r", False), (_S('CORE_TEXT', 'scene_heading_cast'), None, "l", False)],
                  rows, total=["", "", fmt_eighths(total_len), f"{len(scenes)} scenes"])
    return rpt


def report_blocks(kind, elements, meta=None):
    meta = meta or {}
    label = dict(REPORT_KINDS).get(kind, kind)
    sub = meta.get("title") or "Untitled"
    if kind in EXTRA_REPORTS:
        import scriptextras
        return scriptextras.report_blocks(kind, elements, meta)
    if kind in ("cast", "sets", "daynight", "scenelist"):
        r = build_report(kind, elements, meta)
        return r.title, r.sub, r.blocks
    blocks = []
    if kind in ("characters", "locations"):
        _n, om, _runs = analyze(elements)
        printed = [e for e, o in zip(elements, om) if not o]
    if kind == "characters":
        label = _S('CORE_TEXT', 'character_report')
        rows = [[name, str(n), str(w), str(len(scn))]
                for name, (n, w, scn) in sorted(character_stats(printed).items(), key=lambda kv: -kv[1][1])]
        if rows:
            blocks.append(("table", [("Character", "l"), ("Speeches", "r"), ("Words", "r"), ("Scenes", "r")], rows, None))
        else:
            blocks.append(("text", _S('CORE_TEXT', 'there_are_no_speaking_characters')))
    elif kind == "scenes":
        label = _S('CORE_TEXT', 'scene_report')
        lay = paginate(elements, meta=meta, include_empty=False)
        rows, n = [], 0
        for e in elements:
            if e.kind == SCENE and e.text.strip():
                n += 1
                pg = lay.scene_pages.get(n)
                pg = lay.page_labels[pg - 1] if pg and pg <= len(lay.page_labels) else "?"
                rows.append([str(e.snum or n), pg, e.text.strip().upper(), "Omitted" if e.omit else ""])
        if rows:
            blocks.append(("table", [("#", "r"), ("Page", "r"), ("Heading", "l"), ("Status", "l")], rows, None))
        else:
            blocks.append(("text", _S('CORE_TEXT', 'there_are_no_scenes')))
    elif kind == "locations":
        label = _S('CORE_TEXT', 'location_report')
        locs = collections.defaultdict(lambda: [0, set()])
        for e in printed:
            if e.kind == SCENE and e.text.strip():
                pre, loc, _tod = parse_heading(e.text)
                locs[loc][0] += 1
                if pre:
                    locs[loc][1].add(pre.replace(" ", ""))
        rows = [[loc, str(n), ", ".join(sorted(pres))] for loc, (n, pres) in sorted(locs.items(), key=lambda kv: -kv[1][0])]
        if rows:
            blocks.append(("table", [("Location", "l"), ("Scenes", "r"), ("Int/Ext", "l")], rows, None))
        else:
            blocks.append(("text", _S('CORE_TEXT', 'there_are_no_locations')))
    elif kind == "notes":
        label = _S('CORE_TEXT', 'script_notes')
        blocks.append(("text", _S('CORE_TEXT', 'script_notes_are_private_they_are_never_2')))
        rows = []
        for _i, scene, k, text, note in collect_notes(elements):
            snippet = " ".join(text.split())
            snippet = (snippet[:50].rstrip() + "...") if len(snippet) > 50 else snippet
            rows.append([str(scene) if scene is not None else "-", k, snippet, " ".join(note.split())])
        if rows:
            blocks.append(("table", [("Scene", "r"), ("Element", "l"), ("Text", "l"), ("Note", "l")], rows, None))
        else:
            blocks.append(("text", _S('CORE_TEXT', 'there_are_no_script_notes')))
    elif kind == "cards":
        label = _S('CORE_TEXT', 'index_card_report')
        rows = []
        for c in scene_cards(elements, meta):
            body = " ".join((c["synopsis"].strip() or c["auto"] or "").split())
            rows.append([c["label"] or "-", c["page"] or "", (c["heading"].strip().upper() or _S('CORE_TEXT', 'untitled_scene_2')),
                         "Omitted" if c["omit"] else "", body])
        if rows:
            blocks.append(("table", [("#", "r"), ("Page", "r"), ("Heading", "l"), ("Status", "l"), ("Synopsis", "l")], rows, None))
        else:
            blocks.append(("text", _S('CORE_TEXT', 'there_are_no_index_cards')))
    elif kind == "tags":
        label = _S('CORE_TEXT', 'tag_report')
        tb = meta.get("tags")
        if not isinstance(tb, dict) or not any(sp for el in elements for sp in el.tags):
            blocks.append(("text", _S('CORE_TEXT', 'nothing_in_this_script_has_been_tagged')))
            return label, sub, blocks
        nums, omitted, _r = analyze(elements, omit_thru(meta))
        lay = paginate(elements, meta=meta, include_empty=False)
        page_of = {}
        for pi, page in enumerate(lay.pages):
            for ln in page:
                if ln.src is not None and ln.src not in page_of:
                    page_of[ln.src] = lay.page_labels[pi] if pi < len(lay.page_labels) else str(pi + 1)
        where, scene_label, scene_head, scene_page = {}, "", "", ""
        for i, el in enumerate(elements):
            if nums[i] is not None:
                scene_label, scene_head = el.snum or str(nums[i]), el.text.strip().upper()
                scene_page = page_of.get(i, "")
            where[i] = (scene_label, scene_head, scene_page)
        items = {t["id"]: t for t in tb["items"]}
        hits = collections.defaultdict(list)
        for i, el in enumerate(elements):
            if omitted[i]:
                continue
            for a, z, tid in el.tags:
                if tid in items:
                    hits[tid].append(i)
        rows = []
        for cat in tb["cats"]:
            for t in sorted((t for t in tb["items"] if t["cat"] == cat["id"] and hits.get(t["id"])),
                            key=lambda t: t["name"].casefold()):
                seen, refs = set(), []
                for i in hits[t["id"]]:
                    lab, _h, _pg = where[i]
                    pg = page_of.get(i, "")
                    if (lab, pg) not in seen:
                        seen.add((lab, pg))
                        refs.append(("Sc " + lab if lab else _S('CORE_TEXT', 'before_1st_scene')) + (f" p.{pg}" if pg else ""))
                rows.append([cat["name"], t["name"], str(len(hits[t["id"]])), "; ".join(refs)])
        blocks.append(("heading", _S('CORE_TEXT', 'by_category_2')))
        blocks.append(("table", [("Category", "l"), ("Tag", "l"), ("Count", "r"), ("Where", "l")], rows, None))
        by_scene = collections.OrderedDict()
        for i in sorted({i for lst in hits.values() for i in lst}):
            by_scene.setdefault(where[i][:3], set()).add(i)
        srows = []
        for (lab, head, pg), idxs in by_scene.items():
            per_cat = collections.defaultdict(list)
            for tid, lst in hits.items():
                n = sum(1 for i in lst if i in idxs)
                if n:
                    per_cat[items[tid]["cat"]].append(items[tid]["name"] + (f" x{n}" if n > 1 else ""))
            parts = [f"{cat['name']}: " + ", ".join(sorted(per_cat[cat["id"]], key=str.casefold))
                     for cat in tb["cats"] if per_cat.get(cat["id"])]
            srows.append([lab or "-", pg, head, "  \u00b7  ".join(parts)])
        blocks.append(("heading", _S('CORE_TEXT', 'by_scene_2')))
        blocks.append(("table", [("Scene", "r"), ("Page", "r"), ("Heading", "l"), ("Tags", "l")], srows, None))
    return label, sub, blocks


def report_plain(kind, elements, meta=None):
    r = build_report(kind, elements, meta)
    return f"{r.title.upper()}  -  {r.sub}\n" + "=" * min(70, r.width) + "\n" + r.plain() + "\n"


def report_streams(F, kinds, elements, meta, wm=None, wm_F=None):
    streams = []
    width, margin = _report_width()
    x0 = margin * CW
    _d = datetime.date.today()
    today = f"{_d.strftime('%B')} {_d.day}, {_d.year}"
    cap = max(10, int((PAGE_H - 144) // 12) - 3)
    for kind in kinds:
        rpt = build_report(kind, elements, meta)
        pages, cur, used = [], [], 0
        for cells, hid in rpt.lines:
            if used >= cap:
                pages.append(cur)
                cur, used = [], 0
                if hid is not None:
                    for h in rpt.heads[hid]:
                        cur.append(h)
                        used += 1
            if used == 0 and not cells and not cur:
                continue
            cur.append(cells)
            used += 1
        pages.append(cur)
        for n, pg in enumerate(pages):
            s = []
            if wm and wm["layer"] == "behind":
                s.append(_watermark_stream(wm_F or F, wm))
            hy = PAGE_H - 43
            right = x0 + width * CW
            s.append(F.text(x0, hy, rpt.title, True))
            s.append(F.text(right - F.width(today), hy, today))
            s.append(F.text(x0, hy - 12, rpt.sub + ("  (continued)" if n else "")))
            pn = _S('CORE_TEXT', 'page_v0_of_v1', v0=n + 1, v1=len(pages))
            s.append(F.text(right - F.width(pn), hy - 12, pn))
            s.append(f"q 0.75 w {x0:.2f} {hy - 18:.2f} m {right:.2f} {hy - 18:.2f} l S Q\n")
            for r, cells in enumerate(pg):
                y = PAGE_H - 72 - 9 - 12 * (r + 3)
                for c in cells:
                    if len(c) > 3:
                        s.append(f"q 0.5 w {x0 + c[0] * CW:.2f} {y + 3:.2f} m {x0 + (c[0] + c[3]) * CW:.2f} {y + 3:.2f} l S Q\n")
                    elif c[1]:
                        s.append(F.text(x0 + c[0] * CW, y, c[1], c[2]))
            if wm and wm["layer"] == "over":
                s.append(_watermark_stream(wm_F or F, wm))
            streams.append("".join(s))
    return streams


def build_reports_pdf(elements, meta, kinds, **kw) -> bytes:
    return build_pdf(elements, meta, reports=kinds, reports_only=True, **kw)


ENC_MAGIC = b"KWX-ENC1\n"
_PBKDF2_ROUNDS = 200_000


class PasswordRequired(Exception):
    pass


class WrongPassword(Exception):
    pass


def _file_keys(password, salt):
    k = hashlib.pbkdf2_hmac("sha256", password.encode("utf-8"), salt, _PBKDF2_ROUNDS, dklen=64)
    return k[:32], k[32:]


def encrypt_bytes(data, password):
    import hmac
    salt, nonce = os.urandom(16), os.urandom(16)
    ek, mk = _file_keys(password, salt)
    body = ENC_MAGIC + salt + nonce + aes_ctr(ek, nonce, data)
    return body + hmac.new(mk, body, hashlib.sha256).digest()


def decrypt_bytes(blob, password):
    import hmac
    if not blob.startswith(ENC_MAGIC) or len(blob) < len(ENC_MAGIC) + 32 + 32:
        raise ValueError(_S('CORE_TEXT', 'this_is_not_a_protected_script'))
    o = len(ENC_MAGIC)
    salt, nonce, body, mac = blob[o:o + 16], blob[o + 16:o + 32], blob[o + 32:-32], blob[-32:]
    ek, mk = _file_keys(password, salt)
    if not hmac.compare_digest(hmac.new(mk, blob[:-32], hashlib.sha256).digest(), mac):
        raise WrongPassword(_S('CORE_TEXT', 'that_password_is_not_right_or_the'))
    return aes_ctr(ek, nonce, body)


def is_protected(path):
    try:
        with open(path, "rb") as fh:
            if fh.read(len(ENC_MAGIC)) == ENC_MAGIC:
                return True
        info = restricted_info(path)
        return bool(info and info.get("password"))
    except OSError:
        return False


RO_MAGIC = b"KWX-RO1"
RO_MANIFEST, RO_PAYLOAD, RO_SIGNATURE = "manifest.json", "script.osf.enc", "signature"
_RO_SECRET = hashlib.sha256(b"Kinowright/KWX-RO/1/" + bytes(range(7, 250, 11))).digest()
_RO_ROUNDS = 100_000
_RO_MAX = 256 * 1024 * 1024

RO_PERMS = [
    ("copy", _S('CORE_TEXT', 'copy_text_to_the_clipboard'), False),
    ("save_as", _S('CORE_TEXT', 'save_an_editable_copy_save_as_save'), False),
    ("export", _S('CORE_TEXT', 'export_pdf_final_draft_fountain_html_text'), False),
    ("print", _S('CORE_TEXT', 'print_print_preview'), False),
    ("table_read", _S('CORE_TEXT', 'table_read_read_the_script_aloud'), True),
]
RO_PERM_KEYS = [k for k, _l, _d in RO_PERMS]


class ReadOnlyError(Exception):
    pass


class TamperedFile(ValueError):
    pass


def _ro_keys(password, salt):
    secret = _RO_SECRET + (password or "").encode("utf-8")
    k = hashlib.pbkdf2_hmac("sha256", secret, salt, _RO_ROUNDS, dklen=64)
    return k[:32], k[32:]


def _ro_mac(mk, manifest, payload):
    import hmac
    msg = RO_MAGIC + struct.pack(">II", len(manifest), len(payload)) + manifest + payload
    return hmac.new(mk, msg, hashlib.sha256).hexdigest().encode("ascii")


def is_restricted_bytes(raw):
    if raw[:2] != b"PK":
        return False
    try:
        with zipfile.ZipFile(io.BytesIO(raw)) as z:
            return z.comment == RO_MAGIC
    except (zipfile.BadZipFile, OSError):
        return False


def build_restricted(osf_bytes, perms, password=None, title=""):
    salt, nonce = os.urandom(16), os.urandom(16)
    ek, mk = _ro_keys(password, salt)
    payload = aes_ctr(ek, nonce, osf_bytes)
    manifest = json.dumps({
        "format": "KWX-RO", "version": 1, "title": str(title or "")[:200],
        "created": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "password": bool(password),
        "perms": {k: bool((perms or {}).get(k)) for k in RO_PERM_KEYS},
        "salt": base64.b64encode(salt).decode("ascii"), "nonce": base64.b64encode(nonce).decode("ascii"),
    }, sort_keys=True, separators=(",", ":")).encode("utf-8")
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w", zipfile.ZIP_STORED) as z:
        z.comment = RO_MAGIC
        z.writestr(RO_MANIFEST, manifest)
        z.writestr(RO_PAYLOAD, payload)
        z.writestr(RO_SIGNATURE, _ro_mac(mk, manifest, payload))
    return buf.getvalue()


def _ro_parts(raw):
    try:
        with zipfile.ZipFile(io.BytesIO(raw)) as z:
            infos = z.infolist()
            names = [i.filename for i in infos]
            if (z.comment != RO_MAGIC or sorted(names) != sorted([RO_MANIFEST, RO_PAYLOAD, RO_SIGNATURE])
                    or any(i.compress_type != zipfile.ZIP_STORED or i.file_size > _RO_MAX for i in infos)):
                raise TamperedFile(_S('CORE_TEXT', 'this_read_only_script_has_been_modified'))
            manifest, payload, sig = z.read(RO_MANIFEST), z.read(RO_PAYLOAD), z.read(RO_SIGNATURE)
        info = json.loads(manifest.decode("utf-8"))
        if not isinstance(info, dict) or info.get("format") != "KWX-RO" or info.get("version") != 1:
            raise ValueError
        base64.b64decode(info["salt"], validate=True), base64.b64decode(info["nonce"], validate=True)
    except TamperedFile:
        raise
    except Exception:
        raise TamperedFile(_S('CORE_TEXT', 'this_read_only_script_is_damaged_or'))
    return manifest, info, payload, sig


def restricted_info(path):
    try:
        with open(path, "rb") as fh:
            raw = fh.read()
        if not is_restricted_bytes(raw):
            return None
        return _ro_parts(raw)[1]
    except (TamperedFile, OSError):
        return None


def load_restricted(raw, password=None):
    import hmac
    manifest, info, payload, sig = _ro_parts(raw)
    if info.get("password") and not password:
        raise PasswordRequired(_S('CORE_TEXT', 'this_script_is_password_protected'))
    ek, mk = _ro_keys(password if info.get("password") else None, base64.b64decode(info["salt"]))
    if not hmac.compare_digest(_ro_mac(mk, manifest, payload), sig):
        if info.get("password"):
            raise WrongPassword(_S('CORE_TEXT', 'that_password_is_not_right_or_the_2'))
        raise TamperedFile(_S('CORE_TEXT', 'this_read_only_script_has_been_modified'))
    perms = info.get("perms") if isinstance(info.get("perms"), dict) else {}
    perms = {k: perms.get(k) is True for k in RO_PERM_KEYS}
    return aes_ctr(ek, base64.b64decode(info["nonce"]), payload), perms


def save_restricted(path, elements, meta, perms, password=None):
    meta = dict(meta)
    meta.pop("versions", None)
    meta.pop("beatboard", None)
    keep = used_image_ids(elements, meta)
    meta["images"] = {k: v for k, v in (meta.get("images") or {}).items() if k in keep}
    data = build_restricted(to_osf(elements, meta), perms, password, meta.get("title") or "")
    tmp = path + ".tmp"
    with open(tmp, "wb") as fh:
        fh.write(data)
    os.replace(tmp, path)


OSF_BUILTIN = [SCENE, ACTION, CHARACTER, PAREN, DIALOGUE, TRANSITION, SHOT]
OSF_RUN_ATTRS = ((BOLD, "bold"), (ITALIC, "italic"), (UNDERLINE, "underline"), (STRIKE, "strikethrough"))
OSF_TITLE_KEYS = ("title", "written_by", "author", "based_on", "contact", "draft_date", "copyright",
                  "season_episode", "episode_title", "network", "production_company", "production_no")


def _osf_runs(text, fmt, revs):
    if not text:
        return [("", PLAIN, 0)]
    f = fmt if fmt_active(fmt, len(text)) else [PLAIN] * len(text)
    out, i = [], 0
    while i < len(text):
        key = (tuple(f[i]), revs[i])
        j = i
        while j < len(text) and (tuple(f[j]), revs[j]) == key:
            j += 1
        out.append((text[i:j], key[0], key[1]))
        i = j
    return out


def _osf_style_name(kind):
    return kind


def _osf_title_paras(meta):
    out = [("", "", "")] * 14
    out.append((meta.get("title") or "", "center", "Title"))
    out += [("", "center", "")] * 3
    if meta.get("author"):
        out += [(meta.get("written_by") or _S('CORE_TEXT', 'written_by'), "center", ""), ("", "center", "")]
        out.append((meta["author"], "center", "Author"))
    out += [("", "", "")] * 12
    for k, bm in (("copyright", "Copyright"), ("draft_date", "Draft"), ("contact", "Contact")):
        out.append((meta.get(k) or "", "", bm))
        out.append(("", "", ""))
    return out


def to_osf(elements, meta) -> bytes:
    import uuid
    meta = dict(meta)
    root = ET.Element("document", {"type": _S('CORE_TEXT', 'open_screenplay_format_document'), "version": "40"})
    ET.SubElement(root, "info", uuid=str(uuid.uuid4()).upper(), draft_uuid=str(uuid.uuid4()).upper())
    ET.SubElement(root, "settings", {
        "page_width": str(round(float(meta.get("page_w_in") or 8.5) * 254)),
        "page_height": str(round(float(meta.get("page_h_in") or 11) * 254)),
        "margin_top": "317", "margin_bottom": "220", "margin_left": "317", "margin_right": "317",
        "normal_linesperinch": "6.0", "element_spacing": "1.00",
        "cont_text": str(meta.get("contd_text") or "(CONT'D)"),
        "more_text": str(meta.get("more_text") or "(MORE)"),
        "page_header": str(meta.get("header") or "#."), "page_footer": str(meta.get("footer") or ""),
        "pagenumber_start": str(meta.get("page_start") or 1),
        "revision": str(int(meta.get("revision_color") or 0)),
        "show_revisions": "true", "show_all_revisions": "true"})
    font = meta.get("font_family") or "Courier Screenplay"
    styles = ET.SubElement(root, "styles")
    used = [ACTION]
    for e in elements:
        if e.kind not in used:
            used.append(e.kind)
    ET.SubElement(styles, "style", {"name": "Normal Text", "builtin": "1", "builtin_index": "0",
                                    "font": font, "size": "12"})
    for kind in OSF_BUILTIN + [k for k in used if k not in OSF_BUILTIN]:
        at = {"name": kind}
        if kind in OSF_BUILTIN:
            at.update(builtin="1", builtin_index=str(OSF_BUILTIN.index(kind) + 1))
        at.update(basestyle="Normal Text", font=font, size="12")
        if kind in CAPS:
            at["allcaps"] = "1"
        try:
            if default_align(kind) != "left":
                at["align"] = default_align(kind)
        except (KeyError, IndexError):
            pass
        ET.SubElement(styles, "style", at)
    ET.SubElement(styles, "header_style", basestyle="Normal Text")
    ET.SubElement(styles, "footer_style", basestyle="Normal Text")

    paras = ET.SubElement(root, "paragraphs")
    rights = dual_right_map(elements)
    lefts = set(rights.values())
    for i, e in enumerate(elements):
        pa = {}
        if e.note:
            pa["note"] = e.note
        if e.synopsis:
            pa["synopsis"] = e.synopsis
        if e.card:
            pa["synopsis_color"] = e.card
        if e.omit:
            pa["kw_omit"] = "1"
        if e.sub and e.kind == SCENE:
            pa["kw_sub"] = "1"
        if e.snum:
            pa["kw_snum"] = e.snum
        if e.uid:
            pa["kw_uid"] = e.uid
        if e.tags:
            pa["kw_tags"] = json.dumps(e.tags, separators=(",", ":"))
        if e.alts:
            pa["kw_alts"] = json.dumps(e.alts, separators=(",", ":"))
        if e.plock:
            pa["kw_plock"], pa["kw_plockc"] = e.plock, str(e.plock_c)
        if e.kind == IMAGE and isinstance(e.img, dict):
            pa["kw_image"] = json.dumps(e.img)
        p = ET.SubElement(paras, "para", pa)
        sa = {"basestyle": _osf_style_name(e.kind)}
        if e.align in ALIGN_KEYS and e.align != default_align(e.kind):
            sa["align"] = e.align
        if e.pbreak:
            sa["pagebreakbefore"] = "1"
        if i in lefts:
            sa["dualdialogue"] = "1"
        ET.SubElement(p, "style", sa)
        for run, (fl, fg, bg), rev in _osf_runs(e.text, e.fmt, rev_chars(e)):
            ta = {name: "1" for bit, name in OSF_RUN_ATTRS if fl & bit}
            if fg:
                ta["color"] = fg
            if bg:
                ta["bgcolor"] = bg
            if rev:
                ta["revision"] = str(rev)
            ET.SubElement(p, "text", ta).text = run

    tp = ET.SubElement(root, "titlepage")
    for text, align, bm in _osf_title_paras(meta):
        p = ET.SubElement(tp, "para", {"bookmark": bm} if bm else {})
        ET.SubElement(p, "style", {"basestyle": "Normal Text", **({"align": align} if align else {})})
        ET.SubElement(p, "text", {"underline": "1"} if bm == "Title" and text else {}).text = text

    sp = ET.SubElement(root, "spelling", language="en_US")
    ET.SubElement(sp, "user_dictionary")
    ET.SubElement(sp, "ignored")

    lists = ET.SubElement(root, "lists")
    names = []
    for e in elements:
        if e.kind == CHARACTER and e.text.strip():
            n = re.sub(r"\s*\(.*?\)\s*", " ", e.text).strip()
            if n and n not in names:
                names.append(n)
    ch = ET.SubElement(lists, "characters")
    for n in names:
        ET.SubElement(ch, "character", name=n)
    locs = []
    for e in elements:
        if e.kind == SCENE and e.text.strip():
            m = re.match(r"^\s*(?:INT\./EXT\.|I/E\.?|INT\.?|EXT\.?)\s*(.*?)(?:\s+-\s+[^-]*)?$", e.text, re.I)
            n = (m.group(1) if m else e.text).strip()
            if n and n not in locs:
                locs.append(n)
    lo = ET.SubElement(lists, "locations")
    for n in locs:
        ET.SubElement(lo, "location", name=n)
    for group, tag, vals in (
            ("scene_intros", "scene_intro", ["INT.", "EXT.", "INT./EXT."]),
            ("scene_times", "scene_time", ["DAY", "NIGHT", "MORNING", "AFTERNOON", "EVENING", "LATER",
                                          _S('CORE_TEXT', 'moments_later'), "CONTINUOUS", _S('CORE_TEXT', 'the_next_day')]),
            ("extensions", "extension", ["(V.O.)", "(O.S.)", "(O.C.)", "(SUBTITLE)"]),
            ("transitions", "transition", [_S('CORE_TEXT', 'cut_to'), _S('CORE_TEXT', 'fade_in'), _S('CORE_TEXT', 'fade_out'), _S('CORE_TEXT', 'fade_to'), _S('CORE_TEXT', 'dissolve_to'),
                                           _S('CORE_TEXT', 'back_to'), _S('CORE_TEXT', 'match_cut_to'), _S('CORE_TEXT', 'jump_cut_to'), _S('CORE_TEXT', 'fade_to_black')])):
        g = ET.SubElement(lists, group)
        for v in vals:
            ET.SubElement(g, tag, name=v)
    rc = ET.SubElement(lists, "revision_colors")
    for i, nm in enumerate(["White", "Blue", "Pink", "Yellow", "Green", "Goldenrod", "Buff", "Salmon",
                            "Cherry", "Tan"]):
        ET.SubElement(rc, "revision_color", name=nm, index=str(i), color_name=nm, color_index=str(i),
                      mark="" if i == 0 else "*")
    ET.SubElement(lists, "tag_categories")
    ET.SubElement(lists, "highlight_rules")

    kw = ET.SubElement(root, "kinwright", version="1")
    ET.SubElement(kw, "saved").text = datetime.datetime.now().isoformat()
    ET.SubElement(kw, "meta").text = "\n" + json.dumps(meta, indent=2) + "\n"
    ET.indent(root, space="  ")
    return b'<?xml version="1.0" encoding="UTF-8"?>\n' + ET.tostring(root, encoding="utf-8") + b"\n"


def from_osf(data: bytes):
    root = ET.fromstring(data)
    meta = dict(DEFAULT_META)
    kwm = root.find("kinwright/meta")
    if kwm is not None and (kwm.text or "").strip():
        try:
            meta.update(json.loads(kwm.text))
        except ValueError:
            pass
    else:
        st = root.find("settings")
        if st is not None:
            try:
                meta["page_w_in"] = round(float(st.get("page_width")) / 254, 2)
                meta["page_h_in"] = round(float(st.get("page_height")) / 254, 2)
            except (TypeError, ValueError):
                pass
            if st.get("more_text"):
                meta["more_text"] = st.get("more_text")
            if st.get("cont_text"):
                meta["contd_text"] = st.get("cont_text")
        marks = {"Title": "title", "Author": "author", "Copyright": "copyright",
                 "Draft": "draft_date", "Contact": "contact"}
        for p in root.findall("titlepage/para"):
            k = marks.get(p.get("bookmark"))
            if k:
                meta[k] = "".join(t.text or "" for t in p.findall("text"))
    elements = []
    pending_dual = False
    for p in root.findall("paragraphs/para"):
        sty = p.find("style")
        base = (sty.get("basestyle") if sty is not None else "") or ACTION
        kind = base if base in ELEMENTS else _FDX_IN.get(base, ACTION)
        text, fmt, revs = "", [], []
        for t in p.findall("text"):
            seg = t.text or ""
            if kind != IMAGE:
                seg = seg.replace("\n", " ")
            fl = sum(bit for bit, name in OSF_RUN_ATTRS if (t.get(name) or t.get(name.replace("strikethrough", "strike"))) in ("1", "true"))
            try:
                rv = int(t.get("revision") or 0)
            except ValueError:
                rv = 0
            text += seg
            fmt.extend([(fl, t.get("color") or "", t.get("bgcolor") or "")] * len(seg))
            revs.extend([rv] * len(seg))
        e = Element(kind, text)
        if fmt_active(fmt, len(text)):
            e.fmt = fmt
        if any(revs):
            e.revmap = revs
            e.rev = max(revs)
        al = ((sty.get("align") if sty is not None else "") or "").lower()
        e.align = al if al in ALIGN_KEYS and al != default_align(kind) else ""
        e.pbreak = sty is not None and sty.get("pagebreakbefore") in ("1", "true")
        if kind == CHARACTER:
            if pending_dual:
                e.dual, pending_dual = True, False
            elif sty is not None and sty.get("dualdialogue") in ("1", "true"):
                pending_dual = True
        e.note = p.get("note") or ""
        e.synopsis = p.get("synopsis") or ""
        e.card = p.get("synopsis_color") or ""
        e.omit = p.get("kw_omit") == "1"
        e.sub = kind == SCENE and p.get("kw_sub") == "1"
        e.snum = p.get("kw_snum") or ""
        e.uid = p.get("kw_uid") or ""
        if p.get("kw_tags"):
            try:
                e.tags = json.loads(p.get("kw_tags"))
            except ValueError:
                e.tags = []
        if p.get("kw_alts"):
            try:
                alts = json.loads(p.get("kw_alts"))
                e.alts = [str(a) for a in alts] if isinstance(alts, list) else []
            except ValueError:
                e.alts = []
        e.plock = p.get("kw_plock") or ""
        try:
            e.plock_c = int(p.get("kw_plockc") or 0)
        except ValueError:
            e.plock_c = 0
        if kind == IMAGE and p.get("kw_image"):
            try:
                e.img = json.loads(p.get("kw_image"))
            except ValueError:
                pass
        elements.append(e)
    settle_revisions(elements)
    settle_tags(elements)
    settle_locks(elements, meta)
    return elements, meta


ZIP_MAGIC = b"KWX-Z1"
ZIP_MANIFEST, ZIP_SCRIPT = "manifest.json", "script.osf"


def build_zipped(osf_bytes):
    manifest = json.dumps({
        "format": "KWX", "version": 1,
        "saved": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
    }, sort_keys=True, separators=(",", ":")).encode("utf-8")
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w", zipfile.ZIP_DEFLATED, compresslevel=6) as z:
        z.comment = ZIP_MAGIC
        z.writestr(ZIP_MANIFEST, manifest)
        z.writestr(ZIP_SCRIPT, osf_bytes)
    return buf.getvalue()


def _zip_kind(raw):
    if raw[:2] != b"PK":
        return ""
    try:
        with zipfile.ZipFile(io.BytesIO(raw)) as z:
            return "kwx" if z.comment == ZIP_MAGIC else "legacy"
    except (zipfile.BadZipFile, OSError):
        return ""


def _read_zipped(raw):
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        info = z.getinfo(ZIP_SCRIPT)
        if info.file_size > 512 * 1024 * 1024:
            raise ValueError(_S('CORE_TEXT', 'this_script_file_is_too_large_to'))
        return z.read(info)


def save_native(path, xml_bytes, elements, meta, password=None):
    tmp = path + ".tmp"
    meta = dict(meta)
    keep = used_image_ids(elements, meta)
    meta["images"] = {k: v for k, v in (meta.get("images") or {}).items() if k in keep}
    data = to_osf(elements, meta)
    if path.lower().endswith(".kwx"):
        data = build_zipped(data)
    if password:
        data = encrypt_bytes(data, password)
    with open(tmp, "wb") as fh:
        fh.write(data)
    os.replace(tmp, path)


def _load_legacy_zip(raw):
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        meta = dict(DEFAULT_META)
        meta.update(json.loads(z.read("meta.json")).get("meta", {}))
        rows = [r for r in json.loads(z.read("elements.json")) if r[0] != "Notation"]
        elements = [Element(r[0], r[1], r[2], decode_fmt(r[3] if len(r) > 3 else [], len(r[1])),
                            bool(r[4]) if len(r) > 4 else False,
                            bool(r[5]) if len(r) > 5 else False,
                            r[6] if len(r) > 6 and r[6] in ALIGN_KEYS else "",
                            decode_revmap(r[7], len(r[1])) if len(r) > 7 else [])
                    for r in rows]
        for e, r in zip(elements, rows):
            if len(r) > 8:
                e.note = r[8] if isinstance(r[8], str) else ""
            if len(r) > 9:
                e.synopsis = r[9] if isinstance(r[9], str) else ""
            if len(r) > 10:
                e.card = r[10] if isinstance(r[10], str) else ""
            if len(r) > 11:
                e.pbreak = bool(r[11])
            if len(r) > 12 and isinstance(r[12], dict) and e.kind == IMAGE:
                e.img = r[12]
        settle_revisions(elements)
    return elements, meta


def load_native_ex(path, password=None):
    with open(path, "rb") as fh:
        raw = fh.read()
    perms = None
    if is_restricted_bytes(raw):
        raw, perms = load_restricted(raw, password)
    elif raw.startswith(ENC_MAGIC):
        if not password:
            raise PasswordRequired(_S('CORE_TEXT', 'this_script_is_password_protected'))
        raw = decrypt_bytes(raw, password)
    kind = _zip_kind(raw)
    if kind == "kwx":
        raw = _read_zipped(raw)
        elements, meta = from_osf(raw)
    elif kind == "legacy":
        elements, meta = _load_legacy_zip(raw)
        raw = b""
    else:
        elements, meta = from_osf(raw)
    return raw, elements, meta, perms


def load_native(path, password=None):
    return load_native_ex(path, password)[:3]
