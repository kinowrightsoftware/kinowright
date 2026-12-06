"""Final Draft style extras for KinoWright.

Everything in here is plain Python (no wx) so it can be tested on its own:

  * Format Assistant      format_issues / apply_fix / fix_all
  * Extra reports         report_blocks / blocks_text   ("dialogue", "revisions")
  * Name generator        generate_names
  * Insert helpers        date_text / time_text / SYMBOL_GROUPS
"""
from __future__ import annotations

import base64
import collections
import datetime
import difflib
import hashlib
import random
import re
import textwrap
import zlib

import scriptcore as sc

# --------------------------------------------------------------------------------------
# Format Assistant
# --------------------------------------------------------------------------------------

CODE_EMPTY = "empty"
CODE_SPACES = "spaces"
CODE_NO_PREFIX = "no_prefix"
CODE_NO_TOD = "no_tod"
CODE_CUE_NO_SPEECH = "cue_no_speech"
CODE_SPEECH_NO_CUE = "speech_no_cue"
CODE_PAREN = "paren"
CODE_VARIANT = "variant"
CODE_REPEAT = "repeat"
CODE_EMPTY_SCENE = "empty_scene"

# what the Format Assistant looks for, in the order shown in its options
CHECKS = [
    (CODE_EMPTY, "Empty paragraphs"),
    (CODE_SPACES, "Extra spaces (double, leading or trailing)"),
    (CODE_NO_PREFIX, "Scene headings without INT. / EXT."),
    (CODE_NO_TOD, "Scene headings without a time of day"),
    (CODE_EMPTY_SCENE, "Scene headings followed straight by another heading"),
    (CODE_CUE_NO_SPEECH, "Character names with no dialogue under them"),
    (CODE_SPEECH_NO_CUE, "Dialogue or parentheticals with no character name"),
    (CODE_PAREN, "Parentheticals missing their brackets"),
    (CODE_VARIANT, "Character names that look like typos of another name"),
    (CODE_REPEAT, "Repeated words (the the)"),
]
ALL_CODES = tuple(c for c, _l in CHECKS)

_SPEECH_KINDS = (sc.PAREN, sc.DIALOGUE, sc.LYRICS)
_TEXT_KINDS = (sc.ACTION, sc.DIALOGUE, sc.GENERAL, sc.LYRICS)
_REPEAT_RE = re.compile(r"\b([A-Za-z\u00c0-\u024f']+)([ \t]+)\1\b", re.I)
# words people really do repeat on purpose
_REPEAT_OK = {"had", "that", "no", "so", "very", "bye", "knock", "go", "yeah", "oh", "well", "now", "ha", "ho",
              "ah", "na", "la", "blah", "more", "never", "please", "come", "hush", "yes", "ok", "okay", "hey",
              "hello", "wait", "stop", "run", "again", "tick", "tock", "ding", "dong", "chop", "cha", "boom",
              "bang", "ba", "da", "do", "mm", "hm", "uh", "um", "shh", "sh", "wow", "sorry", "thank", "fire"}


class Issue:
    """One thing the Format Assistant found."""
    __slots__ = ("i", "code", "msg", "fix", "fix_label", "arg")

    def __init__(self, i, code, msg, fix=None, fix_label="", arg=None):
        self.i, self.code, self.msg = i, code, msg
        self.fix, self.fix_label, self.arg = fix, fix_label, arg

    def __repr__(self):
        return f"Issue({self.i}, {self.code!r}, {self.msg!r})"


def reflow_fmt(old, new, fmt):
    """Carry per-character formatting across a change of text."""
    if not fmt or len(fmt) != len(old):
        return []
    out = []
    for tag, i1, i2, j1, j2 in sc._edit_span(old, new):
        if tag == "equal":
            out.extend(fmt[i1:i2])
        elif tag in ("replace", "insert"):
            k = i1 - 1 if i1 > 0 else 0
            st = fmt[min(k, len(fmt) - 1)]
            out.extend([st] * (j2 - j1))
    return out if len(out) == len(new) else []


def _set_text(el, new):
    old = el.text
    if new == old:
        return False
    el.fmt = reflow_fmt(old, new, el.fmt)
    el.text = new
    return True


def _tidy_spaces(text):
    t = re.sub(r"[ \t]{2,}", " ", text)
    return "\n".join(line.strip(" \t") for line in t.split("\n"))


def _name_base(text):
    """(base name, tail) of a character cue: 'JON (V.O.)' -> ('JON', '(V.O.)')."""
    k = text.find("(")
    if k < 0:
        return text.strip(), ""
    return text[:k].strip(), text[k:].strip()


def _is_blank(e):
    return not e.text.strip() and not e.img and not e.note and not e.synopsis and e.kind != sc.IMAGE


def _drop_repeats(text):
    def one(m):
        return m.group(1) if m.group(1).lower() not in _REPEAT_OK else m.group(0)
    return _REPEAT_RE.sub(one, text)


def _name_variants(elements, omitted):
    """{rare name: common name} for names that look like a typo of a more used name."""
    count = collections.Counter()
    for i, e in enumerate(elements):
        if e.kind == sc.CHARACTER and not omitted[i]:
            n = sc.clean_name(e.text)
            if n:
                count[n] += 1
    names = sorted(count, key=lambda n: (-count[n], n))
    found = {}
    for a_i, common in enumerate(names):
        for rare in names[a_i + 1:]:
            if rare in found or count[rare] > 2 or count[common] < 2 * count[rare]:
                continue
            if len(rare) < 3 or re.sub(r"\D", "", rare) != re.sub(r"\D", "", common):
                continue
            if difflib.SequenceMatcher(None, common, rare).ratio() >= 0.84:
                found[rare] = common
    return found


def format_issues(elements, meta=None, codes=None):
    """Look through the script and return a list of Issue, in script order."""
    want = set(codes) if codes is not None else set(ALL_CODES)
    meta = meta or {}
    nums, omitted, _runs = sc.analyze(elements, sc.omit_thru(meta))
    out = []
    n = len(elements)
    variants = _name_variants(elements, omitted) if CODE_VARIANT in want else {}
    paren_wrapped = bool(sc.PRE_TEXT.get(sc.PAREN) or sc.POST_TEXT.get(sc.PAREN))

    def next_real(i):
        j = i + 1
        while j < n and (omitted[j] or elements[j].kind == sc.IMAGE):
            j += 1
        return j if j < n else None

    def prev_real(i):
        j = i - 1
        while j >= 0 and (omitted[j] or elements[j].kind == sc.IMAGE):
            j -= 1
        return j if j >= 0 else None

    for i, e in enumerate(elements):
        if omitted[i] or e.kind == sc.IMAGE:
            continue
        text = e.text
        label = sc.label(e.kind)
        if _is_blank(e):
            if CODE_EMPTY in want and n > 1:
                out.append(Issue(i, CODE_EMPTY, f"Empty {label.lower()} paragraph", "delete", "Delete it"))
            continue
        if CODE_SPACES in want and e.kind != sc.CAST and _tidy_spaces(text) != text:
            out.append(Issue(i, CODE_SPACES, f"{label}: extra spaces", "spaces", "Remove the extra spaces"))
        if e.kind == sc.SCENE:
            pre, loc, tod = sc.parse_heading(text)
            if CODE_NO_PREFIX in want and not pre:
                out.append(Issue(i, CODE_NO_PREFIX, "Scene heading has no INT. or EXT."))
            elif CODE_NO_TOD in want and loc and not tod:
                out.append(Issue(i, CODE_NO_TOD, "Scene heading has no time of day (DAY, NIGHT ...)"))
            if CODE_EMPTY_SCENE in want:
                j = next_real(i)
                if j is not None and elements[j].kind == sc.SCENE and elements[j].text.strip():
                    out.append(Issue(i, CODE_EMPTY_SCENE, "Scene heading is followed by another scene heading"))
        elif e.kind == sc.CHARACTER:
            if CODE_CUE_NO_SPEECH in want:
                j = next_real(i)
                if j is None or elements[j].kind not in _SPEECH_KINDS:
                    out.append(Issue(i, CODE_CUE_NO_SPEECH, f"{sc.clean_name(text)} has nothing to say"))
            if CODE_VARIANT in want:
                base, tail = _name_base(text)
                key = sc.clean_name(text)
                if key in variants:
                    out.append(Issue(i, CODE_VARIANT, f"{key} may be a typo of {variants[key]}", "rename",
                                     f"Change to {variants[key]}", arg=(key, variants[key])))
        elif e.kind in (sc.DIALOGUE, sc.PAREN):
            if CODE_SPEECH_NO_CUE in want:
                j = prev_real(i)
                if j is None or elements[j].kind not in (sc.CHARACTER,) + _SPEECH_KINDS:
                    out.append(Issue(i, CODE_SPEECH_NO_CUE, f"{label} with no character name above it",
                                     "to_action", "Change to Action"))
            if e.kind == sc.PAREN and CODE_PAREN in want and not paren_wrapped:
                t = text.strip()
                if not (t.startswith("(") and t.endswith(")")):
                    out.append(Issue(i, CODE_PAREN, "Parenthetical is missing its ( )", "wrap", "Add the brackets"))
        if CODE_REPEAT in want and e.kind in _TEXT_KINDS and _drop_repeats(text) != text:
            m = next((m for m in _REPEAT_RE.finditer(text) if m.group(1).lower() not in _REPEAT_OK), None)
            word = m.group(1) if m else ""
            out.append(Issue(i, CODE_REPEAT, f"The word \"{word}\" is repeated", "repeat", "Remove the repeat"))
    return out


def apply_fix(elements, issue):
    """Apply the issue's fix to elements (edited in place). Returns True when something changed.
    A 'delete' fix removes the element, so the caller must run format_issues again afterwards."""
    if not issue.fix or not (0 <= issue.i < len(elements)):
        return False
    e = elements[issue.i]
    if issue.fix == "delete":
        if len(elements) > 1 and _is_blank(e):
            del elements[issue.i]
            return True
        return False
    if issue.fix == "spaces":
        return _set_text(e, _tidy_spaces(e.text))
    if issue.fix == "repeat":
        return _set_text(e, _drop_repeats(e.text))
    if issue.fix == "wrap":
        t = e.text.strip()
        if not t:
            return False
        return _set_text(e, ("" if t.startswith("(") else "(") + t + ("" if t.endswith(")") else ")"))
    if issue.fix == "to_action":
        if e.kind in (sc.DIALOGUE, sc.PAREN):
            e.kind = sc.ACTION
            return True
        return False
    if issue.fix == "rename" and issue.arg:
        old, new = issue.arg
        if e.kind != sc.CHARACTER or sc.clean_name(e.text) != old:
            return False
        _base, tail = _name_base(e.text)
        return _set_text(e, new + ((" " + tail) if tail else ""))
    return False


def fix_all(elements, issues):
    """Apply every fixable issue (bottom to top so the indices stay valid). Returns how many were fixed."""
    done = 0
    for iss in sorted((x for x in issues if x.fix), key=lambda x: -x.i):
        if apply_fix(elements, iss):
            done += 1
    return done


# --------------------------------------------------------------------------------------
# Reports: dialogue by character, revision report
# --------------------------------------------------------------------------------------

EXTRA_REPORT_KINDS = [("dialogue", "Dialogue by Character"), ("revisions", "Revision Report")]


def _page_map(elements, meta):
    lay = sc.paginate(elements, meta=meta, include_empty=False)
    page_of = {}
    for pi, page in enumerate(lay.pages):
        for ln in page:
            if ln.src is not None and ln.src not in page_of:
                page_of[ln.src] = lay.page_labels[pi] if pi < len(lay.page_labels) else str(pi + 1)
    return lay, page_of


def _one_line(t):
    return " ".join((t or "").split())


def dialogue_blocks(elements, meta):
    nums, omitted, _r = sc.analyze(elements, sc.omit_thru(meta))
    _lay, page_of = _page_map(elements, meta)
    order, speeches = [], collections.defaultdict(list)
    scene_label = ""
    cur = None          # [name, scene, page, [pieces]]
    for i, e in enumerate(elements):
        if omitted[i]:
            continue
        if nums[i] is not None:
            scene_label = e.snum or str(nums[i])
        if e.kind == sc.CHARACTER and e.text.strip():
            name = sc.clean_name(e.text)
            cur = [name, scene_label, page_of.get(i, ""), []]
            if name:
                if name not in speeches:
                    order.append(name)
                speeches[name].append(cur)
        elif e.kind in _SPEECH_KINDS and cur is not None:
            t = _one_line(e.text)
            if t:
                cur[3].append(f"({t.strip('()')})" if e.kind == sc.PAREN else t)
        elif e.kind != sc.IMAGE:
            cur = None
    blocks = []
    if not order:
        blocks.append(("text", "There are no speaking characters."))
        return blocks
    total_w = sum(len(" ".join(s[3]).split()) for n in order for s in speeches[n])
    blocks.append(("text", f"{len(order)} speaking characters, {total_w} words of dialogue. "
                           "Characters are listed in order of first appearance."))
    for name in order:
        rows = [[s[1] or "-", s[2], " ".join(s[3])] for s in speeches[name] if s[3]]
        words = sum(len(r[2].split()) for r in rows)
        if not rows:
            continue
        blocks.append(("heading", f"{name}  -  {len(rows)} speeches, {words} words"))
        blocks.append(("table", [("Scene", "r"), ("Page", "r"), ("Dialogue", "l")], rows, None))
    return blocks


def revision_blocks(elements, meta):
    lay, page_of = _page_map(elements, meta)
    nums, omitted, _r = sc.analyze(elements, sc.omit_thru(meta))
    by_rev = collections.OrderedDict()
    scene_label, scene_head, scene_page = "", "", ""
    for i, e in enumerate(elements):
        if nums[i] is not None:
            scene_label, scene_head = e.snum or str(nums[i]), e.text.strip().upper()
            scene_page = page_of.get(i, "")
        if e.kind == sc.IMAGE or not e.text.strip():
            continue
        rm = sc.rev_chars(e)
        r = max(rm) if rm else e.rev
        if r <= 0:
            continue
        rec = by_rev.setdefault(r, {"els": 0, "scenes": collections.OrderedDict(), "pages": []})
        rec["els"] += 1
        key = (scene_label, scene_head, scene_page)
        rec["scenes"][key] = rec["scenes"].get(key, 0) + 1
    for pi, page in enumerate(lay.pages):
        label = lay.page_labels[pi] if pi < len(lay.page_labels) else str(pi + 1)
        for r in {ln.rev for ln in page if getattr(ln, "rev", 0)}:
            if r in by_rev and label not in by_rev[r]["pages"]:
                by_rev[r]["pages"].append(label)
    blocks = []
    if not by_rev:
        blocks.append(("text", "There are no revisions in this script. Use Production > Revisions > "
                               "Start / Stop Revisions, then edit; revised text is listed here."))
        return blocks
    locked = int(meta.get("revision_locked") or 0)
    blocks.append(("text", f"Revision rounds locked so far: {locked}. Colours run in the standard order."))
    rows = [[sc.rev_name(r), str(rec["els"]), str(len(rec["scenes"])), str(len(rec["pages"])),
             ", ".join(rec["pages"])] for r, rec in sorted(by_rev.items())]
    blocks.append(("heading", "Summary"))
    blocks.append(("table", [("Colour", "l"), ("Paragraphs", "r"), ("Scenes", "r"), ("Pages", "r"),
                             ("Page numbers", "l")], rows, None))
    for r, rec in sorted(by_rev.items()):
        blocks.append(("heading", f"{sc.rev_name(r)} revisions"))
        srows = [[lab or "-", pg, head or "(before the first scene)", str(k)]
                 for (lab, head, pg), k in rec["scenes"].items()]
        blocks.append(("table", [("Scene", "r"), ("Page", "r"), ("Heading", "l"), ("Paragraphs", "r")], srows, None))
    return blocks


def report_blocks(kind, elements, meta=None):
    meta = meta or {}
    sub = meta.get("title") or "Untitled"
    label = dict(EXTRA_REPORT_KINDS).get(kind, kind)
    if kind == "dialogue":
        return label, sub, dialogue_blocks(elements, meta)
    if kind == "revisions":
        return label, sub, revision_blocks(elements, meta)
    raise KeyError(kind)


def blocks_text(title, sub, blocks, width=78):
    out = [f"{title.upper()}  -  {sub}", "=" * min(70, width), ""]
    for blk in blocks:
        if blk[0] == "heading":
            out += ["", blk[1], "-" * min(len(blk[1]), width)]
        elif blk[0] == "text":
            out += textwrap.wrap(blk[1], width) or [""]
        else:
            cols, rows = blk[1], blk[2]
            widths = []
            for j, (name, _a) in enumerate(cols[:-1]):
                widths.append(min(40, max([len(name)] + [len(r[j]) for r in rows] or [4])))
            lead = sum(w + 2 for w in widths)
            last_w = max(20, width - lead)
            out.append("".join(f"{cols[j][0]:>{w}}  " if cols[j][1] == "r" else f"{cols[j][0]:<{w}}  "
                               for j, w in enumerate(widths)) + cols[-1][0])
            for r in rows:
                head = "".join(f"{r[j][:w]:>{w}}  " if cols[j][1] == "r" else f"{r[j][:w]:<{w}}  "
                               for j, w in enumerate(widths))
                lines = textwrap.wrap(r[-1], last_w) or [""]
                out.append(head + lines[0])
                out += [" " * lead + ln for ln in lines[1:]]
    return "\n".join(out).rstrip() + "\n"


# --------------------------------------------------------------------------------------
# Name generator
# --------------------------------------------------------------------------------------

def _w(s):
    return s.split()


# style -> (female first names, male first names, surnames)
_NAMES = collections.OrderedDict([
    ("English / American", (
        _w("Emma Olivia Charlotte Grace Hannah Megan Rachel Natalie Claire Abigail Lauren Rebecca Sophie Holly Amelia Beth"),
        _w("James Oliver Henry Jack Thomas Daniel Samuel Ryan Nathan Edward Michael George Benjamin Adam Luke Patrick"),
        _w("Smith Taylor Brown Walker Wright Turner Hughes Cooper Bennett Carter Mitchell Reed Hayes Foster Brooks Parker Collins Murray Fletcher Powell"))),
    ("Irish", (
        _w("Aoife Siobhan Niamh Maeve Saoirse Roisin Orla Caoimhe Fiona Eileen Brigid Grainne Deirdre Maureen"),
        _w("Seamus Liam Cian Eoin Declan Padraig Ronan Colm Fergus Donal Cormac Brendan Niall Tadhg"),
        _w("Murphy Kelly Sullivan Walsh Byrne Ryan Doyle Brennan Gallagher Quinn Nolan Fitzgerald Kavanagh Maguire Daly Hogan"))),
    ("Scottish / Welsh", (
        _w("Isla Morag Catriona Elspeth Fiona Ailsa Mairi Rhian Cerys Bethan Seren Megan Eira Gwen"),
        _w("Angus Hamish Callum Duncan Fraser Ewan Rory Gareth Rhys Owain Dylan Iain Alasdair Evan"),
        _w("Campbell Stewart MacDonald Murray Ross Fraser Grant Cameron Davies Evans Jones Griffiths Pritchard Llewellyn Morgan Lloyd"))),
    ("French", (
        _w("Camille Chlo\u00e9 Elodie Margaux Juliette Amelie In\u00e8s Manon Fran\u00e7oise Colette Sylvie Brigitte Lucie Odile"),
        _w("Antoine Luc Julien Etienne Thierry Hugo Maxime Olivier Mathieu Gilles Remy Henri Baptiste Fabrice"),
        _w("Dubois Lefebvre Moreau Laurent Fontaine Girard Rousseau Mercier Lambert Bonnet Faure Roux Marchand Guerin Vidal Blanc"))),
    ("German / Austrian", (
        _w("Anna Greta Lena Katharina Ingrid Heidi Sabine Jana Marlene Helga Lotte Frieda Petra Nina"),
        _w("Lukas Felix Jonas Matthias Stefan Dieter Klaus Anton Florian Johann Ludwig Konrad Markus Rainer"),
        _w("M\u00fcller Schmidt Schneider Fischer Weber Becker Hoffmann Wagner Koch Richter Klein Wolf Neumann Braun Kr\u00fcger Lange"))),
    ("Italian", (
        _w("Giulia Chiara Francesca Elena Valentina Sofia Alessia Lucia Marta Paola Serena Bianca Gianna Rosa"),
        _w("Marco Luca Matteo Giovanni Paolo Antonio Stefano Enzo Carlo Dario Fabio Lorenzo Salvatore Vincenzo"),
        _w("Rossi Russo Ferrari Esposito Bianchi Romano Colombo Ricci Marino Greco Bruno Gallo Conti De Luca Costa Fontana"))),
    ("Spanish / Latin American", (
        _w("Sof\u00eda Camila Valentina Isabella Mar\u00eda Luc\u00eda Carmen Elena Paula Rosa Daniela Marisol Pilar Ximena"),
        _w("Mateo Santiago Diego Carlos Alejandro Javier Miguel Sebasti\u00e1n Andr\u00e9s Rafael Emilio Joaqu\u00edn Ra\u00fal Hugo"),
        _w("Garc\u00eda Rodr\u00edguez Mart\u00ednez L\u00f3pez Hern\u00e1ndez Gonz\u00e1lez P\u00e9rez Ram\u00edrez Torres Flores Morales Ortega Vargas Castillo Ruiz Navarro Cruz"))),
    ("Portuguese / Brazilian", (
        _w("Beatriz Larissa Mariana Ana Carolina Fernanda In\u00eas Leticia Teresa Juliana Rita Helena Bianca Luana"),
        _w("Jo\u00e3o Pedro Rafael Gabriel Tiago Bruno Rui Andr\u00e9 Gustavo Lucas Fernando Caio Mateus Henrique"),
        _w("Silva Santos Oliveira Souza Pereira Costa Almeida Ferreira Rodrigues Carvalho Gomes Martins Ribeiro Lopes Barbosa Teixeira"))),
    ("Russian / Slavic", (
        _w("Natasha Olga Irina Svetlana Katya Tatiana Anya Mila Yelena Zoya Vera Nadia Oksana Dasha"),
        _w("Dmitri Ivan Sergei Alexei Nikolai Viktor Pavel Mikhail Boris Anton Oleg Yuri Andrei Maxim"),
        _w("Ivanov Petrov Smirnov Volkov Kuznetsov Sokolov Popov Lebedev Morozov Novak Kowalski Nowak Horvat Kovac Markovic Orlov"))),
    ("Scandinavian / Dutch", (
        _w("Ingrid Astrid Freja Sigrid Elin Linnea Maja Saga Annika Karin Femke Sanne Liv Hedda"),
        _w("Lars Erik Nils Magnus Anders Soren Olaf Henrik Jens Bjorn Pieter Joost Sven Gunnar"),
        _w("Andersson Johansson Hansen Nielsen Larsen Jensen Lindqvist Berg Dahl Holm de Vries Jansen Bakker Visser van Dijk Smit"))),
    ("Greek / Turkish", (
        _w("Eleni Katerina Sophia Dimitra Ioanna Maria Aylin Elif Zeynep Leyla Selin Defne Nilufer Despina"),
        _w("Nikos Giorgos Dimitris Stavros Kostas Yannis Mehmet Emre Mustafa Kemal Burak Cem Theo Alexandros"),
        _w("Papadopoulos Georgiou Nikolaidis Karras Stavros Yilmaz Kaya Demir Celik Sahin Arslan Dogan Aydin Ozturk Vasilakis Pappas"))),
    ("Arabic / Persian", (
        _w("Layla Amira Fatima Noor Yasmin Salma Samira Hana Zahra Mariam Dalia Rania Shirin Soraya"),
        _w("Omar Karim Tariq Yusuf Samir Khalid Hassan Idris Rashid Nabil Farid Ali Reza Darius"),
        _w("Haddad Nasser Khoury Mansour Farouk Aziz Rahman Saleh Bakr Karimi Rahimi Hosseini Tehrani Jaber Amin Sayegh"))),
    ("Indian / Pakistani", (
        _w("Priya Anjali Meera Kavya Sunita Neha Divya Pooja Aisha Sana Ritu Lakshmi Asha Farah"),
        _w("Arjun Rohan Vikram Rahul Amit Sanjay Aman Ravi Imran Bilal Kabir Nikhil Dev Faisal"),
        _w("Sharma Patel Singh Kumar Gupta Mehta Iyer Reddy Nair Khan Malik Chaudhry Joshi Banerjee Rao Desai"))),
    ("Chinese", (
        _w("Mei Lin Xiu Ying Hua Jing Li Yan Fang Qing Lan Shu Wen Hui Zhen"),
        _w("Wei Jun Ming Hao Chen Bo Tao Jian Lei Feng Kai Yong Hui Peng Long"),
        _w("Wang Li Zhang Liu Chen Yang Huang Zhao Wu Zhou Xu Sun Ma Zhu Hu Guo"))),
    ("Japanese / Korean", (
        _w("Yuki Sakura Hana Akiko Mika Haruka Emi Naomi Min-jung Ji-woo Soo-jin Eun-ji Hye-jin Mi-young"),
        _w("Hiroshi Kenji Takeshi Daisuke Ryo Satoshi Haruto Jun Min-jun Ji-hoon Sung-min Hyun-woo Dong-hyun Tae-yang"),
        _w("Tanaka Sato Suzuki Takahashi Watanabe Yamamoto Nakamura Kobayashi Kim Lee Park Choi Jung Kang Cho Yoon"))),
    ("West African", (
        _w("Amara Adaeze Ngozi Folake Zainab Abena Ama Efua Chidi Nneka Titi Yetunde Kemi Funmi"),
        _w("Chinedu Emeka Kwame Kofi Tunde Segun Ade Obinna Ibrahim Yaw Kwabena Femi Babatunde Ikenna"),
        _w("Okafor Adeyemi Mensah Owusu Bello Okoye Balogh Nwosu Adebayo Boateng Osei Danjuma Eze Okonkwo Appiah Asante"))),
    ("Neutral / Modern", (
        _w("Riley Quinn Avery Rowan Sage Emerson Harper Skyler Jordan Kai Alex Morgan Charlie Jamie"),
        _w("Riley Quinn Avery Rowan Sage Emerson Harper Skyler Jordan Kai Alex Morgan Charlie Jamie"),
        _w("Rivers Stone Hart Lane Marsh Vale Finch Wells Blake Frost Hale Cross Ellis Shaw Rowe West"))),
])
NAME_STYLES = ["Any"] + list(_NAMES)
NAME_GENDERS = ["Any", "Female", "Male"]


def generate_names(style="Any", gender="Any", count=12, rng=None, upper=False, first_only=False, last_only=False):
    """A list of made-up full names. style is one of NAME_STYLES, gender one of NAME_GENDERS."""
    rng = rng or random.Random()
    count = max(1, min(int(count), 200))
    styles = list(_NAMES) if style not in _NAMES else [style]
    out, seen, tries = [], set(), 0
    while len(out) < count and tries < count * 30:
        tries += 1
        st = rng.choice(styles)
        fem, mal, last = _NAMES[st]
        g = gender if gender in ("Female", "Male") else rng.choice(("Female", "Male"))
        first = rng.choice(fem if g == "Female" else mal)
        surname = rng.choice(last)
        name = first if first_only else surname if last_only else f"{first} {surname}"
        if upper:
            name = name.upper()
        if name not in seen:
            seen.add(name)
            out.append(name)
    return out


# --------------------------------------------------------------------------------------
# Insert helpers
# --------------------------------------------------------------------------------------

def date_text(today=None):
    d = today or datetime.date.today()
    return f"{d.strftime('%B')} {d.day}, {d.year}"


def time_text(now=None):
    t = now or datetime.datetime.now()
    h = t.hour % 12 or 12
    return f"{h}:{t.minute:02d} {'AM' if t.hour < 12 else 'PM'}"


def _chars(*points):
    return [chr(p) for p in points]


SYMBOL_GROUPS = collections.OrderedDict([
    ("Punctuation", _chars(0x2014, 0x2013, 0x2026, 0x2018, 0x2019, 0x201C, 0x201D, 0xAB, 0xBB, 0xBF, 0xA1,
                           0xA7, 0xB6, 0x2020, 0x2021, 0x2022, 0xB7)),
    ("Marks and units", _chars(0xA9, 0xAE, 0x2122, 0xB0, 0xB1, 0xD7, 0xF7, 0xB5, 0xB2, 0xB3, 0xBD, 0xBC, 0xBE,
                               0x2116, 0x2264, 0x2265, 0x2260)),
    ("Currency", _chars(0x24, 0xA2, 0xA3, 0xA5, 0x20AC, 0x20A3, 0x20B9, 0x20BD)),
    ("Arrows", _chars(0x2190, 0x2191, 0x2192, 0x2193, 0x21D2, 0x2194)),
    ("Accented capitals", _chars(0xC0, 0xC1, 0xC2, 0xC3, 0xC4, 0xC5, 0xC6, 0xC7, 0xC8, 0xC9, 0xCA, 0xCB,
                                 0xCC, 0xCD, 0xCE, 0xCF, 0xD1, 0xD2, 0xD3, 0xD4, 0xD5, 0xD6, 0xD8, 0x152,
                                 0xD9, 0xDA, 0xDB, 0xDC, 0xDD, 0x178, 0xDF)),
    ("Accented lower case", _chars(0xE0, 0xE1, 0xE2, 0xE3, 0xE4, 0xE5, 0xE6, 0xE7, 0xE8, 0xE9, 0xEA, 0xEB,
                                   0xEC, 0xED, 0xEE, 0xEF, 0xF1, 0xF2, 0xF3, 0xF4, 0xF5, 0xF6, 0xF8, 0x153,
                                   0xF9, 0xFA, 0xFB, 0xFC, 0xFD, 0xFF)),
])


# --------------------------------------------------------------------------------------
# Alternate dialogue: several takes of one paragraph, cycled in place
# --------------------------------------------------------------------------------------

def alt_ok(el):
    return el.kind not in (sc.IMAGE, sc.SCENE)


def alt_add(el):
    """Keep a copy of the current wording as another take; edit the live text freely afterwards."""
    el.alts.append(el.text)
    return len(el.alts) + 1


def alt_cycle(el, step=1):
    """Swap the live text with the next (or previous) take. Returns False when there is only one take."""
    if not el.alts:
        return False
    old = el.text
    if step >= 0:
        new = el.alts.pop(0)
        el.alts.append(old)
    else:
        new = el.alts.pop()
        el.alts.insert(0, old)
    el.text, el.fmt = new, []
    return True


def alt_drop(el):
    """Throw this take away; the next take becomes the live text."""
    if not el.alts:
        return False
    el.text, el.fmt = el.alts.pop(0), []
    return True


def alt_clear(el):
    n = len(el.alts)
    el.alts = []
    return n


# --------------------------------------------------------------------------------------
# Version history: whole-script snapshots kept inside the script's own settings
# --------------------------------------------------------------------------------------

VERSION_LIMIT = 20
AUTO_VERSION_MINUTES = 20


def _digest(elements):
    h = hashlib.sha1()
    for e in elements:
        h.update(repr((e.kind, e.text, tuple(e.fmt), e.omit, e.dual, e.align, e.note, e.synopsis, e.card,
                       e.pbreak, e.sub, e.snum, tuple(e.alts), e.rev)).encode("utf-8", "replace"))
    return h.hexdigest()


def pack_version(elements, name="", auto=False, now=None):
    els = [e.clone() for e in elements]
    raw = sc.to_osf(els, {})
    return {"t": (now or datetime.datetime.now()).isoformat(timespec="seconds"), "name": name or "",
            "auto": bool(auto), "n": len(els), "h": _digest(els),
            "data": base64.b64encode(zlib.compress(raw, 9)).decode("ascii")}


def unpack_version(ver):
    els, _meta = sc.from_osf(zlib.decompress(base64.b64decode(ver["data"])))
    return els


def version_list(meta):
    v = meta.get("versions")
    return v if isinstance(v, list) else []


def add_version(meta, elements, name="", auto=False, now=None):
    """Snapshot the script into meta['versions']. Returns the new entry, or None for an automatic
    snapshot of text that is already the newest version."""
    ver = pack_version(elements, name, auto, now)
    lst = version_list(meta)
    if auto and lst and lst[-1].get("h") == ver["h"]:
        return None
    lst = list(lst) + [ver]
    while len(lst) > VERSION_LIMIT:
        k = next((i for i, v in enumerate(lst[:-1]) if v.get("auto")), 0)
        del lst[k]
    meta["versions"] = lst
    return ver


def should_auto_version(meta, elements, now=None, minutes=AUTO_VERSION_MINUTES):
    lst = version_list(meta)
    if not lst:
        return any(e.text.strip() for e in elements)
    last = lst[-1]
    try:
        age = (now or datetime.datetime.now()) - datetime.datetime.fromisoformat(last["t"])
        if age < datetime.timedelta(minutes=minutes):
            return False
    except (KeyError, ValueError):
        pass
    return last.get("h") != _digest([e.clone() for e in elements])


def delete_version(meta, idx):
    lst = list(version_list(meta))
    if 0 <= idx < len(lst):
        del lst[idx]
        meta["versions"] = lst
        return True
    return False


def version_label(ver):
    try:
        when = datetime.datetime.fromisoformat(ver["t"]).strftime("%b %d, %Y  %H:%M")
    except (KeyError, ValueError):
        when = ver.get("t", "?")
    return when


# --------------------------------------------------------------------------------------
# Story wall and act map (functions keep their old internal names)
# --------------------------------------------------------------------------------------

def board(meta):
    b = meta.get("beatboard")
    if not isinstance(b, dict):
        b = {}
    if not isinstance(b.get("beats"), list):
        b["beats"] = []
    if not isinstance(b.get("pos"), dict):
        b["pos"] = {}
    meta["beatboard"] = b
    return b


def new_beat(b, x, y, text="New beat", color=""):
    import uuid
    beat = {"id": uuid.uuid4().hex[:8], "x": int(x), "y": int(y), "text": text, "color": color}
    b["beats"].append(beat)
    return beat


def scene_key(elements, head):
    return "s:" + (elements[head].uid or str(head))


def story_map(elements, meta):
    """Scenes in script order with a weight (words) and the act they fall in (quarters: 1 / 2 / 2 / 3)."""
    cards = sc.scene_cards(elements, meta)
    weights = [max(8, c["words"]) for c in cards]
    total = float(sum(weights)) or 1.0
    out, run = [], 0.0
    for c, w in zip(cards, weights):
        mid = (run + w / 2.0) / total
        run += w
        act = 1 if mid < 0.25 else 3 if mid > 0.75 else 2
        out.append({"head": c["head"], "label": c["label"] or "", "heading": c["heading"].strip().upper(),
                    "weight": w, "color": c["color"], "omit": c["omit"], "act": act, "page": c["page"] or "",
                    "synopsis": (c["synopsis"].strip() or c["auto"] or ""), "manual": False})
    starts = board(meta).get("act_starts") or {}
    if starts and out:
        idx = {scene_key(elements, m["head"]): i for i, m in enumerate(out)}
        n = len(out)
        k2, k3 = idx.get(starts.get("2")), idx.get(starts.get("3"))
        a2 = k2 if k2 is not None else next((i for i, m in enumerate(out) if m["act"] >= 2), n)
        a3 = k3 if k3 is not None else next((i for i, m in enumerate(out) if m["act"] == 3), n)
        if k2 is None and a2 > a3:
            a2 = a3
        a3 = max(a3, a2)
        for i, m in enumerate(out):
            m["act"] = 1 if i < a2 else 2 if i < a3 else 3
            m["manual"] = k2 is not None or k3 is not None
    return out


def beat_to_scene(beat):
    """Elements for a beat sent to the script: a scene heading carrying the beat as its synopsis."""
    head = sc.Element(sc.SCENE, "INT. LOCATION - DAY")
    head.synopsis = beat.get("text", "")
    head.card = beat.get("color", "")
    return [head, sc.Element(sc.ACTION, "")]


def alt_takes(el):
    """All takes of a paragraph: the live text first, then the stored ones."""
    return [el.text] + list(el.alts)


def alt_paragraphs(elements):
    return [i for i, e in enumerate(elements) if e.alts and e.kind != sc.IMAGE]


def alt_use(el, k):
    """Make take k (1 = first stored take) the live text; the old live text takes its place."""
    if not 1 <= k <= len(el.alts):
        return False
    el.text, el.alts[k - 1] = el.alts[k - 1], el.text
    el.fmt = []
    return True


def alt_delete(el, k):
    if k == 0:
        return alt_drop(el)
    if not 1 <= k <= len(el.alts):
        return False
    del el.alts[k - 1]
    return True


def alt_edit(el, k, text):
    if k == 0:
        el.text, el.fmt = text, []
        return True
    if 1 <= k <= len(el.alts):
        el.alts[k - 1] = text
        return True
    return False
