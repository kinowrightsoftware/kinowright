import bisect
import strings


def T(label):
    return strings.MENU_TITLES.get(label, label)


def S(_group, _key, **kw):
    text = getattr(strings, _group)[_key]
    return text.format(**kw) if kw else text


import contextlib
import copy
import datetime
import functools
import json
import math
import os
import re
import subprocess
import sys
import shutil
import tempfile
import threading
import time
import types
import urllib.parse



def _enable_dpi_awareness():
    if sys.platform != "win32":
        return
    try:
        import ctypes
        try:
            ctypes.windll.user32.SetProcessDpiAwarenessContext(ctypes.c_void_p(-4))
            return
        except Exception:
            pass
        try:
            ctypes.windll.shcore.SetProcessDpiAwareness(2)
            return
        except Exception:
            pass
        ctypes.windll.user32.SetProcessDPIAware()
    except Exception:
        pass


_enable_dpi_awareness()

import wx
import wx.adv
import wx.lib.mixins.listctrl as listmix
try:
    import wx.lib.agw.ribbon as RB
except Exception:
    RB = None

import scriptcore as sc
import scriptimport as sio
import scriptexport as sx
import scriptmerge as sm
import scriptextras as xtra
import scriptpost as spost

try:
    from spylls.hunspell import Dictionary as _SpyllsDictionary
except Exception:
    _SpyllsDictionary = None
try:
    import pyttsx3 as _pyttsx3
except Exception:
    _pyttsx3 = None

APP_NAME = "Kinowright"
APP_VERSION = "2.2.6 (Build 6.12.2026)"
NATIVE_EXT = ".kwx"
NATIVE_EXTS = (".kwx")
TB_ICON = 16
MENU_ICON = 16
BASE_PT = 12
PAGE_W_PT = 612.0
PAGE_H_PT = 792.0
TOP_MARGIN_PT = 72.0
ROW_PT = 12.0
HEADER_TOP_PT = 34.0
FOOTER_TOP_PT = PAGE_H_PT - 45.0
PAGE_GAP_PT = 26.0
DESK_PAD_PT = 24.0
MARGIN_MAX_CHARS = 55
MARGIN_CLICK_COLS = (10.0, 71.0)

NAV_W = 290

PP_CLIP_FMT = wx.DataFormat("KinowrightScriptElements")

VIEW_MODES = (
    ("normal", S('UI_TEXT', 'normal_2'), S('UI_TEXT', 'normal_view_continuous_text_without_headers_foot')),
    ("page", S('UI_TEXT', 'page_view'), S('UI_TEXT', 'page_view_one_page_at_a_time')),
    ("continuous", S('UI_TEXT', 'continuous_2'), S('UI_TEXT', 'continuous_view_pages_joined_end_to_end')),
    ("side", S('UI_TEXT', 'side_by_side_2'), S('UI_TEXT', 'side_by_side_two_pages_next_to')),
)
VIEW_MODE_KEYS = tuple(m[0] for m in VIEW_MODES)
DEFAULT_VIEW_MODE = "page"

UNDO_SKIP_META = frozenset({"rev_export", "versions", "beatboard"})


WORD_RE = re.compile(r"(?<!\w)[^\W\d_]+(?:['\u2019][^\W\d_]+)*(?!\w)", re.UNICODE)

AUTOCAP_SECONDS = 6
_AUTOCAP_ABBREV = {"mr", "mrs", "ms", "dr", "st", "vs", "etc", "e.g", "i.e", "jr", "sr", "mt", "inc", "ltd",
                   "prof", "no", "approx", "dept", "est", "fig", "gen", "gov", "lt", "col", "sgt", "capt"}
_SENT_END_RE = re.compile(r"([.!?])[\"'\u201d\u2019)\]]*\s+$")


def match_case(orig, new):
    if not orig or not new or new != new.lower():
        return new
    letters = [c for c in orig if c.isalpha()]
    if len(letters) > 1 and all(c.isupper() for c in letters):
        return new.upper()
    if orig[0].isupper():
        return new[:1].upper() + new[1:]
    return new


def at_sentence_start(before):
    if not before.strip():
        return True
    m = _SENT_END_RE.search(before)
    if not m:
        return False
    head = before[:m.start()]
    if m.group(1) == "." and head.endswith("."):
        return False
    word = re.search(r"([A-Za-z.]+)$", head)
    if m.group(1) == "." and word and word.group(1).lower().strip(".") in _AUTOCAP_ABBREV:
        return False
    if m.group(1) == "." and re.search(r"(?:^|\s)[A-Za-z]$", head):
        return False
    return True



_OPENING_CTX = set("([{<\u2014\u2013-/\u201c\u2018")


def smart_quote(ch, before):
    opening = (not before) or before[-1].isspace() or before[-1] in _OPENING_CTX
    if ch == '"':
        return "\u201c" if opening else "\u201d"
    return "\u2018" if opening else "\u2019"


SPELL_BUILTIN = "English (US, built in)"


class SpellChecker:

    def __init__(self, config):
        self.config = config
        self.h = None
        self.user = set()
        self.current = ""
        self.error = ""
        self.cache = {}
        self.session = set()
        self.dicts = {}
        try:
            self.user_dir = wx.StandardPaths.Get().GetUserDataDir()
            os.makedirs(self.user_dir, exist_ok=True)
        except Exception:
            self.user_dir = os.path.expanduser("~")
        self.user_path = os.path.join(self.user_dir, "user_dictionary.txt")
        self.custom = self._read_custom()
        self.scan()
        want = config.Read("SpellLang", "")
        if want and not self.load(want):
            self.load_default()
        elif not want:
            self.load_default()

    @property
    def available(self):
        return self.h is not None

    def search_dirs(self):
        home = os.path.expanduser("~")
        dirs = [resource_path("dictionaries"), resource_path("hunspell"),
                os.path.join(self.user_dir, "dictionaries")]
        dirs += [d for d in os.environ.get("DICPATH", "").split(os.pathsep) if d]
        dirs += ["/usr/share/hunspell", "/usr/share/myspell", "/usr/share/myspell/dicts",
                 "/usr/local/share/hunspell", "/opt/homebrew/share/hunspell",
                 "/Library/Spelling", os.path.join(home, "Library", "Spelling"),
                 os.path.join(os.environ.get("APPDATA", home), "hunspell"),
                 os.path.join(sys.prefix, "share", "hunspell"),
                 os.path.join(sys.prefix, "Lib", "site-packages", "hunspell", "dictionaries")]
        return [d for d in dirs if d and os.path.isdir(d)]

    def _read_custom(self):
        try:
            data = json.loads(self.config.Read("SpellCustom", "[]"))
            return [p for p in data if isinstance(p, str)]
        except Exception:
            return []

    def remember(self, dic_path):
        dic_path = os.path.abspath(dic_path)
        if dic_path not in self.custom:
            self.custom.append(dic_path)
            try:
                self.config.Write("SpellCustom", json.dumps(self.custom))
                self.config.Flush()
            except Exception:
                pass

    def scan(self):
        self.dicts = {}
        for d in self.search_dirs():
            try:
                names = os.listdir(d)
            except OSError:
                continue
            for f in names:
                if f.lower().endswith(".dic") and not f.lower().startswith(("hyph", "th_")):
                    dic = os.path.join(d, f)
                    aff = dic[:-4] + ".aff"
                    if os.path.exists(aff):
                        self.dicts.setdefault(f[:-4], (dic, aff))
        for p in self.custom:
            if p.lower().endswith(".dic") and os.path.exists(p) and os.path.exists(p[:-4] + ".aff"):
                self.dicts[os.path.basename(p)[:-4]] = (p, p[:-4] + ".aff")
        if _SpyllsDictionary is not None:
            self.dicts[SPELL_BUILTIN] = None

    def load_default(self):
        names = sorted(self.dicts)
        for pick in ([n for n in names if n.lower().replace("-", "_") == "en_us"] + [SPELL_BUILTIN]
                     + [n for n in names if n.lower().startswith("en")] + names):
            if self.load(pick):
                return True
        return False

    def load(self, key):
        self.h, self.error = None, ""
        self.cache.clear()
        if _SpyllsDictionary is None:
            self.error = S('UI_TEXT', 'spylls_is_not_installed_install_it_with')
            return False
        pair = self.dicts.get(key)
        if key == SPELL_BUILTIN:
            try:
                self.h = _SpyllsDictionary.from_files("en_US")
            except Exception as ex:
                self.h, self.error = None, S('UI_TEXT', 'could_not_load_the_built_in_dictionary') % ex
                return False
            return self._finish_load(key)
        picked = None
        if pair is None and key.lower().endswith(".dic") and os.path.exists(key):
            picked = os.path.abspath(key)
            pair = (picked, picked[:-4] + ".aff")
            key = os.path.basename(key)[:-4]
            self.dicts[key] = pair
        if pair is None or not os.path.exists(pair[1]):
            self.error = S('UI_TEXT', 'no_hunspell_dictionary_dic_aff_was_found')
            return False
        try:
            self.h = _SpyllsDictionary.from_files(pair[0][:-4])
        except Exception as ex:
            self.h, self.error = None, S('UI_TEXT', 'could_not_load_the_dictionary_s') % ex
            return False
        ok = self._finish_load(key)
        if ok and picked:
            self.remember(picked)
        return ok

    def _finish_load(self, key):
        self.current = key
        self.user = set()
        try:
            with open(self.user_path, encoding="utf-8") as fh:
                self.user = set(fh.read().split())
        except OSError:
            pass
        return True

    def _spell(self, w):
        try:
            return bool(self.h.lookup(w))
        except Exception:
            return True

    def check(self, word):
        if self.h is None:
            return True
        w = word.replace("\u2019", "'")
        if w in self.session or w.lower() in self.session or w in self.user or w.lower() in self.user:
            return True
        r = self.cache.get(w)
        if r is None:
            r = self._spell(w)
            if len(self.cache) > 20000:
                self.cache.clear()
            self.cache[w] = r
        return r

    def suggest(self, word):
        if self.h is None:
            return []
        w = word.replace("\u2019", "'")
        try:
            out = []
            for sug in self.h.suggest(w):
                out.append(sug)
                if len(out) >= 8:
                    break
            return out
        except Exception:
            return []

    def ignore(self, word):
        self.session.add(word.replace("\u2019", "'"))

    def add(self, word):
        w = word.replace("\u2019", "'")
        self.user.add(w)
        self.cache[w] = True
        try:
            with open(self.user_path, "a", encoding="utf-8") as fh:
                fh.write(w + "\n")
        except OSError:
            pass


TABLE_READ_DEFAULTS = {"scene": True, "action": True, "paren": False, "transition": False,
                       "names": False, "rate": 175, "from": "caret"}


def _spoken_heading(t):
    t = t.strip()
    t = re.sub(r"^(INT\.?/EXT\.?|I/E\.?)\s*", "Interior and exterior. ", t, flags=re.I)
    t = re.sub(r"^INT\.?\s*", "Interior. ", t, flags=re.I)
    t = re.sub(r"^EXT\.?\s*", "Exterior. ", t, flags=re.I)
    return re.sub(r"\s+[-\u2013\u2014]\s+", ". ", t).title()


def build_table_read(elements, start, opts):
    segs, who = [], None
    for ei in range(max(0, start), len(elements)):
        el = elements[ei]
        txt = " ".join(el.text.split())
        if el.omit or not txt:
            continue
        k = el.kind
        if k == sc.SCENE:
            who = None
            if opts["scene"]:
                segs.append((ei, _spoken_heading(txt), None))
        elif k == sc.CHARACTER:
            who = re.sub(r"\(.*?\)", "", txt).strip().upper() or None
            if opts["names"] and who:
                segs.append((ei, who.title(), who))
        elif k == sc.DIALOGUE:
            segs.append((ei, txt, who))
        elif k == sc.PAREN:
            if opts["paren"]:
                segs.append((ei, txt.strip("() "), who))
        elif k == sc.TRANSITION:
            if opts["transition"]:
                segs.append((ei, txt.title(), None))
        else:
            if opts["action"]:
                segs.append((ei, txt, None))
    return segs


class _PyttsxSpeech:
    def __init__(self, rate):
        self.engine = _pyttsx3.init()
        self.voices = [v.id for v in (self.engine.getProperty("voices") or [])]
        self.rate = rate

    def count(self):
        return max(1, len(self.voices))

    def speak(self, text, i):
        if self.voices:
            self.engine.setProperty("voice", self.voices[i % len(self.voices)])
        self.engine.setProperty("rate", self.rate)
        self.engine.say(text)
        self.engine.runAndWait()

    def stop(self):
        try:
            self.engine.stop()
        except Exception:
            pass


class _NativeSpeech:

    def __init__(self, rate):
        self.rate, self.proc, self.names = rate, None, []
        self.flags = 0x08000000 if sys.platform.startswith("win") else 0
        if sys.platform == "darwin":
            self.kind = "mac"
            out = subprocess.run(["say", "-v", "?"], capture_output=True, text=True).stdout
            for line in out.splitlines():
                m = re.match(r"^(.*?)\s+([a-z]{2}_[A-Z]{2})\s", line)
                if m and m.group(2).startswith("en_"):
                    self.names.append(m.group(1).strip())
        elif sys.platform.startswith("win"):
            self.kind = "win"
            out = self._ps("Add-Type -AssemblyName System.Speech;"
                           "(New-Object System.Speech.Synthesis.SpeechSynthesizer).GetInstalledVoices()"
                           "|ForEach-Object{$_.VoiceInfo.Name}").stdout
            self.names = [n.strip() for n in out.splitlines() if n.strip()]
        else:
            self.kind = "espeak"
            self.exe = shutil.which("espeak-ng") or shutil.which("espeak")
            if not self.exe:
                raise RuntimeError("no speech engine")
            self.names = ["en+m3", "en+f2", "en+m5", "en+f4", "en+m1", "en+f1", "en+m7", "en+f3"]

    def _ps(self, script, env=None, capture=True):
        e = dict(os.environ)
        e.update(env or {})
        return subprocess.run(["powershell", "-NoProfile", "-Command", script], capture_output=capture,
                              text=True, env=e, creationflags=self.flags)

    def count(self):
        return max(1, len(self.names))

    def speak(self, text, i):
        name = self.names[i % len(self.names)] if self.names else None
        if self.kind == "mac":
            cmd = ["say", "-r", str(self.rate)] + (["-v", name] if name else []) + [text]
            env = None
        elif self.kind == "win":
            rate = max(-10, min(10, int(round((self.rate - 175) / 17.0))))
            script = ("Add-Type -AssemblyName System.Speech;$s=New-Object System.Speech.Synthesis.SpeechSynthesizer;"
                      "$s.Rate=%d;" % rate + ("$s.SelectVoice($env:TR_VOICE);" if name else "") + "$s.Speak($env:TR_TEXT)")
            cmd = ["powershell", "-NoProfile", "-Command", script]
            env = dict(os.environ, TR_TEXT=text, TR_VOICE=name or "")
        else:
            cmd = [self.exe, "-s", str(self.rate), "-v", name, text]
            env = None
        self.proc = subprocess.Popen(cmd, env=env, creationflags=self.flags)
        self.proc.wait()

    def stop(self):
        try:
            if self.proc and self.proc.poll() is None:
                self.proc.terminate()
        except Exception:
            pass


class TableReader:

    def __init__(self, frame, segments, rate):
        self.frame, self.segments, self.rate = frame, segments, rate
        self.stopping = threading.Event()
        self.running = True
        self.speech = None
        self.thread = threading.Thread(target=self._run, daemon=True)

    def start(self):
        self.thread.start()

    def stop(self):
        self.stopping.set()
        if self.speech is not None:
            self.speech.stop()

    def _run(self):
        err = None
        try:
            try:
                if _pyttsx3 is None:
                    raise RuntimeError("fallback")
                self.speech = _PyttsxSpeech(self.rate)
            except Exception:
                self.speech = _NativeSpeech(self.rate)
            n = self.speech.count()
            voices = {}
            for ei, text, who in self.segments:
                if self.stopping.is_set():
                    break
                if who is None:
                    vi = 0
                else:
                    if who not in voices:
                        voices[who] = (1 + len(voices)) % n if n > 1 else 0
                        if n > 1 and voices[who] == 0:
                            voices[who] = 1
                    vi = voices[who]
                wx.CallAfter(self.frame.table_read_highlight, ei)
                self.speech.speak(text, vi)
        except Exception as ex:
            err = str(ex)
            if err in ("no speech engine", "fallback"):
                err = (S('UI_TEXT', 'no_speech_engine_was_found_install_one'))
        self.running = False
        wx.CallAfter(self.frame.table_read_finished, err)


def resource_path(rel):
    base = getattr(sys, "_MEIPASS", os.path.dirname(os.path.abspath(__file__)))
    return os.path.join(base, rel)


sc.FONT_DIR = resource_path("fonts")
_bundled_wx_ok = None


def bundled_wx_face():
    global _bundled_wx_ok
    fam = sc.bundled_family()
    if not fam:
        return ""
    if _bundled_wx_ok is None:
        ok = False
        add = getattr(wx.Font, "AddPrivateFont", None)
        if add:
            paths = [os.path.join(sc.FONT_DIR, fn) for fn in sc.BUNDLED_FONT_FILES.values()]
            try:
                paths += [face["path"] for face, _b, _i in (sc.bundled_font() or {}).values()]
            except Exception:
                pass
            for p in dict.fromkeys(paths):
                if os.path.isfile(p):
                    try:
                        ok = bool(add(p)) or ok
                    except Exception:
                        pass
        _bundled_wx_ok = ok
    return fam if _bundled_wx_ok else ""


ICON_FILES = {
    "new": "new.png", "open": "open.png", "save": "save.png",
    "save_as": "save-as.png", "print": "print.png", "pdf": "pdf.png",
    "import": "import.png", "export": "export.png", "title_page": "title-page.png",
    "settings": "settings.png", "exit": "exit.png", "undo": "undo.png",
    "redo": "redo.png", "cut": "cut.png", "copy": "copy.png", "paste": "paste.png",
    "select_all": "select-all.png", "find": "find.png", "replace": "replace.png",
    "bold": "bold.png", "italic": "italic.png", "underline": "underline.png", "strike": "strikethrough.png",
    "scene_up": "up.png", "scene_down": "down.png", "navigator": "navigator.png",
    "fullscreen": "fullscreen.png", "zoom_in": "zoom-in.png",
    "view_normal": "view-normal.png", "view_page": "view-page.png",
    "view_continuous": "view-continuous.png", "view_side": "view-side.png",
    "zoom_out": "zoom-out.png", "revision": "revision.png", "report": "report.png",
    "about": "about.png", "help": "help.png", "autosave": "save-all.png",
    "html": "html-file.png", "generic": "generic-file.png",
    "align_left": "left.png", "align_center": "center.png",
    "align_right": "right.png", "align_justify": "justify.png",
    "plaintext": "plaintext-file.png", "xml": "xml-file.png",
    "finaldraft": "finaldraft.png", "fountain": "fountain.png",
    sc.SCENE: "scene.png", sc.ACTION: "action.png",
    sc.CHARACTER: "character.png", sc.PAREN: "parenthetical.png",
    sc.DIALOGUE: "dialogue.png", sc.TRANSITION: "transition.png",
    sc.SHOT: "shot.png", sc.GENERAL: "general.png", sc.ACT: "act.png",
    sc.MONTAGE: "montage.png", sc.MONTAGE_ITEM: "montage-item.png", sc.LYRICS: "lyrics.png",
    sc.INTERCUT: "intercut.png", sc.SUPER: "super.png", sc.SOUND: "sound-effect.png",
    sc.CAST: "cast-list.png", sc.END_ACT: "end.png", sc.SHOW_TITLE: "title.png", sc.SUBHEADING: "scene.png",
    "dual": "dual-dialogue.png",
    "rep_stats": "script-stats.png", "rep_characters": "character-report.png",
    "rep_scenes": "scene-report.png", "rep_locations": "location-report.png",
    "script_font": "fonts.png", "page_setup": "page-setup.png", "watermark": "watermark.png",
    "note_edit": "notes.png", "note_del": "delete.png", "note_next": "next.png",
    "note_prev": "previous.png", "note_list": "notes-list.png", "cards_show": "index-card.png", "scene_syn": "synopsis.png",
    "protect": "password.png",
    "imp_odt": "generic-file.png", "share": "share.png", "share_kwx": "app.png",
    "compare": "merge.png", "export_ro": "read-only.png",
    "find_next": "next.png", "find_prev": "previous.png", "goto": "go-to.png",
    "empty_finder": "find-empty.png", "spell_check": "spellcheck.png", "title_setup": "title-page.png",
    "scene_select": "select-scene.png", "scene_dup": "duplicate-scene.png", "scene_del": "delete.png",
    "subscene_add": "sub-scene.png",
    "text_color": "text-color.png", "highlight": "highlight.png",
    "rep_cast": "cast-list.png", "rep_sets": "scene-report.png",
    "rep_daynight": "day-night.png", "rep_scenelist": "list.png",
    "rep_notes": "notes.png", "rep_cards": "index-card.png",
    "rep_dialogue": "dialogue-report.png", "rep_revisions": "revision.png",
    "format_assist": "spellcheck.png", "name_gen": "cast-list.png",
    "header": "header.png", "footer": "footer.png", "scene_numbers": "numbering.png",
    "omit": "omit.png", "restore": "restore.png", "thru": "thru.png",
    "more": "more.png", "contd": "continue.png",
    "rev_lock": "rev-lock.png", "rev_color": "rev-color.png", "rev_mark": "rev-mark.png",
    "rev_unmark": "rev-unmark.png", "rev_clear": "rev-clear.png",
    "lock_scenes": "lock-scenes.png", "lock_pages": "lock-pages.png", "relock_pages": "relock-pages.png",
    "tag_mode": "tag-mode.png", "tag_sel": "tag-sel.png", "tag_untag": "tag-untag.png",
    "tag_prev": "previous.png", "tag_next": "next.png", "tag_mgr": "tag-mgr.png",
    "tag_show": "show-tags.png", "tag_report": "tag-report.png",
    "tr_start": "tr-start.png", "tr_begin": "tr-begin.png", "tr_opts": "settings.png", "timestamps": "settings.png",
    "image_insert": "insert-image.png", "image_size": "image-size.png",
    "homepage": "homepage.png", "dictionaries": "dictionaries.png", "updates": "update.png",
    "imp_celtx": "celtx.png", "imp_highland": "highland.png", "imp_html": "html-file.png",
    "imp_docx": "word-file.png", "imp_rtf": "generic-file.png", "imp_pdf": "pdf.png", "imp_scriv": "scrivener.png",
    "imp_sbx": "studiobinder.png", "imp_fadein": "fadein.png",
    "exp_avid": "avid.png", "exp_epub": "epub-file.png", "exp_docx": "word-file.png", "exp_rtf": "generic-file.png",
    "exp_scriv": "scrivener.png", "exp_sbx": "studiobinder.png", "exp_sched": "xml-file.png",
    "exp_fadein": "fadein.png",
    "close_tab": "close.png", "new_tab": "new-tab.png", "next_tab": "next.png", "prev_tab": "previous.png",
    "copy_text": "copy-text.png", "show_folder": "file-folder.png",
}
_icon_cache = {}
TAB_ICON_KEYS = ("close_tab", "new_tab", "next_tab", "prev_tab", "copy_text", "show_folder")

FORMAT_ICONS = {
    "imp_celtx": ("CX", (226, 88, 52), "in"), "imp_highland": ("HL", (214, 150, 28), "in"),
    "imp_html": ("HT", (232, 120, 40), "in"), "imp_docx": ("W", (43, 87, 154), "in"),
    "imp_rtf": ("RTF", (96, 80, 160), "in"), "imp_pdf": ("PDF", (200, 40, 40), "in"),
    "imp_scriv": ("SC", (46, 128, 120), "in"), "imp_sbx": ("SB", (30, 36, 56), "in"),
    "imp_fadein": ("FI", (50, 130, 190), "in"), "imp_odt": ("ODT", (30, 140, 90), "in"),
    "exp_avid": ("AV", (120, 60, 150), "out"), "exp_epub": ("EP", (120, 150, 40), "out"),
    "exp_docx": ("W", (43, 87, 154), "out"), "exp_rtf": ("RTF", (96, 80, 160), "out"),
    "exp_scriv": ("SC", (46, 128, 120), "out"), "exp_sbx": ("SB", (30, 36, 56), "out"),
    "exp_sched": ("OSF", (190, 70, 110), "out"), "exp_fadein": ("FI", (50, 130, 190), "out"),
    "share_kwx": ("KW", (176, 48, 48), "out"),
}


def _format_icon(key, size):
    letters, rgb, way = FORMAT_ICONS[key]
    s = size / 16.0
    def P(v):
        return int(round(v * s))
    bmp = wx.Bitmap(size, size, 32)
    bmp.UseAlpha()
    dc = wx.MemoryDC(bmp)
    dc.SetBackground(wx.Brush(wx.Colour(0, 0, 0, 0)))
    dc.Clear()
    col = wx.Colour(*rgb)
    dc.SetPen(wx.Pen(wx.Colour(80, 88, 100), max(1, P(0.8))))
    dc.SetBrush(wx.Brush(wx.Colour(252, 252, 252)))
    dc.DrawPolygon([wx.Point(P(2), P(1)), wx.Point(P(10.5), P(1)), wx.Point(P(14), P(4.5)),
                    wx.Point(P(14), P(15)), wx.Point(P(2), P(15))])
    dc.SetPen(wx.TRANSPARENT_PEN)
    dc.SetBrush(wx.Brush(col))
    dc.DrawRectangle(P(2.6), P(5.2), P(10.8), P(4.6))
    dc.SetBrush(wx.Brush(wx.Colour(185, 190, 198)))
    for y in (11, 13):
        dc.DrawRectangle(P(3.5), P(y), P(5), max(1, P(0.9)))
    dc.SetTextForeground(wx.WHITE)
    dc.SetFont(wx.Font(max(5, int(size * (0.30 if len(letters) > 2 else 0.36))), wx.FONTFAMILY_SWISS,
                       wx.FONTSTYLE_NORMAL, wx.FONTWEIGHT_BOLD))
    tw, th = dc.GetTextExtent(letters)
    dc.DrawText(letters, P(2.6) + (P(10.8) - tw) // 2, P(5.2) + (P(4.6) - th) // 2)
    arrow = wx.Colour(30, 150, 70) if way == "in" else wx.Colour(40, 100, 210)
    dc.SetPen(wx.Pen(arrow, max(1, P(0.8))))
    dc.SetBrush(wx.Brush(wx.WHITE))
    dc.DrawCircle(P(11.5), P(12.2), max(2, P(3.4)))
    dc.SetPen(wx.TRANSPARENT_PEN)
    dc.SetBrush(wx.Brush(arrow))
    if way == "in":
        dc.DrawPolygon([wx.Point(P(9.6), P(11.4)), wx.Point(P(13.4), P(11.4)), wx.Point(P(11.5), P(14.2))])
        dc.DrawRectangle(P(10.9), P(9.9), max(1, P(1.2)), P(1.8))
    else:
        dc.DrawPolygon([wx.Point(P(9.6), P(13.0)), wx.Point(P(13.4), P(13.0)), wx.Point(P(11.5), P(10.2))])
        dc.DrawRectangle(P(10.9), P(12.6), max(1, P(1.2)), P(1.8))
    dc.SelectObject(wx.NullBitmap)
    return bmp



KIND_TILES = {sc.VISUAL: ("VIS", (40, 110, 160)), sc.BROLL: ("B-R", (60, 140, 110))}


def _placeholder(key, size, label=None, rgb=None):
    h = sum(ord(c) * (i + 3) for i, c in enumerate(key))
    colour = wx.Colour(*rgb) if rgb else wx.Colour(60 + h % 120, 60 + (h // 7) % 120, 90 + (h // 13) % 120)
    bmp = wx.Bitmap(size, size)
    dc = wx.MemoryDC(bmp)
    dc.SetBackground(wx.Brush(colour))
    dc.Clear()
    dc.SetTextForeground(wx.WHITE)
    dc.SetFont(wx.Font(max(6, size // 3), wx.FONTFAMILY_SWISS,
                       wx.FONTSTYLE_NORMAL, wx.FONTWEIGHT_BOLD))
    label = label or "".join(w[0] for w in key.replace("_", " ").split()[:2]).upper() or "?"
    tw, th = dc.GetTextExtent(label)
    dc.DrawText(label, (size - tw) // 2, (size - th) // 2)
    dc.SelectObject(wx.NullBitmap)
    return bmp


def _image_icon(key, size):
    bmp = wx.Bitmap(size, size, 32)
    bmp.UseAlpha()
    dc = wx.MemoryDC(bmp)
    dc.SetBackground(wx.Brush(wx.Colour(0, 0, 0, 0)))
    dc.Clear()
    s = size / 16.0
    def P(v):
        return int(round(v * s))
    dc.SetPen(wx.Pen(wx.Colour(70, 80, 95), max(1, P(1))))
    dc.SetBrush(wx.Brush(wx.Colour(205, 232, 250)))
    dc.DrawRectangle(P(1), P(2), P(14), P(12))
    dc.SetPen(wx.TRANSPARENT_PEN)
    dc.SetBrush(wx.Brush(wx.Colour(250, 200, 60)))
    dc.DrawCircle(P(11), P(6), max(1, P(1.6)))
    dc.SetBrush(wx.Brush(wx.Colour(70, 150, 90)))
    dc.DrawPolygon([wx.Point(P(2), P(13)), wx.Point(P(6), P(7.5)), wx.Point(P(9.5), P(13))])
    dc.SetBrush(wx.Brush(wx.Colour(45, 120, 70)))
    dc.DrawPolygon([wx.Point(P(7), P(13)), wx.Point(P(11), P(9)), wx.Point(P(14), P(13))])
    if key == "image_size":
        dc.SetPen(wx.Pen(wx.Colour(200, 40, 40), max(1, P(1.2))))
        dc.DrawLine(P(3), P(15), P(13), P(15))
        dc.DrawLine(P(3), P(15), P(5), P(13.5))
        dc.DrawLine(P(3), P(15), P(5), P(16.5) if P(16.5) < size else size - 1)
        dc.DrawLine(P(13), P(15), P(11), P(13.5))
        dc.DrawLine(P(13), P(15), P(11), P(16.5) if P(16.5) < size else size - 1)
    dc.SelectObject(wx.NullBitmap)
    return bmp


def _tag_show_icon(size):
    bmp = wx.Bitmap(size, size, 32)
    bmp.UseAlpha()
    dc = wx.MemoryDC(bmp)
    dc.SetBackground(wx.Brush(wx.Colour(0, 0, 0, 0)))
    dc.Clear()
    gc = wx.GraphicsContext.Create(dc)
    s = size / 16.0
    if gc:
        gc.SetPen(wx.Pen(wx.Colour(70, 80, 95), max(1, int(round(s)))))
        gc.SetBrush(wx.Brush(wx.Colour(250, 250, 250)))
        path = gc.CreatePath()
        path.MoveToPoint(1 * s, 8 * s)
        path.AddQuadCurveToPoint(8 * s, 0.5 * s, 15 * s, 8 * s)
        path.AddQuadCurveToPoint(8 * s, 15.5 * s, 1 * s, 8 * s)
        path.CloseSubpath()
        gc.DrawPath(path)
        gc.SetPen(wx.TRANSPARENT_PEN)
        gc.SetBrush(wx.Brush(wx.Colour(250, 190, 40)))
        gc.DrawEllipse(5 * s, 5 * s, 6 * s, 6 * s)
        gc.SetBrush(wx.Brush(wx.Colour(50, 55, 70)))
        gc.DrawEllipse(7 * s, 7 * s, 2 * s, 2 * s)
    dc.SelectObject(wx.NullBitmap)
    return bmp


def _home_icon(size):
    bmp = wx.Bitmap(size, size, 32)
    bmp.UseAlpha()
    dc = wx.MemoryDC(bmp)
    dc.SetBackground(wx.Brush(wx.Colour(0, 0, 0, 0)))
    dc.Clear()
    s = size / 16.0
    def P(v):
        return int(round(v * s))
    dc.SetPen(wx.Pen(wx.Colour(70, 80, 95), max(1, P(1))))
    dc.SetBrush(wx.Brush(wx.Colour(240, 225, 195)))
    dc.DrawRectangle(P(3), P(7.5), P(10), P(7))
    dc.SetBrush(wx.Brush(wx.Colour(200, 70, 60)))
    dc.DrawPolygon([wx.Point(P(1), P(8)), wx.Point(P(8), P(1.5)), wx.Point(P(15), P(8))])
    dc.SetBrush(wx.Brush(wx.Colour(120, 85, 60)))
    dc.DrawRectangle(P(6.5), P(10), P(3), P(4.5))
    dc.SelectObject(wx.NullBitmap)
    return bmp


def _tab_icon(key, size):
    bmp = wx.Bitmap(size, size, 32)
    bmp.UseAlpha()
    dc = wx.MemoryDC(bmp)
    dc.SetBackground(wx.Brush(wx.Colour(0, 0, 0, 0)))
    dc.Clear()
    s = size / 16.0
    def P(v):
        return int(round(v * s))
    def pt(x, y):
        return wx.Point(P(x), P(y))
    ink, fill, soft = wx.Colour(70, 80, 95), wx.Colour(246, 246, 246), wx.Colour(150, 160, 175)
    pen_w = max(1, P(1))

    def tab_page(accent=None):
        dc.SetPen(wx.Pen(ink, pen_w))
        dc.SetBrush(wx.Brush(accent or fill))
        dc.DrawPolygon([pt(1.5, 14.5), pt(1.5, 2.5), pt(7, 2.5), pt(8.5, 4.5), pt(14.5, 4.5), pt(14.5, 14.5)])

    if key == "close_tab":
        tab_page()
        dc.SetPen(wx.TRANSPARENT_PEN)
        dc.SetBrush(wx.Brush(wx.Colour(200, 50, 50)))
        dc.DrawCircle(P(11.5), P(11), max(2, P(3.6)))
        dc.SetPen(wx.Pen(wx.WHITE, max(1, P(1.3))))
        dc.DrawLine(P(10), P(9.5), P(13), P(12.5))
        dc.DrawLine(P(10), P(12.5), P(13), P(9.5))
    elif key == "new_tab":
        tab_page()
        dc.SetPen(wx.TRANSPARENT_PEN)
        dc.SetBrush(wx.Brush(wx.Colour(46, 160, 80)))
        dc.DrawCircle(P(11.5), P(11), max(2, P(3.6)))
        dc.SetPen(wx.Pen(wx.WHITE, max(1, P(1.3))))
        dc.DrawLine(P(9.5), P(11), P(13.5), P(11))
        dc.DrawLine(P(11.5), P(9), P(11.5), P(13))
    elif key in ("next_tab", "prev_tab"):
        tab_page()
        dc.SetPen(wx.TRANSPARENT_PEN)
        dc.SetBrush(wx.Brush(wx.Colour(52, 108, 200)))
        if key == "next_tab":
            dc.DrawPolygon([pt(4, 8), pt(8.5, 8), pt(8.5, 6.5), pt(12, 9.5), pt(8.5, 12.5), pt(8.5, 11), pt(4, 11)])
        else:
            dc.DrawPolygon([pt(12, 8), pt(7.5, 8), pt(7.5, 6.5), pt(4, 9.5), pt(7.5, 12.5), pt(7.5, 11), pt(12, 11)])
    elif key == "copy_text":
        dc.SetPen(wx.Pen(soft, pen_w))
        dc.SetBrush(wx.Brush(fill))
        dc.DrawRectangle(P(2), P(1.5), P(8), P(10))
        dc.SetPen(wx.Pen(ink, pen_w))
        dc.DrawRectangle(P(6), P(5), P(8), P(10))
        dc.SetPen(wx.Pen(wx.Colour(52, 108, 200), pen_w))
        for i in range(4):
            y = 7 + i * 2
            dc.DrawLine(P(7.5), P(y), P(12.5 if i < 3 else 10.5), P(y))
    elif key == "show_folder":
        dc.SetPen(wx.Pen(wx.Colour(150, 110, 30), pen_w))
        dc.SetBrush(wx.Brush(wx.Colour(240, 200, 90)))
        dc.DrawPolygon([pt(1, 13.5), pt(1, 3), pt(6, 3), pt(7.5, 5), pt(15, 5), pt(15, 13.5)])
        dc.SetPen(wx.Pen(ink, pen_w))
        dc.SetBrush(wx.Brush(fill))
        dc.DrawRectangle(P(4.5), P(6.5), P(6), P(5))
        dc.SetPen(wx.TRANSPARENT_PEN)
        dc.SetBrush(wx.Brush(wx.Colour(240, 200, 90)))
        dc.DrawPolygon([pt(1, 13.5), pt(3, 8.5), pt(15.5, 8.5), pt(14, 13.5)])
        dc.SetPen(wx.Pen(wx.Colour(150, 110, 30), pen_w))
        dc.DrawLine(P(1), P(13.5), P(3), P(8.5))
        dc.DrawLine(P(3), P(8.5), P(15), P(8.5))
        dc.DrawLine(P(1), P(13.5), P(14), P(13.5))
    dc.SelectObject(wx.NullBitmap)
    return bmp


def icon_file_exists(key):
    fn = ICON_FILES.get(key)
    return bool(fn) and os.path.exists(resource_path(os.path.join("icons", fn)))


def _view_icon(key, size):
    s = float(size)
    ink, fill, soft = wx.Colour(70, 80, 95), wx.Colour(246, 246, 246), wx.Colour(150, 160, 175)
    bmp = wx.Bitmap(size, size)
    dc = wx.MemoryDC(bmp)
    dc.SetBackground(wx.Brush(wx.WHITE))
    dc.Clear()

    def u(v):
        return int(round(v * s / 16.0))

    def sheet(x, y, w, h, lines=3):
        dc.SetPen(wx.Pen(ink, 1))
        dc.SetBrush(wx.Brush(fill))
        dc.DrawRectangle(u(x), u(y), max(2, u(w)), max(2, u(h)))
        dc.SetPen(wx.Pen(soft, 1))
        for i in range(lines):
            ly = u(y + 2.5 + i * 2.5)
            if ly < u(y + h) - 1:
                dc.DrawLine(u(x + 1.5), ly, u(x + w - 1.5), ly)

    if key == "view_normal":
        sheet(2, 1, 12, 14, 5)
        dc.SetPen(wx.Pen(ink, 1, wx.PENSTYLE_SHORT_DASH))
        dc.DrawLine(u(1), u(8), u(15), u(8))
    elif key == "view_continuous":
        sheet(3.5, 0.5, 9, 7.5, 2)
        sheet(3.5, 8, 9, 7.5, 2)
    elif key == "view_side":
        sheet(0.5, 2, 7, 12, 4)
        sheet(8.5, 2, 7, 12, 4)
    else:
        dc.SetPen(wx.TRANSPARENT_PEN)
        dc.SetBrush(wx.Brush(soft))
        dc.DrawRectangle(u(4), u(2), u(10), u(13))
        sheet(3, 1, 10, 13, 4)
    dc.SelectObject(wx.NullBitmap)
    img = bmp.ConvertToImage()
    img.SetMaskColour(255, 255, 255)
    return wx.Bitmap(img)


_ui_scale_cache = []
_dpi_scale_cache = []


def _system_dpi_scale():
    try:
        import ctypes
        u = ctypes.windll.user32
        get = getattr(u, "GetDpiForSystem", None)
        if get:
            return float(get()) / 96.0
        hdc = u.GetDC(0)
        try:
            return float(ctypes.windll.gdi32.GetDeviceCaps(hdc, 88)) / 96.0
        finally:
            u.ReleaseDC(0, hdc)
    except Exception:
        return 1.0


def ui_scale(win=None):
    if win is not None:
        _ui_scale_cache.clear()
    if not _ui_scale_cache:
        sf = 1.0
        try:
            tmp = None
            if win is None:
                win = wx.GetApp().GetTopWindow() if wx.GetApp() else None
            if win is None:
                tmp = win = wx.Frame(None)
            sf = float(win.GetContentScaleFactor())
            if tmp is not None:
                tmp.Destroy()
        except Exception:
            try:
                sf = wx.Display().GetPPI().x / 96.0 if sys.platform == "win32" else 1.0
            except Exception:
                sf = 1.0
        _ui_scale_cache.append(max(1.0, sf))
    return _ui_scale_cache[0]


def dpi_scale():
    if not _dpi_scale_cache:
        sf, tmp, ok = 1.0, None, False
        try:
            app = wx.GetApp()
            win = app.GetTopWindow() if app else None
            if win is None:
                tmp = win = wx.Frame(None)
            if sys.platform == "win32":
                get = getattr(win, "GetDPIScaleFactor", None)
                sf = float(get()) if get else win.GetDPI().x / 96.0
                sf = max(sf, _system_dpi_scale())
            else:
                sf = float(win.GetContentScaleFactor())
            ok = True
        except Exception:
            sf = _system_dpi_scale() if sys.platform == "win32" else 1.0
        finally:
            if tmp is not None:
                try:
                    tmp.Destroy()
                except Exception:
                    pass
        sf = max(1.0, sf)
        if not ok:
            return sf
        _dpi_scale_cache.append(sf)
    return _dpi_scale_cache[0]


def metric_scale():
    return dpi_scale() if sys.platform == "win32" else 1.0


def phys(size):
    return max(1, int(round(size * ui_scale())))


def hidpi(bmp, size):
    sf = ui_scale()
    if sf > 1.0 and hasattr(bmp, "SetScaleFactor"):
        bmp.SetScaleFactor(sf)
    return bmp


def _logical_size(bmp):
    for name in ("GetLogicalSize", "GetScaledSize"):
        get = getattr(bmp, name, None)
        if get:
            try:
                sz = get()
                if sz.GetWidth() > 0 and sz.GetHeight() > 0:
                    return sz.GetWidth(), sz.GetHeight()
            except Exception:
                pass
    try:
        sf = float(bmp.GetScaleFactor()) or 1.0
    except Exception:
        sf = 1.0
    return max(1, int(round(bmp.GetWidth() / sf))), max(1, int(round(bmp.GetHeight() / sf)))


class RibbonBitmap(wx.Bitmap):

    def __init__(self, src):
        super().__init__(src)
        self._lw, self._lh = _logical_size(src)

    def GetSize(self):
        return wx.Size(self._lw, self._lh)

    def GetWidth(self):
        return self._lw

    def GetHeight(self):
        return self._lh


def ribbon_bitmap(bmp):
    if bmp is None or not bmp.IsOk() or isinstance(bmp, RibbonBitmap):
        return bmp
    return RibbonBitmap(bmp)


def ribbon_disabled(bmp):
    if bmp is None or not bmp.IsOk():
        return wx.NullBitmap
    try:
        out = wx.Bitmap(bmp.ConvertToImage().ConvertToGreyscale())
        sf = float(bmp.GetScaleFactor()) if hasattr(bmp, "GetScaleFactor") else 1.0
        if sf != 1.0 and hasattr(out, "SetScaleFactor"):
            out.SetScaleFactor(sf)
        return ribbon_bitmap(out)
    except Exception:
        return wx.NullBitmap


def icon(key, size):
    ck = (key, size)
    if ck in _icon_cache:
        return _icon_cache[ck]
    px = phys(size)
    bmp = None
    fn = ICON_FILES.get(key)
    if fn:
        path = resource_path(os.path.join("icons", fn))
        if os.path.exists(path):
            img = wx.Image(path, wx.BITMAP_TYPE_PNG)
            if img.IsOk():
                img.Rescale(px, px, wx.IMAGE_QUALITY_HIGH)
                bmp = wx.Bitmap(img)
    if bmp is None:
        bmp = _view_icon(key, px) if key in ("view_normal", "view_page", "view_continuous", "view_side") \
            else _image_icon(key, px) if key in ("image_insert", "image_size") \
            else _home_icon(px) if key == "homepage" \
            else _tab_icon(key, px) if key in TAB_ICON_KEYS \
            else _format_icon(key, px) if key in FORMAT_ICONS \
            else _placeholder(str(key), px, *KIND_TILES[key]) if key in KIND_TILES \
            else _placeholder(str(key), px)
    hidpi(bmp, size)
    _icon_cache[ck] = bmp
    return bmp


def ribbon_icon_path(key):
    fn = ICON_FILES.get(key)
    if not fn:
        return None
    path = resource_path(os.path.join("icons", os.path.splitext(fn)[0] + "_ribbon.png"))
    return path if os.path.exists(path) else None


def ribbon_icon(key, size):
    path = ribbon_icon_path(key)
    if not path:
        return icon(key, size)
    ck = ("ribbon", key, size)
    if ck in _icon_cache:
        return _icon_cache[ck]
    img = wx.Image(path, wx.BITMAP_TYPE_PNG)
    if not img.IsOk():
        return icon(key, size)
    img.Rescale(phys(size), phys(size), wx.IMAGE_QUALITY_HIGH)
    bmp = wx.Bitmap(img)
    hidpi(bmp, size)
    _icon_cache[ck] = bmp
    return bmp


def safe_focus(win, _retry=True):
    try:
        if win is None:
            return
        if win.IsShownOnScreen() and win.IsEnabled():
            win.SetFocus()
        elif _retry:
            wx.CallAfter(safe_focus, win, False)
    except RuntimeError:
        pass


def open_external(path):
    try:
        if sys.platform.startswith("win"):
            os.startfile(path)
        elif sys.platform == "darwin":
            subprocess.Popen(["open", path])
        else:
            subprocess.Popen(["xdg-open", path])
    except Exception as ex:
        wx.MessageBox(S('DIALOG_MESSAGES', 'could_not_open_the_file', ex=ex), APP_NAME, wx.ICON_ERROR)


LIGHT_THEME = {
    "window_bg": (231, 229, 229), "window_fg": (20, 20, 20),
    "field_bg": (255, 255, 255), "field_fg": (0, 0, 0),
    "desk_bg": (130, 130, 142),
    "page_bg": (255, 255, 255), "page_fg": (0, 0, 0),
}


def parse_colour(v):
    if isinstance(v, str):
        return wx.Colour(v)
    return wx.Colour(*[int(x) for x in list(v)[:3]])


NATIVE_MENUBAR = True


def blend(c1, c2, t):
    return wx.Colour(int(c1.Red() + (c2.Red() - c1.Red()) * t),
                     int(c1.Green() + (c2.Green() - c1.Green()) * t),
                     int(c1.Blue() + (c2.Blue() - c1.Blue()) * t))


def theme_dialog(dlg, parent):
    if hasattr(parent, "apply_theme_to"):
        parent.apply_theme_to(dlg)


_KEYNAMES = {"UP": wx.WXK_UP, "DOWN": wx.WXK_DOWN, "LEFT": wx.WXK_LEFT, "RIGHT": wx.WXK_RIGHT,
             "HOME": wx.WXK_HOME, "END": wx.WXK_END, "DEL": wx.WXK_DELETE,
             "DELETE": wx.WXK_DELETE, "INS": wx.WXK_INSERT, "INSERT": wx.WXK_INSERT,
             "PGUP": wx.WXK_PAGEUP, "PGDN": wx.WXK_PAGEDOWN, "ENTER": wx.WXK_RETURN,
             "TAB": wx.WXK_TAB, "SPACE": wx.WXK_SPACE, "ESC": wx.WXK_ESCAPE}


def parse_accel(text, cmd):
    parts = text.replace(" ", "").split("+")
    key = parts[-1]
    flags = 0
    for p in parts[:-1]:
        p = p.upper()
        if p in ("CTRL", "CMD", "COMMAND"):
            flags |= wx.ACCEL_CTRL
        elif p == "ALT":
            flags |= wx.ACCEL_ALT
        elif p == "SHIFT":
            flags |= wx.ACCEL_SHIFT
    k = key.upper()
    if k in _KEYNAMES:
        code = _KEYNAMES[k]
    elif re.fullmatch(r"F([1-9]|1[0-2])", k):
        code = wx.WXK_F1 + int(k[1:]) - 1
    elif len(key) == 1:
        code = ord(k)
    else:
        return None
    return wx.AcceleratorEntry(flags, code, cmd)


class MenuCollector:
    def __init__(self):
        self.items = []

    def Append(self, menu, title):
        self.items.append((menu, title))
        return True


class ThemedMenuBar(wx.Panel):
    PAD_X, PAD_Y = 9, 4

    def __init__(self, frame, menus):
        super().__init__(frame, style=wx.BORDER_NONE)
        self.frame, self.menus = frame, menus
        self.cols = (wx.Colour(231, 229, 229), wx.Colour(20, 20, 20), wx.Colour(190, 190, 190))
        self.hot = self.open = -1
        self.show_mn = False
        self._rects = []
        self.SetBackgroundStyle(wx.BG_STYLE_PAINT)
        self.Bind(wx.EVT_ERASE_BACKGROUND, lambda e: None)
        self.SetMinSize((-1, self.GetTextExtent("Ag")[1] + 2 * self.PAD_Y + 1))
        self.Bind(wx.EVT_PAINT, self._on_paint)
        self.Bind(wx.EVT_MOTION, self._on_motion)
        self.Bind(wx.EVT_LEAVE_WINDOW, self._on_leave)
        self.Bind(wx.EVT_LEFT_DOWN, self._on_down)
        self.Bind(wx.EVT_SIZE, lambda e: (self.Refresh(), e.Skip()))

    @staticmethod
    def split(title):
        out, mn, i = "", -1, 0
        while i < len(title):
            ch = title[i]
            if ch == "&" and i + 1 < len(title):
                if title[i + 1] == "&":
                    out += "&"
                    i += 2
                    continue
                if mn < 0:
                    mn = len(out)
                i += 1
                continue
            out += ch
            i += 1
        return out, mn

    def set_colours(self, bg, fg, border):
        self.cols = (bg, fg, border)
        self.Refresh()

    def set_mnemonics(self, on):
        if on != self.show_mn:
            self.show_mn = on
            self.Refresh()

    def _hit(self, pos):
        for i, r in enumerate(self._rects):
            if r.Contains(pos):
                return i
        return -1

    def _on_motion(self, evt):
        h = self._hit(evt.GetPosition())
        if h != self.hot:
            self.hot = h
            self.Refresh()
        evt.Skip()

    def _on_leave(self, evt):
        if self.hot != -1:
            self.hot = -1
            self.Refresh()
        evt.Skip()

    def _on_down(self, evt):
        self.set_mnemonics(False)
        i = self._hit(evt.GetPosition())
        if i >= 0:
            self.popup(i)

    def popup(self, i):
        if not (0 <= i < len(self._rects)):
            return
        menu = self.menus[i][0]
        self.open = i
        self.Refresh()
        self.Update()
        r = self._rects[i]
        self.PopupMenu(menu, r.x, r.GetBottom() + 1)
        self.open = -1
        self.show_mn = False
        self.hot = self._hit(self.ScreenToClient(wx.GetMousePosition()))
        self.Refresh()

    def _on_paint(self, evt):
        dc = wx.AutoBufferedPaintDC(self)
        bg, fg, border = self.cols
        w, h = self.GetClientSize()
        dc.SetBackground(wx.Brush(bg))
        dc.Clear()
        dc.SetFont(self.GetFont())
        self._rects = []
        x = 4
        for i, (menu, title) in enumerate(self.menus):
            text, mn = self.split(title)
            tw, th = dc.GetTextExtent(text)
            r = wx.Rect(x, 0, tw + 2 * self.PAD_X, h - 1)
            self._rects.append(r)
            if i == self.open or i == self.hot:
                dc.SetPen(wx.TRANSPARENT_PEN)
                dc.SetBrush(wx.Brush(blend(bg, fg, 0.16)))
                dc.DrawRectangle(r)
            tx, ty = r.x + self.PAD_X, (h - 1 - th) // 2
            dc.SetTextForeground(fg)
            dc.DrawText(text, tx, ty)
            if mn >= 0 and self.show_mn:
                ux = tx + dc.GetTextExtent(text[:mn])[0]
                uw = dc.GetTextExtent(text[mn])[0]
                dc.SetPen(wx.Pen(fg))
                dc.DrawLine(ux, ty + th - 1, ux + uw, ty + th - 1)
            x = r.GetRight() + 1
        dc.SetPen(wx.Pen(border))
        dc.DrawLine(0, h - 1, w, h - 1)


STATUS_ITEMS = {
    "element":   (S('UI_TEXT', 'element_type_action_dialogue'), 200, True),
    "scene":     (S('UI_TEXT', 'scene_number_3_41'), 100, False),
    "page":      (S('UI_TEXT', 'page_number_4_112'), 110, True),
    "position":  (S('UI_TEXT', 'paragraph_and_column'), 150, False),
    "selection": (S('UI_TEXT', 'selection_size'), 130, False),
    "words":     (S('UI_TEXT', 'word_count'), 100, True),
    "chars":     (S('UI_TEXT', 'character_count'), 120, False),
    "runtime":   (S('UI_TEXT', 'estimated_running_time'), 130, False),
    "zoom":      (S('UI_TEXT', 'zoom_level'), 90, False),
    "save":      (S('UI_TEXT', 'saved_modified'), 85, False),
    "format":    (S('UI_TEXT', 'script_type'), 150, False),
    "revision":  (S('UI_TEXT', 'revision_mode_2'), 130, False),
    "clock":     (S('UI_TEXT', 'clock'), 70, False),
    "autosave":  (S('UI_TEXT', 'autosave_countdown'), 130, False),
}
STATUS_ORDER = list(STATUS_ITEMS)
STATUS_DEFAULT = [k for k in STATUS_ORDER if STATUS_ITEMS[k][2]]
STATUS_TIMEOUT_DEFAULT = 6
AUTOSAVE_MIN_SECS = 10
AUTOSAVE_MAX_SECS = 7200
_STATUS_NUM_KEYS = {0: "msg", 1: "element", 2: "page", 3: "words"}


class ThemedStatusBar(wx.Panel):

    def __init__(self, parent):
        super().__init__(parent, style=wx.BORDER_NONE)
        self.keys = ["msg"]
        self.mins = [-1]
        self.texts = {}
        self.msg_timeout = STATUS_TIMEOUT_DEFAULT * 1000
        self._msg_timer = wx.Timer(self)
        self.cols = (wx.Colour(231, 229, 229), wx.Colour(20, 20, 20), wx.Colour(190, 190, 190))
        self.SetBackgroundStyle(wx.BG_STYLE_PAINT)
        self.Bind(wx.EVT_ERASE_BACKGROUND, lambda e: None)
        self.SetMinSize((-1, self.GetTextExtent("Ag")[1] + 10))
        self.Bind(wx.EVT_PAINT, self._on_paint)
        self.Bind(wx.EVT_SIZE, lambda e: (self.Refresh(), e.Skip()))
        self.Bind(wx.EVT_TIMER, self._on_msg_timeout, self._msg_timer)

    def configure(self, keys, mins):
        self.keys = list(keys)
        self.mins = list(mins)
        self.Refresh()

    def set_timeout(self, ms):
        self.msg_timeout = max(0, int(ms))
        if not self.msg_timeout:
            self._msg_timer.Stop()
        elif self.texts.get("msg"):
            self._msg_timer.StartOnce(self.msg_timeout)

    def SetStatusText(self, text, key="msg"):
        if isinstance(key, int):
            key = _STATUS_NUM_KEYS.get(key, "msg")
        text = text or ""
        if key == "msg":
            if text and self.msg_timeout:
                self._msg_timer.StartOnce(self.msg_timeout)
            elif not text:
                self._msg_timer.Stop()
        if self.texts.get(key, "") != text:
            self.texts[key] = text
            if key in self.keys:
                self.Refresh()

    set_text = SetStatusText

    def _on_msg_timeout(self, evt):
        if self.texts.get("msg"):
            self.texts["msg"] = ""
            self.Refresh()

    def set_colours(self, bg, fg, border):
        self.cols = (bg, fg, border)
        self.Refresh()

    def _on_paint(self, evt):
        dc = wx.AutoBufferedPaintDC(self)
        bg, fg, border = self.cols
        w, h = self.GetClientSize()
        dc.SetBackground(wx.Brush(bg))
        dc.Clear()
        dc.SetFont(self.GetFont())
        widths = []
        for key, v in zip(self.keys, self.mins):
            if v > 0:
                v = max(v, dc.GetTextExtent(self.texts.get(key, ""))[0] + 24)
            widths.append(v)
        fixed = sum(v for v in widths if v > 0)
        weight = sum(-v for v in widths if v < 0) or 1
        rest = max(0, w - fixed)
        x = 0
        th = dc.GetTextExtent("Ag")[1]
        for i, (key, v) in enumerate(zip(self.keys, widths)):
            cw = v if v > 0 else int(rest * (-v) / weight)
            if i:
                dc.SetPen(wx.Pen(border))
                dc.DrawLine(x, 4, x, h - 4)
            dc.SetClippingRegion(x + 1, 0, max(1, cw - 2), h)
            dc.SetTextForeground(fg)
            dc.DrawText(self.texts.get(key, ""), x + 8, (h - th) // 2 + 1)
            dc.DestroyClippingRegion()
            x += cw
        dc.SetPen(wx.Pen(border))
        dc.DrawLine(0, 0, w, 0)


class AutosaveDialog(wx.Dialog):

    def __init__(self, parent, on, secs, show):
        super().__init__(parent, title=S('DIALOG_TITLES', 'autosave_options'), style=wx.DEFAULT_DIALOG_STYLE)
        self.on = wx.CheckBox(self, label=S('DIALOG_LABELS', 'autosave_enable'))
        self.on.SetValue(bool(on))
        self.mins = wx.SpinCtrl(self, min=0, max=AUTOSAVE_MAX_SECS // 60, initial=secs // 60, size=(70, -1))
        self.secs = wx.SpinCtrl(self, min=0, max=59, initial=secs % 60, size=(60, -1))
        self.show = wx.CheckBox(self, label=S('DIALOG_LABELS', 'autosave_show_timer'))
        self.show.SetValue(bool(show))
        row = wx.BoxSizer(wx.HORIZONTAL)
        row.Add(wx.StaticText(self, label=S('DIALOG_LABELS', 'autosave_every')), 0, wx.ALIGN_CENTER_VERTICAL | wx.RIGHT, 8)
        row.Add(self.mins, 0, wx.RIGHT, 4)
        row.Add(wx.StaticText(self, label=S('DIALOG_LABELS', 'autosave_minutes')), 0, wx.ALIGN_CENTER_VERTICAL | wx.RIGHT, 10)
        row.Add(self.secs, 0, wx.RIGHT, 4)
        row.Add(wx.StaticText(self, label=S('DIALOG_LABELS', 'autosave_seconds')), 0, wx.ALIGN_CENTER_VERTICAL)
        note = wx.StaticText(self, label=S('DIALOG_LABELS', 'autosave_min_note'))
        note.Wrap(380)
        s = wx.BoxSizer(wx.VERTICAL)
        s.Add(self.on, 0, wx.ALL, 12)
        s.Add(row, 0, wx.LEFT | wx.RIGHT | wx.BOTTOM, 12)
        s.Add(self.show, 0, wx.LEFT | wx.RIGHT | wx.BOTTOM, 12)
        s.Add(note, 0, wx.LEFT | wx.RIGHT | wx.BOTTOM, 12)
        s.Add(self.CreateButtonSizer(wx.OK | wx.CANCEL), 0, wx.EXPAND | wx.ALL, 8)
        self.SetSizerAndFit(s)
        theme_dialog(self, parent)
        self.CenterOnParent()

    def result(self):
        secs = self.mins.GetValue() * 60 + self.secs.GetValue()
        secs = max(AUTOSAVE_MIN_SECS, min(AUTOSAVE_MAX_SECS, secs))
        return self.on.GetValue(), secs, self.show.GetValue()


class StatusLayoutDialog(wx.Dialog):

    def __init__(self, frame, page=0):
        super().__init__(frame, title=S('DIALOG_TITLES', 'customize_status_bar_and_layout'),
                         style=wx.DEFAULT_DIALOG_STYLE | wx.RESIZE_BORDER)
        f = frame
        nb = wx.Notebook(self)

        p1 = wx.Panel(nb)
        s1 = wx.BoxSizer(wx.VERTICAL)
        s1.Add(wx.StaticText(p1, label=S('DIALOG_LABELS', 'tick_what_the_status_bar_should_show_move_up')),
               0, wx.ALL, 8)
        self.order = list(f._status_keys) + [k for k in STATUS_ORDER if k not in f._status_keys]
        row = wx.BoxSizer(wx.HORIZONTAL)
        self.lst = wx.CheckListBox(p1, choices=[STATUS_ITEMS[k][0] for k in self.order], size=(300, 250))
        for i, k in enumerate(self.order):
            self.lst.Check(i, k in f._status_keys)
        row.Add(self.lst, 1, wx.EXPAND | wx.LEFT | wx.RIGHT, 8)
        col = wx.BoxSizer(wx.VERTICAL)
        up = wx.Button(p1, label=S('DIALOG_LABELS', 'move_up'))
        dn = wx.Button(p1, label=S('DIALOG_LABELS', 'move_down'))
        rs = wx.Button(p1, label=S('DIALOG_LABELS', 'defaults'))
        for b in (up, dn, rs):
            col.Add(b, 0, wx.EXPAND | wx.BOTTOM, 6)
        row.Add(col, 0, wx.RIGHT, 8)
        s1.Add(row, 1, wx.EXPAND)
        trow = wx.BoxSizer(wx.HORIZONTAL)
        trow.Add(wx.StaticText(p1, label=S('DIALOG_LABELS', 'hide_messages_after_seconds_0_keep')), 0,
                 wx.ALIGN_CENTER_VERTICAL | wx.RIGHT, 8)
        self.timeout = wx.SpinCtrl(p1, min=0, max=60, initial=f.status_timeout, size=(70, -1))
        trow.Add(self.timeout, 0)
        s1.Add(trow, 0, wx.ALL, 8)
        p1.SetSizer(s1)
        nb.AddPage(p1, S('DIALOG_TITLES', 'status_bar'))
        up.Bind(wx.EVT_BUTTON, lambda e: self._move(-1))
        dn.Bind(wx.EVT_BUTTON, lambda e: self._move(1))
        rs.Bind(wx.EVT_BUTTON, self._status_defaults)

        p2 = wx.Panel(nb)
        s2 = wx.BoxSizer(wx.VERTICAL)
        s2.Add(wx.StaticText(p2, label=S('DIALOG_LABELS', 'parts_of_the_window_to_show')), 0, wx.ALL, 8)
        self.cb = {}
        for key, label, val in (("toolbar", S('UI_TEXT', 'toolbar'), f.show_toolbar),
                                ("tabbar", S('UI_TEXT', 'document_tabs'), f.show_tabbar),
                                ("statusbar", S('UI_TEXT', 'status_bar'), f.show_statusbar),
                                ("nav", S('UI_TEXT', 'scene_navigator_3'), f.splitter.IsSplit()),
                                ("ruler", S('UI_TEXT', 'ruler_2'), f.ruler_on)):
            c = wx.CheckBox(p2, label=label)
            c.SetValue(bool(val))
            self.cb[key] = c
            s2.Add(c, 0, wx.LEFT | wx.RIGHT | wx.BOTTOM, 10)
        self.side = wx.RadioBox(p2, label=S('DIALOG_LABELS', 'scene_navigator_side'), choices=[S('DIALOG_LABELS', 'left'), S('DIALOG_LABELS', 'right')], majorDimension=2)
        self.side.SetSelection(1 if f.nav_side == "right" else 0)
        s2.Add(self.side, 0, wx.ALL, 8)
        wrow = wx.BoxSizer(wx.HORIZONTAL)
        wrow.Add(wx.StaticText(p2, label=S('DIALOG_LABELS', 'scene_navigator_width_pixels')), 0, wx.ALIGN_CENTER_VERTICAL | wx.RIGHT, 8)
        self.navw = wx.SpinCtrl(p2, min=150, max=600, initial=f.nav_w, size=(80, -1))
        wrow.Add(self.navw, 0)
        s2.Add(wrow, 0, wx.ALL, 8)
        rl = wx.Button(p2, label=S('DIALOG_LABELS', 'reset_layout'))
        s2.Add(rl, 0, wx.ALL, 8)
        p2.SetSizer(s2)
        nb.AddPage(p2, S('DIALOG_TITLES', 'layout'))
        rl.Bind(wx.EVT_BUTTON, self._layout_defaults)

        top = wx.BoxSizer(wx.VERTICAL)
        top.Add(nb, 1, wx.EXPAND | wx.ALL, 8)
        top.Add(self.CreateStdDialogButtonSizer(wx.OK | wx.CANCEL), 0, wx.EXPAND | wx.ALL, 8)
        self.SetSizerAndFit(top)
        nb.SetSelection(page)

    def _move(self, d):
        i = self.lst.GetSelection()
        j = i + d
        if i < 0 or not 0 <= j < len(self.order):
            return
        checks = [self.lst.IsChecked(n) for n in range(len(self.order))]
        self.order[i], self.order[j] = self.order[j], self.order[i]
        checks[i], checks[j] = checks[j], checks[i]
        self.lst.Set([STATUS_ITEMS[k][0] for k in self.order])
        for n, c in enumerate(checks):
            self.lst.Check(n, c)
        self.lst.SetSelection(j)

    def _status_defaults(self, evt):
        self.order = list(STATUS_DEFAULT) + [k for k in STATUS_ORDER if k not in STATUS_DEFAULT]
        self.lst.Set([STATUS_ITEMS[k][0] for k in self.order])
        for n, k in enumerate(self.order):
            self.lst.Check(n, k in STATUS_DEFAULT)
        self.timeout.SetValue(STATUS_TIMEOUT_DEFAULT)

    def _layout_defaults(self, evt):
        for c in self.cb.values():
            c.SetValue(True)
        self.side.SetSelection(0)
        self.navw.SetValue(NAV_W)

    def result(self):
        return {
            "status_keys": [k for n, k in enumerate(self.order) if self.lst.IsChecked(n)],
            "timeout": self.timeout.GetValue(),
            "toolbar": self.cb["toolbar"].GetValue(), "tabbar": self.cb["tabbar"].GetValue(),
            "statusbar": self.cb["statusbar"].GetValue(), "nav": self.cb["nav"].GetValue(),
            "ruler": self.cb["ruler"].GetValue(),
            "side": "right" if self.side.GetSelection() == 1 else "left",
            "navw": self.navw.GetValue(),
        }


COLOR_CHOICES = [(S('UI_TEXT', 'black'), "#000000"), (S('UI_TEXT', 'red'), "#C00000"), (S('UI_TEXT', 'orange'), "#E36C09"),
                 (S('UI_TEXT', 'green'), "#00802B"), (S('UI_TEXT', 'blue'), "#0000FF"), (S('UI_TEXT', 'purple'), "#7030A0"),
                 (S('UI_TEXT', 'gray'), "#7F7F7F"), (S('UI_TEXT', 'white'), "#FFFFFF")]
HILITE_CHOICES = [(S('UI_TEXT', 'yellow'), "#FFFF00"), (S('UI_TEXT', 'bright_green'), "#00FF00"), (S('UI_TEXT', 'cyan'), "#00FFFF"),
                  (S('UI_TEXT', 'pink'), "#FF66CC"), (S('UI_TEXT', 'orange'), "#FFC000"), (S('UI_TEXT', 'light_gray'), "#D9D9D9")]


def colour_hex(c):
    return "#%02X%02X%02X" % (c.Red(), c.Green(), c.Blue())


def swatch_icon(hexc, size=MENU_ICON):
    lsize = size
    size = phys(size)
    bmp = wx.Bitmap(size, size)
    dc = wx.MemoryDC(bmp)
    dc.SetBackground(wx.Brush(wx.Colour(hexc)))
    dc.Clear()
    dc.SetPen(wx.Pen(wx.Colour(110, 110, 110)))
    dc.SetBrush(wx.TRANSPARENT_BRUSH)
    dc.DrawRectangle(0, 0, size, size)
    dc.SelectObject(wx.NullBitmap)
    return hidpi(bmp, lsize)


def color_tool_icon(kind, hexc=None, size=TB_ICON, ribbon=False):
    key = "text_color" if kind == "fg" else "highlight"
    lsize = size
    rib = bool(ribbon) and ribbon_icon_path(key) is not None
    if icon_file_exists(key) or rib:
        size = phys(lsize)
        img = (ribbon_icon if rib else icon)(key, lsize).ConvertToImage()
        if not img.HasAlpha():
            img.InitAlpha()
        col = wx.Colour(hexc or ("#C00000" if kind == "fg" else "#FFEB3B"))
        edge = wx.Colour(110, 110, 110)
        if kind == "bg":
            inner = size
            small = img
            if not small.HasAlpha():
                small.InitAlpha()
            off = (size - inner) // 2
            out = wx.Image(size, size)
            for y in range(size):
                for x in range(size):
                    sx, sy = x - off, y - off
                    if 0 <= sx < inner and 0 <= sy < inner:
                        a = small.GetAlpha(sx, sy) / 255.0
                        pr, pg, pb = small.GetRed(sx, sy), small.GetGreen(sx, sy), small.GetBlue(sx, sy)
                    else:
                        a, pr, pg, pb = 0.0, 0, 0, 0
                    r = int(round(pr * a + col.Red() * (1 - a)))
                    g = int(round(pg * a + col.Green() * (1 - a)))
                    b = int(round(pb * a + col.Blue() * (1 - a)))
                    if x in (0, size - 1) or y in (0, size - 1):
                        r, g, b = edge.Red(), edge.Green(), edge.Blue()
                    out.SetRGB(x, y, r, g, b)
            return hidpi(wx.Bitmap(out), lsize)
        bar_h = max(2, int(round(size * 0.2)))
        inset = max(1, size // 8)
        x0, x1 = inset, size - inset - 1
        y0 = max(0, size - bar_h - 1)
        y1 = min(size - 1, y0 + bar_h - 1)
        for y in range(y0, y1 + 1):
            for x in range(x0, x1 + 1):
                img.SetRGB(x, y, col.Red(), col.Green(), col.Blue())
                img.SetAlpha(x, y, 255)
        return hidpi(wx.Bitmap(img), lsize)
    size = phys(lsize)
    bmp = wx.Bitmap(size, size)
    dc = wx.MemoryDC(bmp)
    dc.SetBackground(wx.Brush(wx.Colour(hexc or "#FFEB3B") if kind == "bg"
                              else wx.Colour(238, 238, 238)))
    dc.Clear()
    dc.SetPen(wx.Pen(wx.Colour(120, 120, 120)))
    dc.SetBrush(wx.TRANSPARENT_BRUSH)
    dc.DrawRectangle(0, 0, size, size)
    dc.SetTextForeground(wx.BLACK)
    dc.SetFont(wx.Font(max(8, int(size * 0.62)), wx.FONTFAMILY_SWISS,
                       wx.FONTSTYLE_NORMAL, wx.FONTWEIGHT_BOLD))
    tw, th = dc.GetTextExtent("A")
    dc.DrawText("A", (size - tw) // 2, (size - th) // 2 - (2 if kind == "fg" else 0))
    if kind == "fg":
        dc.SetPen(wx.TRANSPARENT_PEN)
        dc.SetBrush(wx.Brush(wx.Colour(hexc or "#C00000")))
        bar_h = max(2, int(round(size * 0.2)))
        dc.DrawRectangle(max(1, size // 8), size - bar_h - 2, size - 2 * max(1, size // 8), bar_h)
    dc.SelectObject(wx.NullBitmap)
    return hidpi(bmp, lsize)


class TextDialog(wx.Dialog):
    def __init__(self, parent, title, text):
        super().__init__(parent, title=title, size=(720, 560),
                         style=wx.DEFAULT_DIALOG_STYLE | wx.RESIZE_BORDER)
        tc = wx.TextCtrl(self, value=text, style=wx.TE_MULTILINE | wx.TE_READONLY | wx.HSCROLL)
        tc.SetFont(wx.Font(10, wx.FONTFAMILY_TELETYPE, wx.FONTSTYLE_NORMAL, wx.FONTWEIGHT_NORMAL))
        s = wx.BoxSizer(wx.VERTICAL)
        s.Add(tc, 1, wx.EXPAND | wx.ALL, 8)
        s.Add(self.CreateButtonSizer(wx.OK), 0, wx.EXPAND | wx.ALL, 8)
        self.SetSizer(s)
        theme_dialog(self, parent)
        self.CenterOnParent()


class PostSettingsDialog(wx.Dialog):

    def __init__(self, parent, title, st):
        super().__init__(parent, title=title, style=wx.DEFAULT_DIALOG_STYLE)
        d = getattr(parent, "FromDIP", lambda v: v)
        grid = wx.FlexGridSizer(0, 2, d(8), d(10))
        grid.AddGrowableCol(1, 1)
        self.fps = wx.Choice(self, choices=[c[0] for c in spost.FPS_CHOICES])
        cur = next((k for k, c in enumerate(spost.FPS_CHOICES)
                    if abs(c[1] - st["fps"]) < 0.01 and c[2] == st["drop"]), 2)
        self.fps.SetSelection(cur)
        self.start = wx.TextCtrl(self, value=st["start"])
        self.wpm = wx.SpinCtrl(self, min=40, max=400, initial=int(st["wpm"]))
        self.gap = wx.TextCtrl(self, value=f"{st['gap']:g}")
        self.action = wx.CheckBox(self, label=S('POST_TEXT', 'dlg_action'))
        self.action.SetValue(bool(st["action"]))
        for lab, ctl in ((S('POST_TEXT', 'dlg_fps'), self.fps), (S('POST_TEXT', 'dlg_start'), self.start),
                         (S('POST_TEXT', 'dlg_wpm'), self.wpm), (S('POST_TEXT', 'dlg_gap'), self.gap)):
            grid.Add(wx.StaticText(self, label=lab), 0, wx.ALIGN_CENTER_VERTICAL)
            grid.Add(ctl, 1, wx.EXPAND)
        s = wx.BoxSizer(wx.VERTICAL)
        s.Add(grid, 0, wx.EXPAND | wx.ALL, d(12))
        s.Add(self.action, 0, wx.LEFT | wx.RIGHT, d(12))
        s.Add(wx.StaticText(self, label=S('POST_TEXT', 'dlg_note')), 0, wx.ALL, d(12))
        s.Add(self.CreateButtonSizer(wx.OK | wx.CANCEL), 0, wx.EXPAND | wx.ALL, d(8))
        self.SetSizerAndFit(s)
        theme_dialog(self, parent)
        self.CenterOnParent()

    def values(self):
        _lab, fps, drop = spost.FPS_CHOICES[max(0, self.fps.GetSelection())]
        try:
            gap = float(self.gap.GetValue().replace(",", "."))
        except ValueError:
            gap = spost.DEFAULTS["gap"]
        start = self.start.GetValue().strip()
        if spost.tc_to_frames(start, fps, drop) is None:
            start = spost.DEFAULTS["start"]
        return {"fps": fps, "drop": drop, "wpm": self.wpm.GetValue(), "gap": gap, "start": start,
                "action": self.action.GetValue()}


class TimestampsDialog(wx.Dialog):

    def __init__(self, frame, elements, meta):
        super().__init__(frame, title=S('POST_TEXT', 'ts_title'), size=(1040, 680),
                         style=wx.DEFAULT_DIALOG_STYLE | wx.RESIZE_BORDER)
        self.frame, self.els, self.meta = frame, elements, meta
        self.orig = [e.note for e in elements]
        self.st = spost.settings(meta)
        self.rows, self.info, self.shown, self.user = [], {}, [], {}
        self._busy = False
        d = getattr(self, "FromDIP", lambda v: v)
        s = wx.BoxSizer(wx.VERTICAL)

        top = wx.BoxSizer(wx.HORIZONTAL)
        self.summary = wx.StaticText(self, label="")
        top.Add(self.summary, 1, wx.ALIGN_CENTER_VERTICAL | wx.RIGHT, d(10))
        top.Add(wx.StaticText(self, label=S('POST_TEXT', 'ts_show')), 0, wx.ALIGN_CENTER_VERTICAL | wx.RIGHT, d(6))
        self.filter = wx.Choice(self, choices=[S('POST_TEXT', k) for k in
                                               ('ts_filter_all', 'ts_filter_scenes', 'ts_filter_speech', 'ts_filter_set')])
        self.filter.SetSelection(0)
        top.Add(self.filter, 0, wx.ALIGN_CENTER_VERTICAL | wx.RIGHT, d(10))
        self.b_settings = wx.Button(self, label=S('POST_TEXT', 'ts_settings'))
        top.Add(self.b_settings, 0, wx.ALIGN_CENTER_VERTICAL)
        s.Add(top, 0, wx.EXPAND | wx.ALL, d(10))

        self.lc = wx.ListCtrl(self, style=wx.LC_REPORT | wx.LC_SINGLE_SEL | wx.LC_HRULES | wx.LC_VRULES)
        for i, (title, w) in enumerate(((S('POST_TEXT', 'col_scene'), 60), (S('POST_TEXT', 'col_in'), 105),
                                        (S('POST_TEXT', 'col_out'), 105), (S('POST_TEXT', 'col_dur'), 85),
                                        (S('POST_TEXT', 'col_lane'), 90), (S('POST_TEXT', 'col_character'), 120),
                                        (S('POST_TEXT', 'col_text'), 330), (S('POST_TEXT', 'ts_col_set'), 90))):
            self.lc.InsertColumn(i, title, width=d(w))
        s.Add(self.lc, 1, wx.EXPAND | wx.LEFT | wx.RIGHT, d(10))

        self.cue = wx.StaticText(self, label=S('POST_TEXT', 'ts_pick'), style=wx.ST_ELLIPSIZE_END)
        s.Add(self.cue, 0, wx.EXPAND | wx.LEFT | wx.RIGHT | wx.TOP, d(10))
        row = wx.BoxSizer(wx.HORIZONTAL)
        self.tc = wx.TextCtrl(self, size=(d(130), -1), style=wx.TE_PROCESS_ENTER)
        self.dur = wx.TextCtrl(self, size=(d(100), -1), style=wx.TE_PROCESS_ENTER)
        for lab, ctl in ((S('POST_TEXT', 'ts_tc'), self.tc), (S('POST_TEXT', 'ts_dur'), self.dur)):
            row.Add(wx.StaticText(self, label=lab), 0, wx.ALIGN_CENTER_VERTICAL | wx.RIGHT, d(6))
            row.Add(ctl, 0, wx.ALIGN_CENTER_VERTICAL | wx.RIGHT, d(14))
        self.b_apply = wx.Button(self, label=S('POST_TEXT', 'ts_apply'))
        self.b_clear = wx.Button(self, label=S('POST_TEXT', 'ts_clear_cue'))
        self.b_clear_all = wx.Button(self, label=S('POST_TEXT', 'ts_clear_all'))
        row.Add(self.b_apply, 0, wx.RIGHT, d(6))
        row.Add(self.b_clear, 0, wx.RIGHT, d(6))
        row.AddStretchSpacer(1)
        row.Add(self.b_clear_all, 0)
        s.Add(row, 0, wx.EXPAND | wx.ALL, d(10))
        self.msg = wx.StaticText(self, label="")
        s.Add(self.msg, 0, wx.EXPAND | wx.LEFT | wx.RIGHT, d(10))
        hint = wx.StaticText(self, label=S('POST_TEXT', 'ts_hint'))
        hint.Wrap(d(980))
        s.Add(hint, 0, wx.ALL, d(10))
        s.Add(self.CreateButtonSizer(wx.OK | wx.CANCEL), 0, wx.EXPAND | wx.LEFT | wx.RIGHT | wx.BOTTOM, d(10))
        self.SetSizer(s)

        self.lc.Bind(wx.EVT_LIST_ITEM_SELECTED, lambda e: self._sync_fields())
        self.filter.Bind(wx.EVT_CHOICE, lambda e: self._fill(self._cur_i()))
        self.b_settings.Bind(wx.EVT_BUTTON, lambda e: self._settings())
        self.b_apply.Bind(wx.EVT_BUTTON, lambda e: self._apply())
        self.b_clear.Bind(wx.EVT_BUTTON, lambda e: self._clear_cue())
        self.b_clear_all.Bind(wx.EVT_BUTTON, lambda e: self._clear_all())
        self.tc.Bind(wx.EVT_TEXT_ENTER, lambda e: self._apply())
        self.dur.Bind(wx.EVT_TEXT_ENTER, lambda e: self._apply())
        theme_dialog(self, frame)
        self._rebuild()
        self._fill(None)
        self.CenterOnParent()

    @staticmethod
    def _focus(ctl):
        if ctl.IsEnabled() and ctl.IsShownOnScreen():
            ctl.SetFocus()
            return True
        return False

    def _fmt(self, frames):
        return spost.frames_to_tc(frames, self.info["fps"], self.info["drop"])

    def _rebuild(self):
        self.rows, self.info = spost.build(self.els, self.meta, **self.st)
        self.user = {r["i"]: spost.row_timing(self.els, r["i"]) for r in self.rows}
        info = self.info
        runtime = "%d:%02d:%02d" % (lambda sec: (sec // 3600, sec // 60 % 60, sec % 60))(int(round(info["total"] / info["fps"])))
        n = sum(1 for t in self.user.values() if t[0] or t[1])
        self.summary.SetLabel(S('POST_TEXT', 'ts_summary', fps="%g" % info["fps"], df=" DF" if info["drop"] else "",
                                start=self._fmt(info["start"]), runtime=runtime, n=n))

    def _keep(self, r):
        k = self.filter.GetSelection()
        if k == 1:
            return r["lane"] in ("SCENE", "ACT")
        if k == 2:
            return r["lane"] in ("DIALOGUE", "VO", "LYRICS")
        if k == 3:
            return any(self.user.get(r["i"], ("", "")))
        return True

    def _fill(self, select_i):
        self._busy = True
        self.lc.Freeze()
        try:
            self.lc.DeleteAllItems()
            self.shown = [n for n, r in enumerate(self.rows) if self._keep(r)]
            fps = self.info["fps"]
            for k, n in enumerate(self.shown):
                r = self.rows[n]
                utc, udur = self.user.get(r["i"], ("", ""))
                tags = " + ".join(t for t, on in ((S('POST_TEXT', 'ts_set_tc'), utc), (S('POST_TEXT', 'ts_set_dur'), udur)) if on)
                text = " ".join(r["text"].split())
                vals = (r["scene"], self._fmt(r["tc_in"]), self._fmt(r["tc_out"]) if r["dur"] else "",
                        "%.2f" % (r["dur"] / fps) if r["dur"] else "", spost.lane_name(r["lane"]), r["who"],
                        text if len(text) <= 90 else text[:89] + "\u2026", tags)
                self.lc.InsertItem(k, vals[0])
                for c, v in enumerate(vals[1:], 1):
                    self.lc.SetItem(k, c, v)
        finally:
            self.lc.Thaw()
            self._busy = False
        if self.shown:
            pos = next((k for k, n in enumerate(self.shown) if self.rows[n]["i"] == select_i), 0)
            self.lc.Select(pos)
            self.lc.Focus(pos)
            self.lc.EnsureVisible(pos)
        self._sync_fields()

    def _cur(self):
        k = self.lc.GetFirstSelected()
        return self.rows[self.shown[k]] if 0 <= k < len(self.shown) else None

    def _cur_i(self):
        r = self._cur()
        return r["i"] if r else None

    def _sync_fields(self):
        if self._busy:
            return
        r = self._cur()
        for w in (self.tc, self.dur, self.b_apply, self.b_clear):
            w.Enable(r is not None)
        self.msg.SetLabel("")
        if r is None:
            self.cue.SetLabel(S('POST_TEXT', 'ts_pick'))
            self.tc.ChangeValue("")
            self.dur.ChangeValue("")
            return
        utc, udur = self.user.get(r["i"], ("", ""))
        fps = self.info["fps"]
        self.cue.SetLabel(S('POST_TEXT', 'ts_cue', lane=spost.lane_name(r["lane"]), who=r["who"],
                            text=" ".join(r["text"].split())[:120]))
        self.tc.ChangeValue(utc)
        self.tc.SetHint(S('POST_TEXT', 'ts_est', v=self._fmt(r["tc_in"])))
        marker = r["lane"] in spost.MARKERS
        self.dur.Enable(not marker)
        self.dur.ChangeValue("" if marker else udur)
        self.dur.SetHint("" if marker else S('POST_TEXT', 'ts_est', v="%.1f" % (r["dur"] / fps)))
        if marker:
            self.msg.SetLabel(S('POST_TEXT', 'ts_marker_note'))

    def _apply(self):
        r = self._cur()
        if r is None:
            return
        fps, drop = self.info["fps"], self.info["drop"]
        tc_txt, dur_txt = self.tc.GetValue().strip(), self.dur.GetValue().strip()
        tc = dur = None
        if tc_txt:
            tc = spost.parse_tc(tc_txt, fps, drop)
            if tc is None:
                self.msg.SetLabel(S('POST_TEXT', 'ts_bad_tc'))
                self._focus(self.tc)
                wx.Bell()
                return
        if dur_txt and r["lane"] not in spost.MARKERS:
            dur = spost.parse_dur(dur_txt)
            if dur is None:
                self.msg.SetLabel(S('POST_TEXT', 'ts_bad_dur'))
                self._focus(self.dur)
                wx.Bell()
                return
        spost.set_timing(self.els, r["i"], tc, dur)
        k = self.lc.GetFirstSelected()
        self._rebuild()
        self._fill(r["i"])
        nxt = k + 1
        if 0 <= nxt < len(self.shown) and self.filter.GetSelection() != 3:
            self.lc.Select(nxt)
            self.lc.Focus(nxt)
            self.lc.EnsureVisible(nxt)
        if self._focus(self.tc):
            self.tc.SelectAll()

    def _clear_cue(self):
        r = self._cur()
        if r is None:
            return
        spost.set_timing(self.els, r["i"], None, None)
        self._rebuild()
        self._fill(r["i"])

    def _clear_all(self):
        if wx.MessageBox(S('POST_TEXT', 'ts_clear_all_q'), S('POST_TEXT', 'ts_title'),
                         wx.YES_NO | wx.NO_DEFAULT | wx.ICON_QUESTION, self) != wx.YES:
            return
        spost.clear_all_timing(self.els)
        self._rebuild()
        self._fill(self._cur_i())

    def _settings(self):
        with PostSettingsDialog(self, S('POST_TEXT', 'ts_settings_title'), self.st) as dlg:
            if dlg.ShowModal() != wx.ID_OK:
                return
            self.st = dlg.values()
        self._rebuild()
        self._fill(self._cur_i())

    def result(self):
        return {i: e.note for i, e in enumerate(self.els) if e.note != self.orig[i]}, dict(self.st)


class _ReportList(wx.ListCtrl, listmix.ListCtrlAutoWidthMixin):
    def __init__(self, parent):
        wx.ListCtrl.__init__(self, parent, style=wx.LC_REPORT | wx.LC_SINGLE_SEL | wx.LC_HRULES | wx.LC_VRULES)
        listmix.ListCtrlAutoWidthMixin.__init__(self)


class ReportDialog(wx.Dialog):

    def __init__(self, parent, title, kind, elements, meta):
        d = getattr(parent, "FromDIP", lambda v: v)
        size = wx.Size(d(960), d(680))
        try:
            idx = wx.Display.GetFromWindow(parent)
            area = wx.Display(idx if idx != wx.NOT_FOUND else 0).GetClientArea()
            size = wx.Size(min(size.width, int(area.width * 0.94)), min(size.height, int(area.height * 0.94)))
        except Exception:
            pass
        super().__init__(parent, title=title, size=size, style=wx.DEFAULT_DIALOG_STYLE | wx.RESIZE_BORDER)
        self.frame, self.kind, self.elements, self.meta = parent, kind, elements, meta
        rtitle, sub, blocks = sc.report_blocks(kind, elements, meta)
        self._wrapped = []
        scroll = wx.ScrolledWindow(self, style=wx.VSCROLL)
        scroll.SetScrollRate(0, d(12))
        self._scroll = scroll
        body = wx.BoxSizer(wx.VERTICAL)

        head = wx.StaticText(scroll, label=rtitle)
        head.SetFont(_stat_font(head, 1.5, True))
        body.Add(head, 0, wx.EXPAND | wx.LEFT | wx.RIGHT | wx.TOP, d(16))
        subl = wx.StaticText(scroll, label=sub)
        body.Add(subl, 0, wx.EXPAND | wx.LEFT | wx.RIGHT | wx.BOTTOM, d(12))
        body.Add(wx.StaticLine(scroll), 0, wx.EXPAND | wx.LEFT | wx.RIGHT | wx.BOTTOM, d(10))

        for blk in blocks:
            if blk[0] == "heading":
                lbl = wx.StaticText(scroll, label=blk[1])
                lbl.SetFont(_stat_font(lbl, 1.1, True))
                body.Add(lbl, 0, wx.EXPAND | wx.LEFT | wx.RIGHT | wx.TOP, d(16))
                self._wrapped.append((lbl, blk[1]))
            elif blk[0] == "text":
                lbl = wx.StaticText(scroll, label=blk[1])
                body.Add(lbl, 0, wx.EXPAND | wx.LEFT | wx.RIGHT | wx.TOP, d(8))
                self._wrapped.append((lbl, blk[1]))
            else:
                body.Add(self._make_table(scroll, d, blk[1], blk[2], blk[3]), 0, wx.EXPAND | wx.ALL, d(12))
        body.AddSpacer(d(8))
        scroll.SetSizer(body)

        buttons = wx.BoxSizer(wx.HORIZONTAL)
        copy_btn = wx.Button(self, label=S('DIALOG_LABELS', 'report_copy_text'))
        copy_btn.Bind(wx.EVT_BUTTON, self._on_copy)
        buttons.Add(copy_btn, 0, wx.RIGHT, d(8))
        buttons.AddStretchSpacer(1)
        ok = wx.Button(self, wx.ID_OK)
        ok.SetDefault()
        buttons.Add(ok, 0)
        s = wx.BoxSizer(wx.VERTICAL)
        s.Add(scroll, 1, wx.EXPAND)
        s.Add(buttons, 0, wx.EXPAND | wx.ALL, d(8))
        self.SetSizer(s)
        self.SetEscapeId(wx.ID_OK)
        scroll.Bind(wx.EVT_SIZE, self._on_size)
        theme_dialog(self, parent)
        self.CenterOnParent()
        wx.CallAfter(self._rewrap)

    def _make_table(self, parent, d, cols, rows, total):
        lc = _ReportList(parent)
        for j, (name, align) in enumerate(cols):
            lc.InsertColumn(j, name, wx.LIST_FORMAT_RIGHT if align == "r" else wx.LIST_FORMAT_LEFT)
        allrows = list(rows) + ([total] if total else [])
        for r, row in enumerate(allrows):
            lc.InsertItem(r, row[0])
            for j in range(1, len(cols)):
                lc.SetItem(r, j, row[j])
            if total and r == len(allrows) - 1:
                lc.SetItemFont(r, _stat_font(lc, 1.0, True))
        for j in range(len(cols)):
            if j == len(cols) - 1:
                lc.SetColumnWidth(j, d(120))
                continue
            lc.SetColumnWidth(j, wx.LIST_AUTOSIZE)
            w = lc.GetColumnWidth(j)
            lc.SetColumnWidth(j, wx.LIST_AUTOSIZE_USEHEADER)
            lc.SetColumnWidth(j, min(d(420), max(w, lc.GetColumnWidth(j))))
        row_h = lc.GetCharHeight() + d(8)
        lc.SetMinSize(wx.Size(-1, row_h * min(len(allrows), 18) + row_h + d(6)))
        return lc

    def _rewrap(self):
        w = self._scroll.GetClientSize().width - self.FromDIP(40)
        if w > 100:
            for lbl, text in self._wrapped:
                lbl.SetLabel(text)
                lbl.Wrap(w)
        self._scroll.Layout()
        self._scroll.FitInside()

    def _on_size(self, evt):
        evt.Skip()
        wx.CallAfter(self._rewrap)

    def _on_copy(self, evt):
        text = sc.report_text(self.kind, self.elements, self.meta)
        if wx.TheClipboard.Open():
            try:
                wx.TheClipboard.SetData(wx.TextDataObject(text))
            finally:
                wx.TheClipboard.Close()
            if hasattr(self.frame, "SetStatusText"):
                self.frame.SetStatusText(S('DIALOG_LABELS', 'report_copied'), 0)


STAT_ACCENTS = [(52, 108, 200), (46, 128, 120), (214, 120, 40), (150, 70, 150), (200, 60, 70), (214, 170, 28)]
STAT_KIND_COLOURS = {sc.SCENE: (214, 120, 40), sc.ACTION: (52, 108, 200), sc.CHARACTER: (150, 70, 150),
                     sc.DIALOGUE: (46, 128, 120), sc.PAREN: (214, 170, 28), sc.TRANSITION: (200, 60, 70)}
STAT_TOD_COLOURS = {"DAY": (240, 180, 40), "NIGHT": (50, 70, 140), "DAWN": (240, 140, 110),
                    "DUSK": (150, 90, 160), "OTHER": (150, 155, 165)}
STAT_IE_COLOURS = {"INT": (52, 108, 200), "EXT": (46, 160, 110), "INT/EXT": (150, 70, 150), "": (150, 155, 165)}
STAT_GREY = (150, 155, 165)
STAT_TOP_N = 10


def _stat_font(win, scale=1.0, bold=False):
    f = wx.Font(win.GetFont())
    if scale != 1.0:
        f.SetPointSize(max(6, int(round(f.GetPointSize() * scale))))
    if bold:
        f.SetWeight(wx.FONTWEIGHT_BOLD)
    return f


def _stat_fit(dc, text, max_w):
    if max_w <= 0:
        return ""
    if dc.GetTextExtent(text)[0] <= max_w:
        return text
    while len(text) > 1 and dc.GetTextExtent(text + "\u2026")[0] > max_w:
        text = text[:-1]
    return text.rstrip() + "\u2026"


def _stat_percent(value, total):
    pct = 100.0 * value / (total or 1)
    return "<1%" if 0 < pct < 0.5 else "%d%%" % int(round(pct))


def _stat_runtime(pages):
    return S('UI_TEXT', 'd_min') % pages if pages < 60 else "~%dh %02dm" % (pages // 60, pages % 60)


class _StatPanel(wx.Panel):

    def __init__(self, parent, frame):
        super().__init__(parent, style=wx.BORDER_NONE)
        self.frame = frame
        self.SetBackgroundStyle(wx.BG_STYLE_PAINT)
        self.Bind(wx.EVT_ERASE_BACKGROUND, lambda e: None)
        self.Bind(wx.EVT_PAINT, self._on_paint)
        self.Bind(wx.EVT_SIZE, self._on_size)
        self.Bind(wx.EVT_MOUSEWHEEL, self._on_wheel)

    def _d(self, n):
        return self.FromDIP(n) if hasattr(self, "FromDIP") else n

    def _on_size(self, evt):
        evt.Skip()
        self.Refresh(False)

    def _on_paint(self, evt):
        dc = wx.AutoBufferedPaintDC(self)
        dc.SetBackground(wx.Brush(self.frame._tc("window_bg")))
        dc.Clear()
        w, h = self.GetClientSize()
        self.draw(dc, w, h)

    def _on_wheel(self, evt):
        sw = self.GetParent()
        while sw is not None and not isinstance(sw, wx.ScrolledWindow):
            sw = sw.GetParent()
        if sw is None:
            evt.Skip()
            return
        delta = float(evt.GetWheelDelta() or 120)
        lines = evt.GetLinesPerAction() or 3
        steps = int(round(-evt.GetWheelRotation() / delta * lines * 3))
        if steps == 0:
            steps = -1 if evt.GetWheelRotation() > 0 else 1
        ox, oy = sw.GetViewStart()
        sw.Scroll(ox, max(0, oy + steps))

    def draw(self, dc, w, h):
        raise NotImplementedError


class StatCard(_StatPanel):

    def __init__(self, parent, frame, value, caption, accent):
        super().__init__(parent, frame)
        self.value, self.caption, self.accent = value, caption, accent
        self._big = _stat_font(self, 1.9, True)
        self._small = _stat_font(self)
        dc = wx.ClientDC(self)
        dc.SetFont(self._big)
        self._bh = dc.GetTextExtent("0")[1]
        dc.SetFont(self._small)
        self._sh = dc.GetTextExtent("Ag")[1]
        d = self._d
        self.SetMinSize(wx.Size(d(96), d(10) + d(3) + d(6) + self._bh + d(2) + self._sh + d(10)))
        self.SetToolTip(caption)

    def draw(self, dc, w, h):
        f, d = self.frame, self._d
        wbg, wfg = f._tc("window_bg"), f._tc("window_fg")
        fbg, ffg = f._tc("field_bg"), f._tc("field_fg")
        dc.SetPen(wx.Pen(blend(wbg, wfg, 0.16)))
        dc.SetBrush(wx.Brush(fbg))
        dc.DrawRoundedRectangle(0, 0, w - 1, h - 1, d(6))
        pad = d(12)
        dc.SetPen(wx.TRANSPARENT_PEN)
        dc.SetBrush(wx.Brush(wx.Colour(*self.accent)))
        dc.DrawRectangle(pad, d(10), d(22), d(3))
        y = d(10) + d(3) + d(6)
        dc.SetFont(self._big)
        dc.SetTextForeground(ffg)
        dc.DrawText(_stat_fit(dc, self.value, w - 2 * pad), pad, y)
        dc.SetFont(self._small)
        dc.SetTextForeground(blend(fbg, ffg, 0.55))
        dc.DrawText(_stat_fit(dc, self.caption, w - 2 * pad), pad, y + self._bh + d(2))


class StatStackedBar(_StatPanel):

    def __init__(self, parent, frame, segments, empty=""):
        super().__init__(parent, frame)
        self.segs = [s for s in segments if s[1] > 0]
        self.empty = empty
        self._font = self.GetFont()
        dc = wx.ClientDC(self)
        dc.SetFont(self._font)
        th = dc.GetTextExtent("Ag")[1]
        d = self._d
        self.bar_h, self.row_h = d(18), th + d(8)
        h = (self.bar_h + d(10) + len(self.segs) * self.row_h) if self.segs else self.row_h
        self.SetMinSize(wx.Size(d(120), h))

    def draw(self, dc, w, h):
        f, d = self.frame, self._d
        wbg, wfg = f._tc("window_bg"), f._tc("window_fg")
        faint = blend(wbg, wfg, 0.55)
        dc.SetFont(self._font)
        th = dc.GetTextExtent("Ag")[1]
        if not self.segs:
            dc.SetTextForeground(faint)
            dc.DrawText(self.empty, 0, 0)
            return
        total = float(sum(s[1] for s in self.segs))
        n, cum, start = len(self.segs), 0.0, 0
        dc.SetPen(wx.TRANSPARENT_PEN)
        for i, (_label, val, rgb, _detail) in enumerate(self.segs):
            cum += val
            end = w if i == n - 1 else int(round(w * cum / total))
            dc.SetBrush(wx.Brush(wx.Colour(*rgb)))
            dc.DrawRectangle(start, 0, max(1, end - start - (1 if i < n - 1 else 0)), self.bar_h)
            start = end
        y = self.bar_h + d(10)
        sw = d(10)
        for label, val, rgb, detail in self.segs:
            dc.SetPen(wx.TRANSPARENT_PEN)
            dc.SetBrush(wx.Brush(wx.Colour(*rgb)))
            dc.DrawRectangle(0, y + (self.row_h - sw) // 2, sw, sw)
            right = "%s   %s" % (format(val, ","), _stat_percent(val, total))
            rw = dc.GetTextExtent(right)[0]
            ty = y + (self.row_h - th) // 2
            dc.SetTextForeground(wfg)
            x = sw + d(8)
            label = _stat_fit(dc, label, w - rw - x - d(12))
            dc.DrawText(label, x, ty)
            if detail:
                room = w - rw - x - dc.GetTextExtent(label + "  ")[0] - d(12)
                if room > d(30):
                    dc.SetTextForeground(faint)
                    dc.DrawText(_stat_fit(dc, detail, room), x + dc.GetTextExtent(label + "  ")[0], ty)
            dc.SetTextForeground(wfg)
            dc.DrawText(right, w - rw, ty)
            y += self.row_h


class StatBarChart(_StatPanel):

    def __init__(self, parent, frame, rows, colour=STAT_ACCENTS[0], empty=""):
        super().__init__(parent, frame)
        self.rows, self.colour, self.empty = list(rows), colour, empty
        self._hot = -1
        self._font = self.GetFont()
        dc = wx.ClientDC(self)
        dc.SetFont(self._font)
        self.row_h = dc.GetTextExtent("Ag")[1] + self._d(10)
        self.SetMinSize(wx.Size(self._d(120), max(1, len(self.rows)) * self.row_h + self._d(2)))
        self.Bind(wx.EVT_MOTION, self._on_motion)
        self.Bind(wx.EVT_LEAVE_WINDOW, self._on_leave)

    def _on_motion(self, evt):
        i = evt.GetPosition().y // self.row_h
        i = i if 0 <= i < len(self.rows) else -1
        if i != self._hot:
            self._hot = i
            tip = self.rows[i][4] if i >= 0 else ""
            if tip:
                self.SetToolTip(tip)
            else:
                self.UnsetToolTip()
            self.Refresh(False)
        evt.Skip()

    def _on_leave(self, evt):
        if self._hot != -1:
            self._hot = -1
            self.Refresh(False)
        evt.Skip()

    def draw(self, dc, w, h):
        f, d = self.frame, self._d
        wbg, wfg = f._tc("window_bg"), f._tc("window_fg")
        dc.SetFont(self._font)
        th = dc.GetTextExtent("Ag")[1]
        if not self.rows:
            dc.SetTextForeground(blend(wbg, wfg, 0.55))
            dc.DrawText(self.empty, 0, 0)
            return
        pad = d(8)
        vmax = float(max(r[1] for r in self.rows)) or 1.0
        label_w = min(int(w * 0.40), max(dc.GetTextExtent(r[0])[0] for r in self.rows) + pad)
        val_w = max(dc.GetTextExtent(r[2])[0] for r in self.rows) + pad
        bar_x = label_w + pad
        bar_w = max(10, w - bar_x - val_w - pad)
        bar_h = max(6, self.row_h - d(12))
        for i, (label, val, vtext, rgb, _tip) in enumerate(self.rows):
            y = i * self.row_h
            if i == self._hot:
                dc.SetPen(wx.TRANSPARENT_PEN)
                dc.SetBrush(wx.Brush(blend(wbg, wfg, 0.07)))
                dc.DrawRectangle(0, y, w, self.row_h)
            ty = y + (self.row_h - th) // 2
            dc.SetTextForeground(wfg)
            dc.DrawText(_stat_fit(dc, label, label_w), 0, ty)
            by = y + (self.row_h - bar_h) // 2
            dc.SetPen(wx.TRANSPARENT_PEN)
            dc.SetBrush(wx.Brush(blend(wbg, wfg, 0.08)))
            dc.DrawRectangle(bar_x, by, bar_w, bar_h)
            length = 0 if val <= 0 else max(2, int(round(bar_w * val / vmax)))
            if length:
                dc.SetBrush(wx.Brush(wx.Colour(*(rgb or self.colour))))
                dc.DrawRectangle(bar_x, by, length, bar_h)
            dc.SetTextForeground(wfg)
            dc.DrawText(vtext, bar_x + bar_w + pad, ty)


class StatsDialog(wx.Dialog):

    def __init__(self, parent, title, st, text):
        d = getattr(parent, "FromDIP", lambda v: v)
        size = wx.Size(d(920), d(720))
        try:
            idx = wx.Display.GetFromWindow(parent)
            area = wx.Display(idx if idx != wx.NOT_FOUND else 0).GetClientArea()
            size = wx.Size(min(size.width, int(area.width * 0.94)), min(size.height, int(area.height * 0.94)))
        except Exception:
            pass
        super().__init__(parent, title=title, size=size, style=wx.DEFAULT_DIALOG_STYLE | wx.RESIZE_BORDER)
        self.frame, self.st, self.text = parent, st, text
        self._notes = []
        L = lambda key, **kw: S('DIALOG_LABELS', key, **kw)

        scroll = wx.ScrolledWindow(self, style=wx.VSCROLL)
        scroll.SetScrollRate(0, d(12))
        body = wx.BoxSizer(wx.VERTICAL)

        head = wx.StaticText(scroll, label=st["title"])
        head.SetFont(_stat_font(head, 1.5, True))
        self._wrapped = []
        body.Add(head, 0, wx.EXPAND | wx.LEFT | wx.RIGHT | wx.TOP, d(16))
        note = wx.StaticText(scroll, label=L('stats_counts_note'))
        self._notes.append(note)
        body.Add(note, 0, wx.EXPAND | wx.LEFT | wx.RIGHT | wx.BOTTOM, d(16))
        self._wrapped += [(head, None, d(32)), (note, None, d(32))]

        scenes_cap = L('stats_scenes_omitted', n=st["omitted"]) if st["omitted"] else L('stats_scenes')
        cards = wx.GridSizer(0, 6, d(10), d(10))
        self._cards = cards
        for i, (value, caption) in enumerate(((str(st["pages"]), L('stats_pages')),
                                               (str(st["scenes"]), scenes_cap),
                                               (str(st["speaking_characters"]), L('stats_characters')),
                                               (str(st["unique_locations"]), L('stats_locations')),
                                               (format(st["total_words"], ","), L('stats_words')),
                                               (_stat_runtime(st["pages"]), L('stats_runtime')))):
            cards.Add(StatCard(scroll, parent, value, caption, STAT_ACCENTS[i % len(STAT_ACCENTS)]), 1, wx.EXPAND)
        body.Add(cards, 0, wx.EXPAND | wx.LEFT | wx.RIGHT, d(16))

        kind_words = {k: w for k, _lbl, _n, w in st["elements"]}
        other = st["total_words"] - kind_words.get(sc.DIALOGUE, 0) - kind_words.get(sc.ACTION, 0)
        balance = StatStackedBar(scroll, parent, [
            (L('stats_dialogue'), kind_words.get(sc.DIALOGUE, 0), STAT_KIND_COLOURS[sc.DIALOGUE], ""),
            (L('stats_action'), kind_words.get(sc.ACTION, 0), STAT_KIND_COLOURS[sc.ACTION], ""),
            (L('stats_everything_else'), max(0, other), STAT_GREY, L('stats_everything_else_detail'))],
            empty=L('stats_no_scenes'))
        ie_names = {"INT": L('stats_interior'), "EXT": L('stats_exterior'),
                    "INT/EXT": L('stats_interior_exterior'), "": L('stats_no_int_ext')}
        int_ext = StatStackedBar(scroll, parent,
                                 [(ie_names[ie], n, STAT_IE_COLOURS[ie], "") for ie, n in st["int_ext"]],
                                 empty=L('stats_no_scenes'))
        tod_names = {"DAY": L('stats_day'), "NIGHT": L('stats_night'), "DAWN": L('stats_dawn'),
                     "DUSK": L('stats_dusk'), "OTHER": L('stats_other')}
        tod = StatStackedBar(scroll, parent,
                             [(tod_names[g], n, STAT_TOD_COLOURS[g], L('stats_n_pages', n=sc.fmt_eighths(e)))
                              for g, n, e in st["time_of_day"]], empty=L('stats_no_scenes'))

        shown = [r for r in st["elements"] if r[2]]
        shown.sort(key=lambda r: -r[3])
        palette = [c for c in STAT_ACCENTS]
        element_rows = []
        for i, (kind, lbl, count, words) in enumerate(shown):
            element_rows.append((lbl, words, L('stats_n_words', n=format(words, ",")),
                                 STAT_KIND_COLOURS.get(kind, palette[i % len(palette)]),
                                 L('stats_tip_element', label=lbl, count=count, words=format(words, ","))))
        elements_chart = StatBarChart(scroll, parent, element_rows, empty=L('stats_no_scenes'))

        chars = st["characters"]
        char_rows = [(c["name"], c["words"], L('stats_n_words', n=format(c["words"], ",")), STAT_KIND_COLOURS[sc.CHARACTER],
                      L('stats_tip_character', name=c["name"], speeches=c["speeches"], words=format(c["words"], ","),
                        scenes=c["scenes"])) for c in chars[:STAT_TOP_N]]
        chars_chart = StatBarChart(scroll, parent, char_rows, empty=L('stats_no_dialogue'))

        locs = st["locations"]
        loc_rows = []
        for lc in locs[:STAT_TOP_N]:
            ie = "/".join(sorted(lc["ie"], key=lambda k: sc.IE_GROUPS.index(k) if k in sc.IE_GROUPS else 9))
            loc_rows.append((lc["loc"], lc["scenes"],
                             L('stats_n_scenes_one' if lc["scenes"] == 1 else 'stats_n_scenes', n=lc["scenes"]),
                             STAT_ACCENTS[1],
                             L('stats_tip_location', loc=lc["loc"], scenes=lc["scenes"],
                               pages=sc.fmt_eighths(lc["eighths"]), ie=("(" + ie + ")") if ie else "").strip()))
        locs_chart = StatBarChart(scroll, parent, loc_rows, empty=L('stats_no_scenes'))

        longest = st["longest_scenes"]
        long_rows = [("%s.  %s" % (s["label"], s["heading"]), s["eighths"], L('stats_n_pages', n=sc.fmt_eighths(s["eighths"])),
                      STAT_ACCENTS[2], s["heading"]) for s in longest]
        long_chart = StatBarChart(scroll, parent, long_rows, empty=L('stats_no_scenes'))

        def section(title, widget, caption=""):
            box = wx.BoxSizer(wx.VERTICAL)
            lbl = wx.StaticText(scroll, label=title)
            lbl.SetFont(_stat_font(lbl, 1.1, True))
            box.Add(lbl, 0, wx.EXPAND | wx.BOTTOM, d(2))
            self._wrapped.append((lbl, box, 0))
            if caption:
                cap = wx.StaticText(scroll, label=caption)
                self._notes.append(cap)
                self._wrapped.append((cap, box, 0))
                box.Add(cap, 0, wx.EXPAND | wx.BOTTOM, d(6))
            else:
                box.AddSpacer(d(6))
            box.Add(widget, 0, wx.EXPAND)
            return box

        self._rows = []

        def row(left, right=None):
            r = wx.GridSizer(0, 2, d(22), d(24))
            r.Add(left, 1, wx.EXPAND)
            if right is not None:
                r.Add(right, 1, wx.EXPAND)
            else:
                r.AddStretchSpacer(1)
            self._rows.append(r)
            body.Add(r, 0, wx.EXPAND | wx.LEFT | wx.RIGHT | wx.TOP, d(22))

        row(section(L('stats_dialogue_vs_action'), balance, L('stats_share_of_words')),
            section(L('stats_int_ext'), int_ext, L('stats_number_of_scenes')))
        row(section(L('stats_time_of_day'), tod, L('stats_time_note')),
            section(L('stats_words_by_element'), elements_chart))
        row(section(L('stats_characters_title'), chars_chart,
                    L('stats_characters_note', shown=min(len(chars), STAT_TOP_N), total=len(chars))),
            section(L('stats_locations_title'), locs_chart,
                    L('stats_locations_note', shown=min(len(locs), STAT_TOP_N), total=len(locs))))
        row(section(L('stats_longest_title'), long_chart, L('stats_longest_note')))
        body.AddSpacer(d(16))
        scroll.SetSizer(body)

        self.copy_btn = wx.Button(self, label=L('stats_copy_as_text'))
        close = wx.Button(self, wx.ID_CLOSE, label=L('stats_close'))
        close.SetDefault()
        buttons = wx.BoxSizer(wx.HORIZONTAL)
        buttons.Add(self.copy_btn, 0, wx.ALIGN_CENTER_VERTICAL)
        buttons.AddStretchSpacer(1)
        buttons.Add(close, 0, wx.ALIGN_CENTER_VERTICAL)
        top = wx.BoxSizer(wx.VERTICAL)
        top.Add(scroll, 1, wx.EXPAND)
        top.Add(buttons, 0, wx.EXPAND | wx.ALL, d(10))
        self.SetSizer(top)
        self.SetMinSize(wx.Size(min(d(560), size.width), min(d(420), size.height)))
        self.SetEscapeId(wx.ID_CLOSE)
        self.copy_btn.Bind(wx.EVT_BUTTON, self.on_copy)
        close.Bind(wx.EVT_BUTTON, lambda e: self.EndModal(wx.ID_CLOSE))
        theme_dialog(self, parent)
        wbg, wfg = parent._tc("window_bg"), parent._tc("window_fg")
        for n in self._notes:
            n.SetForegroundColour(blend(wbg, wfg, 0.55))
        self._scroll, self._body, self._d_ = scroll, body, d
        self._relaying = False
        scroll.Bind(wx.EVT_SIZE, self._on_scroll_size)
        self._relayout()
        self.CenterOnParent()
        close.SetFocus()

    def _on_scroll_size(self, evt):
        evt.Skip()
        self._relayout()

    def _relayout(self):
        if self._relaying:
            return
        self._relaying = True
        try:
            scroll, d = self._scroll, self._d_
            w = max(d(200), scroll.GetClientSize().width)
            inner = w - d(32)
            cols = max(1, min(6, (inner + d(10)) // (d(96) + d(10))))
            if cols == 5:
                cols = 3
            elif cols == 4:
                cols = 3
            self._cards.SetCols(cols)
            self._cards.SetRows(0)
            rcols = 2 if inner >= d(560) else 1
            for r in self._rows:
                r.SetCols(rcols)
                r.SetRows(0)
            col_w = inner if rcols == 1 else (inner - d(24)) // 2
            for ctrl, box, margin in self._wrapped:
                ctrl.Wrap(max(d(80), inner - margin if box is None else col_w))
            self._body.Layout()
            scroll.FitInside()
        finally:
            self._relaying = False

    def on_copy(self, evt):
        if wx.TheClipboard.Open():
            try:
                wx.TheClipboard.SetData(wx.TextDataObject(self.text))
            finally:
                wx.TheClipboard.Close()
        self.copy_btn.SetLabel(S('DIALOG_LABELS', 'stats_copied'))
        wx.CallLater(1500, self._reset_copy_label)

    def _reset_copy_label(self):
        try:
            self.copy_btn.SetLabel(S('DIALOG_LABELS', 'stats_copy_as_text'))
        except RuntimeError:
            pass



class TitlePageDialog(wx.Dialog):
    FIELDS = [("title", "Title", False),
              ("written_by", S('UI_TEXT', 'credit_line'), False), ("author", "Author(s)", True),
              ("based_on", S('UI_TEXT', 'based_on_source'), False), ("contact", "Contact", True),
              ("draft_date", S('UI_TEXT', 'draft_date'), False), ("copyright", "Copyright", False)]

    def __init__(self, parent, meta):
        super().__init__(parent, title=S('DIALOG_TITLES', 'title_page'), style=wx.DEFAULT_DIALOG_STYLE | wx.RESIZE_BORDER)
        grid = wx.FlexGridSizer(0, 2, 8, 10)
        grid.AddGrowableCol(1, 1)
        self.ctrls = {}
        for key, label, multi in self.FIELDS:
            grid.Add(wx.StaticText(self, label=label), 0, wx.ALIGN_TOP | wx.TOP, 4)
            c = wx.TextCtrl(self, value=meta.get(key, ""), size=(380, 64 if multi else -1),
                            style=wx.TE_MULTILINE if multi else 0)
            self.ctrls[key] = c
            grid.Add(c, 1, wx.EXPAND)
        s = wx.BoxSizer(wx.VERTICAL)
        s.Add(grid, 1, wx.EXPAND | wx.ALL, 12)
        s.Add(self.CreateButtonSizer(wx.OK | wx.CANCEL), 0, wx.EXPAND | wx.ALL, 8)
        self.SetSizerAndFit(s)
        theme_dialog(self, parent)
        self.CenterOnParent()

    def values(self):
        return {k: c.GetValue() for k, c in self.ctrls.items()}


class PdfPropertiesDialog(TitlePageDialog):
    FIELDS = [("pdf_title", "Title", False), ("pdf_author", "Author", False),
              ("pdf_subject", S('UI_TEXT', 'subject'), False), ("pdf_keywords", S('UI_TEXT', 'keywords'), True)]

    def __init__(self, parent, meta):
        super().__init__(parent, meta)
        self.SetTitle(S('DIALOG_TITLES', 'pdf_properties'))
        for key, fallback in (("pdf_title", "title"), ("pdf_author", "author")):
            try:
                self.ctrls[key].SetHint(meta.get(fallback, "") or "")
            except Exception:
                pass
        note = wx.StaticText(self, label=S('DIALOG_LABELS', 'application_and_producer_are_always_leave') % (sc.PDF_APP, sc.PDF_PRODUCER))
        self.GetSizer().Insert(1, note, 0, wx.LEFT | wx.RIGHT | wx.BOTTOM, 12)
        self.Fit()
        theme_dialog(self, parent)


IMAGE_WILDCARD = "Pictures|*.png;*.jpg;*.jpeg;*.gif;*.bmp;*.tif;*.tiff;*.webp|All files|*.*"
_IMG_BMP_CACHE = {}


def load_image_record(path):
    img = wx.Image(path)
    if not img.IsOk():
        raise ValueError(S('UI_TEXT', 'that_file_could_not_be_read_as'))
    if img.HasMask() and not img.HasAlpha():
        img.InitAlpha()
    w, h = img.GetSize()
    big = max(w, h)
    if big > sc.IMG_MAX_PX:
        k = sc.IMG_MAX_PX / float(big)
        w, h = max(1, int(round(w * k))), max(1, int(round(h * k)))
        img = img.Scale(w, h, wx.IMAGE_QUALITY_HIGH)
    alpha = bytes(img.GetAlpha()) if img.HasAlpha() else None
    return sc.make_image_record(w, h, bytes(img.GetData()), alpha, os.path.basename(path))


def image_bitmap(rec, key, w_px, h_px):
    ck = (key, w_px, h_px)
    bmp = _IMG_BMP_CACHE.get(ck)
    if bmp is None:
        try:
            w, h, rgb, alpha = sc.image_raw(rec)
            img = wx.Image(w, h, bytearray(rgb))
            if alpha:
                img.SetAlpha(bytearray(alpha))
            if (w_px, h_px) != (w, h):
                img.Rescale(w_px, h_px, wx.IMAGE_QUALITY_HIGH)
            bmp = wx.Bitmap(img)
        except Exception:
            bmp = False
        if len(_IMG_BMP_CACHE) > 48:
            _IMG_BMP_CACHE.clear()
        _IMG_BMP_CACHE[ck] = bmp
    return bmp or None


class TitleSetupDialog(wx.Dialog):

    def __init__(self, parent, meta):
        super().__init__(parent, title=S('DIALOG_TITLES', 'title_page_setup'), style=wx.DEFAULT_DIALOG_STYLE | wx.RESIZE_BORDER)
        self.parent_frame = parent
        self.pool = dict(meta.get("images") or {})
        self.items = [dict(i) for i in (meta.get("title_images") or []) if isinstance(i, dict) and i.get("id") in self.pool]
        self.style_rb = wx.RadioBox(self, label=S('DIALOG_LABELS', 'title_page_style'), majorDimension=1, style=wx.RA_SPECIFY_COLS,
                                    choices=[lbl for _k, lbl in sc.TITLE_STYLES])
        self.style_rb.SetSelection(1 if sc.title_style(meta) == "series" else 0)

        self.font_family = meta.get("title_font_family")
        fb = wx.StaticBoxSizer(wx.HORIZONTAL, self, S('UI_TEXT', 'title_page_font'))
        self.font_lbl = wx.StaticText(fb.GetStaticBox(), label="")
        font_btn = wx.Button(fb.GetStaticBox(), label=S('DIALOG_LABELS', 'choose_font'))
        fb.Add(self.font_lbl, 1, wx.ALIGN_CENTER_VERTICAL | wx.ALL, 6)
        fb.Add(font_btn, 0, wx.ALL, 6)
        self.show_font()
        font_btn.Bind(wx.EVT_BUTTON, self.on_font)

        se = wx.StaticBoxSizer(wx.VERTICAL, self, S('UI_TEXT', 'season_episode_line_tv_series'))
        row = wx.BoxSizer(wx.HORIZONTAL)
        self.season = wx.SpinCtrl(self, min=0, max=99, initial=1, size=(64, -1))
        self.episode = wx.SpinCtrl(self, min=0, max=999, initial=1, size=(72, -1))
        self.fmt_ch = wx.Choice(self, choices=[sc.season_episode_text(i, 1, 3) for i in range(len(sc.SEASON_EPISODE_FORMATS))])
        self.fmt_ch.SetSelection(0)
        fill = wx.Button(self, label=S('DIALOG_LABELS', 'fill_in_the_line'))
        for lbl, ctl in ((S('UI_TEXT', 'season'), self.season), (S('UI_TEXT', 'episode'), self.episode), ("as", self.fmt_ch)):
            row.Add(wx.StaticText(se.GetStaticBox(), label=lbl), 0, wx.ALIGN_CENTER_VERTICAL | wx.RIGHT, 4)
            row.Add(ctl, 0, wx.RIGHT, 10)
        row.Add(fill, 0)
        for c in (self.season, self.episode, self.fmt_ch, fill):
            c.Reparent(se.GetStaticBox())
        self.line = wx.TextCtrl(se.GetStaticBox(), value=meta.get("season_episode", "") or "")
        se.Add(row, 0, wx.ALL, 6)
        se.Add(self.line, 0, wx.EXPAND | wx.LEFT | wx.RIGHT | wx.BOTTOM, 6)

        pic = wx.StaticBoxSizer(wx.VERTICAL, self, S('UI_TEXT', 'title_page_pictures'))
        pb = pic.GetStaticBox()
        self.lst = wx.ListCtrl(pb, style=wx.LC_REPORT | wx.LC_SINGLE_SEL, size=(460, 120))
        for i, (t, w) in enumerate(((S('UI_TEXT', 'position'), 190), (S('UI_TEXT', 'picture'), 190), (S('UI_TEXT', 'width'), 70))):
            self.lst.InsertColumn(i, t, width=w)
        add_row = wx.BoxSizer(wx.HORIZONTAL)
        self.slot_ch = wx.Choice(pb, choices=[lbl for _k, lbl in sc.TITLE_IMAGE_SLOTS])
        self.slot_ch.SetSelection(0)
        self.width_sp = wx.SpinCtrlDouble(pb, min=0.25, max=6.0, initial=2.0, inc=0.25, size=(72, -1))
        add_btn = wx.Button(pb, label=S('DIALOG_LABELS', 'add_picture'))
        self.rm_btn = wx.Button(pb, label=S('DIALOG_LABELS', 'remove'))
        add_row.Add(self.slot_ch, 1, wx.RIGHT, 6)
        add_row.Add(wx.StaticText(pb, label=S('DIALOG_LABELS', 'width_in')), 0, wx.ALIGN_CENTER_VERTICAL | wx.RIGHT, 4)
        add_row.Add(self.width_sp, 0, wx.RIGHT, 6)
        add_row.Add(add_btn, 0, wx.RIGHT, 6)
        add_row.Add(self.rm_btn, 0)
        pic.Add(self.lst, 1, wx.EXPAND | wx.ALL, 6)
        pic.Add(add_row, 0, wx.EXPAND | wx.LEFT | wx.RIGHT | wx.BOTTOM, 6)

        s = wx.BoxSizer(wx.VERTICAL)
        s.Add(self.style_rb, 0, wx.EXPAND | wx.ALL, 10)
        s.Add(fb, 0, wx.EXPAND | wx.LEFT | wx.RIGHT | wx.BOTTOM, 10)
        s.Add(se, 0, wx.EXPAND | wx.LEFT | wx.RIGHT | wx.BOTTOM, 10)
        s.Add(pic, 1, wx.EXPAND | wx.LEFT | wx.RIGHT | wx.BOTTOM, 10)
        s.Add(self.CreateButtonSizer(wx.OK | wx.CANCEL), 0, wx.EXPAND | wx.ALL, 8)
        self.SetSizerAndFit(s)
        fill.Bind(wx.EVT_BUTTON, self.on_fill)
        add_btn.Bind(wx.EVT_BUTTON, self.on_add)
        self.rm_btn.Bind(wx.EVT_BUTTON, self.on_remove)
        self.lst.Bind(wx.EVT_LIST_ITEM_SELECTED, lambda e: self.sync())
        self.lst.Bind(wx.EVT_LIST_ITEM_DESELECTED, lambda e: self.sync())
        self.fill_list()
        theme_dialog(self, parent)
        self.CenterOnParent()

    def show_font(self):
        f = self.font_family
        self.font_lbl.SetLabel(S('DIALOG_LABELS', 'same_as_the_script') if f is None else f or S('UI_TEXT', 'courier_default'))
        self.Layout()

    def on_font(self, evt):
        if not sc.HAVE_FONTTOOLS:
            wx.MessageBox(S('DIALOG_MESSAGES', 'choosing_other_fonts_needs_the_fonttools'), APP_NAME, wx.ICON_INFORMATION)
            return
        with FontDialog(self.parent_frame, self.font_family, S('UI_TEXT', 'title_page_font_2'), S('UI_TEXT', 'same_as_the_script')) as dlg:
            if dlg.ShowModal() != wx.ID_OK:
                return
            fam = dlg.value()
        if fam is None:
            return
        self.font_family = None if fam == FONT_SAME else fam
        self.show_font()

    def fill_list(self):
        self.lst.DeleteAllItems()
        slots = dict(sc.TITLE_IMAGE_SLOTS)
        for i, it in enumerate(self.items):
            self.lst.InsertItem(i, slots.get(it.get("slot"), ""))
            self.lst.SetItem(i, 1, (self.pool.get(it["id"]) or {}).get("name") or "picture")
            self.lst.SetItem(i, 2, "%.2f in" % float(it.get("w_in", 2.0)))
        self.sync()

    def sync(self):
        self.rm_btn.Enable(self.lst.GetFirstSelected() >= 0)

    def on_fill(self, evt):
        self.line.SetValue(sc.season_episode_text(self.fmt_ch.GetSelection(), self.season.GetValue(), self.episode.GetValue()))

    def on_add(self, evt):
        with wx.FileDialog(self, S('DIALOG_TITLES', 'add_a_title_page_picture'), wildcard=IMAGE_WILDCARD,
                           style=wx.FD_OPEN | wx.FD_FILE_MUST_EXIST) as dlg:
            if dlg.ShowModal() != wx.ID_OK:
                return
            path = dlg.GetPath()
        try:
            rec = load_image_record(path)
        except Exception as ex:
            wx.MessageBox(str(ex), APP_NAME, wx.ICON_ERROR)
            return
        holder = {"images": self.pool}
        key = sc.add_image(holder, rec)
        self.items.append({"id": key, "slot": sc.TITLE_IMAGE_SLOTS[max(0, self.slot_ch.GetSelection())][0],
                           "w_in": float(self.width_sp.GetValue())})
        self.fill_list()

    def on_remove(self, evt):
        i = self.lst.GetFirstSelected()
        if i >= 0:
            del self.items[i]
            self.fill_list()

    def values(self):
        return {"style": sc.TITLE_STYLES[self.style_rb.GetSelection()][0], "season_episode": self.line.GetValue(),
                "items": self.items, "pool": self.pool, "font": self.font_family}


class ImageSizeDialog(wx.Dialog):
    def __init__(self, parent, w_in):
        super().__init__(parent, title=S('DIALOG_TITLES', 'image_size'))
        self.sp = wx.SpinCtrlDouble(self, min=0.25, max=6.0, initial=float(w_in), inc=0.25, size=(90, -1))
        row = wx.BoxSizer(wx.HORIZONTAL)
        row.Add(wx.StaticText(self, label=S('DIALOG_LABELS', 'width_inches')), 0, wx.ALIGN_CENTER_VERTICAL | wx.RIGHT, 8)
        row.Add(self.sp, 0)
        s = wx.BoxSizer(wx.VERTICAL)
        s.Add(row, 0, wx.ALL, 12)
        s.Add(wx.StaticText(self, label=S('DIALOG_LABELS', 'the_height_follows_the_picture_s_proportions')),
              0, wx.LEFT | wx.RIGHT | wx.BOTTOM, 12)
        s.Add(self.CreateButtonSizer(wx.OK | wx.CANCEL), 0, wx.EXPAND | wx.ALL, 8)
        self.SetSizerAndFit(s)
        theme_dialog(self, parent)
        self.CenterOnParent()

    def value(self):
        return float(self.sp.GetValue())


_exact_bi_face = None


_extra_wx_done = False


def register_extra_wx_fonts():
    global _extra_wx_done
    if _extra_wx_done:
        return
    _extra_wx_done = True
    add = getattr(wx.Font, "AddPrivateFont", None)
    if not add:
        return
    for p in sc.extra_font_files():
        try:
            add(p)
        except Exception:
            pass


def exact_bold_italic_face():
    global _exact_bi_face
    if _exact_bi_face is not None:
        return _exact_bi_face
    _exact_bi_face = ""
    try:
        base = bundled_wx_face()
        slot = (sc.bundled_font() or {}).get((True, True))
        add = getattr(wx.Font, "AddPrivateFont", None)
        if not (base and slot and add) or slot[1] or slot[2]:
            return _exact_bi_face
        from fontTools.ttLib import TTFont
        src = slot[0]["path"]
        fam = "CourierKinowrightBoldItalicExact"
        f = TTFont(src, fontNumber=max(0, int(slot[0].get("index") or 0)))
        nm = f["name"]
        for nid in (16, 17, 21, 22, 25):
            nm.removeNames(nameID=nid)
        for nid, text in ((1, fam), (2, S('UI_TEXT', 'regular')), (3, fam + "-Regular"), (4, fam), (6, fam + "-Regular")):
            nm.setName(text, nid, 3, 1, 0x409)
            nm.setName(text, nid, 1, 0, 0)
        if "OS/2" in f:
            os2 = f["OS/2"]
            os2.usWeightClass = 400
            os2.fsSelection = (os2.fsSelection & ~0b100001) | 0b1000000
        f["head"].macStyle = 0
        out_dir = os.path.join(tempfile.gettempdir(), "kinowright_fonts")
        os.makedirs(out_dir, exist_ok=True)
        out = os.path.join(out_dir, "%s-%d.ttf" % (fam, os.getpid()))
        f.save(out)
        if add(out):
            _exact_bi_face = fam
    except Exception:
        _exact_bi_face = ""
    return _exact_bi_face


def make_wx_font(face, pt, bold=False, italic=False):
    register_extra_wx_fonts()
    if bold and italic and face and face == bundled_wx_face():
        exact = exact_bold_italic_face()
        if exact:
            face, bold, italic = exact, False, False
    f = wx.Font(12, wx.FONTFAMILY_TELETYPE,
                wx.FONTSTYLE_ITALIC if italic else wx.FONTSTYLE_NORMAL,
                wx.FONTWEIGHT_BOLD if bold else wx.FONTWEIGHT_NORMAL, faceName=face)
    if hasattr(f, "SetFractionalPointSize"):
        f.SetFractionalPointSize(pt)
    else:
        f.SetPointSize(max(1, int(round(pt))))
    return f


def fonts_render_differently(f1, f2, probe="HgkRe"):
    def pixels(f):
        bmp = wx.Bitmap(480, 200, 24)
        dc = wx.MemoryDC(bmp)
        try:
            dc.SetBackground(wx.WHITE_BRUSH)
            dc.Clear()
            dc.SetFont(f)
            dc.SetTextForeground(wx.BLACK)
            dc.DrawText(probe, 4, 4)
        finally:
            dc.SelectObject(wx.NullBitmap)
        return bytes(bmp.ConvertToImage().GetData())
    try:
        return pixels(f1) != pixels(f2)
    except Exception:
        return True


FONT_SAME = "<same as script>"


def script_font_spec(frame, family=None):
    face, base_pt = "Courier New", float(BASE_PT)
    fam = ((family if family is not None else frame.meta.get("font_family")) or "").strip()
    if not fam:
        bf, fit = bundled_wx_face(), sc.font_fit("")
        if bf and fit:
            face, base_pt = bf, fit["size"]
    if fam:
        frame.ensure_font_index()
        fit = sc.font_fit(fam)
        if fit:
            face, base_pt = fam, fit["size"]
    return face, base_pt


DEFAULT_FONT_LABEL = "Courier Kinowright (default)"
FONT_SAMPLE = [(15, S('UI_TEXT', 'int_lighthouse_night'), ""), (15, S('UI_TEXT', 'the_lamp_sweeps_across_the_black_water'), ""),
               (37, "MARA", ""), (31, "(quietly)", ""),
               (25, S('UI_TEXT', 'sphinx_of_black_quartz'), ""), (25, S('UI_TEXT', 'judge_my_vow_bold_italic'), "bi"),
               (15, "0123456789  ,.;:!?\"'()-", "")]


class FontPreview(wx.Panel):

    def __init__(self, parent, frame):
        super().__init__(parent, size=(430, 150), style=wx.BORDER_SIMPLE)
        self.frame = frame
        self.family = ""
        self.SetBackgroundStyle(wx.BG_STYLE_PAINT)
        self.Bind(wx.EVT_ERASE_BACKGROUND, lambda e: None)
        self.SetMinSize((430, 150))
        self.Bind(wx.EVT_PAINT, self.on_paint)

    def set_family(self, family):
        self.family = family
        self.Refresh()

    def on_paint(self, evt):
        dc = wx.AutoBufferedPaintDC(self)
        dc.SetBackground(wx.Brush(self.frame._tc("page_bg")))
        dc.Clear()
        dc.SetTextForeground(self.frame._tc("page_fg"))
        face, pt = "Courier New", float(BASE_PT)
        fit = sc.font_fit(self.family)
        if fit:
            face, pt = (self.family or bundled_wx_face() or face), fit["size"]
        ppi = wx.ScreenDC().GetPPI()[0] or 96
        cell = sc.CW * ppi / 72.0
        fonts = {k: make_wx_font(face, pt * 0.9, "b" in k, "i" in k) for k in ("", "bi")}
        y = 6
        for col, text, style in FONT_SAMPLE:
            dc.SetFont(fonts[style])
            x = 8 + (col - 15) * cell * 0.9
            if style:
                head, _, tail = text.partition("  ")
                dc.SetFont(fonts[""])
                dc.DrawText(head, int(x), y)
                x += dc.GetTextExtent(head + "  ")[0]
                for word, k in ((S('UI_TEXT', 'bold_2'), "b"), (S('UI_TEXT', 'italic_2'), "i")):
                    dc.SetFont(make_wx_font(face, pt * 0.9, k == "b", k == "i"))
                    dc.DrawText(word, int(x), y)
                    x += dc.GetTextExtent(word + "  ")[0]
            else:
                dc.DrawText(text, int(x), y)
            y += int(12 * ppi / 72.0 * 1.05) + 1


class FontDialog(wx.Dialog):

    def __init__(self, parent, current, title=S('UI_TEXT', 'script_font'), same_label=None):
        super().__init__(parent, title=title, style=wx.DEFAULT_DIALOG_STYLE | wx.RESIZE_BORDER)
        self.frame = parent
        self.same_label = same_label
        self.current = FONT_SAME if (current is None and same_label) else (current or "").strip()
        self.shown = []
        parent.ensure_font_index()
        self.families = self._usable_families()
        cur_mono = dict((n.lower(), m) for n, m in self.families).get(self.current.lower(), True)

        self.search = wx.SearchCtrl(self, size=(300, -1))
        self.search.ShowCancelButton(True)
        self.search.SetDescriptiveText(S('UI_TEXT', 'search_fonts'))
        self.mono = wx.CheckBox(self, label=S('DIALOG_LABELS', 'monospaced_fonts_only_recommended'))
        self.mono.SetValue(bool(cur_mono))
        self.lb = wx.ListBox(self, size=(300, 230), style=wx.LB_SINGLE)
        self.preview = FontPreview(self, parent)
        self.note = wx.StaticText(self, label="")
        s = wx.BoxSizer(wx.VERTICAL)
        s.Add(wx.StaticText(self, label=S('DIALOG_LABELS', 'fonts_installed_on_this_computer')), 0, wx.LEFT | wx.RIGHT | wx.TOP, 10)
        s.Add(self.search, 0, wx.LEFT | wx.RIGHT | wx.TOP | wx.EXPAND, 10)
        s.Add(self.mono, 0, wx.LEFT | wx.RIGHT | wx.TOP, 10)
        s.Add(self.lb, 1, wx.LEFT | wx.RIGHT | wx.TOP | wx.EXPAND, 10)
        s.Add(self.preview, 0, wx.LEFT | wx.RIGHT | wx.TOP | wx.EXPAND, 10)
        s.Add(self.note, 0, wx.LEFT | wx.RIGHT | wx.TOP | wx.EXPAND, 10)
        s.Add(self.CreateButtonSizer(wx.OK | wx.CANCEL), 0, wx.EXPAND | wx.ALL, 10)
        self.SetSizerAndFit(s)
        self.SetMinSize(self.GetSize())
        self.search.Bind(wx.EVT_TEXT, lambda e: self.fill())
        self.mono.Bind(wx.EVT_CHECKBOX, lambda e: self.fill())
        self.lb.Bind(wx.EVT_LISTBOX, lambda e: self.on_pick())
        self.lb.Bind(wx.EVT_LISTBOX_DCLICK, self.on_dclick)
        self.fill(select=self.current)
        theme_dialog(self, parent)
        self.CenterOnParent()

    @staticmethod
    def _usable_families():
        fams = sc.font_families()
        try:
            names = {n.lstrip("@").lower() for n in wx.FontEnumerator().GetFacenames()}
        except Exception:
            names = set()
        register_extra_wx_fonts()
        names |= sc.extra_font_families()
        both = [(n, m) for n, m in fams if n.lower() in names]
        return both or fams

    def fill(self, select=None):
        want = (select if select is not None else (self.value() or "")).lower()
        q = self.search.GetValue().strip().lower()
        mono_only = self.mono.GetValue()
        rows = [(FONT_SAME, self.same_label)] if (self.same_label and not q) else []
        if not q or q in "Courier Kinowright default":
            rows.append(("", DEFAULT_FONT_LABEL))
        included = sc.included_family_names()
        inc_tag = S('DIALOG_LABELS', 'included_with_kinowright')
        inc_rows, other_rows = [], []
        for name, is_mono in self.families:
            is_inc = name.lower() in included
            if mono_only and not is_mono and not is_inc and name.lower() != want:
                continue
            if q and q not in name.lower():
                continue
            if is_inc:
                inc_rows.append((name, name + "   " + inc_tag + ("" if is_mono else "   (proportional)")))
            else:
                other_rows.append((name, name + ("" if is_mono else "   (proportional)")))
        rows += inc_rows + other_rows
        self.shown = [v for v, _l in rows]
        self.lb.Set([l for _v, l in rows])
        idx = next((i for i, v in enumerate(self.shown) if v.lower() == want), wx.NOT_FOUND)
        if idx == wx.NOT_FOUND and rows:
            idx = 0 if not select else wx.NOT_FOUND
        if idx != wx.NOT_FOUND:
            self.lb.SetSelection(idx)
        self.on_pick()

    def value(self):
        i = self.lb.GetSelection()
        return self.shown[i] if 0 <= i < len(self.shown) else None

    def on_pick(self):
        i = self.lb.GetSelection()
        ok, msg = True, ""
        fam = self.shown[i] if 0 <= i < len(self.shown) else None
        if fam is None:
            ok, msg = False, S('UI_TEXT', 'pick_a_font_from_the_list')
            self.preview.set_family("")
        elif fam == FONT_SAME:
            self.preview.set_family((self.frame.meta.get("font_family") or "").strip())
            msg = S('UI_TEXT', 'uses_the_same_font_as_the_script')
        else:
            self.preview.set_family(fam)
            if fam:
                ok, msg = sc.font_status(fam)
                fit = sc.font_fit(fam) if ok else None
                if ok and fit and not fit["mono"]:
                    msg = (S('UI_TEXT', 'proportional_font_text_still_wraps_on_the'))
                if ok and fit and not fit.get("latin", True):
                    msg = (msg + "\n" if msg else "") + "This font has no Latin letters; line spacing and baseline are adjusted automatically."
                elif ok and fit and (fit["asc"] + fit["desc"]) > 1.6:
                    msg = (msg + "\n" if msg else "") + "This font has unusually tall metrics; the baseline is adjusted automatically."

            else:
                msg = S('UI_TEXT', 'the_default_screenplay_font_courier_kinowright_1')
        self.note.SetLabel(msg)
        self.note.Wrap(430)
        self.Layout()
        ok_btn = self.FindWindowById(wx.ID_OK)
        if ok_btn:
            ok_btn.Enable(ok)

    def on_dclick(self, evt):
        ok_btn = self.FindWindowById(wx.ID_OK)
        if ok_btn and ok_btn.IsEnabled():
            self.EndModal(wx.ID_OK)


class PageSetupDialog(wx.Dialog):

    def __init__(self, parent, meta):
        super().__init__(parent, title=S('DIALOG_TITLES', 'page_setup'), style=wx.DEFAULT_DIALOG_STYLE)
        self.names = list(sc.PAGE_SIZE_ORDER) + [sc.CUSTOM_PAGE]
        labels = ["%s  (%.2f x %.2f in)" % (n, sc.PAGE_SIZES[n][0] / 72, sc.PAGE_SIZES[n][1] / 72)
                  for n in sc.PAGE_SIZE_ORDER] + [S('UI_TEXT', 'custom_size')]
        cur = meta.get("page_size") or sc.DEFAULT_PAGE
        self.size_ch = wx.Choice(self, choices=labels)
        self.size_ch.SetSelection(self.names.index(cur) if cur in self.names else 0)
        lo_w, hi_w = sc.PAGE_MIN_W / 72.0, sc.PAGE_MAX_W / 72.0
        lo_h, hi_h = sc.PAGE_MIN_H / 72.0, sc.PAGE_MAX_H / 72.0
        _, w_pt, h_pt = sc.page_dims(meta)
        self.w_sp = wx.SpinCtrlDouble(self, min=lo_w, max=hi_w, initial=min(hi_w, max(lo_w, w_pt / 72.0)), inc=0.05)
        self.h_sp = wx.SpinCtrlDouble(self, min=lo_h, max=hi_h, initial=min(hi_h, max(lo_h, h_pt / 72.0)), inc=0.05)
        for sp in (self.w_sp, self.h_sp):
            sp.SetDigits(2)
        self.start_sp = wx.SpinCtrl(self, min=1, max=9999, initial=max(1, min(9999, int(meta.get("page_start") or 1))))
        self.first_cb = wx.CheckBox(self, label=S('DIALOG_LABELS', 'print_the_page_number_on_the_first_page_too'))
        self.first_cb.SetValue(bool(meta.get("page_first")))
        grid = wx.FlexGridSizer(0, 2, 8, 10)
        grid.Add(wx.StaticText(self, label=S('DIALOG_LABELS', 'page_size')), 0, wx.ALIGN_CENTER_VERTICAL)
        grid.Add(self.size_ch, 1, wx.EXPAND)
        grid.Add(wx.StaticText(self, label=S('DIALOG_LABELS', 'custom_width_in')), 0, wx.ALIGN_CENTER_VERTICAL)
        grid.Add(self.w_sp)
        grid.Add(wx.StaticText(self, label=S('DIALOG_LABELS', 'custom_height_in')), 0, wx.ALIGN_CENTER_VERTICAL)
        grid.Add(self.h_sp)
        grid.Add(wx.StaticText(self, label=S('DIALOG_LABELS', 'first_page_number')), 0, wx.ALIGN_CENTER_VERTICAL)
        grid.Add(self.start_sp)
        note = wx.StaticText(self, label=S('DIALOG_LABELS', 'the_text_keeps_a_1_5_in_left_and_1_in_right'))
        note.Wrap(420)
        s = wx.BoxSizer(wx.VERTICAL)
        s.Add(grid, 0, wx.EXPAND | wx.ALL, 12)
        s.Add(self.first_cb, 0, wx.LEFT | wx.RIGHT | wx.BOTTOM, 12)
        s.Add(note, 0, wx.LEFT | wx.RIGHT | wx.BOTTOM, 12)
        s.Add(self.CreateButtonSizer(wx.OK | wx.CANCEL), 0, wx.EXPAND | wx.ALL, 8)
        self.SetSizerAndFit(s)
        self.size_ch.Bind(wx.EVT_CHOICE, lambda e: self._sync())
        self._sync()
        theme_dialog(self, parent)
        self.CenterOnParent()

    def _sync(self):
        custom = self.names[max(0, self.size_ch.GetSelection())] == sc.CUSTOM_PAGE
        self.w_sp.Enable(custom)
        self.h_sp.Enable(custom)

    def values(self):
        return {"page_size": self.names[max(0, self.size_ch.GetSelection())],
                "page_w_in": round(self.w_sp.GetValue(), 2), "page_h_in": round(self.h_sp.GetValue(), 2),
                "page_start": self.start_sp.GetValue(), "page_first": self.first_cb.GetValue()}


class SuggestListsDialog(wx.Dialog):

    def __init__(self, parent):
        super().__init__(parent, title=S('DIALOG_TITLES', 'suggest_lists'), size=(700, 480),
                         style=wx.DEFAULT_DIALOG_STYLE | wx.RESIZE_BORDER)
        self.vals = {m[0]: list(m[2]) for m in SUGGEST_LIST_META}
        self.cur = 0
        self.lb = wx.ListBox(self, choices=[m[1] for m in SUGGEST_LIST_META], style=wx.LB_SINGLE)
        self.lb.SetSelection(0)
        self.lb.Bind(wx.EVT_LISTBOX, self._on_pick)
        self.note = wx.StaticText(self, label=SUGGEST_LIST_META[0][4])
        self.tc = wx.TextCtrl(self, value="\n".join(self.vals[SUGGEST_LIST_META[0][0]]),
                              style=wx.TE_MULTILINE | wx.HSCROLL)
        self.tc.SetFont(wx.Font(10, wx.FONTFAMILY_TELETYPE, wx.FONTSTYLE_NORMAL, wx.FONTWEIGHT_NORMAL))
        hint = wx.StaticText(self, label=S('DIALOG_LABELS', 'suggest_one_per_line'))
        reset = wx.Button(self, label=S('DIALOG_LABELS', 'suggest_reset_list'))
        reset.Bind(wx.EVT_BUTTON, self._on_reset)

        right = wx.BoxSizer(wx.VERTICAL)
        right.Add(self.note, 0, wx.BOTTOM, 4)
        right.Add(self.tc, 1, wx.EXPAND)
        row = wx.BoxSizer(wx.HORIZONTAL)
        row.Add(hint, 1, wx.ALIGN_CENTER_VERTICAL)
        row.Add(reset, 0)
        right.Add(row, 0, wx.EXPAND | wx.TOP, 6)
        body = wx.BoxSizer(wx.HORIZONTAL)
        body.Add(self.lb, 0, wx.EXPAND | wx.RIGHT, 10)
        body.Add(right, 1, wx.EXPAND)
        s = wx.BoxSizer(wx.VERTICAL)
        s.Add(body, 1, wx.EXPAND | wx.ALL, 10)
        s.Add(self.CreateButtonSizer(wx.OK | wx.CANCEL), 0, wx.EXPAND | wx.ALL, 8)
        self.SetSizer(s)
        theme_dialog(self, parent)
        self.CenterOnParent()

    def _flush(self):
        self.vals[SUGGEST_LIST_META[self.cur][0]] = clean_suggest_list(self.tc.GetValue())

    def _on_pick(self, evt):
        i = self.lb.GetSelection()
        if i == wx.NOT_FOUND or i == self.cur:
            return
        self._flush()
        self.cur = i
        self.note.SetLabel(SUGGEST_LIST_META[i][4])
        self.tc.SetValue("\n".join(self.vals[SUGGEST_LIST_META[i][0]]))

    def _on_reset(self, evt):
        self.tc.SetValue("\n".join(SUGGEST_LIST_META[self.cur][3]))

    def values(self):
        self._flush()
        return self.vals


class MoreContdDialog(wx.Dialog):

    DIALOGUE = (("more_on", S('UI_TEXT', 'print_more_at_the_bottom_of_the'), True),
                ("contd_page_on", S('UI_TEXT', 'repeat_the_name_with_cont_d_at'), True),
                ("contd_auto", S('UI_TEXT', 'add_cont_d_automatically_when_a_character'), False))
    SCENES = (("scene_more_on", S('UI_TEXT', 'print_continued_at_the_bottom_of_the'), False),
              ("scene_contd_on", S('UI_TEXT', 'print_continued_at_the_top_of_the'), False))
    NUM_STYLES = (S('UI_TEXT', 'in_the_margins_like_the_scene_heading'), S('UI_TEXT', 'in_the_text_continued'))

    def __init__(self, parent, meta):
        super().__init__(parent, title=S('DIALOG_TITLES', 'more_cont_d'), style=wx.DEFAULT_DIALOG_STYLE)
        self.defaults = {k: d for k, _l, d in self.DIALOGUE + self.SCENES}
        self.defaults.update({"more_text": "(MORE)", "contd_text": "(CONT'D)",
                              "scene_more_text": "(CONTINUED)", "scene_contd_text": "CONTINUED:"})
        self.checks, self.texts = {}, {}

        def check(parent_box, key, label):
            cb = wx.CheckBox(parent_box.GetStaticBox(), label=label)
            cb.SetValue(bool(meta.get(key, self.defaults[key])))
            cb.Bind(wx.EVT_CHECKBOX, lambda e: self._sync())
            self.checks[key] = cb
            parent_box.Add(cb, 0, wx.ALL, 4)

        def text_row(parent_box, key, label):
            row = wx.BoxSizer(wx.HORIZONTAL)
            sb = parent_box.GetStaticBox()
            row.Add(wx.StaticText(sb, label=label), 0, wx.ALIGN_CENTER_VERTICAL | wx.RIGHT, 8)
            tc = wx.TextCtrl(sb, value=str(meta.get(key) or self.defaults[key]), size=(150, -1))
            self.texts[key] = tc
            row.Add(tc, 0)
            parent_box.Add(row, 0, wx.ALL, 4)

        s = wx.BoxSizer(wx.VERTICAL)
        box = wx.StaticBoxSizer(wx.VERTICAL, self, "Dialogue")
        check(box, *self.DIALOGUE[0][:2])
        text_row(box, "more_text", S('UI_TEXT', 'more_text'))
        check(box, *self.DIALOGUE[1][:2])
        check(box, *self.DIALOGUE[2][:2])
        text_row(box, "contd_text", S('UI_TEXT', 'cont_d_text'))
        s.Add(box, 0, wx.EXPAND | wx.ALL, 10)
        box = wx.StaticBoxSizer(wx.VERTICAL, self, "Scenes")
        check(box, *self.SCENES[0][:2])
        text_row(box, "scene_more_text", S('UI_TEXT', 'bottom_of_page_text'))
        check(box, *self.SCENES[1][:2])
        text_row(box, "scene_contd_text", S('UI_TEXT', 'top_of_page_text'))
        row = wx.BoxSizer(wx.HORIZONTAL)
        sb = box.GetStaticBox()
        row.Add(wx.StaticText(sb, label=S('DIALOG_LABELS', 'scene_number')), 0, wx.ALIGN_CENTER_VERTICAL | wx.RIGHT, 8)
        self.num_style = wx.Choice(sb, choices=list(self.NUM_STYLES))
        self.num_style.SetSelection(1 if meta.get("scene_contd_style", "side") == "inline" else 0)
        row.Add(self.num_style, 0)
        box.Add(row, 0, wx.ALL, 4)
        s.Add(box, 0, wx.EXPAND | wx.LEFT | wx.RIGHT | wx.BOTTOM, 10)
        note = wx.StaticText(self, label=S('DIALOG_LABELS', 'scene_marks_are_printed_in_the_top_and'))
        note.Wrap(400)
        s.Add(note, 0, wx.LEFT | wx.RIGHT | wx.BOTTOM, 12)
        s.Add(self.CreateButtonSizer(wx.OK | wx.CANCEL), 0, wx.EXPAND | wx.ALL, 8)
        self.SetSizerAndFit(s)
        self._sync()
        theme_dialog(self, parent)
        self.CenterOnParent()

    def _sync(self):
        c = {k: cb.GetValue() for k, cb in self.checks.items()}
        self.texts["more_text"].Enable(c["more_on"])
        self.texts["contd_text"].Enable(c["contd_page_on"] or c["contd_auto"])
        self.texts["scene_more_text"].Enable(c["scene_more_on"])
        self.texts["scene_contd_text"].Enable(c["scene_contd_on"])
        self.num_style.Enable(c["scene_contd_on"])

    def values(self):
        out = {k: cb.GetValue() for k, cb in self.checks.items()}
        for k, tc in self.texts.items():
            out[k] = tc.GetValue().strip() or self.defaults[k]
        out["scene_contd_style"] = "inline" if self.num_style.GetSelection() == 1 else "side"
        return out


class WatermarkDialog(wx.Dialog):

    def __init__(self, parent, wm):
        super().__init__(parent, title=S('DIALOG_TITLES', 'watermark'), style=wx.DEFAULT_DIALOG_STYLE)
        w = sc.watermark_settings(wm) or sc.watermark_settings({"text": "DRAFT"})
        self.text = wx.TextCtrl(self, value=(wm or {}).get("text", "") if wm else "", size=(260, -1))
        self.text.SetHint(S('UI_TEXT', 'e_g_draft_confidential_a_name'))
        self.parent_frame = parent
        self.font = w["font"]
        self.font_btn = wx.Button(self, label=self._font_label())
        self.font_btn.Bind(wx.EVT_BUTTON, self.on_pick_font)
        self.font_btn.Enable(bool(sc.HAVE_FONTTOOLS))
        self.colour = wx.ColourPickerCtrl(self, colour=wx.Colour(w["color"]))
        self.opacity = wx.Slider(self, value=int(round(w["opacity"] * 100)), minValue=5, maxValue=100, size=(200, -1))
        self.angle = wx.SpinCtrl(self, min=-90, max=90, initial=int(round(w["angle"])))
        self.size = wx.SpinCtrl(self, min=0, max=500, initial=int(w["size"]))
        self.bold = wx.CheckBox(self, label=S('DIALOG_LABELS', 'bold'))
        self.bold.SetValue(w["bold"])
        self.pages = wx.Choice(self, choices=[lab for _k, lab in sc.WM_PAGES])
        self.pages.SetSelection([k for k, _l in sc.WM_PAGES].index(w["pages"]))
        self.layer = wx.Choice(self, choices=[lab for _k, lab in sc.WM_LAYERS])
        self.layer.SetSelection([k for k, _l in sc.WM_LAYERS].index(w["layer"]))
        grid = wx.FlexGridSizer(0, 2, 8, 10)
        for label, ctrl in ((S('UI_TEXT', 'text'), self.text), (S('UI_TEXT', 'font'), self.font_btn), (S('UI_TEXT', 'colour'), self.colour), (S('UI_TEXT', 'opacity'), self.opacity),
                            (S('UI_TEXT', 'angle_degrees'), self.angle), (S('UI_TEXT', 'size_points_0_automatic'), self.size),
                            ("", self.bold), (S('UI_TEXT', 'print_on'), self.pages), (S('UI_TEXT', 'layer'), self.layer)):
            grid.Add(wx.StaticText(self, label=label), 0, wx.ALIGN_CENTER_VERTICAL)
            grid.Add(ctrl, 1, wx.EXPAND)
        note = wx.StaticText(self, label=S('DIALOG_LABELS', 'the_watermark_appears_in_the_editor_in_pdfs'))
        note.Wrap(420)
        s = wx.BoxSizer(wx.VERTICAL)
        s.Add(grid, 0, wx.EXPAND | wx.ALL, 12)
        s.Add(note, 0, wx.LEFT | wx.RIGHT | wx.BOTTOM, 12)
        s.Add(self.CreateButtonSizer(wx.OK | wx.CANCEL), 0, wx.EXPAND | wx.ALL, 8)
        self.SetSizerAndFit(s)
        theme_dialog(self, parent)
        self.CenterOnParent()

    def _font_label(self):
        return S('UI_TEXT', 'same_as_the_script') if self.font is None else (self.font or DEFAULT_FONT_LABEL)

    def on_pick_font(self, evt=None):
        with FontDialog(self.parent_frame, self.font, S('UI_TEXT', 'watermark_font'), S('UI_TEXT', 'same_as_the_script')) as dlg:
            if dlg.ShowModal() != wx.ID_OK:
                return
            fam = dlg.value()
        if fam is None:
            return
        self.font = None if fam == FONT_SAME else fam
        self.font_btn.SetLabel(self._font_label())
        self.Layout()

    def values(self):
        return sc.watermark_settings({
            "text": self.text.GetValue(), "font": self.font, "color": colour_hex(self.colour.GetColour()),
            "opacity": self.opacity.GetValue() / 100.0, "angle": self.angle.GetValue(),
            "size": self.size.GetValue(), "bold": self.bold.GetValue(),
            "pages": sc.WM_PAGES[max(0, self.pages.GetSelection())][0],
            "layer": sc.WM_LAYERS[max(0, self.layer.GetSelection())][0]})


class FilePasswordDialog(wx.Dialog):

    def __init__(self, parent, protected):
        super().__init__(parent, title=S('DIALOG_TITLES', 'password_protect_script'), style=wx.DEFAULT_DIALOG_STYLE)
        self.pw = wx.TextCtrl(self, style=wx.TE_PASSWORD, size=(260, -1))
        self.pw2 = wx.TextCtrl(self, style=wx.TE_PASSWORD, size=(260, -1))
        grid = wx.FlexGridSizer(0, 2, 8, 10)
        grid.Add(wx.StaticText(self, label=S('DIALOG_LABELS', 'new_password')), 0, wx.ALIGN_CENTER_VERTICAL)
        grid.Add(self.pw, 1, wx.EXPAND)
        grid.Add(wx.StaticText(self, label=S('DIALOG_LABELS', 'type_it_again')), 0, wx.ALIGN_CENTER_VERTICAL)
        grid.Add(self.pw2, 1, wx.EXPAND)
        text = (S('UI_TEXT', 'this_script_is_password_protected_leave_both')
                if protected else S('UI_TEXT', 'leave_both_fields_empty_for_no_password'))
        note = wx.StaticText(self, label=S('DIALOG_LABELS', 'the_file_is_encrypted_aes_256_when_you_save', text=text))
        note.Wrap(400)
        s = wx.BoxSizer(wx.VERTICAL)
        s.Add(grid, 0, wx.EXPAND | wx.ALL, 12)
        s.Add(note, 0, wx.LEFT | wx.RIGHT | wx.BOTTOM, 12)
        s.Add(self.CreateButtonSizer(wx.OK | wx.CANCEL), 0, wx.EXPAND | wx.ALL, 8)
        self.SetSizerAndFit(s)
        self.Bind(wx.EVT_BUTTON, self._on_ok, id=wx.ID_OK)
        theme_dialog(self, parent)
        self.CenterOnParent()

    def _on_ok(self, evt):
        if self.pw.GetValue() != self.pw2.GetValue():
            wx.MessageBox(S('DIALOG_MESSAGES', 'the_two_passwords_are_not_the_same'), APP_NAME, wx.ICON_WARNING)
            return
        evt.Skip()

    def value(self):
        return self.pw.GetValue()


class ReadOnlyExportDialog(wx.Dialog):

    def __init__(self, parent):
        super().__init__(parent, title=S('DIALOG_TITLES', 'export_read_only_kwx'), style=wx.DEFAULT_DIALOG_STYLE)
        intro = wx.StaticText(self, label=(S('DIALOG_LABELS', 'the_receiver_can_read_the_script_in')))
        intro.Wrap(440)
        self.boxes = {}
        s = wx.BoxSizer(wx.VERTICAL)
        s.Add(intro, 0, wx.ALL, 12)
        for key, label, default in sc.RO_PERMS:
            cb = wx.CheckBox(self, label=label)
            cb.SetValue(default)
            self.boxes[key] = cb
            s.Add(cb, 0, wx.LEFT | wx.RIGHT | wx.BOTTOM, 12)
        self.pw = wx.TextCtrl(self, style=wx.TE_PASSWORD, size=(240, -1))
        self.pw2 = wx.TextCtrl(self, style=wx.TE_PASSWORD, size=(240, -1))
        grid = wx.FlexGridSizer(0, 2, 8, 10)
        grid.Add(wx.StaticText(self, label=S('DIALOG_LABELS', 'password_to_open_optional')), 0, wx.ALIGN_CENTER_VERTICAL)
        grid.Add(self.pw, 1, wx.EXPAND)
        grid.Add(wx.StaticText(self, label=S('DIALOG_LABELS', 'type_it_again')), 0, wx.ALIGN_CENTER_VERTICAL)
        grid.Add(self.pw2, 1, wx.EXPAND)
        s.Add(grid, 0, wx.EXPAND | wx.ALL, 12)
        note = wx.StaticText(self, label=(S('DIALOG_LABELS', 'your_own_script_is_not_changed_keep_it')))
        note.Wrap(440)
        s.Add(note, 0, wx.LEFT | wx.RIGHT | wx.BOTTOM, 12)
        s.Add(self.CreateButtonSizer(wx.OK | wx.CANCEL), 0, wx.EXPAND | wx.ALL, 8)
        self.SetSizerAndFit(s)
        self.Bind(wx.EVT_BUTTON, self._on_ok, id=wx.ID_OK)
        theme_dialog(self, parent)
        self.CenterOnParent()

    def _on_ok(self, evt):
        if self.pw.GetValue() != self.pw2.GetValue():
            wx.MessageBox(S('DIALOG_MESSAGES', 'the_two_passwords_are_not_the_same'), APP_NAME, wx.ICON_WARNING)
            return
        evt.Skip()

    def values(self):
        return {k: cb.GetValue() for k, cb in self.boxes.items()}, self.pw.GetValue()


class PdfExportDialog(wx.Dialog):

    def __init__(self, parent, meta, has_revisions, prefs):
        super().__init__(parent, title=S('DIALOG_TITLES', 'export_pdf'), style=wx.DEFAULT_DIALOG_STYLE)
        prefs = prefs or {}
        self.has_rev = has_revisions
        wm = sc.watermark_settings(meta.get("watermark"))
        s = wx.BoxSizer(wx.VERTICAL)

        box = wx.StaticBoxSizer(wx.VERTICAL, self, S('UI_TEXT', 'pages'))
        box_p = box.GetStaticBox()
        row = wx.BoxSizer(wx.HORIZONTAL)
        row.Add(wx.StaticText(box_p, label=S('DIALOG_LABELS', 'page_range')), 0, wx.ALIGN_CENTER_VERTICAL | wx.RIGHT, 8)
        self.range = wx.TextCtrl(box_p, size=(180, -1))
        self.range.SetHint(S('UI_TEXT', 'all_e_g_1_5_8_12'))
        row.Add(self.range, 0)
        box.Add(row, 0, wx.ALL, 6)
        self.duplex = wx.CheckBox(box_p, label=S('DIALOG_LABELS', 'set_up_for_double_sided_printing_mirrored'))
        self.duplex.SetValue(bool(prefs.get("duplex")))
        box.Add(self.duplex, 0, wx.LEFT | wx.BOTTOM, 6)
        self.rev_only = wx.CheckBox(box_p, label=S('DIALOG_LABELS', 'revised_pages_only'))
        self.rev_only.Enable(has_revisions)
        box.Add(self.rev_only, 0, wx.LEFT | wx.BOTTOM, 6)
        self.rev_ch = None
        if has_revisions:
            r2 = wx.BoxSizer(wx.HORIZONTAL)
            r2.Add(wx.StaticText(box_p, label=S('DIALOG_LABELS', 'revisions_look_like')), 0, wx.ALIGN_CENTER_VERTICAL | wx.RIGHT, 8)
            self.rev_ch = wx.Choice(box_p, choices=[lab for _k, lab in sc.REV_EXPORT_MODES])
            keys = [k for k, _l in sc.REV_EXPORT_MODES]
            self.rev_ch.SetSelection(keys.index(meta.get("rev_export")) if meta.get("rev_export") in keys else 0)
            r2.Add(self.rev_ch, 1)
            box.Add(r2, 0, wx.EXPAND | wx.ALL, 6)
        s.Add(box, 0, wx.EXPAND | wx.ALL, 10)

        rbox = wx.StaticBoxSizer(wx.VERTICAL, self, S('UI_TEXT', 'add_reports_to_the_front_of_the'))
        rbox_p = rbox.GetStaticBox()
        self.reports = wx.CheckListBox(rbox_p, choices=[lab for _k, lab in sc.REPORT_KINDS], size=(-1, 110))
        for i, (k, _l) in enumerate(sc.REPORT_KINDS):
            self.reports.Check(i, k in (prefs.get("reports") or []))
        rbox.Add(self.reports, 0, wx.EXPAND | wx.ALL, 6)
        s.Add(rbox, 0, wx.EXPAND | wx.LEFT | wx.RIGHT | wx.BOTTOM, 10)

        self.wm_cb = wx.CheckBox(self, label=S('DIALOG_LABELS', 'include_the_watermark') % wm["text"] if wm else S('DIALOG_LABELS', 'watermark_none_set_see_document_watermark'))
        self.wm_cb.SetValue(bool(wm))
        self.wm_cb.Enable(bool(wm))
        s.Add(self.wm_cb, 0, wx.LEFT | wx.RIGHT | wx.BOTTOM, 12)

        sec = wx.StaticBoxSizer(wx.VERTICAL, self, S('UI_TEXT', 'password_protection_leave_empty_for_none'))
        sec_p = sec.GetStaticBox()
        grid = wx.FlexGridSizer(0, 2, 6, 10)
        grid.AddGrowableCol(1, 1)
        self.open_pw = wx.TextCtrl(sec_p, style=wx.TE_PASSWORD)
        self.open_pw2 = wx.TextCtrl(sec_p, style=wx.TE_PASSWORD)
        self.owner_pw = wx.TextCtrl(sec_p, style=wx.TE_PASSWORD)
        self.method = wx.Choice(sec_p, choices=[lab for _k, lab in sc.PDF_ENCRYPTION])
        mk = [k for k, _l in sc.PDF_ENCRYPTION]
        self.method.SetSelection(mk.index(prefs.get("method")) if prefs.get("method") in mk else 0)
        for label, ctrl in ((S('UI_TEXT', 'password_to_open'), self.open_pw), (S('UI_TEXT', 'type_it_again'), self.open_pw2),
                            (S('UI_TEXT', 'owner_password_to_lift_restrictions'), self.owner_pw), (S('UI_TEXT', 'encryption'), self.method)):
            grid.Add(wx.StaticText(sec_p, label=label), 0, wx.ALIGN_CENTER_VERTICAL)
            grid.Add(ctrl, 1, wx.EXPAND)
        sec.Add(grid, 0, wx.EXPAND | wx.ALL, 6)
        sec.Add(wx.StaticText(sec_p, label=S('DIALOG_LABELS', 'allow_readers_to')), 0, wx.LEFT | wx.TOP, 6)
        self.perms = wx.CheckListBox(sec_p, choices=[lab for _k, lab in sc.PDF_PERMISSIONS], size=(-1, 120))
        allow = prefs.get("allow") or {}
        for i, (k, _l) in enumerate(sc.PDF_PERMISSIONS):
            self.perms.Check(i, bool(allow.get(k, True)))
        sec.Add(self.perms, 0, wx.EXPAND | wx.ALL, 6)
        hint = wx.StaticText(sec_p, label=S('DIALOG_LABELS', 'restrictions_only_apply_when_a_password_is'))
        hint.Wrap(430)
        sec.Add(hint, 0, wx.LEFT | wx.RIGHT | wx.BOTTOM, 6)
        s.Add(sec, 0, wx.EXPAND | wx.LEFT | wx.RIGHT | wx.BOTTOM, 10)
        s.Add(self.CreateButtonSizer(wx.OK | wx.CANCEL), 0, wx.EXPAND | wx.ALL, 8)
        self.SetSizerAndFit(s)
        self.Bind(wx.EVT_BUTTON, self._on_ok, id=wx.ID_OK)
        theme_dialog(self, parent)
        self.CenterOnParent()

    def _on_ok(self, evt):
        if self.open_pw.GetValue() != self.open_pw2.GetValue():
            wx.MessageBox(S('DIALOG_MESSAGES', 'the_two_open_passwords_are_not_the_same'), APP_NAME, wx.ICON_WARNING)
            return
        evt.Skip()

    def values(self):
        allow = {k: self.perms.IsChecked(i) for i, (k, _l) in enumerate(sc.PDF_PERMISSIONS)}
        method = sc.PDF_ENCRYPTION[max(0, self.method.GetSelection())][0]
        sec = sc.PdfSecurity(self.open_pw.GetValue(), self.owner_pw.GetValue(), method, allow)
        rev_mode = sc.REV_EXPORT_MODES[max(0, self.rev_ch.GetSelection())][0] if self.rev_ch is not None else None
        reports = [k for i, (k, _l) in enumerate(sc.REPORT_KINDS) if self.reports.IsChecked(i)]
        duplex = bool(self.duplex.GetValue())
        return {"rev_mode": rev_mode, "prefs": {"method": method, "allow": allow, "reports": reports, "duplex": duplex},
                "build": {"reports": reports, "duplex": duplex, "pages": self.range.GetValue().strip() or None,
                          "revised_only": bool(self.rev_only.GetValue() and self.has_rev),
                          "watermark": None if self.wm_cb.GetValue() else False,
                          "security": sec if sec.active else None}}


class ReportsExportDialog(wx.Dialog):

    def __init__(self, parent, meta, prefs):
        super().__init__(parent, title=S('DIALOG_TITLES', 'export_reports_as_pdf'), style=wx.DEFAULT_DIALOG_STYLE)
        wm = sc.watermark_settings(meta.get("watermark"))
        chosen = (prefs or {}).get("reports") or list(sc.REPORT_DEFAULT)
        s = wx.BoxSizer(wx.VERTICAL)
        s.Add(wx.StaticText(self, label=S('DIALOG_LABELS', 'reports_to_include')), 0, wx.ALL, 12)
        self.reports = wx.CheckListBox(self, choices=[lab for _k, lab in sc.REPORT_KINDS], size=(320, 130))
        for i, (k, _l) in enumerate(sc.REPORT_KINDS):
            self.reports.Check(i, k in chosen)
        s.Add(self.reports, 0, wx.EXPAND | wx.LEFT | wx.RIGHT, 12)
        self.wm_cb = wx.CheckBox(self, label=S('DIALOG_LABELS', 'include_the_watermark') % wm["text"] if wm else S('DIALOG_LABELS', 'watermark_none_set'))
        self.wm_cb.SetValue(bool(wm))
        self.wm_cb.Enable(bool(wm))
        s.Add(self.wm_cb, 0, wx.ALL, 12)
        grid = wx.FlexGridSizer(0, 2, 6, 10)
        self.pw = wx.TextCtrl(self, style=wx.TE_PASSWORD, size=(200, -1))
        self.pw2 = wx.TextCtrl(self, style=wx.TE_PASSWORD, size=(200, -1))
        for label, ctrl in ((S('UI_TEXT', 'password_to_open_optional'), self.pw), (S('UI_TEXT', 'type_it_again'), self.pw2)):
            grid.Add(wx.StaticText(self, label=label), 0, wx.ALIGN_CENTER_VERTICAL)
            grid.Add(ctrl, 1, wx.EXPAND)
        s.Add(grid, 0, wx.LEFT | wx.RIGHT | wx.BOTTOM, 12)
        s.Add(wx.StaticText(self, label=S('DIALOG_LABELS', 'to_print_them_with_the_script_instead_tick')),
              0, wx.LEFT | wx.RIGHT | wx.BOTTOM, 12)
        s.Add(self.CreateButtonSizer(wx.OK | wx.CANCEL), 0, wx.EXPAND | wx.ALL, 8)
        self.SetSizerAndFit(s)
        self.Bind(wx.EVT_BUTTON, self._on_ok, id=wx.ID_OK)
        theme_dialog(self, parent)
        self.CenterOnParent()

    def _on_ok(self, evt):
        if not any(self.reports.IsChecked(i) for i in range(len(sc.REPORT_KINDS))):
            wx.MessageBox(S('DIALOG_MESSAGES', 'tick_at_least_one_report'), APP_NAME, wx.ICON_INFORMATION)
            return
        if self.pw.GetValue() != self.pw2.GetValue():
            wx.MessageBox(S('DIALOG_MESSAGES', 'the_two_passwords_are_not_the_same'), APP_NAME, wx.ICON_WARNING)
            return
        evt.Skip()

    def values(self):
        reports = [k for i, (k, _l) in enumerate(sc.REPORT_KINDS) if self.reports.IsChecked(i)]
        sec = sc.PdfSecurity(self.pw.GetValue(), "", "AES-256")
        return {"reports": reports,
                "build": {"reports": reports, "reports_only": True,
                          "watermark": None if self.wm_cb.GetValue() else False,
                          "security": sec if sec.active else None}}


class CompareMergeDialog(wx.Dialog):
    def __init__(self, parent, changes, mine, theirs, mode, other_name):
        super().__init__(parent, title=S('DIALOG_TITLES', 'compare_merge'),
                         style=wx.DEFAULT_DIALOG_STYLE | wx.RESIZE_BORDER)
        self.changes, self.mine, self.theirs = changes, mine, theirs
        head = S('DIALOG_LABELS', 'merge_header', n=len(changes), name=other_name)
        if mode == "text":
            head += "\n\n" + S('DIALOG_LABELS', 'merge_text_match_warning')
        intro = wx.StaticText(self, label=head)
        intro.Wrap(640)
        self.lst = wx.CheckListBox(self, choices=[c.label for c in changes], size=(660, 240))
        for i, c in enumerate(changes):
            self.lst.Check(i, c.default)
        self.yours = wx.TextCtrl(self, style=wx.TE_MULTILINE | wx.TE_READONLY, size=(320, 130))
        self.theirs_box = wx.TextCtrl(self, style=wx.TE_MULTILINE | wx.TE_READONLY, size=(320, 130))
        cols = wx.BoxSizer(wx.HORIZONTAL)
        for title, box in ((S('DIALOG_LABELS', 'merge_yours'), self.yours), (S('DIALOG_LABELS', 'merge_theirs'), self.theirs_box)):
            col = wx.BoxSizer(wx.VERTICAL)
            col.Add(wx.StaticText(self, label=title), 0, wx.BOTTOM, 3)
            col.Add(box, 1, wx.EXPAND)
            cols.Add(col, 1, wx.EXPAND | wx.RIGHT, 8)
        all_b = wx.Button(self, label=S('DIALOG_LABELS', 'merge_tick_all'))
        none_b = wx.Button(self, label=S('DIALOG_LABELS', 'merge_tick_none'))
        row = wx.BoxSizer(wx.HORIZONTAL)
        row.Add(all_b, 0, wx.RIGHT, 6)
        row.Add(none_b, 0)
        s = wx.BoxSizer(wx.VERTICAL)
        s.Add(intro, 0, wx.ALL, 12)
        s.Add(self.lst, 1, wx.EXPAND | wx.LEFT | wx.RIGHT, 12)
        s.Add(row, 0, wx.ALL, 8)
        s.Add(cols, 0, wx.EXPAND | wx.LEFT | wx.RIGHT, 12)
        bs = self.CreateButtonSizer(wx.OK | wx.CANCEL)
        s.Add(bs, 0, wx.EXPAND | wx.ALL, 8)
        self.SetSizerAndFit(s)
        self.FindWindowById(wx.ID_OK).SetLabel(S('DIALOG_LABELS', 'merge_ok'))
        all_b.Bind(wx.EVT_BUTTON, lambda e: self._tick(True))
        none_b.Bind(wx.EVT_BUTTON, lambda e: self._tick(False))
        self.lst.Bind(wx.EVT_LISTBOX, self._show)
        theme_dialog(self, parent)
        self.CenterOnParent()
        if changes:
            self.lst.SetSelection(0)
            self._show()

    def _tick(self, on):
        for i in range(len(self.changes)):
            self.lst.Check(i, on)

    def _show(self, evt=None):
        i = self.lst.GetSelection()
        if i == wx.NOT_FOUND:
            return
        c = self.changes[i]
        self.yours.SetValue(sm.describe(self.mine[c.mi]) if c.mi is not None else S('DIALOG_LABELS', 'merge_not_in_yours'))
        self.theirs_box.SetValue(sm.describe(self.theirs[c.ti]) if c.ti is not None else S('DIALOG_LABELS', 'merge_not_in_theirs'))

    def accepted(self):
        return {i for i in range(len(self.changes)) if self.lst.IsChecked(i)}


class FileDrop(wx.FileDropTarget):
    def __init__(self, frame):
        super().__init__()
        self.frame = frame

    def OnDropFiles(self, x, y, filenames):
        wx.CallAfter(self.frame.open_path, filenames[0])
        return True


SCENE_PREFIXES = ["INT.", "EXT.", "INT./EXT.", "I/E."]
CHAR_EXTENSIONS = ["(V.O.)", "(O.S.)", "(O.C.)", "(CONT'D)", "(FILTERED)"]
_PREFIX_BASE = r"INT\./EXT\.?|INT/EXT\.?|EXT\./INT\.?|I/E\.?|INT\.?|EXT\.?|EST\.?"
_PREFIX_RE = re.compile(r"^(" + _PREFIX_BASE + r")\s+(.*)$", re.I)
MAX_SUGGESTIONS = 60

TRANSITION_SUGGESTIONS = list(strings.SUGGEST_TRANSITIONS)
SHOT_SUGGESTIONS = list(strings.SUGGEST_SHOTS)

SUGGEST_LIST_META = [
    (_k, strings.DIALOG_LABELS["suggest_list_" + _k], _live, list(_live),
     strings.DIALOG_LABELS["suggest_note_" + _k])
    for _k, _live in (("scene_prefixes", SCENE_PREFIXES), ("times", sc.TIMES_OF_DAY),
                      ("char_ext", CHAR_EXTENSIONS), ("transitions", TRANSITION_SUGGESTIONS),
                      ("shots", SHOT_SUGGESTIONS))
]


def _rebuild_prefix_re():
    global _PREFIX_RE
    extra = []
    for p in sorted(SCENE_PREFIXES, key=len, reverse=True):
        core = p.strip().rstrip(".")
        if core:
            extra.append(re.escape(core) + r"\.?")
    _PREFIX_RE = re.compile(r"^(" + "|".join(extra + [_PREFIX_BASE]) + r")\s+(.*)$", re.I)


def clean_suggest_list(text_or_lines):
    lines = text_or_lines.splitlines() if isinstance(text_or_lines, str) else text_or_lines
    out = []
    for ln in lines:
        v = str(ln).strip().upper()
        if v and v not in out:
            out.append(v)
    return out


def apply_suggest_lists(custom):
    for key, _label, live, default, _note in SUGGEST_LIST_META:
        vals = custom.get(key)
        live[:] = clean_suggest_list(vals) if isinstance(vals, list) else list(default)
    _rebuild_prefix_re()


def load_suggest_lists(config):
    try:
        data = json.loads(config.Read("SuggestLists", "") or "{}")
        if not isinstance(data, dict):
            data = {}
    except Exception:
        data = {}
    apply_suggest_lists(data)


def save_suggest_lists(config):
    custom = {key: list(live) for key, _l, live, default, _n in SUGGEST_LIST_META if list(live) != default}
    config.Write("SuggestLists", json.dumps(custom))
    config.Flush()


_NAME_WORD_RE = re.compile(r"[^\W_]+(?:['\u2019][^\W_]+)*")
ACTION_SUGGESTIONS = 8


def title_case_name(name):
    t = re.sub(r"[^\W\d_]+", lambda m: m.group(0)[:1].upper() + m.group(0)[1:].lower(), name)
    return re.sub(r"(?<=[a-z])(['\u2019])(S|T|D|LL|RE|VE|M)\b", lambda m: m.group(1) + m.group(2).lower(), t)


def match_typed_case(name, typed):
    letters = [c for c in typed if c.isalpha()]
    if len(letters) >= 2 and all(c.isupper() for c in letters):
        return name.upper()
    return title_case_name(name)


def rank_matches(items, q):
    starts, words, subs = [], [], []
    for it in items:
        if it == q:
            continue
        if it.startswith(q):
            starts.append(it)
        elif any((sep + q) in it for sep in (" ", "-", "'", "(", "/", ".")):
            words.append(it)
        elif len(q) >= 2 and q in it:
            subs.append(it)
    return starts + words + subs


class SuggestPopup(wx.PopupWindow):
    ROWS = 8

    def __init__(self, parent, on_pick):
        super().__init__(parent, wx.BORDER_SIMPLE)
        self.on_pick = on_pick
        self.lb = wx.ListBox(self, style=wx.LB_SINGLE | wx.NO_BORDER)
        self.lb.Bind(wx.EVT_LEFT_UP, self._click)

    def _click(self, evt):
        i = self.lb.HitTest(evt.GetPosition())
        if i != wx.NOT_FOUND:
            self.on_pick(i)
        else:
            evt.Skip()

    def popup_at(self, labels, x, y_below, line_h, fg, bg):
        lb = self.lb
        lb.Set(labels)
        lb.SetSelection(0)
        lb.SetBackgroundColour(bg)
        lb.SetForegroundColour(fg)
        dc = wx.ClientDC(lb)
        dc.SetFont(lb.GetFont())
        w = max(dc.GetTextExtent(t)[0] for t in labels) + 36
        w = max(160, min(w, 520))
        rows = min(len(labels), self.ROWS)
        h = rows * (lb.GetCharHeight() + 5) + 6
        idx = wx.Display.GetFromWindow(self.GetParent())
        area = wx.Display(idx if idx != wx.NOT_FOUND else 0).GetClientArea()
        y = y_below
        if y + h > area.GetBottom():
            y = y_below - line_h - h
        x = max(area.GetLeft(), min(x, area.GetRight() - w))
        self.SetSize(x, y, w, h)
        lb.SetSize(self.GetClientSize())
        if not self.IsShown():
            self.Show()


class MarginEditor:
    STATUS = ("Editing the page %s: {page} = page number, {pages}, {title}, {season}, {episode}, {eptitle}, {author}, {date}, {draft}, {revision}...  "
              "Align Left / Center / Right moves the selected text (or this part) to that side.  Enter or Esc to finish.")

    def __init__(self, view, frame):
        self.view = view
        self.frame = frame
        self.active = False
        self.field = "header"
        self.page = 0
        self.caret = 0
        self.anchor = 0
        self.dragging = False
        self._undo = []
        self._redo = []
        self._last_tag = ""
        self._last_time = 0.0
        self._start = None
        self._base_clean = False

    def val(self, field=None):
        return self.frame.meta.get(field or self.field) or ""

    def clamp(self):
        n = len(self.val())
        self.caret = max(0, min(self.caret, n))
        self.anchor = max(0, min(self.anchor, n))

    ZONE_KEYS = ("left", "center", "right")

    @staticmethod
    def _starts(parts):
        return [0, len(parts[0]) + 1, len(parts[0]) + len(parts[1]) + 2]

    def zone_at(self, off=None):
        v = self.val()
        return min(2, v[:self.caret if off is None else off].count("\t"))

    def align_key(self):
        return self.ZONE_KEYS[self.zone_at()]

    @staticmethod
    def _cut(zone, i, j):
        pre, post = zone[:i].rstrip(), zone[j:].lstrip()
        return (pre + " " + post) if (pre and post) else (pre or post)

    def set_align(self, key):
        target = self.ZONE_KEYS.index(key) if key in self.ZONE_KEYS else 0
        v = self.val()
        parts = sc.margin_zones(v)
        starts = self._starts(parts)
        new = parts[:]
        moved, src = "", []
        if self.has_selection():
            a, b = self.sel_range()
            picked = []
            for z in range(3):
                za, zb = max(a, starts[z]), min(b, starts[z] + len(parts[z]))
                if za < zb:
                    picked.append(parts[z][za - starts[z]:zb - starts[z]].strip())
                    new[z] = self._cut(parts[z], za - starts[z], zb - starts[z])
                    src.append(z)
            moved = " ".join(p for p in picked if p)
        else:
            z = self.zone_at()
            moved = parts[z].strip()
            if moved:
                new[z] = ""
                src.append(z)
        if moved and src and all(z == target for z in src):
            return
        if not moved:
            new = parts[:]
            if any(c for c in parts[1:]) or target:
                st = self._starts(parts)
                self._edit("\t".join(parts), st[target] + len(parts[target]), S('UI_TEXT', 'align'))
                self.caret = self.anchor = st[target] + len(parts[target])
                self.view._reset_blink()
                self.view.Refresh(False)
                self.frame.sync_ui()
            return
        old_t = new[target]
        before = min(src) < target
        if old_t:
            new[target] = (moved + " " + old_t) if before else (old_t + " " + moved)
        else:
            new[target] = moved
        ns = self._starts(new)
        s0 = ns[target] + (0 if (before or not old_t) else len(old_t) + 1)
        was_sel = self.has_selection()
        self._edit("\t".join(new), s0 + len(moved), S('UI_TEXT', 'align'))
        if was_sel:
            self.anchor = s0
        self.view._reset_blink()
        self.view.Refresh(False)
        self.frame.sync_ui()

    def _normalise(self):
        for f in ("header", "footer"):
            v = self.frame.meta.get(f) or ""
            if "\t" in v:
                p = sc.margin_zones(v)
                self.frame.meta[f] = p[0] if not (p[1].strip() or p[2].strip()) else "\t".join(p)

    def begin(self, field, page, offset):
        if self.frame.restrictions is not None:
            return
        if not self.active:
            self._start = (self.frame.meta.get("header") or "", self.frame.meta.get("footer") or "")
            self._base_clean = not self.view.is_modified()
            self._undo.clear()
            self._redo.clear()
            self._last_tag = ""
        self.active = True
        self.field, self.page = field, page
        self.caret = self.anchor = max(0, min(offset, len(self.val())))
        self.view._reset_blink()
        self.view.Refresh(False)
        self.frame.SetStatusText(self.STATUS % field, 0)

    def end(self):
        if not self.active:
            return
        self.active = False
        self.dragging = False
        self._normalise()
        self._commit_session()
        self.view.Refresh(False)
        self.frame.SetStatusText(S('STATUS_TEXT', 'script'), 0)

    def _commit_session(self):
        start, self._start = self._start, None
        clean, self._base_clean = self._base_clean, False
        self._undo.clear()
        self._redo.clear()
        self._last_tag = ""
        now = (self.frame.meta.get("header") or "", self.frame.meta.get("footer") or "")
        if start is not None and start != now:
            self.view.push_override({"header": start[0], "footer": start[1]}, S('UI_TEXT', 'page_header_footer'), clean)

    def finish(self):
        self.end()
        safe_focus(self.view)
        self.frame.sync_ui()

    def reset(self):
        self._start = None
        self.end()
        self._undo.clear()
        self._redo.clear()
        self._last_tag = ""

    def has_selection(self):
        return self.caret != self.anchor

    def sel_range(self):
        return min(self.caret, self.anchor), max(self.caret, self.anchor)

    @staticmethod
    def _word_left(v, i):
        while i > 0 and v[i - 1].isspace():
            i -= 1
        while i > 0 and not v[i - 1].isspace():
            i -= 1
        return i

    @staticmethod
    def _word_right(v, i):
        n = len(v)
        while i < n and not v[i].isspace():
            i += 1
        while i < n and v[i].isspace():
            i += 1
        return i

    def move_to(self, off, shift=False):
        self.caret = max(0, min(off, len(self.val())))
        if not shift:
            self.anchor = self.caret
        self.view._reset_blink()
        self.view.Refresh(False)
        self.frame.sync_ui()

    def select_all(self):
        self.anchor, self.caret = 0, len(self.val())
        self.view.Refresh(False)

    def select_word(self):
        v = self.val()
        a = self._word_left(v, self.caret)
        b = self.caret
        while b < len(v) and not v[b].isspace():
            b += 1
        self.anchor, self.caret = a, b
        self.view.Refresh(False)

    def _snapshot(self):
        m = self.frame.meta
        return (m.get("header") or "", m.get("footer") or "",
                self.field, self.page, self.caret, self.anchor)

    def _restore(self, snap):
        header, footer, self.field, self.page, self.caret, self.anchor = snap
        self.frame.meta["header"] = header
        self.frame.meta["footer"] = footer
        self.page = max(0, min(self.page, len(self.view.layout.pages) - 1))
        self.clamp()
        self._last_tag = ""
        self.view._reset_blink()
        self._changed()

    def can_undo(self):
        return bool(self._undo)

    def can_redo(self):
        return bool(self._redo)

    def _push_undo(self, tag, coalesce=False):
        self.frame.guard_edit()
        now = time.monotonic()
        self.view._redo.clear()
        if coalesce and self._undo and tag == self._last_tag and (now - self._last_time) < 1.2:
            self._last_time = now
            self._redo.clear()
            return
        self._undo.append(self._snapshot())
        if len(self._undo) > 200:
            self._undo.pop(0)
        self._redo.clear()
        self._last_tag, self._last_time = tag, now

    def undo(self):
        if not self._undo:
            return False
        self._redo.append(self._snapshot())
        self._restore(self._undo.pop())
        return True

    def redo(self):
        if not self._redo:
            return False
        self._undo.append(self._snapshot())
        self._restore(self._redo.pop())
        return True

    def _changed(self):
        self.view.mark_dirty()
        self.view.Refresh(False)
        self.frame.update_title()
        self.frame.sync_ui()

    def _edit(self, new_val, caret, tag, coalesce=False):
        if new_val == self.val():
            self.caret = self.anchor = caret
            return False
        self._push_undo(tag + ":" + self.field, coalesce)
        self.frame.meta[self.field] = new_val
        self.caret = self.anchor = caret
        self.view._reset_blink()
        self._changed()
        return True

    def insert_text(self, s, coalesce=True, tag="Typing"):
        s = s.replace("\r\n", " ").replace("\r", " ").replace("\n", " ").replace("\t", " ")
        v = self.val()
        a, b = self.sel_range()
        room = MARGIN_MAX_CHARS - (len(v) - (b - a))
        if len(s) > room:
            wx.Bell()
            self.frame.SetStatusText(S('STATUS_TEXT', 'the_is_limited_to_characters') % (self.field, MARGIN_MAX_CHARS), 0)
            s = s[:max(0, room)]
            if not s:
                return False
        return self._edit(v[:a] + s + v[b:], a + len(s), tag, coalesce and a == b)

    def delete_selection(self, tag=S('UI_TEXT', 'delete')):
        v = self.val()
        a, b = self.sel_range()
        return self._edit(v[:a] + v[b:], a, tag)

    def backspace(self, word=False):
        if self.has_selection():
            self.delete_selection()
            return
        if self.caret == 0:
            return
        v = self.val()
        i = self._word_left(v, self.caret) if word else self.caret - 1
        self._edit(v[:i] + v[self.caret:], i, S('UI_TEXT', 'backspace'), not word)

    def delete(self, word=False):
        if self.has_selection():
            self.delete_selection()
            return
        v = self.val()
        if self.caret >= len(v):
            return
        j = self._word_right(v, self.caret) if word else self.caret + 1
        self._edit(v[:self.caret] + v[j:], self.caret, S('UI_TEXT', 'delete'), not word)

    def copy(self):
        if not self.has_selection():
            return
        if not self.frame.can("copy"):
            return self.frame.deny("copying text")
        a, b = self.sel_range()
        if wx.TheClipboard.Open():
            try:
                wx.TheClipboard.SetData(wx.TextDataObject(self.val()[a:b]))
            finally:
                wx.TheClipboard.Close()

    def cut(self):
        if self.has_selection():
            self.frame.guard_edit()
            self.copy()
            self.delete_selection(S('UI_TEXT', 'cut'))

    def can_paste(self):
        if not wx.TheClipboard.Open():
            return False
        try:
            return (wx.TheClipboard.IsSupported(wx.DataFormat(wx.DF_TEXT))
                    or wx.TheClipboard.IsSupported(wx.DataFormat(wx.DF_UNICODETEXT)))
        finally:
            wx.TheClipboard.Close()

    def paste(self):
        data = wx.TextDataObject()
        ok = False
        if wx.TheClipboard.Open():
            try:
                ok = wx.TheClipboard.GetData(data)
            finally:
                wx.TheClipboard.Close()
        if ok and data.GetText():
            self.insert_text(data.GetText(), coalesce=False, tag="Paste")

    def on_key_down(self, evt):
        k = evt.GetKeyCode()
        ctrl = evt.ControlDown() or evt.MetaDown()
        alt = evt.AltDown()
        shift = evt.ShiftDown()
        f = self.frame
        if ctrl and not alt and k in (wx.WXK_ADD, wx.WXK_NUMPAD_ADD):
            f.set_zoom(self.view.zoom + 0.1)
            return
        if ctrl and not alt and k in (wx.WXK_SUBTRACT, wx.WXK_NUMPAD_SUBTRACT):
            f.set_zoom(self.view.zoom - 0.1)
            return
        if ctrl and not alt and k == ord("Z") and shift:
            f.do_redo()
            return
        v = self.val()
        if ctrl and not alt:
            if k == wx.WXK_LEFT:
                self.move_to(self._word_left(v, self.caret), shift)
            elif k == wx.WXK_RIGHT:
                self.move_to(self._word_right(v, self.caret), shift)
            elif k == wx.WXK_HOME:
                self.move_to(0, shift)
            elif k == wx.WXK_END:
                self.move_to(len(v), shift)
            elif k == wx.WXK_BACK:
                self.backspace(word=True)
            elif k == wx.WXK_DELETE:
                self.delete(word=True)
            else:
                evt.Skip()
            return
        if alt:
            evt.Skip()
            return
        if k == wx.WXK_LEFT:
            if self.has_selection() and not shift:
                self.move_to(self.sel_range()[0])
            else:
                self.move_to(self.caret - 1, shift)
        elif k == wx.WXK_RIGHT:
            if self.has_selection() and not shift:
                self.move_to(self.sel_range()[1])
            else:
                self.move_to(self.caret + 1, shift)
        elif k in (wx.WXK_HOME, wx.WXK_UP):
            self.move_to(0, shift)
        elif k in (wx.WXK_END, wx.WXK_DOWN):
            self.move_to(len(v), shift)
        elif k == wx.WXK_BACK:
            self.backspace()
        elif k == wx.WXK_DELETE:
            self.delete()
        elif k in (wx.WXK_RETURN, wx.WXK_NUMPAD_ENTER, wx.WXK_ESCAPE, wx.WXK_TAB):
            self.finish()
        else:
            evt.Skip()

    def on_char(self, evt):
        uc = evt.GetUnicodeKey()
        if uc < 32 or uc == 127 or evt.ControlDown() or evt.AltDown() or evt.MetaDown():
            return
        self.insert_text(chr(uc))


class ScriptView(wx.ScrolledWindow):

    def __init__(self, parent, frame):
        super().__init__(parent, style=wx.VSCROLL | wx.HSCROLL | wx.WANTS_CHARS | wx.NO_BORDER)
        self.frame = frame
        self.SetBackgroundStyle(wx.BG_STYLE_PAINT)
        self.Bind(wx.EVT_ERASE_BACKGROUND, lambda e: None)
        self.SetScrollRate(14, 14)

        self.elements = [sc.Element(sc.SCENE, "")]
        self.caret = (0, 0)
        self.anchor = (0, 0)
        self.typing_style = sc.PLAIN
        self.goal_x = None

        self.layout = sc.Layout()
        self.omitted = []
        self.runs = {}
        self.editable = []
        self.el_to_lines = {}

        self._undo = []
        self._redo = []
        self._version = 0
        self._saved_version = 0
        self._last_undo_tag = ""
        self._last_undo_time = 0.0

        self.tuned_char = None
        self._tuned_els = frozenset()

        self.zoom = 1.0
        self._zoom_base = 1.0
        self.view_mode = DEFAULT_VIEW_MODE
        self.zoom_fit = False
        self._fitting = False
        self.typewriter = False
        self.spell_on = False
        self._spell_cache = {}
        self._spell_typing = None
        self._autocap = None
        self._autocap_timer = wx.Timer(self)
        self._ppi = wx.ScreenDC().GetPPI()[0] or 96
        self._fonts = {}
        self._line_x_cache = {}

        self._caret_on = True
        self.idle_caret = False
        self._blink_timer = wx.Timer(self)
        self._blink_timer.Start(530)
        self._dragging = False
        self._word_drag = None
        self._drag_pending = None
        self._text_drag = False
        self._drop_pos = None
        self._cursor_kind = None
        self._ac = None
        self.margin = MarginEditor(self, frame)
        self._hf_hover = None
        self._note_hits = []
        self._note_hover = None

        self.Bind(wx.EVT_PAINT, self.on_paint)
        self.Bind(wx.EVT_SIZE, self.on_size)
        self.Bind(wx.EVT_LEFT_DOWN, self.on_left_down)
        self.Bind(wx.EVT_LEFT_DCLICK, self.on_left_dclick)
        self.Bind(wx.EVT_RIGHT_DOWN, self.on_right_down)
        self.Bind(wx.EVT_MOTION, self.on_motion)
        self.Bind(wx.EVT_LEFT_UP, self.on_left_up)
        self.Bind(wx.EVT_MOUSE_CAPTURE_LOST, self.on_capture_lost)
        self.Bind(wx.EVT_LEAVE_WINDOW, self.on_leave)
        self.Bind(wx.EVT_MOUSEWHEEL, self.on_wheel)
        self.Bind(wx.EVT_KEY_DOWN, self.on_key_down)
        self.Bind(wx.EVT_CHAR, self.on_char)
        self.Bind(wx.EVT_SET_FOCUS, self.on_focus)
        self.Bind(wx.EVT_KILL_FOCUS, self.on_kill_focus)
        self.Bind(wx.EVT_TIMER, self.on_blink, self._blink_timer)
        self.Bind(wx.EVT_TIMER, self._autocap_expire, self._autocap_timer)
        try:
            self.EnableTouchEvents(wx.TOUCH_ZOOM_GESTURE)
            self.Bind(wx.EVT_GESTURE_ZOOM, self.on_gesture_zoom)
        except Exception:
            pass

        self._rebuild_fonts()
        self.relayout()

    @staticmethod
    def _clone_elements(els):
        return [e.clone() for e in els]

    def set_elements(self, els, reset_undo=True):
        self.margin.reset()
        self._rebuild_fonts()
        self.elements = self._clone_elements(els) if els else [sc.Element(sc.SCENE, "")]
        for e in self.elements:
            if len(e.fmt) != len(e.text):
                e.fmt = []
            if e.kind in sc.CAPS:
                up = e.text.upper()
                if len(up) == len(e.text):
                    e.text = up
        sc.ensure_uids(self.elements)
        sc.settle_revisions(self.elements)
        sc.settle_tags(self.elements)
        self.caret = (0, 0)
        self.anchor = (0, 0)
        self.goal_x = None
        self._ac = None
        if reset_undo:
            self._undo.clear()
            self._redo.clear()
            self._version = 0
            self._saved_version = 0
            self._last_undo_tag = ""
        self.relayout()
        self._sync_typing_style()

    def get_elements(self):
        return self._clone_elements(sc.ensure_uids(self.elements))

    def is_modified(self):
        return self._version != self._saved_version

    def mark_dirty(self):
        if self._version == self._saved_version:
            self._saved_version = -1

    def discard_edits(self):
        self._saved_version = self._version

    def can_undo(self):
        return bool(self._undo)

    def can_redo(self):
        return bool(self._redo)

    @staticmethod
    def _settings_of(meta):
        return {k: copy.deepcopy(v) for k, v in meta.items() if k not in UNDO_SKIP_META}

    def _settings_snapshot(self):
        return self._settings_of(self.frame.meta)

    def _capture(self, tag=""):
        return (self._clone_elements(self.elements), self.caret, self.anchor, self._version,
                self._settings_snapshot(), tag)

    def _flush_sessions(self):
        self.margin.end()
        tv = getattr(self.frame, "title_view", None)
        if tv is not None:
            tv.commit_session()

    def _push_entry(self, entry):
        self._undo.append(entry)
        if len(self._undo) > 200:
            self._undo.pop(0)
        self._redo.clear()
        self._version += 1
        self._last_undo_tag = ""
        self._last_undo_time = time.monotonic()

    def push_override(self, values, tag, was_clean=False):
        settings = self._settings_snapshot()
        settings.update(copy.deepcopy(values))
        entry = (self._clone_elements(self.elements), self.caret, self.anchor, self._version, settings, tag)
        self._push_entry(entry)
        if was_clean and self._saved_version == -1:
            self._saved_version = entry[3]

    @contextlib.contextmanager
    def undoable(self, tag):
        self.frame.guard_edit()
        self._flush_sessions()
        before = self._capture(tag)
        rec = types.SimpleNamespace(elements=False)
        yield rec
        if rec.elements or self._settings_snapshot() != before[4]:
            self._push_entry(before)

    def _push_undo(self, tag="", coalesce=False):
        self.frame.guard_edit()
        self._flush_sessions()
        now = time.monotonic()
        if (coalesce and self._undo and tag == self._last_undo_tag
                and (now - self._last_undo_time) < 1.2):
            self._last_undo_time = now
            self._redo.clear()
            self._version += 1
            return
        self._undo.append(self._capture(tag))
        if len(self._undo) > 200:
            self._undo.pop(0)
        self._redo.clear()
        self._version += 1
        self._last_undo_tag = tag
        self._last_undo_time = now

    def _restore_entry(self, entry, verb):
        els, caret, anchor, ver, settings, tag = entry
        before = self._settings_snapshot()
        changed = settings != before
        if changed:
            meta = self.frame.meta
            for k in [k for k in meta if k not in UNDO_SKIP_META]:
                del meta[k]
            meta.update(copy.deepcopy(settings))
            sc.apply_meta_format(meta, remember=False)
            self._rebuild_fonts()
        self.elements = els
        sc.settle_revisions(self.elements)
        sc.settle_tags(self.elements)
        self.caret = caret
        self.anchor = anchor
        self._version = ver
        self._last_undo_tag = ""
        self.goal_x = None
        self.relayout()
        self._sync_typing_style()
        self.ensure_caret_visible()
        self.frame.history_applied(changed, before, settings, verb, tag)

    def undo(self):
        if self.undo_autocap():
            return True
        self._flush_sessions()
        if not self._undo:
            return False
        entry = self._undo.pop()
        self._redo.append(self._capture(entry[5]))
        self._restore_entry(entry, S('UI_TEXT', 'undo'))
        return True

    def redo(self):
        self._flush_sessions()
        if not self._redo:
            return False
        entry = self._redo.pop()
        self._undo.append(self._capture(entry[5]))
        self._restore_entry(entry, S('UI_TEXT', 'redo'))
        return True

    def _scale(self):
        return (self._ppi / 72.0) * self.zoom

    def _page_metrics(self):
        sc_f = self._scale()
        pw = max(120, int(round(sc.PAGE_W * sc_f)))
        ph = max(160, int(round(sc.PAGE_H * sc_f)))
        gap = max(6, int(round(PAGE_GAP_PT * sc_f))) if self.view_mode in ("page", "side") else 0
        pad = max(8, int(round(DESK_PAD_PT * sc_f)))
        cw_client = self.GetClientSize()[0]
        cols = self._page_cols()
        px = max(pad, (cw_client - (cols * pw + (cols - 1) * gap)) // 2)
        col_px = pw / (sc.PAGE_W / sc.CW)
        row_px = ROW_PT * sc_f
        top_px = TOP_MARGIN_PT * sc_f
        return pw, ph, gap, pad, px, col_px, row_px, top_px

    def _page_cols(self):
        return 2 if self.view_mode == "side" else 1

    def _page_origin(self, pi):
        pw, ph, gap, pad, px0, _c, _r, _t = self._page_metrics()
        cols = self._page_cols()
        return px0 + (pi % cols) * (pw + gap), pad + (pi // cols) * (ph + gap)

    def _page_at(self, vx, vy, clamp=True):
        pw, ph, gap, pad, px0, _c, _r, _t = self._page_metrics()
        cols = self._page_cols()
        n = max(1, len(self.layout.pages))
        row = int((vy - pad) // (ph + gap))
        col = 1 if (cols == 2 and vx >= px0 + pw + gap / 2.0) else 0
        pi = row * cols + col
        if clamp:
            return max(0, min(pi, n - 1))
        return pi if 0 <= pi < len(self.layout.pages) else None

    def set_view_mode(self, mode):
        if mode not in VIEW_MODE_KEYS or mode == self.view_mode:
            return
        self._flush_sessions()
        self.view_mode = mode
        self._line_x_cache.clear()
        self._update_virtual_size()
        self.apply_zoom_fit()
        self.ensure_caret_visible()
        self.Refresh(False)

    def _rebuild_fonts(self):
        face, base_pt = script_font_spec(self.frame)
        self.font_face = face
        pt = base_pt * self.zoom
        self._fonts = {}
        for bold in (False, True):
            for italic in (False, True):
                self._fonts[(bold, italic)] = make_wx_font(face, max(5.0, pt), bold, italic)
        self._fake_bold_italic = not fonts_render_differently(self._fonts[(True, False)], self._fonts[(True, True)])
        self._y_adj = self._baseline_adjust(face, max(5.0, pt))
        sf = wx.Font(self._fonts[(False, False)])
        if hasattr(sf, "SetFractionalPointSize"):
            sf.SetFractionalPointSize(max(4.5, pt * 0.78))
        else:
            sf.SetPointSize(max(4, int(round(pt * 0.78))))
        self._fonts["small"] = sf

    def _baseline_adjust(self, face, pt):
        try:
            ref = bundled_wx_face() or "Courier New"
            if not face or face == ref:
                return 0
            bmp = wx.Bitmap(8, 8, 24)
            dc = wx.MemoryDC(bmp)
            try:
                dc.SetFont(make_wx_font(ref, pt))
                rh, rd_ = dc.GetFullTextExtent("Hg")[1:3]
                ref_asc = rh - rd_
                dc.SetFont(make_wx_font(face, pt))
                th, desc = dc.GetFullTextExtent("Hg")[1:3]
                asc = th - desc
            finally:
                dc.SelectObject(wx.NullBitmap)
            adj = int(round(ref_asc - asc))
            lim = int(pt * 1.2 * self._ppi / 72.0)
            return max(-lim, min(lim, adj))
        except Exception:
            return 0

    def relayout(self):
        if not self.elements:
            self.elements = [sc.Element(sc.SCENE, "")]
        sc.settle_locks(self.elements, self.frame.meta)
        _nums, omitted, runs = sc.analyze(self.elements, sc.omit_thru(self.frame.meta))
        self.omitted = omitted
        self.runs = runs
        self.layout = sc.paginate(self.elements, meta=self.frame.meta, include_empty=True)

        self.editable = []
        self.el_to_lines = {}
        for pi, pg in enumerate(self.layout.pages):
            for li, ln in enumerate(pg):
                if ln.src is not None:
                    self.editable.append((pi, li, ln))
                    self.el_to_lines.setdefault(ln.src, []).append((pi, li, ln))

        self.caret = self._clamp_pos(self.caret)
        self.anchor = self._clamp_pos(self.anchor)
        self.margin.clamp()
        self._line_x_cache.clear()
        self._refresh_tuned()
        self._update_virtual_size()
        self.Refresh(False)

    def _refresh_tuned(self):
        out, name, on = set(), self.tuned_char, False
        if name:
            for i, el in enumerate(self.elements):
                if not el.text.strip():
                    continue
                if el.kind == sc.CHARACTER:
                    on = sc.clean_name(el.text) == name
                    if on:
                        out.add(i)
                elif el.kind in sc.SPEECH:
                    if on:
                        out.add(i)
                else:
                    on = False
        self._tuned_els = frozenset(out)

    def set_tuned_char(self, name):
        self.tuned_char = (name or "").strip().upper() or None
        self._refresh_tuned()
        self.Refresh(False)

    def speaker_at(self, ei):
        while 0 <= ei < len(self.elements):
            el = self.elements[ei]
            if el.kind == sc.CHARACTER:
                return sc.clean_name(el.text) or None
            if el.kind not in sc.SPEECH:
                return None
            ei -= 1
        return None

    def _clamp_pos(self, pos):
        ei, off = pos
        ei = max(0, min(ei, len(self.elements) - 1))
        if self.omitted and self.omitted[ei]:
            for head, r in self.runs.items():
                if head <= ei:
                    ei = head
            return (ei, 0)
        off = max(0, min(off, len(self.elements[ei].text)))
        return (ei, off)

    def _update_virtual_size(self):
        pw, ph, gap, pad, _px, _col, _row, _top = self._page_metrics()
        cols = self._page_cols()
        rows = (max(1, len(self.layout.pages)) + cols - 1) // cols
        vh = pad * 2 + rows * ph + (rows - 1) * gap
        vw = cols * pw + (cols - 1) * gap + pad * 2
        self.SetVirtualSize((vw, vh))

    def set_zoom(self, z, fit=False):
        self.zoom = max(0.2 if fit else 0.5, min(3.0, z))
        self._rebuild_fonts()
        self._line_x_cache.clear()
        self._update_virtual_size()
        self.ensure_caret_visible()
        self.Refresh(False)

    def _desk_width_at(self, z):
        sc_f = (self._ppi / 72.0) * z
        pw = max(120, int(round(sc.PAGE_W * sc_f)))
        gap = max(6, int(round(PAGE_GAP_PT * sc_f))) if self.view_mode in ("page", "side") else 0
        pad = max(8, int(round(DESK_PAD_PT * sc_f)))
        cols = self._page_cols()
        return cols * pw + (cols - 1) * gap + pad * 2

    def fit_zoom_value(self):
        cw = self.GetClientSize()[0]
        if cw <= 0:
            return self.zoom
        lo, hi = 0.2, 3.0
        if self._desk_width_at(lo) > cw:
            return lo
        for _ in range(24):
            mid = (lo + hi) / 2.0
            if self._desk_width_at(mid) <= cw:
                lo = mid
            else:
                hi = mid
        return lo

    def set_zoom_fit(self, on):
        self.zoom_fit = bool(on)
        self.ShowScrollbars(wx.SHOW_SB_NEVER if self.zoom_fit else wx.SHOW_SB_DEFAULT, wx.SHOW_SB_DEFAULT)
        if self.zoom_fit:
            self.apply_zoom_fit(force=True)
        else:
            self.Scroll(-1, -1)
            self._update_virtual_size()
            self.Refresh(False)

    def apply_zoom_fit(self, force=False):
        if not self.zoom_fit or self._fitting:
            return False
        self._fitting = True
        changed = False
        try:
            for _ in range(3):
                z = self.fit_zoom_value()
                if abs(z - self.zoom) < 0.002 and not (force and not changed):
                    break
                self.set_zoom(z, fit=True)
                changed = True
                force = False
            if self.GetViewStart()[0]:
                self.Scroll(0, self.GetViewStart()[1])
        finally:
            self._fitting = False
        if changed:
            cb = getattr(self.frame, "on_fit_zoom_changed", None)
            if cb:
                cb()
        return changed

    def has_selection(self):
        return self.caret != self.anchor

    def sel_bounds(self):
        if self.caret <= self.anchor:
            return self.caret, self.anchor
        return self.anchor, self.caret

    def is_omitted_pos(self, pos=None):
        ei = (pos or self.caret)[0]
        return 0 <= ei < len(self.omitted) and self.omitted[ei]

    def _sync_typing_style(self):
        ei, off = self.caret
        el = self.elements[ei]
        if el.fmt and len(el.fmt) == len(el.text) and len(el.text) > 0:
            probe = max(0, min(off - 1, len(el.text) - 1))
            self.typing_style = tuple(el.fmt[probe])
        else:
            self.typing_style = sc.PLAIN

    def _line_start_x(self, dc, ln, px, col_px):
        return px + ln.col * col_px

    def _char_x_in_line(self, dc, ln, x_start, rel_idx):
        x = self._char_x_raw(dc, ln, x_start, rel_idx)
        if ln.pad and rel_idx > 0:
            dc.SetFont(self._fonts[(False, False)])
            x += ln.pad[min(rel_idx, len(ln.text))] * dc.GetTextExtent(" ")[0]
        return x

    def _char_x_raw(self, dc, ln, x_start, rel_idx):
        if rel_idx <= 0:
            return x_start
        txt = ln.text
        rel_idx = min(rel_idx, len(txt))
        if not ln.fmt:
            dc.SetFont(self._fonts[(ln.bold, False)])
            return x_start + dc.GetTextExtent(txt[:rel_idx])[0]
        x = x_start
        i = 0
        while i < rel_idx:
            fl = ln.fmt[i][0] if i < len(ln.fmt) else 0
            bold = ln.bold or bool(fl & 1)
            italic = bool(fl & 2)
            j = i + 1
            while j < rel_idx:
                fl2 = ln.fmt[j][0] if j < len(ln.fmt) else 0
                if (ln.bold or bool(fl2 & 1)) != bold or bool(fl2 & 2) != italic:
                    break
                j += 1
            dc.SetFont(self._fonts[(bold, italic)])
            x += dc.GetTextExtent(txt[i:j])[0]
            i = j
        return x

    def _line_tag_cols(self, ln):
        meta = self.frame.meta
        if ln.src is None or ln.omit or ln.is_more or ln.is_contd or not sc.tags_shown(meta):
            return None
        if not (0 <= ln.src < len(self.elements)):
            return None
        el = self.elements[ln.src]
        if not el.tags:
            return None
        cols = sc.tag_colors(meta)
        out, found = [None] * len(ln.text), False
        lo, hi = ln.pre, ln.pre + (ln.c1 - ln.c0)
        for a, z, t in el.tags:
            col = cols.get(t)
            if not col:
                continue
            for k in range(max(lo, a - ln.c0 + ln.pre), min(hi, z - ln.c0 + ln.pre, len(ln.text))):
                out[k] = col
                found = True
        return out if found else None

    def _draw_line_text(self, dc, ln, x_start, ly, ly_i, row_px, row_h_i, base_col, override=None):
        ly_box = ly_i
        ly_i = ly_i + getattr(self, "_y_adj", 0)
        xi = int(round(x_start))
        fmt = sc.revised_fmt(ln)
        has_fmt = len(fmt) == len(ln.text)
        pad = ln.pad
        tgc = self._line_tag_cols(ln) if override is None else None
        if not has_fmt and not pad and not tgc:
            dc.SetFont(self._fonts[(ln.bold, False)])
            dc.SetTextForeground(override or base_col)
            dc.DrawText(ln.text, xi, ly_i)
            return
        sp_w = 0
        if pad:
            dc.SetFont(self._fonts[(False, False)])
            sp_w = dc.GetTextExtent(" ")[0]
        x_adv, idx, n_txt = x_start, 0, len(ln.text)
        while idx < n_txt:
            st = tuple(fmt[idx]) if has_fmt else sc.PLAIN
            pv = pad[idx] if pad else 0
            tg = tgc[idx] if tgc else None
            j = idx + 1
            while j < n_txt and (tuple(fmt[j]) if has_fmt else sc.PLAIN) == st and (not pad or pad[j] == pv) \
                    and (not tgc or tgc[j] == tg):
                j += 1
            x_cur = x_adv + pv * sp_w
            flags, fg_hex, bg_hex = st
            bold = ln.bold or bool(flags & 1)
            italic = bool(flags & 2)
            fake_bi = bold and italic and getattr(self, "_fake_bold_italic", False)
            dc.SetFont(self._fonts[(False, True) if fake_bi else (bold, italic)])
            seg = ln.text[idx:j]
            seg_w = dc.GetTextExtent(seg)[0]
            if bg_hex and override is None:
                dc.SetPen(wx.TRANSPARENT_PEN)
                dc.SetBrush(wx.Brush(wx.Colour(bg_hex)))
                dc.DrawRectangle(int(round(x_cur)), ly_box, max(1, int(round(seg_w))), row_h_i)
            if tg:
                tcol = wx.Colour(tg)
                if not bg_hex:
                    dc.SetPen(wx.TRANSPARENT_PEN)
                    dc.SetBrush(wx.Brush(tcol))
                    dc.DrawRectangle(int(round(x_cur)), ly_box, max(1, int(round(seg_w))), row_h_i)
                dc.SetPen(wx.Pen(wx.Colour(int(tcol.Red() * .55), int(tcol.Green() * .55), int(tcol.Blue() * .55)),
                                 max(1, int(round(self.zoom)))))
                uy = ly_box + row_h_i - 1
                dc.DrawLine(int(round(x_cur)), uy, int(round(x_cur + seg_w)), uy)
            txt_col = override or (wx.Colour(fg_hex) if fg_hex else base_col)
            dc.SetTextForeground(txt_col)
            dc.DrawText(seg, int(round(x_cur)), ly_i)
            if fake_bi:
                dc.DrawText(seg, int(round(x_cur)) + max(1, int(round(self.zoom * 0.7))), ly_i)
            if flags & 4:
                _tw, _th, _desc, _ext = dc.GetFullTextExtent("Hg")
                uy = int(round(ly_i + _th - _desc + 1.6 * row_px / ROW_PT))
                dc.SetPen(wx.Pen(txt_col, max(1, int(round(self.zoom)))))
                dc.DrawLine(int(round(x_cur)), uy, int(round(x_cur + seg_w)), uy)
            if flags & sc.STRIKE:
                sy = int(round(ly + row_px * 0.55))
                dc.SetPen(wx.Pen(txt_col, max(1, int(round(self.zoom)))))
                dc.DrawLine(int(round(x_cur)), sy, int(round(x_cur + seg_w)), sy)
            x_adv += seg_w
            idx = j

    def _find_caret_line(self, pos):
        ei, off = pos
        lines = self.el_to_lines.get(ei)
        if not lines:
            return None
        if len(lines) == 1:
            pi, li, ln = lines[0]
            return pi, li, ln, max(0, min(off - ln.c0 + ln.pre, len(ln.text)))
        for pi, li, ln in lines[:-1]:
            if ln.c0 <= off < ln.c1:
                return pi, li, ln, off - ln.c0 + ln.pre
        pi, li, ln = lines[-1]
        return pi, li, ln, max(0, min(off - ln.c0 + ln.pre, len(ln.text)))

    def caret_rect_virt(self, pos=None):
        pos = pos or self.caret
        res = self._find_caret_line(pos)
        pw, ph, gap, pad, px, col_px, row_px, top_px = self._page_metrics()
        if res is None:
            return int(px + 15 * col_px), int(pad + top_px), max(8, int(row_px)), 0
        pi, _li, ln, rel = res
        px, page_y = self._page_origin(pi)
        dc = wx.ClientDC(self)
        x_start = self._line_start_x(dc, ln, px, col_px)
        cx = self._char_x_in_line(dc, ln, x_start, 0 if ln.omit else rel)
        cy = page_y + top_px + ln.row * row_px
        return int(round(cx)), int(round(cy)), max(8, int(round(row_px))), pi

    def caret_screen_point(self):
        vx, vy, lh, _pi = self.caret_rect_virt()
        sx, sy = self.CalcScrolledPosition(vx, vy + lh)
        return self.ClientToScreen(wx.Point(sx, sy)), lh

    def ensure_caret_visible(self):
        vx, vy, lh, _pi = self.caret_rect_virt()
        ux, uy = self.GetScrollPixelsPerUnit()
        ox, oy = self.GetViewStart()
        scroll_x, scroll_y = ox * ux, oy * uy
        cw, ch = self.GetClientSize()

        new_x, new_y = scroll_x, scroll_y
        margin_y = max(lh * 2, 24)
        if self.typewriter:
            new_y = max(0, vy + lh // 2 - ch // 2)
        elif vy < scroll_y + margin_y:
            new_y = max(0, vy - margin_y)
        elif vy + lh + margin_y > scroll_y + ch:
            new_y = max(0, vy + lh + margin_y - ch)

        if vx < scroll_x + 20:
            new_x = max(0, vx - 40)
        elif vx + 20 > scroll_x + cw:
            new_x = max(0, vx + 40 - cw)

        if new_x != scroll_x or new_y != scroll_y:
            self.Scroll(int(new_x // ux), int(new_y // uy))

    def _hit_test(self, client_x, client_y):
        vx, vy = self.CalcUnscrolledPosition(client_x, client_y)
        pw, ph, gap, pad, px, col_px, row_px, top_px = self._page_metrics()
        n_pages = max(1, len(self.layout.pages))

        pi = self._page_at(vx, vy)
        px, page_y = self._page_origin(pi)
        rel_row = (vy - (page_y + top_px)) / row_px

        pg_lines = [(idx, ln) for idx, ln in enumerate(self.layout.pages[pi]) if ln.src is not None]
        if not pg_lines:
            if not self.editable:
                return (0, 0)
            if pi == 0:
                return (self.editable[0][2].src, 0)
            for epi, _eli, eln in reversed(self.editable):
                if epi <= pi:
                    return (eln.src, eln.c1)
            return (self.editable[0][2].src, 0)

        dmin = min(abs((ln.row + 0.5) - rel_row) for _i, ln in pg_lines)
        cands = [ln for _i, ln in pg_lines if abs((ln.row + 0.5) - rel_row) <= dmin + 1e-6]
        if len(cands) > 1:
            dc0 = wx.ClientDC(self)

            def hdist(ln):
                x0 = self._line_start_x(dc0, ln, px, col_px)
                x1 = self._char_x_in_line(dc0, ln, x0, len(ln.text))
                return 0 if x0 <= vx <= x1 else min(abs(vx - x0), abs(vx - x1))
            best_ln = min(cands, key=hdist)
        else:
            best_ln = cands[0]
        if best_ln.omit:
            return (best_ln.src, 0)

        dc = wx.ClientDC(self)
        x_start = self._line_start_x(dc, best_ln, px, col_px)
        txt = best_ln.text
        if vx <= x_start:
            return (best_ln.src, best_ln.c0)

        prev_x = x_start
        for k in range(1, len(txt) + 1):
            kx = self._char_x_in_line(dc, best_ln, x_start, k)
            if vx < (prev_x + kx) * 0.5:
                return (best_ln.src, best_ln.off_at(k - 1))
            prev_x = kx

        lines_of_el = self.el_to_lines.get(best_ln.src, [])
        is_last = bool(lines_of_el) and lines_of_el[-1][2] is best_ln
        if not is_last and txt.endswith(" ") and len(txt) > 0:
            return (best_ln.src, best_ln.c1 - 1)
        return (best_ln.src, best_ln.c1)

    def _margin_zone_at(self, cx, cy):
        vx, vy = self.CalcUnscrolledPosition(cx, cy)
        pw, ph, gap, pad, px, col_px, _row, _top = self._page_metrics()
        if self.view_mode == "normal":
            return None
        pi = self._page_at(vx, vy, clamp=False)
        if pi is None:
            return None
        px, py = self._page_origin(pi)
        if not (py <= vy <= py + ph):
            return None
        if not (px + (sc.PAGE_LEFT - 5) * col_px <= vx <= px + (sc.PAGE_RIGHT - 4) * col_px):
            return None
        rel = (vy - py) / self._scale()
        if HEADER_TOP_PT - 6 <= rel <= HEADER_TOP_PT + 12:
            return pi, "header"
        if (sc.PAGE_H - 45.0) - 6 <= rel <= (sc.PAGE_H - 45.0) + 15:
            return pi, "footer"
        return None

    def _margin_extra(self, pi):
        pages = self.layout.pages
        return (max(1, len(pages)), (sc.page_rev(pages[pi]) if 0 <= pi < len(pages) else 0),
                sc.page_number(self.frame.meta, pi + 1, self.layout))

    def _margin_bounds(self, field, pi, px, col_px, dc):
        x0 = px + sc.PAGE_LEFT * col_px
        full = px + sc.PAGE_RIGHT * col_px
        x1 = full
        if field == "header" and sc.show_page_no(self.frame.meta, pi + 1):
            pstr = f"{sc.page_number(self.frame.meta, pi + 1, self.layout)}."
            x1 = full - dc.GetTextExtent(pstr)[0] - 2 * col_px
        return x0, x1, (x0 + full) / 2.0

    def _margin_offset_at(self, field, pi, vx, raw=False):
        _pw, _ph, _gap, _pad, _px0, col_px, _row, _top = self._page_metrics()
        px = self._page_origin(pi)[0]
        tpl = self.frame.meta.get(field) or ""
        dc = wx.ClientDC(self)
        dc.SetFont(self._fonts[(False, False)])
        bx0, bx1, bxc = self._margin_bounds(field, pi, px, col_px, dc)
        fmt = (lambda t: t) if raw else (lambda t: sc.format_margin_text(t, pi + 1, self.frame.meta,
                                                                          *self._margin_extra(pi)))
        origins = [o[0] for o in sc.margin_place(fmt(tpl), bx0, bx1, lambda t: dc.GetTextExtent(t)[0], bxc)]
        best, best_d = 0, None
        for k in range(len(tpl) + 1):
            pre = tpl[:k]
            z = min(2, pre.count("\t"))
            part = sc.margin_zones(fmt(pre))[z]
            d = abs(vx - (origins[z] + dc.GetTextExtent(part)[0]))
            if best_d is None or d < best_d:
                best, best_d = k, d
        return best

    def _margin_click(self, zone, pt, shift=False, word=False):
        pi, field = zone
        m = self.margin
        same = m.active and m.field == field and m.page == pi
        vx = self.CalcUnscrolledPosition(pt.x, pt.y)[0]
        off = self._margin_offset_at(field, pi, vx, raw=same)
        if same:
            m.caret = max(0, min(off, len(m.val())))
            if not shift:
                m.anchor = m.caret
            self._reset_blink()
        else:
            m.begin(field, pi, off)
        if word:
            m.select_word()
        self._ac = None
        self.goal_x = None
        self.Refresh(False)
        self.frame.sync_ui()

    def _draw_av_table(self, dc, px, py, top_px, col_px, row_px, rows, page_bg, fg):
        l, m, r = (int(round(px + e * col_px)) for e in sc.av_edges())
        ink = blend(page_bg, fg, 0.85)
        shade = blend(page_bg, fg, 0.10)
        for t, b, head in sc.av_grid(rows):
            yt = int(round(py + top_px + t * row_px))
            yb = int(round(py + top_px + b * row_px))
            if head:
                dc.SetPen(wx.TRANSPARENT_PEN)
                dc.SetBrush(wx.Brush(shade))
                dc.DrawRectangle(l, yt, r - l, yb - yt)
            dc.SetPen(wx.Pen(ink, 1))
            dc.SetBrush(wx.TRANSPARENT_BRUSH)
            dc.DrawRectangle(l, yt, r - l, yb - yt)
            dc.DrawLine(m, yt, m, yb)
            if head:
                dc.SetFont(self._fonts[(True, False)])
                dc.SetTextForeground(ink)
                for x0, x1, title in ((l, m, sc.AV_TITLES[0]), (m, r, sc.AV_TITLES[1])):
                    tw, th = dc.GetTextExtent(title)
                    dc.DrawText(title, int(x0 + (x1 - x0 - tw) / 2), int(yt + (yb - yt - th) / 2))

    def _draw_margin(self, dc, field, pi, px, y, col_px, row_px, faint, fg, page_bg, sel_bg):
        m = self.margin
        tpl = self.frame.meta.get(field) or ""
        x, y = int(round(px + sc.PAGE_LEFT * col_px)), int(round(y))
        row_h = int(round(row_px)) + 1
        editing = m.active and m.field == field and m.page == pi
        hovered = self._hf_hover == (pi, field)
        dc.SetFont(self._fonts[(False, False)])
        bx0, bx1, bxc = self._margin_bounds(field, pi, px, col_px, dc)
        meas = lambda t: dc.GetTextExtent(t)[0]
        if editing or hovered:
            dc.SetBrush(wx.TRANSPARENT_BRUSH)
            dc.SetPen(wx.Pen(blend(page_bg, fg, 0.55 if editing else 0.28), 1,
                             wx.PENSTYLE_SOLID if editing else wx.PENSTYLE_DOT))
            dc.DrawRectangle(x - 4, y - 2, int(round((sc.PAGE_RIGHT - sc.PAGE_LEFT) * col_px)) + 8, row_h + 3)
        if editing:
            places = sc.margin_place(tpl, bx0, bx1, meas, bxc)
            zparts = [p[1] for p in places]
            zstart = m._starts(zparts)
            if m.has_selection():
                a, b = m.sel_range()
                dc.SetPen(wx.TRANSPARENT_PEN)
                dc.SetBrush(wx.Brush(sel_bg))
                for z in range(3):
                    za, zb = max(a, zstart[z]), min(b, zstart[z] + len(zparts[z]))
                    if za < zb:
                        xa = places[z][0] + meas(zparts[z][:za - zstart[z]])
                        xb = places[z][0] + meas(zparts[z][:zb - zstart[z]])
                        dc.DrawRectangle(int(round(xa)), y, max(2, int(round(xb - xa))), row_h)
            dc.SetTextForeground(fg)
            for (zx, zt) in places:
                if zt:
                    dc.DrawText(zt, int(round(zx)), y)
            if self._caret_on and self.HasFocus():
                cz = m.zone_at()
                cx = int(round(places[cz][0] + meas(zparts[cz][:m.caret - zstart[cz]])))
                dc.SetPen(wx.Pen(fg, max(1, int(round(1.5 * self.zoom)))))
                dc.DrawLine(cx, y + 1, cx, y + row_h - 2)
        elif tpl:
            dc.SetTextForeground(faint)
            shown = sc.format_margin_text(tpl, pi + 1, self.frame.meta, *self._margin_extra(pi))
            for (zx, zt) in sc.margin_place(shown, bx0, bx1, meas, bxc):
                if zt.strip():
                    dc.DrawText(zt.strip(), int(round(zx)), y)
        elif hovered:
            dc.SetTextForeground(faint)
            dc.DrawText(S('UI_TEXT', 'click_to_add_a_page') + field, x, y)
        dc.SetTextForeground(faint)

    def on_leave(self, evt):
        if self._hf_hover is not None:
            self._hf_hover = None
            self.Refresh(False)
        evt.Skip()

    def _page_bg_colour(self, page_rev):
        base = self.frame._tc("page_bg")
        if page_rev > 0:
            return blend(base, wx.Colour(sc.rev_tint(page_rev)), 1.0)
        return base

    def on_paint(self, evt):
        dc = wx.AutoBufferedPaintDC(self)
        ox, oy = self.GetViewStart()
        ux, uy = self.GetScrollPixelsPerUnit()
        scroll_x, scroll_y = ox * ux, oy * uy
        dc.SetDeviceOrigin(-scroll_x, -scroll_y)

        cw, ch = self.GetClientSize()
        desk = self.frame._tc("desk_bg")
        fg_default = self.frame._tc("page_fg")
        shadow_col = blend(desk, wx.BLACK, 0.28)
        border_col = blend(desk, fg_default, 0.25)

        dc.SetBackground(wx.Brush(desk))
        dc.Clear()

        pw, ph, gap, pad, px, col_px, row_px, top_px = self._page_metrics()
        left_on, right_on = sc.number_sides(self.frame.meta)
        star_col = sc.rev_star_col(self.frame.meta)
        sc_f = self._scale()
        header_y = HEADER_TOP_PT * sc_f
        rev_tag_y = (HEADER_TOP_PT + 12.0) * sc_f
        footer_y = (sc.PAGE_H - 45.0) * sc_f
        shadow_off = max(2, int(round(4 * self.zoom)))

        has_sel = self.has_selection()
        sel_s, sel_e = self.sel_bounds() if has_sel else ((0, 0), (0, 0))
        sel_bg = wx.Colour(180, 213, 255)
        sel_fg = wx.BLACK
        tuned = self._tuned_els
        wm = sc.watermark_settings(self.frame.meta.get("watermark"))

        caret_res = self._find_caret_line(self.caret)
        self.frame.ruler_sync(scroll_x, self._page_origin(caret_res[0])[0] if caret_res else px,
                              col_px, caret_res)
        mode = self.view_mode
        chrome = mode != "normal"
        spell_on = self.spell_on and self.frame.speller.available
        self._note_hits = []
        show_notes = getattr(self.frame, "note_marks", True)

        for pi, pg in enumerate(self.layout.pages):
            px, py = self._page_origin(pi)
            if py + ph < scroll_y - 20 or py > scroll_y + ch + 20:
                continue

            page_rev = max([ln.rev for ln in pg] or [0])
            page_bg = self._page_bg_colour(page_rev)
            faint = blend(page_bg, fg_default, 0.45)

            dc.SetPen(wx.TRANSPARENT_PEN)
            if mode in ("page", "side"):
                dc.SetBrush(wx.Brush(shadow_col))
                dc.DrawRectangle(px + shadow_off, py + shadow_off, pw, ph)
            if mode == "normal":
                dc.SetBrush(wx.Brush(page_bg))
                dc.DrawRectangle(px, py, pw, ph + 1)
                if pi > 0:
                    dc.SetPen(wx.Pen(blend(page_bg, fg_default, 0.35), 1, wx.PENSTYLE_SHORT_DASH))
                    dc.DrawLine(px, py, px + pw, py)
                    dc.SetFont(self._fonts["small"])
                    dc.SetTextForeground(blend(page_bg, fg_default, 0.5))
                    dc.DrawText(f"Page {sc.page_number(self.frame.meta, pi + 1, self.layout)}", px + 4, py + 2)
            else:
                dc.SetPen(wx.Pen(border_col))
                dc.SetBrush(wx.Brush(page_bg))
                dc.DrawRectangle(px, py, pw, ph + (1 if mode == "continuous" else 0))

            dc.SetClippingRegion(px + 1, py + 1, pw - 2, ph - 2)
            dc.SetBackgroundMode(wx.BRUSHSTYLE_TRANSPARENT)

            self._draw_watermark(dc, wm, "behind", pi, px, py, pw, ph, sc_f)

            dc.SetFont(self._fonts[(False, False)])
            dc.SetTextForeground(faint)
            if chrome and sc.show_page_no(self.frame.meta, pi + 1):
                pstr = f"{sc.page_number(self.frame.meta, pi + 1, self.layout)}."
                pw_txt = dc.GetTextExtent(pstr)[0]
                dc.DrawText(pstr, int(round(px + sc.PAGE_RIGHT * col_px - pw_txt)), int(round(py + header_y)))
            if chrome:
                self._draw_margin(dc, "header", pi, px, py + header_y, col_px, row_px,
                                  faint, fg_default, page_bg, sel_bg)
            if page_rev and chrome:
                dc.SetFont(self._fonts["small"])
                tag = f"{sc.rev_name(page_rev)} Revisions"
                dc.DrawText(tag, int(round(px + sc.PAGE_LEFT * col_px)), int(round(py + rev_tag_y)))

            if chrome:
                self._draw_margin(dc, "footer", pi, px, py + footer_y, col_px, row_px,
                                  faint, fg_default, page_bg, sel_bg)

            if getattr(self.layout, "av", False) and pi < len(self.layout.tables):
                self._draw_av_table(dc, px, py, top_px, col_px, row_px, self.layout.tables[pi],
                                    page_bg, fg_default)

            for li, ln in enumerate(pg):
                ly = py + top_px + ln.row * row_px
                ly_i = int(round(ly))
                row_h_i = max(1, int(round(row_px)) + 1)
                x_start = self._line_start_x(dc, ln, px, col_px)


                if ln.src is not None and ln.sub == 0 and not ln.omit and self.elements[ln.src].kind == sc.IMAGE:
                    self._draw_image(dc, self.elements[ln.src], ln.src, px, ly_i, sc_f,
                                     self.caret[0] == ln.src or (has_sel and sel_s[0] <= ln.src < sel_e[0]))

                if tuned and ln.src in tuned and ln.text and not ln.omit:
                    is_cue = self.elements[ln.src].kind == sc.CHARACTER
                    tx1 = self._char_x_in_line(dc, ln, x_start, len(ln.text))
                    dc.SetPen(wx.TRANSPARENT_PEN)
                    dc.SetBrush(wx.Brush(blend(page_bg, wx.Colour(255, 190, 0), 0.50 if is_cue else 0.26)))
                    dc.DrawRectangle(int(round(x_start)) - 2, ly_i, max(2, int(round(tx1 - x_start))) + 4, row_h_i)

                sel_k0 = sel_k1 = None
                if has_sel and ln.src is not None:
                    if ln.omit:
                        if sel_s <= (ln.src, 0) < sel_e:
                            sel_k0, sel_k1 = 0, len(ln.text)
                    else:
                        if sel_s[0] <= ln.src <= sel_e[0]:
                            a = 0 if ln.src > sel_s[0] else sel_s[1]
                            b = len(self.elements[ln.src].text) if ln.src < sel_e[0] else sel_e[1]
                            k0 = max(0, a - ln.c0 + ln.pre) if ln.src == sel_s[0] else 0
                            k1 = min(len(ln.text), b - ln.c0 + ln.pre) if ln.src == sel_e[0] else len(ln.text)
                            if k1 > k0 or (ln.text == "" and sel_s[0] <= ln.src < sel_e[0]):
                                sel_k0, sel_k1 = k0, k1
                                sx0 = self._char_x_in_line(dc, ln, x_start, k0)
                                sx1 = (sx0 + col_px) if k1 == k0 else self._char_x_in_line(dc, ln, x_start, k1)
                                dc.SetPen(wx.TRANSPARENT_PEN)
                                dc.SetBrush(wx.Brush(sel_bg))
                                dc.DrawRectangle(int(round(sx0)), ly_i, max(2, int(round(sx1 - sx0))), row_h_i)
                if sel_k0 is not None and ln.omit:
                    sx0 = x_start
                    sx1 = self._char_x_in_line(dc, ln, x_start, len(ln.text))
                    dc.SetPen(wx.TRANSPARENT_PEN)
                    dc.SetBrush(wx.Brush(sel_bg))
                    dc.DrawRectangle(int(round(sx0)), ly_i, max(2, int(round(sx1 - sx0))), row_h_i)

                if ln.text:
                    base_col = faint if (ln.src is None or ln.is_more or ln.is_contd) else fg_default
                    if sel_k0 is None or sel_k1 <= sel_k0:
                        self._draw_line_text(dc, ln, x_start, ly, ly_i, row_px, row_h_i, base_col)
                    elif sel_k0 <= 0 and sel_k1 >= len(ln.text):
                        self._draw_line_text(dc, ln, x_start, ly, ly_i, row_px, row_h_i, base_col, sel_fg)
                    else:
                        xi = int(round(x_start))
                        sx0 = int(round(self._char_x_in_line(dc, ln, x_start, sel_k0)))
                        sx1 = int(round(self._char_x_in_line(dc, ln, x_start, sel_k1)))
                        cy0, chh = ly_i - 4, row_h_i + 10
                        for cx0, cx1, col in ((xi - 400, sx0, None), (sx0, sx1, sel_fg), (sx1, sx1 + 4000, None)):
                            if cx1 <= cx0:
                                continue
                            dc.DestroyClippingRegion()
                            dc.SetClippingRegion(max(cx0, px + 1), max(cy0, py + 1),
                                                 max(1, min(cx1, px + pw - 1) - max(cx0, px + 1)),
                                                 max(1, min(cy0 + chh, py + ph - 1) - max(cy0, py + 1)))
                            self._draw_line_text(dc, ln, x_start, ly, ly_i, row_px, row_h_i, base_col, col)
                        dc.DestroyClippingRegion()
                        dc.SetClippingRegion(px + 1, py + 1, pw - 2, ph - 2)

                if (spell_on and ln.src is not None and ln.text and not ln.omit and not ln.is_more
                        and not ln.is_contd and self.elements[ln.src].kind not in sc.CAPS):
                    self._draw_squiggles(dc, ln, x_start, ly_i, row_h_i)

                if self._autocap and ln.src is not None and ln.text and not ln.omit:
                    self._draw_autocap_mark(dc, ln, x_start, ly_i, row_h_i)

                if (ln.src is not None and ln.src in self.layout.auto_contd
                        and ln.sub == 0 and not ln.omit):
                    dc.SetFont(self._fonts[(False, False)])
                    dc.SetTextForeground(faint)
                    pass

                if ln.num is not None:
                    dc.SetFont(self._fonts[(False, False)])
                    dc.SetTextForeground(fg_default)
                    if left_on:
                        nw = dc.GetTextExtent(ln.num)[0]
                        dc.DrawText(ln.num, int(round(px + (sc.PAGE_LEFT - 2) * col_px - nw)), ly_i + getattr(self, "_y_adj", 0))
                    if right_on:
                        dc.DrawText(ln.num, int(round(px + (sc.PAGE_RIGHT + 1) * col_px)), ly_i + getattr(self, "_y_adj", 0))

                if ln.rev:
                    dc.SetFont(self._fonts[(False, False)])
                    dc.SetTextForeground(wx.Colour(sc.rev_ink(ln.rev)))
                    dc.DrawText("*", int(round(px + star_col * col_px)), ly_i + getattr(self, "_y_adj", 0))

                if (show_notes and ln.src is not None and ln.sub == 0 and not ln.omit
                        and self.elements[ln.src].note.strip()):
                    mw = max(7, int(round(2.3 * col_px)))
                    mh = max(7, int(round(row_px * 0.8)))
                    mx = int(round(px + (sc.PAGE_RIGHT + 6.8) * col_px))
                    my = ly_i + max(0, (int(round(row_px)) - mh) // 2)
                    dc.SetPen(wx.Pen(wx.Colour(168, 128, 0)))
                    dc.SetBrush(wx.Brush(wx.Colour(255, 214, 64)))
                    dc.DrawRoundedRectangle(mx, my, mw, mh, 2)
                    dc.SetPen(wx.Pen(wx.Colour(120, 90, 0)))
                    for fy in (0.32, 0.55, 0.78):
                        yy = my + int(mh * fy)
                        dc.DrawLine(mx + 2, yy, mx + mw - 2 - (3 if fy > 0.7 else 0), yy)
                    self._note_hits.append((mx, my, mx + mw, my + mh, ln.src))

            self._draw_watermark(dc, wm, "over", pi, px, py, pw, ph, sc_f)

            _focus = self.HasFocus()
            if ((self._caret_on and _focus) or (self.idle_caret and not _focus)) and caret_res is not None and caret_res[0] == pi:
                _cpi, _cli, cln, crel = caret_res
                cx = self._char_x_in_line(dc, cln, self._line_start_x(dc, cln, px, col_px),
                                          0 if cln.omit else crel)
                cy = py + top_px + cln.row * row_px
                dc.SetPen(wx.Pen(fg_default if _focus else wx.Colour(128, 128, 128), max(1, int(round(1.5 * self.zoom)))))
                dc.DrawLine(int(round(cx)), int(round(cy + 1)),
                            int(round(cx)), int(round(cy + row_px - 1)))

            if self._text_drag and self._drop_pos is not None:
                drop_res = self._find_caret_line(self._drop_pos)
                if drop_res is not None and drop_res[0] == pi:
                    _dpi, _dli, dln, drel = drop_res
                    dx = self._char_x_in_line(dc, dln, self._line_start_x(dc, dln, px, col_px),
                                              0 if dln.omit else drel)
                    dy = py + top_px + dln.row * row_px
                    dc.SetPen(wx.Pen(fg_default, max(2, int(round(2.5 * self.zoom))), wx.PENSTYLE_SHORT_DASH))
                    dc.DrawLine(int(round(dx)), int(round(dy + 1)),
                                int(round(dx)), int(round(dy + row_px - 1)))

            dc.DestroyClippingRegion()

    def _watermark_bitmap(self, wm, pw, ph, sc_f):
        key = (tuple(sorted(wm.items())), pw, ph, round(sc_f, 4), self.font_face)
        cache = getattr(self, "_wm_cache", None)
        if cache is not None and cache[0] == key:
            return cache[1]
        bmp = None
        try:
            bmp = wx.Bitmap.FromRGBA(pw, ph, 0, 0, 0, 0)
            mdc = wx.MemoryDC(bmp)
            gc = wx.GraphicsContext.Create(mdc)
            if gc is not None:
                text, ang = wm["text"], math.radians(wm["angle"])
                if wm.get("font") is None:
                    font = wx.Font(self._fonts[(bool(wm["bold"]), False)])
                else:
                    font = make_wx_font(script_font_spec(self.frame, wm["font"])[0], 12.0, bool(wm["bold"]), False)

                def set_px(px):
                    font.SetPixelSize(wx.Size(0, max(2, int(round(px)))))
                    gc.SetFont(font, wx.Colour(0, 0, 0))

                size = wm["size"]
                if not size:
                    set_px(100)
                    unit = max(0.01, gc.GetTextExtent(text)[0] / 100.0)
                    c, sn = abs(math.cos(ang)), abs(math.sin(ang))
                    run = min(sc.PAGE_W / c if c > 1e-6 else 1e9, sc.PAGE_H / sn if sn > 1e-6 else 1e9)
                    size = max(14.0, min(0.78 * run / unit, 0.3 * sc.PAGE_W))
                col = wx.Colour(wm["color"])
                font.SetPixelSize(wx.Size(0, max(2, int(round(size * sc_f)))))
                gc.SetFont(font, wx.Colour(col.Red(), col.Green(), col.Blue(),
                                           int(round(wm["opacity"] * 255))))
                tw, th = gc.GetTextExtent(text)[:2]
                gc.Translate(pw / 2.0, ph / 2.0)
                gc.Rotate(-ang)
                gc.DrawText(text, -tw / 2.0, -th / 2.0)
            del gc
            mdc.SelectObject(wx.NullBitmap)
        except Exception:
            bmp = None
        self._wm_cache = (key, bmp)
        return bmp

    def _draw_watermark(self, dc, wm, layer, pi, px, py, pw, ph, sc_f):
        if not wm or wm["layer"] != layer:
            return
        if wm["pages"] == "first" and pi != 0:
            return
        bmp = self._watermark_bitmap(wm, pw, ph, sc_f)
        if bmp is not None:
            dc.DrawBitmap(bmp, int(px), int(py), True)

    def _draw_image(self, dc, el, ei, px, ly_i, sc_f, chosen):
        x_pt, w_pt, h_pt, _rows = sc.image_box(el)
        x, w, h = int(round(px + x_pt * sc_f)), max(2, int(round(w_pt * sc_f))), max(2, int(round(h_pt * sc_f)))
        key = (el.img or {}).get("id")
        rec = (self.frame.meta.get("images") or {}).get(key)
        bmp = image_bitmap(rec, key, w, h) if rec else None
        if bmp:
            dc.DrawBitmap(bmp, x, ly_i, True)
        else:
            dc.SetPen(wx.Pen(wx.Colour(150, 150, 150), 1, wx.PENSTYLE_SHORT_DASH))
            dc.SetBrush(wx.TRANSPARENT_BRUSH)
            dc.DrawRectangle(x, ly_i, w, h)
            dc.SetTextForeground(wx.Colour(150, 150, 150))
            dc.DrawText(S('UI_TEXT', 'picture_missing'), x + 4, ly_i + 4)
        if chosen:
            dc.SetPen(wx.Pen(wx.Colour(0, 120, 215), 2))
            dc.SetBrush(wx.TRANSPARENT_BRUSH)
            dc.DrawRectangle(x - 1, ly_i - 1, w + 2, h + 2)

    def on_size(self, evt):
        evt.Skip()
        self._update_virtual_size()
        self.apply_zoom_fit()
        self.Refresh(False)

    def on_focus(self, evt):
        evt.Skip()
        self.idle_caret = False
        self._caret_on = True
        self.Refresh(False)

    def on_kill_focus(self, evt):
        evt.Skip()
        self._caret_on = False
        self.Refresh(False)

    def on_blink(self, evt):
        if self.HasFocus():
            self._caret_on = not self._caret_on
            self.Refresh(False)

    def _reset_blink(self):
        self._caret_on = True
        self._blink_timer.Start(530)

    def _text_under(self, client_x, client_y):
        vx, vy = self.CalcUnscrolledPosition(client_x, client_y)
        pw, ph, gap, pad, px, col_px, row_px, top_px = self._page_metrics()
        n_pages = len(self.layout.pages)
        if n_pages == 0:
            return False
        pi = self._page_at(vx, vy, clamp=False)
        if pi is None:
            return False
        px, page_y = self._page_origin(pi)
        if not (page_y <= vy <= page_y + ph):
            return False
        rel_row = (vy - (page_y + top_px)) / row_px
        for ln in self.layout.pages[pi]:
            if ln.src is None or ln.omit or not ln.text.strip():
                continue
            if ln.row <= rel_row < ln.row + 1:
                dc = wx.ClientDC(self)
                x0 = self._line_start_x(dc, ln, px, col_px)
                x1 = self._char_x_in_line(dc, ln, x0, len(ln.text))
                if x0 <= vx <= x1:
                    return True
        return False

    def _pos_in_selection(self, pos):
        if not self.has_selection():
            return False
        s, e = self.sel_bounds()
        return s <= pos < e

    def _set_cursor_kind(self, kind):
        if kind != self._cursor_kind:
            self._cursor_kind = kind
            self.SetCursor(wx.Cursor(kind))

    def _note_at(self, pt):
        if not self._note_hits:
            return None
        vx, vy = self.CalcUnscrolledPosition(pt[0], pt[1])
        for x0, y0, x1, y1, ei in self._note_hits:
            if x0 - 1 <= vx <= x1 + 1 and y0 - 1 <= vy <= y1 + 1:
                return ei
        return None

    def _update_cursor(self, evt_pos):
        zone = None if self._text_drag else self._margin_zone_at(*evt_pos)
        if zone != self._hf_hover:
            self._hf_hover = zone
            self.Refresh(False)
        ni = None if (self._text_drag or zone is not None) else self._note_at(evt_pos)
        if ni != self._note_hover:
            self._note_hover = ni
            if ni is not None and 0 <= ni < len(self.elements):
                self.SetToolTip(self.elements[ni].note)
            else:
                self.UnsetToolTip()
        if self._text_drag:
            self._set_cursor_kind(wx.CURSOR_ARROW)
        elif ni is not None:
            self._set_cursor_kind(wx.CURSOR_HAND)
        elif zone is not None:
            self._set_cursor_kind(wx.CURSOR_IBEAM)
        elif self._text_under(*evt_pos):
            if self.has_selection() and self._pos_in_selection(self._hit_test(*evt_pos)):
                self._set_cursor_kind(wx.CURSOR_ARROW)
            else:
                self._set_cursor_kind(wx.CURSOR_IBEAM)
        else:
            self._set_cursor_kind(wx.CURSOR_ARROW)

    def on_left_down(self, evt):
        safe_focus(self)
        self.frame.hide_suggest()
        pt = evt.GetPosition()
        ni = self._note_at(pt)
        if ni is not None and not evt.ShiftDown():
            self.margin.end()
            wx.CallAfter(self.frame.edit_note, ni)
            return
        zone = self._margin_zone_at(*pt)
        if zone is not None:
            self._margin_click(zone, pt, evt.ShiftDown())
            self.margin.dragging = True
            if not self.HasCapture():
                self.CaptureMouse()
            self.frame.sync_ui()
            return
        self.margin.end()
        self._word_drag = None
        pos = self._hit_test(*pt)
        dc = getattr(self, "_dclick_info", None)
        self._dclick_info = None
        if dc and not evt.ShiftDown() and time.monotonic() - dc[0] < 0.6 \
                and abs(pt.x - dc[1].x) <= 4 and abs(pt.y - dc[1].y) <= 4 \
                and pos[0] == dc[2] and not self.is_omitted_pos(pos):
            self.anchor = (pos[0], 0)
            self.caret = (pos[0], len(self.elements[pos[0]].text))
            self._dragging = False
            self._drag_pending = None
            self.goal_x = None
            self._ac = None
            self._reset_blink()
            self._sync_typing_style()
            self.Refresh(False)
            self.frame.sync_ui()
            return
        if (not evt.ShiftDown() and self.has_selection() and self._text_under(*pt)
                and self._pos_in_selection(pos)):
            self._drag_pending = (pt, pos)
            self._text_drag = False
            self._drop_pos = None
            if not self.HasCapture():
                self.CaptureMouse()
            return
        if evt.ShiftDown():
            self.caret = pos
        else:
            self.caret = pos
            self.anchor = pos
        self.goal_x = None
        self._ac = None
        self._reset_blink()
        self._sync_typing_style()
        self._dragging = True
        if not self.HasCapture():
            self.CaptureMouse()
        self.Refresh(False)
        self.frame.sync_ui()

    def on_right_down(self, evt):
        safe_focus(self)
        self.frame.hide_suggest()
        pt = evt.GetPosition()
        if self._margin_zone_at(*pt) is None and self._note_at(pt) is None:
            self.margin.end()
            pos = self._hit_test(*pt)
            if not (self.has_selection() and self._text_under(*pt) and self._pos_in_selection(pos)):
                self.caret = pos
                self.anchor = pos
                self.goal_x = None
                self._ac = None
                self._reset_blink()
                self._sync_typing_style()
                self.Refresh(False)
                self.frame.sync_ui()
        evt.Skip()

    def on_left_dclick(self, evt):
        safe_focus(self)
        self._end_text_drag()
        zone = self._margin_zone_at(*evt.GetPosition())
        if zone is not None:
            self._margin_click(zone, evt.GetPosition(), word=True)
            self.frame.sync_ui()
            return
        self.margin.end()
        ei, off = self._hit_test(*evt.GetPosition())
        if self.is_omitted_pos((ei, off)):
            return
        s, e = self._word_span(ei, off)
        if s == e and off < len(self.elements[ei].text):
            e = off + 1
        self.anchor = (ei, s)
        self.caret = (ei, e)
        self._dclick_info = (time.monotonic(), wx.Point(*evt.GetPosition()), ei)
        self._word_drag = (self.anchor, self.caret)
        self._dragging = True
        if not self.HasCapture():
            self.CaptureMouse()
        self._reset_blink()
        self.Refresh(False)
        self.frame.sync_ui()

    def _word_span(self, ei, off):
        txt = self.elements[ei].text
        off = max(0, min(off, len(txt)))
        s = e = off
        while s > 0 and (txt[s - 1].isalnum() or txt[s - 1] == "_"):
            s -= 1
        while e < len(txt) and (txt[e].isalnum() or txt[e] == "_"):
            e += 1
        return s, e

    def _autoscroll_for(self, pt):
        w, h = self.GetClientSize()
        vx, vy = self.GetViewStart()
        step = 2
        if pt.y < 20 and vy > 0:
            self.Scroll(-1, max(0, vy - step))
        elif pt.y > h - 20:
            self.Scroll(-1, vy + step)

    def _end_text_drag(self):
        self._drag_pending = None
        self._text_drag = False
        self._drop_pos = None
        if self.HasCapture():
            self.ReleaseMouse()
        self._cursor_kind = None

    def on_motion(self, evt):
        pt = evt.GetPosition()
        m = self.margin
        if m.dragging:
            if not evt.LeftIsDown():
                m.dragging = False
                if self.HasCapture():
                    self.ReleaseMouse()
                return
            vx = self.CalcUnscrolledPosition(pt.x, pt.y)[0]
            m.caret = max(0, min(self._margin_offset_at(m.field, m.page, vx, raw=True), len(m.val())))
            self._set_cursor_kind(wx.CURSOR_IBEAM)
            self._reset_blink()
            self.Refresh(False)
            return
        if self._drag_pending is not None:
            if not evt.LeftIsDown():
                self._end_text_drag()
                evt.Skip()
                return
            if not self._text_drag:
                p0 = self._drag_pending[0]
                thr = max(4, wx.SystemSettings.GetMetric(wx.SYS_DRAG_X) or 4)
                if abs(pt.x - p0.x) < thr and abs(pt.y - p0.y) < thr:
                    return
                self._text_drag = True
            self._autoscroll_for(pt)
            self._drop_pos = self._hit_test(pt.x, pt.y)
            self._set_cursor_kind(wx.CURSOR_ARROW)
            self.Refresh(False)
            return
        if not self._dragging or not evt.LeftIsDown():
            self._update_cursor(pt)
            evt.Skip()
            return
        self._set_cursor_kind(wx.CURSOR_IBEAM)
        pos = self._hit_test(*pt)
        self._reset_blink()
        if self._word_drag is not None:
            ws, we = self._word_drag
            ei, off = pos
            if 0 <= ei < len(self.elements):
                s, e = self._word_span(ei, off)
                if s == e:
                    s = e = off
                if pos < ws:
                    anchor, caret = we, (ei, s)
                elif pos > we:
                    anchor, caret = ws, (ei, e)
                else:
                    anchor, caret = ws, we
                if (anchor, caret) != (self.anchor, self.caret):
                    self.anchor, self.caret = anchor, caret
                    self.ensure_caret_visible()
                    self.Refresh(False)
                    self.frame.sync_ui()
            return
        if pos != self.caret:
            self.caret = pos
            self.ensure_caret_visible()
            self.Refresh(False)
            self.frame.sync_ui()

    def _drop_selection(self, drop, copy):
        (s_el, s_off), (e_el, e_off) = self.sel_bounds()
        for ei in range(s_el, e_el + 1):
            if self.omitted[ei]:
                self.frame.SetStatusText(S('STATUS_TEXT', 'selection_includes_an_omitted_scene_restore'), 0)
                return
        if self.is_omitted_pos(drop):
            self.frame.SetStatusText(S('STATUS_TEXT', 'cannot_drop_into_an_omitted_scene'), 0)
            return
        if not copy and (s_el, s_off) <= drop <= (e_el, e_off):
            return
        els = self.get_selected_elements()
        if not els:
            return
        if copy:
            self.caret = drop
            self.anchor = drop
            self._paste_elements(els)
            self.anchor = drop
        else:
            d_el, d_off = drop
            if d_el > e_el:
                new_drop = (d_el - (e_el - s_el), d_off)
            elif d_el == e_el and d_off >= e_off:
                if s_el == e_el:
                    new_drop = (s_el, d_off - (e_off - s_off))
                else:
                    new_drop = (s_el, s_off + (d_off - e_off))
            else:
                new_drop = drop
            self._push_undo(S('UI_TEXT', 'move_text'))
            self._delete_selection_internal()
            self.caret = new_drop
            self.anchor = new_drop
            self._paste_elements(els)
            if self._undo:
                self._undo.pop()
            self.anchor = new_drop
        self.goal_x = None
        self._reset_blink()
        self._sync_typing_style()
        self.ensure_caret_visible()
        self.Refresh(False)
        self.frame.sync_ui()

    def on_left_up(self, evt):
        if self.margin.dragging:
            self.margin.dragging = False
            if self.HasCapture():
                self.ReleaseMouse()
            return
        if self._drag_pending is not None:
            was_drag = self._text_drag
            drop = self._drop_pos
            click_pos = self._drag_pending[1]
            self._end_text_drag()
            if was_drag and drop is not None:
                self._drop_selection(drop, evt.ControlDown() or evt.AltDown())
            else:
                self.caret = click_pos
                self.anchor = click_pos
                self._reset_blink()
                self._sync_typing_style()
                self.Refresh(False)
                self.frame.sync_ui()
            self._update_cursor(evt.GetPosition())
            return
        if self._dragging:
            self._dragging = False
            self._word_drag = None
            if self.HasCapture():
                self.ReleaseMouse()
            self._cursor_kind = None
            self._update_cursor(evt.GetPosition())
            safe_focus(self)
            self._reset_blink()
            if getattr(self.frame, "tag_panel", None) is not None and self.has_selection():
                self.frame.tag_mode_apply()
            self.Refresh(False)
        evt.Skip()

    def on_capture_lost(self, evt):
        self.margin.dragging = False
        self._dragging = False
        self._word_drag = None
        self._cursor_kind = None
        self._reset_blink()
        self._drag_pending = None
        self._text_drag = False
        self._drop_pos = None
        self.Refresh(False)

    def on_wheel(self, evt):
        if evt.ControlDown():
            delta = float(evt.GetWheelDelta() or 120)
            self.frame.set_zoom(self.zoom * (1.1 ** (evt.GetWheelRotation() / delta)))
        elif evt.ShiftDown():
            ux, _uy = self.GetScrollPixelsPerUnit()
            delta = float(evt.GetWheelDelta() or 120)
            lines = evt.GetLinesPerAction() or 3
            steps = int(round(-evt.GetWheelRotation() / delta * lines * 3))
            if steps == 0:
                steps = -1 if evt.GetWheelRotation() > 0 else 1
            ox, oy = self.GetViewStart()
            self.Scroll(max(0, ox + steps), oy)
        else:
            self.frame.hide_suggest()
            evt.Skip()

    def on_gesture_zoom(self, evt):
        if evt.IsGestureStart():
            self._zoom_base = self.zoom
        self.frame.set_zoom(self._zoom_base * evt.GetZoomFactor())

    def _delete_selection_internal(self):
        (s_el, s_off), (e_el, e_off) = self.sel_bounds()
        if (s_el, s_off) == (e_el, e_off):
            return
        for ei in range(s_el, e_el + 1):
            if self.omitted[ei]:
                self.frame.SetStatusText(S('STATUS_TEXT', 'selection_includes_an_omitted_scene_restore'), 0)
                return
        if s_el == e_el:
            el = self.elements[s_el]
            el.text = el.text[:s_off] + el.text[e_off:]
            if el.fmt:
                el.fmt = el.fmt[:s_off] + el.fmt[e_off:]
        else:
            first = self.elements[s_el]
            last = self.elements[e_el]
            tail_txt = last.text[e_off:]
            tail_fmt = last.fmt[e_off:] if last.fmt else []
            head_txt = first.text[:s_off]
            head_fmt = first.fmt[:s_off] if first.fmt else []
            if head_fmt or tail_fmt:
                first.fmt = (head_fmt or [sc.PLAIN] * len(head_txt)) + (tail_fmt or [sc.PLAIN] * len(tail_txt))
            else:
                first.fmt = []
            rm_head = sc.rev_chars(first)[:s_off]
            rm_tail = sc.rev_chars(last)[e_off:]
            tg_head = sc.tags_head(first, s_off)
            tg_tail = [[a + len(head_txt), z + len(head_txt), t] for a, z, t in sc.tags_tail(last, e_off)]
            first.text = head_txt + tail_txt
            sc.tags_set(first, tg_head + tg_tail)
            sc.set_revmap(first, rm_head + rm_tail)
            tgt = self.frame.current_rev()
            if tgt and first.revmap:
                first.revmap[min(s_off, len(first.revmap) - 1)] = tgt
                sc.set_revmap(first, first.revmap)
            del self.elements[s_el + 1:e_el + 1]
        self.caret = (s_el, s_off)
        self.anchor = (s_el, s_off)

    def _autocap_live(self):
        a = self._autocap
        if not a:
            return None
        if time.monotonic() - a["t"] > AUTOCAP_SECONDS or not (0 <= a["ei"] < len(self.elements)):
            self._autocap = None
            return None
        el = self.elements[a["ei"]]
        if a["off"] >= len(el.text) or el.text[a["off"]] != a.get("new", a["orig"].upper()):
            self._autocap = None
            return None
        return a

    def _autocap_expire(self, evt=None):
        if self._autocap:
            self._autocap = None
            self.Refresh(False)

    def undo_autocap(self):
        a = self._autocap_live()
        if not a:
            return False
        el = self.elements[a["ei"]]
        el.text = el.text[:a["off"]] + a["orig"] + el.text[a["off"] + 1:]
        self._autocap = None
        self._autocap_timer.Stop()
        self._version += 1
        self._after_edit()
        self.frame.SetStatusText(S('STATUS_TEXT', a.get("msg", 'automatic_capital_undone')), 0)
        self.Refresh(False)
        return True

    def _draw_autocap_mark(self, dc, ln, x_start, ly_i, row_h_i):
        a = self._autocap_live()
        if not a or ln.src != a["ei"]:
            return
        idx = a["off"] - ln.c0 + ln.pre
        if not (0 <= idx < len(ln.text)) or ln.c0 + idx - ln.pre != a["off"]:
            return
        x0 = int(round(self._char_x_in_line(dc, ln, x_start, idx)))
        x1 = int(round(self._char_x_in_line(dc, ln, x_start, idx + 1)))
        y = ly_i + row_h_i - 1
        dc.SetPen(wx.Pen(wx.Colour(40, 110, 220), 2))
        dc.DrawLine(x0, y, max(x1, x0 + 3), y)

    def _mark_revised(self, ei):
        target = self.frame.current_rev()
        if target and 0 <= ei < len(self.elements):
            self.elements[ei].rev = target

    def insert_text(self, s, coalesce=True, tag="Typing"):
        if self.is_omitted_pos():
            self.frame.SetStatusText(S('STATUS_TEXT', 'omitted_scene_press_ctrl_shift_o_to_restore'), 0)
            return
        self._push_undo(tag, coalesce=coalesce and not self.has_selection())
        if self.has_selection():
            self._delete_selection_internal()
        if self.elements[self.caret[0]].kind == sc.IMAGE:
            self._step_off_image()
        ei, off = self.caret
        el = self.elements[ei]
        if el.kind in sc.CAPS:
            up = s.upper()
            if len(up) == len(s):
                s = up
        auto = None
        if (len(s) == 1 and s.isalpha() and s.islower() and el.kind not in sc.CAPS
                and el.kind not in (sc.PAREN, sc.IMAGE) and not el.omit
                and getattr(self.frame, "autocap_on", True)
                and at_sentence_start(el.text[:off])):
            auto = s
            s = s.upper()
        smartq = None
        if (s in ("'", '"') and el.kind not in sc.CAPS and el.kind != sc.IMAGE and not el.omit
                and getattr(self.frame, "smartq_on", True)):
            smartq = s
            s = smart_quote(s, el.text[:off])
        el.text = el.text[:off] + s + el.text[off:]
        if el.fmt or self.typing_style != sc.PLAIN:
            base_fmt = list(el.fmt) if len(el.fmt) == len(el.text) - len(s) else [sc.PLAIN] * (len(el.text) - len(s))
            el.fmt = base_fmt[:off] + [self.typing_style] * len(s) + base_fmt[off:]
        self._mark_revised(ei)
        self.caret = (ei, off + len(s))
        self.anchor = self.caret
        self._spell_typing = self.caret
        if auto:
            self._autocap = {"ei": ei, "off": off, "orig": auto, "t": time.monotonic()}
            self._autocap_timer.StartOnce(AUTOCAP_SECONDS * 1000)
        elif smartq:
            self._autocap = {"ei": ei, "off": off, "orig": smartq, "new": s, "msg": "smart_quote_undone",
                             "t": time.monotonic()}
            self._autocap_timer.StartOnce(AUTOCAP_SECONDS * 1000)
        self.goal_x = None
        self._after_edit()

    def replace_range(self, ei, start, end, new_text, tag=S('UI_TEXT', 'replace')):
        self._push_undo(tag)
        el = self.elements[ei]
        if tag == "Spelling":
            new_text = match_case(el.text[start:end], new_text)
        if el.kind in sc.CAPS:
            up = new_text.upper()
            if len(up) == len(new_text):
                new_text = up
        el.text = el.text[:start] + new_text + el.text[end:]
        if el.fmt:
            st = el.fmt[start] if start < len(el.fmt) else sc.PLAIN
            el.fmt = el.fmt[:start] + [st] * len(new_text) + el.fmt[end:]
        self._mark_revised(ei)
        self.caret = (ei, start + len(new_text))
        self.anchor = self.caret
        self.goal_x = None
        self._after_edit()

    def _tag_targets(self):
        if not self.has_selection():
            return []
        (s_el, s_off), (e_el, e_off) = self.sel_bounds()
        out = []
        for ei in range(s_el, e_el + 1):
            el = self.elements[ei]
            if self.omitted[ei] or el.kind == sc.IMAGE or not el.text:
                continue
            a = s_off if ei == s_el else 0
            z = e_off if ei == e_el else len(el.text)
            if el.text[a:z].strip():
                out.append((ei, a, z))
        return out

    def selection_tag_text(self):
        return " ".join(" ".join(self.elements[ei].text[a:z] for ei, a, z in self._tag_targets()).split())

    def tag_selection(self, resolve, also_text=None):
        targets = self._tag_targets()
        if not targets:
            return 0
        self._push_undo(S('UI_TEXT', 'tag'), coalesce=False)
        tid = resolve()
        n = 0
        for ei, a, z in targets:
            n += bool(sc.tag_apply(self.elements[ei], a, z, tid))
        if also_text:
            for ei, a, z in sc.tag_find_text(self.elements, also_text, skip=self.omitted):
                n += bool(sc.tag_apply(self.elements[ei], a, z, tid))
        self._after_edit()
        return n

    def edit_tags(self, label, fn):
        self._push_undo(label, coalesce=False)
        fn()
        self._after_edit()

    def tag_spans_at_caret(self):
        ei, off = self.caret
        if not (0 <= ei < len(self.elements)):
            return []
        if self.has_selection():
            return [(ei2, sp) for ei2, a, z in self._tag_targets() for sp in self.elements[ei2].tags
                    if sp[1] > a and sp[0] < z]
        return [(ei, sp) for sp in sc.tags_at(self.elements[ei], off)]

    def untag(self):
        spans = self.tag_spans_at_caret()
        if not spans:
            return 0
        self._push_undo(S('UI_TEXT', 'remove_tag'), coalesce=False)
        for ei, sp in spans:
            sc.tag_remove(self.elements[ei], sp[0], sp[1], sp[2])
        self._after_edit()
        return len(spans)

    def goto_tag(self, delta, tid=None):
        allspans = [(ei, sp) for ei, el in enumerate(self.elements) if not self.omitted[ei]
                    for sp in sorted(el.tags) if tid is None or sp[2] == tid]
        if not allspans:
            return None
        here = (self.caret[0], self.caret[1])
        sel = self.has_selection()
        ref = min(here, (self.anchor[0], self.anchor[1])) if sel else here
        if delta > 0:
            hit = next(((ei, sp) for ei, sp in allspans
                        if ((ei, sp[0]) > ref if sel else (ei, sp[0]) >= ref)), None) or allspans[0]
        else:
            hit = next(((ei, sp) for ei, sp in reversed(allspans) if (ei, sp[0]) < ref), None) or allspans[-1]
        ei, sp = hit
        self.anchor = (ei, sp[0])
        self.caret = (ei, sp[1])
        self.goal_x = None
        self._sync_typing_style()
        self._reset_blink()
        self.ensure_caret_visible()
        self.Refresh(False)
        self.frame.sync_ui()
        return sp

    def _fix_images(self):
        i = 0
        while i < len(self.elements):
            el = self.elements[i]
            if el.kind == sc.IMAGE:
                if not el.img:
                    el.kind = sc.ACTION
                elif el.text:
                    tail = sc.Element(sc.ACTION, el.text, el.rev, list(el.fmt) if len(el.fmt) == len(el.text) else [])
                    tail.revmap = sc.rev_chars(el)
                    el.text, el.fmt, el.revmap = "", [], []
                    self.elements.insert(i + 1, tail)
                    self.caret = (i + 1, self.caret[1]) if self.caret[0] == i else \
                        ((self.caret[0] + 1, self.caret[1]) if self.caret[0] > i else self.caret)
                    self.anchor = (i + 1, self.anchor[1]) if self.anchor[0] == i else \
                        ((self.anchor[0] + 1, self.anchor[1]) if self.anchor[0] > i else self.anchor)
            elif el.img:
                el.img = None
            i += 1

    def _step_off_image(self):
        nxt = self.caret[0] + 1
        if not (nxt < len(self.elements) and self.elements[nxt].kind != sc.IMAGE and not self.omitted[nxt]):
            self.elements.insert(nxt, sc.Element(sc.ACTION, "", self.frame.current_rev()))
        self.caret = (nxt, 0)
        self.anchor = self.caret

    def _delete_image(self, ei, caret=None):
        self._push_undo(S('UI_TEXT', 'delete_image'), coalesce=False)
        del self.elements[ei]
        if not self.elements:
            self.elements.append(sc.Element(sc.ACTION, ""))
        if caret is None:
            j = ei - 1
            caret = (j, len(self.elements[j].text)) if j >= 0 else (0, 0)
        self.caret = self.anchor = caret
        self.goal_x = None
        self._after_edit()

    def image_index(self):
        ei = self.caret[0]
        if 0 <= ei < len(self.elements) and self.elements[ei].kind == sc.IMAGE and self.elements[ei].img:
            return ei
        return None

    def insert_image(self, rec, w_in=None):
        if self.is_omitted_pos():
            self.frame.SetStatusText(S('STATUS_TEXT', 'omitted_scene_press_ctrl_shift_o_to_restore'), 0)
            return False
        ar = int(rec["h"]) / float(int(rec["w"]) or 1)
        if w_in is None:
            w_in = max(0.5, min(3.0, 3.5 / ar))
        with self.undoable(S('UI_TEXT', 'insert_image_3')) as undo:
            key = sc.add_image(self.frame.meta, rec)
            ei, _off = self.caret
            cur = self.elements[ei]
            rev = self.frame.current_rev()
            img = {"id": key, "w_in": round(w_in, 2), "ar": ar}
            self.anchor = self.caret
            if not cur.text.strip() and cur.kind != sc.IMAGE:
                cur.kind, cur.text, cur.fmt, cur.align, cur.dual, cur.img = sc.IMAGE, "", [], "", False, img
                if rev:
                    cur.rev = rev
                idx = ei
            else:
                idx = ei + 1
                el = sc.Element(sc.IMAGE, "", rev)
                el.img = img
                self.elements.insert(idx, el)
            if idx + 1 >= len(self.elements) or self.elements[idx + 1].kind == sc.IMAGE:
                self.elements.insert(idx + 1, sc.Element(sc.ACTION, "", rev))
            self.caret = self.anchor = (idx + 1, 0)
            undo.elements = True
        self._after_edit()
        self.frame.sync_ui()
        return True

    def set_image_width(self, ei, w_in):
        with self.undoable(S('UI_TEXT', 'image_size_2')) as undo:
            self.elements[ei].img["w_in"] = round(float(w_in), 2)
            undo.elements = True
        self._after_edit()

    def _after_edit(self):
        self._fix_images()
        sc.track_revisions(self.elements, self.frame.current_rev())
        sc.track_tags(self.elements)
        self._reset_blink()
        self.relayout()
        self.ensure_caret_visible()
        self.frame.on_document_changed()

    def _move_lr(self, delta, shift=False, word=False):
        ei, off = self.caret
        if not shift and self.has_selection():
            s, e = self.sel_bounds()
            self.caret = s if delta < 0 else e
            self.anchor = self.caret
            self.goal_x = None
            self._sync_typing_style()
            self._reset_blink()
            self.ensure_caret_visible()
            self.Refresh(False)
            return

        if self.is_omitted_pos((ei, off)):
            if delta < 0:
                ei -= 1
                while ei >= 0 and self.omitted[ei]:
                    ei -= 1
                if ei >= 0:
                    off = len(self.elements[ei].text)
                else:
                    ei, off = self.caret
            else:
                ei += 1
                while ei < len(self.elements) and self.omitted[ei]:
                    ei += 1
                if ei < len(self.elements):
                    off = 0
                else:
                    ei, off = self.caret
        elif word:
            txt = self.elements[ei].text
            if delta < 0:
                if off > 0:
                    while off > 0 and txt[off - 1].isspace():
                        off -= 1
                    while off > 0 and not txt[off - 1].isspace():
                        off -= 1
                elif ei > 0:
                    ei -= 1
                    while ei > 0 and self.omitted[ei]:
                        ei -= 1
                    off = 0 if self.omitted[ei] else len(self.elements[ei].text)
            else:
                if off < len(txt):
                    while off < len(txt) and not txt[off].isspace():
                        off += 1
                    while off < len(txt) and txt[off].isspace():
                        off += 1
                elif ei + 1 < len(self.elements):
                    ei += 1
                    while ei < len(self.elements) and self.omitted[ei]:
                        ei += 1
                    if ei >= len(self.elements):
                        ei, off = self.caret
                    else:
                        off = 0
        else:
            if delta < 0:
                if off > 0:
                    off -= 1
                elif ei > 0:
                    ei -= 1
                    while ei > 0 and self.omitted[ei]:
                        ei -= 1
                    off = 0 if self.omitted[ei] else len(self.elements[ei].text)
            else:
                if off < len(self.elements[ei].text):
                    off += 1
                elif ei + 1 < len(self.elements):
                    ei += 1
                    while ei < len(self.elements) and self.omitted[ei]:
                        ei += 1
                    if ei >= len(self.elements):
                        ei, off = self.caret
                    else:
                        off = 0

        self.caret = self._clamp_pos((ei, off))
        if not shift:
            self.anchor = self.caret
        self.goal_x = None
        self._sync_typing_style()
        self._reset_blink()
        self.ensure_caret_visible()
        self.Refresh(False)

    def _move_ud(self, delta_lines, shift=False):
        if not self.editable:
            return
        res = self._find_caret_line(self.caret)
        if res is None:
            return
        pi, li, ln, _rel = res
        if self.goal_x is None:
            self.goal_x = self.caret_rect_virt()[0] - self._page_origin(pi)[0]

        cur_idx = None
        for idx, (epi, eli, _eln) in enumerate(self.editable):
            if epi == pi and eli == li:
                cur_idx = idx
                break
        if cur_idx is None:
            return
        step = 1 if delta_lines > 0 else -1
        target_idx, cur_side, left_to_go = cur_idx, ln.side, abs(delta_lines)
        while left_to_go > 0:
            t2 = target_idx + step
            while (0 <= t2 < len(self.editable) and cur_side is not None
                   and self.editable[t2][2].side is not None and self.editable[t2][2].side != cur_side):
                t2 += step
            here = (self.editable[target_idx][0], self.editable[target_idx][2].row)
            while (0 <= t2 < len(self.editable) and cur_side is None and self.editable[t2][2].side is None
                   and (self.editable[t2][0], self.editable[t2][2].row) == here):
                t2 += step
            if not (0 <= t2 < len(self.editable)):
                break
            target_idx = t2
            cur_side = self.editable[t2][2].side
            left_to_go -= 1
        tpi, _tli, tln = self.editable[target_idx]
        if tln.omit:
            new_pos = (tln.src, 0)
        else:
            pw, _ph, _gap, _pad, _px0, col_px, _row, _top = self._page_metrics()
            px = self._page_origin(tpi)[0]
            goal = self.goal_x + px
            dc = wx.ClientDC(self)
            xs = self._line_start_x(dc, tln, px, col_px)
            if goal <= xs:
                new_pos = (tln.src, tln.c0)
            else:
                prev_x = xs
                picked = None
                for k in range(1, len(tln.text) + 1):
                    kx = self._char_x_in_line(dc, tln, xs, k)
                    if goal < (prev_x + kx) * 0.5:
                        picked = tln.off_at(k - 1)
                        break
                    prev_x = kx
                if picked is None:
                    lines_of_el = self.el_to_lines.get(tln.src, [])
                    is_last = bool(lines_of_el) and lines_of_el[-1][2] is tln
                    picked = (tln.c1 - 1) if (not is_last and tln.text.endswith(" ") and tln.text) else tln.c1
                new_pos = (tln.src, picked)

        self.caret = new_pos
        if not shift:
            self.anchor = self.caret
        self._sync_typing_style()
        self._reset_blink()
        self.ensure_caret_visible()
        self.Refresh(False)

    def _select_rest_of_element(self, to_end):
        if not self.elements:
            return
        ei, off = self.caret
        if to_end:
            if off >= len(self.elements[ei].text):
                nj = ei + 1
                while nj < len(self.elements) and self.omitted[nj]:
                    nj += 1
                if nj < len(self.elements):
                    ei = nj
            self.caret = self._clamp_pos((ei, len(self.elements[ei].text)))
        else:
            if off <= 0:
                nj = ei - 1
                while nj >= 0 and self.omitted[nj]:
                    nj -= 1
                if nj >= 0:
                    ei = nj
            self.caret = self._clamp_pos((ei, 0))
        self.goal_x = None
        self._sync_typing_style()
        self._reset_blink()
        self.ensure_caret_visible()
        self.Refresh(False)

    def _move_home_end(self, to_end, shift=False, ctrl=False):
        if ctrl:
            if not to_end:
                self.caret = self._clamp_pos((0, 0))
            else:
                last = len(self.elements) - 1
                while last > 0 and self.omitted[last]:
                    last -= 1
                self.caret = self._clamp_pos((last, 0 if self.omitted[last] else len(self.elements[last].text)))
        else:
            res = self._find_caret_line(self.caret)
            if res is not None:
                _pi, _li, ln, _rel = res
                if ln.omit:
                    self.caret = (ln.src, 0)
                elif not to_end:
                    self.caret = (ln.src, ln.c0)
                else:
                    lines_of_el = self.el_to_lines.get(ln.src, [])
                    is_last = bool(lines_of_el) and lines_of_el[-1][2] is ln
                    off = (ln.c1 - 1) if (not is_last and ln.text.endswith(" ") and ln.text) else ln.c1
                    self.caret = (ln.src, off)
        if not shift:
            self.anchor = self.caret
        self.goal_x = None
        self._sync_typing_style()
        self._reset_blink()
        self.ensure_caret_visible()
        self.Refresh(False)

    def _backspace(self, word=False):
        if self.has_selection():
            self._push_undo(S('UI_TEXT', 'delete'))
            self._delete_selection_internal()
            self._after_edit()
            return
        ei, off = self.caret
        if self.is_omitted_pos():
            self.frame.SetStatusText(S('STATUS_TEXT', 'omitted_scene_press_ctrl_shift_o_to_restore'), 0)
            return
        if self.elements[ei].kind == sc.IMAGE:
            self._delete_image(ei)
            return
        if off == 0 and ei > 0 and self.elements[ei - 1].kind == sc.IMAGE and not self.omitted[ei - 1]:
            self._delete_image(ei - 1, caret=(ei - 1, 0))
            return
        if not word and off > 0:
            a = self._autocap_live()
            if a and a["ei"] == ei and a["off"] == off - 1:
                self.undo_autocap()
                return
        if off == 0:
            if ei == 0:
                return
            if self.omitted[ei - 1]:
                self.frame.SetStatusText(S('STATUS_TEXT', 'omitted_scene_above_press_ctrl_shift_o_on_it'), 0)
                return
            self._push_undo(S('UI_TEXT', 'merge'), coalesce=False)
            prev = self.elements[ei - 1]
            cur = self.elements[ei]
            join_off = len(prev.text)
            if prev.fmt or cur.fmt:
                prev.fmt = (list(prev.fmt) if prev.fmt else [sc.PLAIN] * len(prev.text)) + \
                           (list(cur.fmt) if cur.fmt else [sc.PLAIN] * len(cur.text))
            tg_join = prev.tags + [[a + join_off, z + join_off, t] for a, z, t in cur.tags]
            prev.text += cur.text
            sc.tags_set(prev, tg_join)
            if prev.kind in sc.CAPS:
                up = prev.text.upper()
                if len(up) == len(prev.text):
                    prev.text = up
            del self.elements[ei]
            self._mark_revised(ei - 1)
            self.caret = (ei - 1, join_off)
            self.anchor = self.caret
            self._after_edit()
            return

        self._push_undo(S('UI_TEXT', 'backspace'), coalesce=not word)
        el = self.elements[ei]
        start = off - 1
        if word:
            while start > 0 and el.text[start].isspace():
                start -= 1
            while start > 0 and not el.text[start - 1].isspace():
                start -= 1
        el.text = el.text[:start] + el.text[off:]
        if el.fmt:
            el.fmt = el.fmt[:start] + el.fmt[off:]
        self._mark_revised(ei)
        self.caret = (ei, start)
        self.anchor = self.caret
        self.goal_x = None
        self._after_edit()

    def _delete(self, word=False):
        if self.has_selection():
            self._push_undo(S('UI_TEXT', 'delete'))
            self._delete_selection_internal()
            self._after_edit()
            return
        ei, off = self.caret
        if self.is_omitted_pos():
            self.frame.SetStatusText(S('STATUS_TEXT', 'omitted_scene_press_ctrl_shift_o_to_restore'), 0)
            return
        el = self.elements[ei]
        if el.kind == sc.IMAGE:
            self._delete_image(ei)
            return
        if off >= len(el.text) and ei + 1 < len(self.elements) and self.elements[ei + 1].kind == sc.IMAGE \
                and not self.omitted[ei + 1]:
            self._delete_image(ei + 1, caret=(ei, off))
            return
        if off >= len(el.text):
            if ei + 1 >= len(self.elements):
                return
            if self.omitted[ei + 1]:
                self.frame.SetStatusText(S('STATUS_TEXT', 'omitted_scene_below_press_ctrl_shift_o_on_it'), 0)
                return
            self._push_undo(S('UI_TEXT', 'merge'), coalesce=False)
            nxt = self.elements[ei + 1]
            if el.fmt or nxt.fmt:
                el.fmt = (list(el.fmt) if el.fmt else [sc.PLAIN] * len(el.text)) + \
                         (list(nxt.fmt) if nxt.fmt else [sc.PLAIN] * len(nxt.text))
            tg_join = el.tags + [[a + len(el.text), z + len(el.text), t] for a, z, t in nxt.tags]
            el.text += nxt.text
            sc.tags_set(el, tg_join)
            if el.kind in sc.CAPS:
                up = el.text.upper()
                if len(up) == len(el.text):
                    el.text = up
            del self.elements[ei + 1]
            self._mark_revised(ei)
            self._after_edit()
            return

        self._push_undo(S('UI_TEXT', 'delete'), coalesce=not word)
        end = off + 1
        if word:
            while end < len(el.text) and not el.text[end].isspace():
                end += 1
            while end < len(el.text) and el.text[end].isspace():
                end += 1
        el.text = el.text[:off] + el.text[end:]
        if el.fmt:
            el.fmt = el.fmt[:off] + el.fmt[end:]
        self._mark_revised(ei)
        self.goal_x = None
        self._after_edit()

    def handle_enter(self, shift=False, same_type=False):
        if shift:
            self.insert_text("\n", coalesce=False, tag="Line break")
            return
        self._push_undo("Enter")
        if self.has_selection():
            self._delete_selection_internal()
        ei, off = self.caret
        el = self.elements[ei]
        rev = self.frame.current_rev()
        if (not same_type and len(self.elements) == 1 and not el.text.strip() and el.kind != sc.IMAGE
                and not self.is_omitted_pos()):
            dlg = wx.MessageDialog(self.frame, S('DIALOG_MESSAGES', 'add_fade_in_to_the_top_of_your_script'), APP_NAME,
                                   wx.YES_NO | wx.YES_DEFAULT | wx.ICON_QUESTION)
            dlg.SetYesNoLabels(S('UI_TEXT', 'add_fade_in'), S('UI_TEXT', 'no_thanks'))
            ans = dlg.ShowModal()
            dlg.Destroy()
            if ans == wx.ID_YES:
                el.kind, el.text, el.fmt, el.align = sc.TRANSITION, S('UI_TEXT', 'fade_in'), [], "left"
                if rev:
                    el.rev = rev
                self.elements.insert(1, sc.Element(sc.NEXT_ELEMENT.get(sc.TRANSITION, sc.SCENE), "", rev))
                self.caret = self.anchor = (1, 0)
                self._ac = None
                self.goal_x = None
                self._after_edit()
                return
        if self.is_omitted_pos():
            ins = ei + 1
            while ins < len(self.elements) and self.omitted[ins]:
                ins += 1
            self.elements.insert(ins, sc.Element(sc.ACTION, "", rev))
            self.caret = (ins, 0)
            self.anchor = self.caret
            self._ac = None
            self._after_edit()
            return

        if el.kind == sc.IMAGE:
            self.elements.insert(ei + 1, sc.Element(sc.ACTION, "", rev))
            self.caret = self.anchor = (ei + 1, 0)
            self._ac = None
            self.goal_x = None
            self._after_edit()
            return

        if el.kind == sc.PAREN and off < len(el.text):
            off = len(el.text)

        if off < len(el.text):
            right_txt = el.text[off:]
            right_fmt = el.fmt[off:] if el.fmt else []
            rm_all = sc.rev_chars(el)
            tg_left, tg_right = sc.tags_head(el, off), sc.tags_tail(el, off)
            el.text = el.text[:off]
            if el.fmt:
                el.fmt = el.fmt[:off]
            new_el = sc.Element(el.kind, right_txt, 0, right_fmt, align=el.align)
            sc.tags_set(el, tg_left)
            sc.tags_set(new_el, tg_right)
            sc.set_revmap(el, rm_all[:off])
            sc.set_revmap(new_el, rm_all[off:])
            self.elements.insert(ei + 1, new_el)
            self.caret = (ei + 1, 0)
        elif same_type:
            new_txt = "()" if el.kind == sc.PAREN else ""
            self.elements.insert(ei + 1, sc.Element(el.kind, new_txt, rev, align=el.align))
            self.caret = (ei + 1, 1 if el.kind == sc.PAREN else 0)
        elif not el.text.strip():
            if sc.AV_COLUMNS and el.kind != sc.SCENE:
                el.kind = sc.NEXT_ELEMENT.get(el.kind, sc.ACTION)
                el.align = ""
                if rev:
                    el.rev = rev
            elif el.kind != sc.ACTION:
                el.kind = sc.ACTION
                el.align = ""
                if rev:
                    el.rev = rev
            else:
                self.elements.insert(ei + 1, sc.Element(sc.ACTION, "", rev, align=el.align))
                self.caret = (ei + 1, 0)
        else:
            nxt_kind = sc.NEXT_ELEMENT[el.kind]
            new_txt = "()" if nxt_kind == sc.PAREN else ""
            self.elements.insert(ei + 1, sc.Element(nxt_kind, new_txt, rev, align=el.align if nxt_kind == el.kind else ""))
            self.caret = (ei + 1, 1 if nxt_kind == sc.PAREN else 0)
        self.anchor = self.caret
        self._ac = None
        self.goal_x = None
        self._after_edit()

    def handle_tab(self, back=False):
        if self.is_omitted_pos():
            self.frame.SetStatusText(S('STATUS_TEXT', 'omitted_scene_press_ctrl_shift_o_to_restore'), 0)
            return
        ei, off = self.caret
        el = self.elements[ei]
        if el.kind == sc.IMAGE:
            return
        if not back and el.text.strip() and not self.has_selection():
            if el.kind == sc.CHARACTER and self._autocomplete(ei, self.frame.characters):
                return
            if el.kind == sc.SCENE:
                up = el.text.strip().upper().rstrip(".")
                if up in ("I", "INT", "E", "EXT"):
                    self.replace_range(ei, 0, len(el.text), "INT. " if up[0] == "I" else "EXT. ", S('UI_TEXT', 'scene_prefix'))
                    return
                if " - " in el.text:
                    pre, _, _tail = el.text.rpartition(" - ")
                    if self._autocomplete(ei, [f"{pre} - {t}" for t in sc.TIMES_OF_DAY]):
                        return
                elif self._autocomplete(ei, self.frame.headings):
                    return
        cyc = sc.cycle_elements()
        self._ac = None
        if el.kind in cyc:
            self.set_kind(cyc[(cyc.index(el.kind) + (-1 if back else 1)) % len(cyc)])
        else:
            self.set_kind(cyc[-1 if back else 0])

    def _autocomplete(self, ei, names):
        text = self.elements[ei].text
        st = self._ac
        if st and text.upper() == st["last"]:
            st["idx"] = (st["idx"] + 1) % len(st["cands"])
        else:
            prefix = text.upper()
            cands = [n for n in names if n.startswith(prefix) and n != prefix]
            if not cands:
                self._ac = None
                return False
            st = self._ac = {"cands": cands, "idx": 0, "last": ""}
        choice = st["cands"][st["idx"]]
        st["last"] = choice
        self.replace_range(ei, 0, len(text), choice, S('UI_TEXT', 'autocomplete'))
        return True

    def on_key_down(self, evt):
        if self.margin.active:
            self.margin.on_key_down(evt)
            return
        k = evt.GetKeyCode()
        ctrl = evt.ControlDown() or evt.MetaDown()
        alt = evt.AltDown()
        shift = evt.ShiftDown()

        if k == wx.WXK_ESCAPE and self.frame.table_reading():
            self.frame.stop_table_read()
            return
        if self._text_drag and k == wx.WXK_ESCAPE:
            self._end_text_drag()
            self.Refresh(False)
            return
        if k == wx.WXK_ESCAPE and not (ctrl or alt or shift) and self.frame.IsFullScreen():
            self.frame.toggle_fullscreen()
            return

        if ctrl and not alt and k in (wx.WXK_ADD, wx.WXK_NUMPAD_ADD):
            self.frame.set_zoom(self.zoom + 0.1)
            return
        if ctrl and not alt and k in (wx.WXK_SUBTRACT, wx.WXK_NUMPAD_SUBTRACT):
            self.frame.set_zoom(self.zoom - 0.1)
            return
        if ctrl and not alt and k == ord("Z") and shift:
            self.frame.do_redo()
            return

        if (k in (wx.WXK_RETURN, wx.WXK_NUMPAD_ENTER, wx.WXK_TAB) and self.frame.suggest_on
                and not self.frame._sug_visible() and self.frame._sug_call is not None
                and self.frame._sug_call.IsRunning() and not ctrl and not alt):
            self.frame._sug_call.Stop()
            self.frame.update_suggest()
        if self.frame._sug_visible() and self.frame.sug_key(evt):
            return

        if ctrl and not alt:
            if shift and k in (wx.WXK_RETURN, wx.WXK_NUMPAD_ENTER):
                self.handle_enter(False, same_type=True)
                self.frame.schedule_suggest()
                self.frame.sync_ui()
                return
            if shift and k in (wx.WXK_UP, wx.WXK_DOWN):
                self._select_rest_of_element(k == wx.WXK_DOWN)
                self.frame.sync_ui()
                return
            if k == wx.WXK_LEFT:
                self._move_lr(-1, shift, word=True)
                self.frame.sync_ui()
                return
            if k == wx.WXK_RIGHT:
                self._move_lr(1, shift, word=True)
                self.frame.sync_ui()
                return
            if k == wx.WXK_HOME:
                self._move_home_end(False, shift, ctrl=True)
                self.frame.sync_ui()
                return
            if k == wx.WXK_END:
                self._move_home_end(True, shift, ctrl=True)
                self.frame.sync_ui()
                return
            if k == wx.WXK_BACK:
                self._backspace(word=True)
                return
            if k == wx.WXK_DELETE:
                self._delete(word=True)
                return
            self.frame.hide_suggest()
            evt.Skip()
            return

        if alt:
            self.frame.hide_suggest()
            evt.Skip()
            return

        if k == wx.WXK_LEFT:
            self._move_lr(-1, shift)
        elif k == wx.WXK_RIGHT:
            self._move_lr(1, shift)
        elif k == wx.WXK_UP:
            self._move_ud(-1, shift)
        elif k == wx.WXK_DOWN:
            self._move_ud(1, shift)
        elif k == wx.WXK_HOME:
            self._move_home_end(False, shift)
        elif k == wx.WXK_END:
            self._move_home_end(True, shift)
        elif k == wx.WXK_PAGEUP:
            self._move_ud(-max(10, sc.LINES_PER_PAGE // 2), shift)
        elif k == wx.WXK_PAGEDOWN:
            self._move_ud(max(10, sc.LINES_PER_PAGE // 2), shift)
        elif k == wx.WXK_BACK:
            self._backspace()
            self.frame.schedule_suggest()
        elif k == wx.WXK_DELETE:
            self._delete()
            self.frame.schedule_suggest()
        elif k in (wx.WXK_RETURN, wx.WXK_NUMPAD_ENTER):
            self.handle_enter(shift)
            self.frame.schedule_suggest()
        elif k == wx.WXK_TAB:
            self.handle_tab(shift)
            self.frame.schedule_suggest()
        else:
            evt.Skip()
        self.frame.sync_ui()

    def on_char(self, evt):
        if self.margin.active:
            self.margin.on_char(evt)
            return
        uc = evt.GetUnicodeKey()
        if uc < 32 or uc == 127 or evt.ControlDown() or evt.AltDown() or evt.MetaDown():
            return
        if self.is_omitted_pos():
            self.frame.SetStatusText(S('STATUS_TEXT', 'omitted_scene_press_ctrl_shift_o_to_restore'), 0)
            return

        ch = chr(uc)
        ei, off = self.caret
        el = self.elements[ei]

        if ch == "(" and el.kind == sc.DIALOGUE and off == 0 and not self.has_selection():
            self._push_undo("Parenthetical")
            el.kind = sc.PAREN
            if not el.text:
                el.text = "()"
                el.fmt = [self.typing_style] * 2 if self.typing_style != sc.PLAIN else []
                self.caret = (ei, 1)
            else:
                el.text = "(" + el.text
                if el.fmt or self.typing_style != sc.PLAIN:
                    base_fmt = list(el.fmt) if len(el.fmt) == len(el.text) - 1 else [sc.PLAIN] * (len(el.text) - 1)
                    el.fmt = [self.typing_style] + base_fmt
                self.caret = (ei, 1)
            self._mark_revised(ei)
            self.anchor = self.caret
            self._after_edit()
            self.frame.sync_ui()
            self.frame.schedule_suggest()
            return

        if (ch == ")" and el.kind == sc.PAREN and not self.has_selection()
                and off < len(el.text) and el.text[off] == ")"):
            self.caret = (ei, off + 1)
            self.anchor = self.caret
            self._reset_blink()
            self.ensure_caret_visible()
            self.Refresh(False)
            self.frame.sync_ui()
            return

        self.insert_text(ch, coalesce=True, tag="Typing")
        self.frame.sync_ui()
        self.frame.schedule_suggest()

    def select_all(self):
        if not self.elements:
            return
        last = len(self.elements) - 1
        while last > 0 and self.omitted[last]:
            last -= 1
        self.anchor = self._clamp_pos((0, 0))
        self.caret = self._clamp_pos((last, 0 if self.omitted[last] else len(self.elements[last].text)))
        self._reset_blink()
        self.Refresh(False)
        self.frame.sync_ui()

    def get_selected_elements(self):
        if not self.has_selection():
            return []
        (s_el, s_off), (e_el, e_off) = self.sel_bounds()
        out = []
        for ei in range(s_el, e_el + 1):
            if self.omitted[ei]:
                continue
            el = self.elements[ei]
            if el.kind == sc.IMAGE:
                continue
            a = s_off if ei == s_el else 0
            b = e_off if ei == e_el else len(el.text)
            sub_txt = el.text[a:b]
            sub_fmt = el.fmt[a:b] if el.fmt else []
            out.append(sc.Element(el.kind, sub_txt, el.rev, list(sub_fmt), False, el.dual, el.align,
                                  sc.rev_chars(el)[a:b]))
        return out

    def get_selected_text(self):
        els = self.get_selected_elements()
        return "\n".join(e.text for e in els)

    def copy(self):
        if not self.has_selection():
            return
        if not self.frame.can("copy"):
            return self.frame.deny("copying text")
        els = self.get_selected_elements()
        plain = "\n".join(e.text for e in els)
        payload = json.dumps([[e.kind, e.text, e.rev, sc.encode_fmt(e.fmt, len(e.text)), bool(e.dual), e.align,
                               sc.encode_revmap(e)] for e in els])
        comp = wx.DataObjectComposite()
        comp.Add(wx.TextDataObject(plain), preferred=True)
        custom = wx.CustomDataObject(PP_CLIP_FMT)
        custom.SetData(payload.encode("utf-8"))
        comp.Add(custom)
        if wx.TheClipboard.Open():
            try:
                wx.TheClipboard.SetData(comp)
            finally:
                wx.TheClipboard.Close()

    def cut(self):
        if not self.has_selection():
            return
        self.frame.guard_edit()
        self.copy()
        self._push_undo(S('UI_TEXT', 'cut'))
        self._delete_selection_internal()
        self._after_edit()
        self.frame.sync_ui()

    def can_paste(self):
        if not wx.TheClipboard.Open():
            return False
        try:
            return (wx.TheClipboard.IsSupported(PP_CLIP_FMT)
                    or wx.TheClipboard.IsSupported(wx.DataFormat(wx.DF_TEXT))
                    or wx.TheClipboard.IsSupported(wx.DataFormat(wx.DF_UNICODETEXT)))
        finally:
            wx.TheClipboard.Close()

    def paste(self):
        if self.is_omitted_pos():
            self.frame.SetStatusText(S('STATUS_TEXT', 'omitted_scene_press_ctrl_shift_o_to_restore'), 0)
            return
        pasted_els = None
        plain_text = None
        if wx.TheClipboard.Open():
            try:
                if wx.TheClipboard.IsSupported(PP_CLIP_FMT):
                    custom = wx.CustomDataObject(PP_CLIP_FMT)
                    if wx.TheClipboard.GetData(custom):
                        raw = bytes(custom.GetData()).decode("utf-8", "replace")
                        rows = json.loads(raw)
                        pasted_els = [
                            sc.Element(r[0], r[1], r[2], sc.decode_fmt(r[3], len(r[1])),
                                       dual=bool(r[4]) if len(r) > 4 else False,
                                       align=r[5] if len(r) > 5 and r[5] in sc.ALIGN_KEYS else "",
                                       revmap=sc.decode_revmap(r[6], len(r[1])) if len(r) > 6 else [])
                            for r in rows
                        ]
                if pasted_els is None:
                    tdo = wx.TextDataObject()
                    if wx.TheClipboard.GetData(tdo):
                        plain_text = tdo.GetText()
            except Exception:
                pass
            finally:
                wx.TheClipboard.Close()

        if pasted_els:
            self._paste_elements(pasted_els)
        elif plain_text:
            plain_text = plain_text.replace("\r\n", "\n").replace("\r", "\n")
            lines = plain_text.split("\n")
            if len(lines) == 1:
                self.insert_text(lines[0], coalesce=False, tag="Paste")
            else:
                cur_kind = self.elements[self.caret[0]].kind
                els = [sc.Element(cur_kind if i == 0 else sc.ACTION, ln) for i, ln in enumerate(lines)]
                self._paste_elements(els)
        self.frame.sync_ui()

    def _paste_elements(self, pasted):
        if not pasted:
            return
        self._push_undo("Paste")
        if self.has_selection():
            self._delete_selection_internal()
        if self.elements[self.caret[0]].kind == sc.IMAGE:
            self._step_off_image()
        ei, off = self.caret
        cur = self.elements[ei]
        rev = self.frame.current_rev()
        if len(pasted) == 1:
            p0 = pasted[0]
            txt = p0.text
            if cur.kind in sc.CAPS:
                up = txt.upper()
                if len(up) == len(txt):
                    txt = up
            fmt0 = list(p0.fmt) if len(p0.fmt) == len(txt) else [sc.PLAIN] * len(txt)
            if cur.fmt or sc.fmt_active(fmt0, len(txt)):
                base_fmt = list(cur.fmt) if len(cur.fmt) == len(cur.text) else [sc.PLAIN] * len(cur.text)
                cur.fmt = base_fmt[:off] + fmt0 + base_fmt[off:]
            cur.text = cur.text[:off] + txt + cur.text[off:]
            if not cur.text[:off] and not cur.text[off + len(txt):] and p0.kind in sc.ELEMENTS:
                cur.kind = p0.kind
                if cur.kind in sc.CAPS:
                    cur.text = cur.text.upper()
            if rev:
                cur.rev = rev
            self.caret = (ei, off + len(txt))
            self.anchor = self.caret
        else:
            tail_txt = cur.text[off:]
            tail_fmt = cur.fmt[off:] if cur.fmt else []
            rm_tail = sc.rev_chars(cur)[off:]
            cur.text = cur.text[:off] + pasted[0].text
            if cur.fmt or pasted[0].fmt:
                f0 = list(cur.fmt[:off]) if cur.fmt else [sc.PLAIN] * off
                f1 = list(pasted[0].fmt) if pasted[0].fmt else [sc.PLAIN] * len(pasted[0].text)
                cur.fmt = f0 + f1
            if not cur.text[:off] and pasted[0].kind in sc.ELEMENTS:
                cur.kind = pasted[0].kind
                cur.align = pasted[0].align
            if cur.kind in sc.CAPS:
                cur.text = cur.text.upper()
            if rev:
                cur.rev = rev
            mid = [sc.Element(e.kind, e.text.upper() if e.kind in sc.CAPS else e.text,
                              rev or e.rev, list(e.fmt), dual=e.dual, align=e.align,
                              revmap=([rev] * len(e.text) if rev else sc.rev_chars(e)))
                   for e in pasted[1:-1]]
            last_p = pasted[-1]
            end_el = sc.Element(last_p.kind, last_p.text + tail_txt, rev or last_p.rev, dual=last_p.dual, align=last_p.align)
            if last_p.fmt or tail_fmt:
                f0 = list(last_p.fmt) if last_p.fmt else [sc.PLAIN] * len(last_p.text)
                f1 = list(tail_fmt) if tail_fmt else [sc.PLAIN] * len(tail_txt)
                end_el.fmt = f0 + f1
            if end_el.kind in sc.CAPS:
                end_el.text = end_el.text.upper()
            rm_end = ([rev] * len(last_p.text) if rev else sc.rev_chars(last_p)) + rm_tail
            if len(rm_end) == len(end_el.text):
                sc.set_revmap(end_el, rm_end)
            ins_list = mid + [end_el]
            self.elements[ei + 1:ei + 1] = ins_list
            new_ei = ei + len(ins_list)
            self.caret = (new_ei, len(last_p.text))
            self.anchor = self.caret
        self._after_edit()

    def set_kind(self, kind):
        (s_el, _s_off), (e_el, _e_off) = self.sel_bounds() if self.has_selection() else (self.caret, self.caret)
        if kind == sc.IMAGE:
            self.frame.SetStatusText(S('STATUS_TEXT', 'use_document_insert_image_to_put_a_picture'), 0)
            return
        touched = [ei for ei in range(s_el, e_el + 1) if not self.omitted[ei] and self.elements[ei].kind != sc.IMAGE]
        if not touched:
            return
        self._push_undo(S('UI_TEXT', 'element_type'))
        rev = self.frame.current_rev()
        for ei in touched:
            el = self.elements[ei]
            if el.kind != kind:
                el.align = ""
            el.kind = kind
            if kind != sc.CHARACTER:
                el.dual = False
            if rev:
                el.rev = rev
            if kind in sc.CAPS:
                up = el.text.upper()
                if len(up) == len(el.text):
                    el.text = up
                else:
                    el.text = up
                    el.fmt = []
            elif kind == sc.PAREN and not el.text.strip():
                el.text = "()"
                el.fmt = []
                if ei == self.caret[0]:
                    self.caret = (ei, 1)
                    self.anchor = self.caret
        self._after_edit()
        safe_focus(self)
        self.frame.sync_ui()
        self.frame.schedule_suggest()

    def set_align(self, align):
        if self.margin.active:
            self.margin.set_align(align if align in ("left", "center", "right") else "left")
            safe_focus(self)
            return
        (s_el, _s_off), (e_el, _e_off) = self.sel_bounds() if self.has_selection() else (self.caret, self.caret)
        touched = [ei for ei in range(s_el, e_el + 1) if not self.omitted[ei]]
        if not touched:
            return
        self._push_undo("Alignment")
        rev = self.frame.current_rev()
        for ei in touched:
            el = self.elements[ei]
            el.align = "" if (align is None or align == sc.default_align(el.kind)) else align
            if rev:
                el.rev = rev
        self._after_edit()
        safe_focus(self)
        self.frame.sync_ui()

    def char_state(self):
        if not self.has_selection():
            fl = self.typing_style[0]
            return (bool(fl & 1), bool(fl & 2), bool(fl & 4), bool(fl & 8))
        (s_el, s_off), (e_el, e_off) = self.sel_bounds()
        b = i = u = x = True
        any_chars = False
        for ei in range(s_el, e_el + 1):
            if self.omitted[ei]:
                continue
            el = self.elements[ei]
            a = s_off if ei == s_el else 0
            z = e_off if ei == e_el else len(el.text)
            for k in range(a, z):
                any_chars = True
                fl = el.fmt[k][0] if (el.fmt and k < len(el.fmt)) else 0
                if not (fl & 1):
                    b = False
                if not (fl & 2):
                    i = False
                if not (fl & 4):
                    u = False
                if not (fl & 8):
                    x = False
        return (b, i, u, x) if any_chars else (False, False, False, False)

    def apply_char(self, which):
        bit = {"bold": 1, "italic": 2, "underline": 4, "strike": 8}[which]
        b, it, u, x = self.char_state()
        cur_on = {"bold": b, "italic": it, "underline": u, "strike": x}[which]
        if not self.has_selection():
            fl, fg, bg = self.typing_style
            fl = (fl & ~bit) if cur_on else (fl | bit)
            self.typing_style = (fl, fg, bg)
            safe_focus(self)
            self.frame.sync_ui()
            return
        self._push_undo(S('UI_TEXT', 'formatting'))
        (s_el, s_off), (e_el, e_off) = self.sel_bounds()
        rev = self.frame.current_rev()
        for ei in range(s_el, e_el + 1):
            if self.omitted[ei]:
                continue
            el = self.elements[ei]
            a = s_off if ei == s_el else 0
            z = e_off if ei == e_el else len(el.text)
            if z <= a:
                continue
            if len(el.fmt) != len(el.text):
                el.fmt = [sc.PLAIN] * len(el.text)
            for k in range(a, z):
                fl, fg, bg = el.fmt[k]
                fl = (fl & ~bit) if cur_on else (fl | bit)
                el.fmt[k] = (fl, fg, bg)
            if rev:
                sc.mark_chars(el, a, z, rev)
        self._after_edit()
        safe_focus(self)
        self.frame.sync_ui()

    def apply_color(self, kind, hexc):
        idx = 1 if kind == "fg" else 2
        val = hexc or ""
        if not self.has_selection():
            st = list(self.typing_style)
            st[idx] = val
            self.typing_style = tuple(st)
            safe_focus(self)
            return
        self._push_undo(S('UI_TEXT', 'color'))
        (s_el, s_off), (e_el, e_off) = self.sel_bounds()
        rev = self.frame.current_rev()
        for ei in range(s_el, e_el + 1):
            if self.omitted[ei]:
                continue
            el = self.elements[ei]
            a = s_off if ei == s_el else 0
            z = e_off if ei == e_el else len(el.text)
            if z <= a:
                continue
            if len(el.fmt) != len(el.text):
                el.fmt = [sc.PLAIN] * len(el.text)
            for k in range(a, z):
                st = list(el.fmt[k])
                st[idx] = val
                el.fmt[k] = tuple(st)
            if rev:
                sc.mark_chars(el, a, z, rev)
        self._after_edit()
        safe_focus(self)

    def move_scene(self, delta, at=None):
        starts = [i for i, e in enumerate(self.elements) if e.kind == sc.SCENE]
        if not starts:
            return False
        cur_ei = self.caret[0] if at is None else at
        cur = [i for i, s0 in enumerate(starts) if s0 <= cur_ei]
        if not cur:
            return False
        j = cur[-1]
        k = j + delta
        if not 0 <= k < len(starts):
            return False
        if self.elements[starts[j]].sub:
            if not self.elements[starts[k]].sub:
                return False
            units, u, w = [[b] for b in range(len(starts))], j, k
        else:
            units = []
            for b, s0 in enumerate(starts):
                if self.elements[s0].sub and units:
                    units[-1].append(b)
                else:
                    units.append([b])
            u = [n for n, g in enumerate(units) if j in g][0]
            w = u + delta
            if not 0 <= w < len(units):
                return False
        self._push_undo(S('UI_TEXT', 'move_scene'))
        bounds = starts + [len(self.elements)]
        blocks = [self.elements[bounds[i]:bounds[i + 1]] for i in range(len(starts))]
        units[u], units[w] = units[w], units[u]
        self.elements = self.elements[:starts[0]] + [e for g in units for b in g for e in blocks[b]]
        head = starts[0] + sum(len(blocks[b]) for g in units[:w] for b in g)
        self.caret = (head, 0)
        self.anchor = self.caret
        self._after_edit()
        return True

    def toggle_omit(self, at=None):
        starts = [i for i, e in enumerate(self.elements) if e.kind == sc.SCENE and e.text.strip()]
        if not starts:
            self.frame.SetStatusText(S('STATUS_TEXT', 'there_is_no_scene_to_omit'), 0)
            return
        if at is not None:
            heads = [at] if at in starts else []
        else:
            (s_el, _), (e_el, _) = self.sel_bounds() if self.has_selection() else (self.caret, self.caret)
            heads = []
            for k, st in enumerate(starts):
                end = starts[k + 1] if k + 1 < len(starts) else len(self.elements)
                if st <= e_el and end > s_el:
                    heads.append(st)
        if not heads:
            self.frame.SetStatusText(S('STATUS_TEXT', 'put_the_caret_inside_a_scene_first'), 0)
            return
        self._push_undo(S('UI_TEXT', 'omit_restore_scene'))
        omit = not all(self.elements[h].omit for h in heads)
        target = self.frame.current_rev()
        for h in heads:
            self.elements[h].omit = omit
            if target:
                self.elements[h].rev = target
        self.caret = (heads[0], 0)
        self.anchor = self.caret
        self._after_edit()
        self.frame.SetStatusText(
            (S('UI_TEXT', 'omitted_d_scene_s') if omit else S('UI_TEXT', 'restored_d_scene_s')) % len(heads), 0
        )

    def _scene_block(self, head):
        end = head + 1
        while end < len(self.elements) and self.elements[end].kind not in (sc.SCENE, sc.ACT, sc.END_ACT):
            end += 1
        return head, end

    def _scene_family_end(self, head):
        end = self._scene_block(head)[1]
        if not self.elements[head].sub:
            while end < len(self.elements) and self.elements[end].kind == sc.SCENE and self.elements[end].sub:
                end = self._scene_block(end)[1]
        return end

    def toggle_subscene(self, at=None):
        head = self.scene_head_at() if at is None else at
        if head is None or not (0 <= head < len(self.elements)) or self.elements[head].kind != sc.SCENE:
            self.frame.SetStatusText(S('STATUS_TEXT', 'put_the_caret_inside_a_scene_first'), 0)
            return False
        el = self.elements[head]
        if not el.sub and not any(e.kind == sc.SCENE for e in self.elements[:head]):
            self.frame.SetStatusText(S('STATUS_TEXT', 'subscene_needs_main_scene'), 0)
            return False
        self._push_undo(S('DIALOG_LABELS', 'undo_make_main_scene') if el.sub else S('DIALOG_LABELS', 'undo_make_sub_scene'))
        el.sub = not el.sub
        self._after_edit()
        return True

    def add_subscene(self, at=None):
        head = self.scene_head_at() if at is None else at
        if head is None or not (0 <= head < len(self.elements)) or self.elements[head].kind != sc.SCENE:
            self.frame.SetStatusText(S('STATUS_TEXT', 'put_the_caret_inside_a_scene_first'), 0)
            return False
        end = self._scene_family_end(head)
        self._push_undo(S('DIALOG_LABELS', 'undo_add_sub_scene'))
        new = sc.Element(sc.SCENE, "")
        new.sub = True
        self.elements.insert(end, new)
        self.caret = (end, 0)
        self.anchor = self.caret
        self.goal_x = None
        self._after_edit()
        return True

    def spell_active(self):
        return self.spell_on and self.frame.speller.available

    def spell_changed(self):
        self._spell_cache.clear()
        self.Refresh(False)

    def _spell_spans(self, text):
        spans = self._spell_cache.get(text)
        if spans is None:
            sp = self.frame.speller
            spans = [(m.start(), m.end()) for m in WORD_RE.finditer(text)
                     if len(m.group()) > 1 and not sp.check(m.group())]
            if len(self._spell_cache) > 4000:
                self._spell_cache.clear()
            self._spell_cache[text] = spans
        return spans

    def _draw_squiggles(self, dc, ln, x_start, ly_i, row_h_i):
        ei, off = self.caret
        if self._spell_typing is not None and self._spell_typing != self.caret:
            self._spell_typing = None
        typing = self._spell_typing is not None
        y = ly_i + row_h_i - 1
        dc.SetPen(wx.Pen(wx.Colour(215, 45, 45), 1))
        for a, b in self._spell_spans(ln.text):
            if typing and ln.src == ei and ln.c0 + a - ln.pre <= off <= ln.c0 + b - ln.pre:
                continue
            x0 = int(round(self._char_x_in_line(dc, ln, x_start, a)))
            x1 = int(round(self._char_x_in_line(dc, ln, x_start, b)))
            pts, x, up = [], x0, False
            while x < x1:
                pts.append(wx.Point(x, y - (2 if up else 0)))
                x += 2
                up = not up
            pts.append(wx.Point(x1, y - (2 if up else 0)))
            if len(pts) > 1:
                dc.DrawLines(pts)

    def spell_word_at(self, pos):
        ei, off = pos
        if not (0 <= ei < len(self.elements)):
            return None
        el = self.elements[ei]
        if el.kind in sc.CAPS or el.omit:
            return None
        sp = self.frame.speller
        for m in WORD_RE.finditer(el.text):
            if m.start() <= off <= m.end():
                w = m.group()
                if len(w) > 1 and not sp.check(w):
                    return ei, m.start(), m.end(), w
                return None
        return None

    def spell_next(self, ei, off):
        sp = self.frame.speller
        for i in range(ei, len(self.elements)):
            el = self.elements[i]
            if el.kind in sc.CAPS or el.omit:
                continue
            for m in WORD_RE.finditer(el.text):
                if i == ei and m.start() < off:
                    continue
                w = m.group()
                if len(w) > 1 and not sp.check(w):
                    return i, m.start(), m.end(), w
        return None

    def scene_head_at(self, ei=None):
        ei = self.caret[0] if ei is None else ei
        for i in range(min(ei, len(self.elements) - 1), -1, -1):
            if self.elements[i].kind == sc.SCENE:
                return i
        return None

    def goto_element(self, ei, off=0):
        ei = max(0, min(ei, len(self.elements) - 1))
        self.caret = (ei, off)
        self.anchor = self.caret
        self.goal_x = None
        self._reset_blink()
        self.ensure_caret_visible()
        self.Refresh(False)
        self.frame.on_caret_moved() if hasattr(self.frame, "on_caret_moved") else None

    def goto_page(self, n):
        pages = self.layout.pages
        if not pages:
            return False
        pi = max(0, min(n - 1, len(pages) - 1))
        for ln in pages[pi]:
            if ln.src is not None:
                self.goto_element(ln.src, ln.c0)
                return True
        return False

    def goto_scene(self, n):
        heads = [i for i, e in enumerate(self.elements)
                 if e.kind == sc.SCENE and e.text.strip() and not e.omit]
        if not heads:
            return False
        self.goto_element(heads[max(0, min(n - 1, len(heads) - 1))])
        return True

    def select_scene(self):
        head = self.scene_head_at()
        if head is None:
            return False
        a, b = self._scene_block(head)
        self.anchor = (a, 0)
        self.caret = (b - 1, len(self.elements[b - 1].text))
        self._reset_blink()
        self.Refresh(False)
        return True

    def change_case(self, mode):
        if self.has_selection():
            (s_el, s_off), (e_el, e_off) = self.sel_bounds()
        else:
            ei, off = self.caret
            t = self.elements[ei].text
            a, b = off, off
            while a > 0 and (t[a - 1].isalnum() or t[a - 1] in "'-"):
                a -= 1
            while b < len(t) and (t[b].isalnum() or t[b] in "'-"):
                b += 1
            if a == b:
                return False
            s_el, s_off, e_el, e_off = ei, a, ei, b

        def conv(s):
            if mode == "upper":
                return s.upper()
            if mode == "lower":
                return s.lower()
            if mode == "title":
                return re.sub(r"[A-Za-z][A-Za-z']*", lambda m: m.group(0)[0].upper() + m.group(0)[1:].lower(), s)
            return s.lower() if s == s.upper() else s.upper()

        self._push_undo(S('UI_TEXT', 'change_case'))
        changed = False
        for ei in range(s_el, e_el + 1):
            el = self.elements[ei]
            a = s_off if ei == s_el else 0
            b = e_off if ei == e_el else len(el.text)
            new = conv(el.text[a:b])
            if len(new) != b - a:
                continue
            if el.kind in sc.CAPS and mode in ("lower", "title"):
                continue
            if new != el.text[a:b]:
                el.text = el.text[:a] + new + el.text[b:]
                self._mark_revised(ei)
                changed = True
        if changed:
            self._after_edit()
        return changed

    def duplicate_scene(self, head):
        if not (0 <= head < len(self.elements)) or self.elements[head].kind != sc.SCENE:
            return False
        a, b = self._scene_block(head)
        self._push_undo(S('UI_TEXT', 'duplicate_scene'))
        copy = [e.clone() for e in self.elements[a:b]]
        self.elements[b:b] = copy
        self.caret = (b, 0)
        self.anchor = self.caret
        self._after_edit()
        return True

    def delete_scene(self, head):
        if not (0 <= head < len(self.elements)) or self.elements[head].kind != sc.SCENE:
            return False
        a, b = self._scene_block(head)
        self._push_undo(S('UI_TEXT', 'delete_scene_2'))
        del self.elements[a:b]
        if not self.elements:
            self.elements = [sc.Element(sc.SCENE, "")]
        self.caret = (min(a, len(self.elements) - 1), 0)
        self.anchor = self.caret
        self._after_edit()
        return True

    def restore_all_omitted(self):
        heads = [i for i, e in enumerate(self.elements) if e.kind == sc.SCENE and e.omit]
        if not heads:
            return 0
        self._push_undo(S('UI_TEXT', 'restore_all_omitted_scenes'))
        target = self.frame.current_rev()
        for h in heads:
            self.elements[h].omit = False
            if target:
                self.elements[h].rev = target
        self._after_edit()
        return len(heads)

    def set_note(self, ei, text):
        if not (0 <= ei < len(self.elements)):
            return False
        text = sc.clean_note(text)
        if text == self.elements[ei].note:
            return False
        self._push_undo(S('UI_TEXT', 'script_note'))
        self.elements[ei].note = text
        self._note_hover = None
        self.UnsetToolTip()
        self._after_edit()
        return True

    def apply_timing_notes(self, notes):
        todo = {i: t for i, t in notes.items() if 0 <= i < len(self.elements) and self.elements[i].note != t}
        if not todo:
            return 0
        self._push_undo(S('POST_TEXT', 'ts_undo'))
        for i, t in todo.items():
            self.elements[i].note = t
        self._note_hover = None
        self.UnsetToolTip()
        self._after_edit()
        return len(todo)

    def set_synopsis(self, head, text):
        if not (0 <= head < len(self.elements)) or self.elements[head].kind != sc.SCENE:
            return False
        text = sc.clean_note(text)
        if text == self.elements[head].synopsis:
            return False
        self._push_undo(S('UI_TEXT', 'scene_synopsis'))
        self.elements[head].synopsis = text
        self._after_edit()
        return True

    def set_scene_color(self, head, color):
        if not (0 <= head < len(self.elements)) or self.elements[head].kind != sc.SCENE:
            return False
        if color == self.elements[head].card:
            return False
        self._push_undo(S('UI_TEXT', 'scene_colour'))
        self.elements[head].card = color
        self._after_edit()
        return True

    def apply_cards(self, cards, focus=None):
        new = sc.apply_cards(self.elements, cards)
        key = lambda e: (e.kind, e.text, e.omit, e.note, e.synopsis, e.card, e.sub)
        if [key(e) for e in new] == [key(e) for e in self.elements]:
            return False
        edited = [bool(c.get("head") is not None and c["head"] < len(self.elements)
                       and c.get("heading", "") != self.elements[c["head"]].text) for c in cards]
        self._push_undo(S('UI_TEXT', 'index_cards_2'))
        self.elements = new
        sc.settle_revisions(self.elements)
        heads = [i for i, e in enumerate(self.elements) if e.kind == sc.SCENE]
        target = self.frame.current_rev()
        for k, h in enumerate(heads[:len(cards)]):
            if target and edited[k] and self.elements[h].text:
                sc.mark_chars(self.elements[h], 0, len(self.elements[h].text), target)
        fi = focus if (focus is not None and 0 <= focus < len(heads)) else 0
        self.caret = (heads[fi] if heads else 0, 0)
        self.anchor = self.caret
        self.goal_x = None
        self._ac = None
        self._after_edit()
        return True

    def recase_for_format(self):
        todo = [e for e in self.elements if e.kind in sc.CAPS and e.text != e.text.upper()
                and len(e.text.upper()) == len(e.text)]
        if not todo:
            return False
        for e in todo:
            e.text = e.text.upper()
            e.snap = (e.text, e.rev)
        return True

    def _block_start(self, ei):
        i = ei
        while i >= 0 and self.elements[i].kind in sc.SPEECH:
            i -= 1
        return i if i >= 0 and self.elements[i].kind == sc.CHARACTER else None

    def dual_state(self):
        if not self.elements:
            return False
        ci = self._block_start(min(self.caret[0], len(self.elements) - 1))
        if ci is None:
            return False
        rights = sc.dual_right_map(self.elements)
        return ci in rights or ci in rights.values()

    def reply(self):
        if self.is_omitted_pos():
            self.frame.SetStatusText(S('STATUS_TEXT', 'omitted_scene_press_ctrl_shift_o_to_restore'), 0)
            return

        def base(t):
            return re.sub(r"\s*\([^)]*\)\s*$", "", t.strip()).strip().upper()

        els = self.elements
        ei = self.caret[0]
        cur = other = None
        for i in range(min(ei, len(els) - 1), -1, -1):
            e = els[i]
            if i < len(self.omitted) and self.omitted[i]:
                continue
            if e.kind in (sc.SCENE, sc.ACT):
                break
            if e.kind == sc.CHARACTER and base(e.text):
                if cur is None:
                    cur = base(e.text)
                elif base(e.text) != cur:
                    other = base(e.text)
                    break
        if cur is None or other is None:
            self.frame.SetStatusText(S('STATUS_TEXT', 'reply_needs_two_different_speakers_earlier'), 0)
            return
        self._push_undo(S('UI_TEXT', 'reply'))
        rev = self.frame.current_rev()
        el = els[ei]
        if el.kind != sc.IMAGE and not el.text.strip():
            el.kind, el.text, el.fmt, el.align, el.dual = sc.CHARACTER, other, [], "", False
            el.revmap = []
            if rev:
                el.rev = rev
            cue = ei
        else:
            ins = ei + 1
            if el.kind in sc.SPEECH or el.kind == sc.CHARACTER:
                while ins < len(els) and els[ins].kind in sc.SPEECH and not (ins < len(self.omitted) and self.omitted[ins]):
                    ins += 1
            els.insert(ins, sc.Element(sc.CHARACTER, other, rev))
            cue = ins
        nxt = sc.NEXT_ELEMENT.get(sc.CHARACTER, sc.DIALOGUE)
        els.insert(cue + 1, sc.Element(nxt, "()" if nxt == sc.PAREN else "", rev))
        self.caret = self.anchor = (cue + 1, 1 if nxt == sc.PAREN else 0)
        self._ac = None
        self.goal_x = None
        self._after_edit()
        self.frame.SetStatusText(S('STATUS_TEXT', 'reply', other=other), 0)
        safe_focus(self)

    def toggle_dual(self):
        if self.is_omitted_pos():
            self.frame.SetStatusText(S('STATUS_TEXT', 'omitted_scene_press_ctrl_shift_o_to_restore'), 0)
            self.frame.sync_ui()
            return
        ci = self._block_start(self.caret[0])
        if ci is None:
            self.frame.SetStatusText(S('STATUS_TEXT', 'put_the_cursor_in_a_character_dialogue_block'), 0)
            self.frame.sync_ui()
            return
        rights = sc.dual_right_map(self.elements)
        if ci in rights or ci in rights.values():
            ri = ci if ci in rights else next(r for r, l in rights.items() if l == ci)
            self._push_undo(S('UI_TEXT', 'dual_dialogue_3'))
            self.elements[ri].dual = False
            self._mark_revised(ri)
        else:
            el = self.elements[ci]
            el.dual = True
            ok = ci in sc.dual_right_map(self.elements)
            el.dual = False
            if not ok:
                self.frame.SetStatusText(
                    S('STATUS_TEXT', 'dual_dialogue_needs_a_character_name_and_a'), 0)
                self.frame.sync_ui()
                return
            self._push_undo(S('UI_TEXT', 'dual_dialogue_3'))
            el.dual = True
            self._mark_revised(ci)
        self._after_edit()
        safe_focus(self)
        self.frame.sync_ui()

    def toggle_pbreak(self):
        (s_el, _a), (e_el, _b) = self.sel_bounds() if self.has_selection() else (self.caret, self.caret)
        touched = [ei for ei in range(s_el, e_el + 1) if not self.omitted[ei]]
        if not touched:
            return
        on = not all(self.elements[ei].pbreak for ei in touched)
        self._push_undo(S('UI_TEXT', 'page_break'))
        for ei in touched:
            self.elements[ei].pbreak = on
        self._after_edit()
        safe_focus(self)
        self.frame.sync_ui()
        self.frame.SetStatusText(S('STATUS_TEXT', 'this_paragraph_starts_a_new_page') if on else S('STATUS_TEXT', 'page_break_before_removed'), 0)

    def set_revision_marks(self, mark):
        rev = self.frame.current_rev() if mark else 0
        if mark and not rev:
            return False
        if self.has_selection():
            (s_el, s_off), (e_el, e_off) = self.sel_bounds()
        else:
            s_el = e_el = self.caret[0]
            s_off, e_off = 0, len(self.elements[s_el].text)
        spans = []
        for ei in range(s_el, e_el + 1):
            el = self.elements[ei]
            a = s_off if ei == s_el else 0
            z = e_off if ei == e_el else len(el.text)
            spans.append((el, a, z))
        self._push_undo(S('UI_TEXT', 'mark_revision') if mark else S('UI_TEXT', 'unmark_revision'))
        for el, a, z in spans:
            if el.text:
                sc.mark_chars(el, a, z, rev)
            else:
                el.rev = rev
                el.revmap = []
                el.snap = (el.text, rev)
        self._after_edit()
        return True

    def clear_revisions(self):
        if not any(e.rev for e in self.elements):
            return
        self._push_undo(S('UI_TEXT', 'clear_revisions'))
        sc.clear_revision_marks(self.elements)
        self._after_edit()


class RulerBar(wx.Panel):
    HEIGHT = 30
    ACCENT = (52, 108, 200)

    def __init__(self, parent, frame):
        super().__init__(parent, style=wx.BORDER_NONE)
        self.frame = frame
        self.SetMinSize((-1, self.HEIGHT))
        self.SetBackgroundStyle(wx.BG_STYLE_PAINT)
        self.Bind(wx.EVT_ERASE_BACKGROUND, lambda e: None)
        self.state = None
        self._font = wx.Font(8, wx.FONTFAMILY_SWISS, wx.FONTSTYLE_NORMAL, wx.FONTWEIGHT_NORMAL)
        self.Bind(wx.EVT_PAINT, self.on_paint)
        self.Bind(wx.EVT_SIZE, self.on_size)

    def on_size(self, evt):
        evt.Skip()
        self.Refresh(False)

    def set_state(self, state, tip):
        if state == self.state:
            return
        self.state = state
        self.SetToolTip(tip)
        self.Refresh(False)

    def on_paint(self, evt):
        dc = wx.AutoBufferedPaintDC(self)
        f = self.frame
        wbg, wfg = f._tc("window_bg"), f._tc("window_fg")
        page_bg, page_fg = f._tc("page_bg"), f._tc("page_fg")
        w, h = self.GetClientSize()
        dc.SetBackground(wx.Brush(blend(wbg, f._tc("desk_bg"), 0.45)))
        dc.Clear()
        dc.SetPen(wx.Pen(blend(wbg, wfg, 0.3)))
        dc.DrawLine(0, h - 1, w, h - 1)
        if not self.state:
            return
        scroll_x, page_x, col_px, col, width, _label = self.state
        x0 = page_x - scroll_x
        cols_f = sc.PAGE_W / sc.CW
        cols = int(cols_f)
        top, bot = 3, h - 4
        xl = x0 + col * col_px
        xr = x0 + (col + width) * col_px
        outside = blend(page_bg, wfg, 0.14)

        dc.SetPen(wx.Pen(blend(wbg, wfg, 0.35)))
        dc.SetBrush(wx.Brush(outside))
        dc.DrawRectangle(int(round(x0)), top, int(round(cols_f * col_px)) + 1, bot - top)
        dc.SetPen(wx.TRANSPARENT_PEN)
        dc.SetBrush(wx.Brush(page_bg))
        dc.DrawRectangle(int(round(xl)), top + 1, max(1, int(round(xr - xl))), bot - top - 1)

        dc.SetFont(self._font)
        dc.SetTextForeground(blend(page_bg, page_fg, 0.75))
        tick = wx.Pen(blend(page_bg, page_fg, 0.6))
        dc.SetPen(tick)
        for i in range(cols + 1):
            if i % 10 == 0:
                ln = 9
            elif i % 5 == 0:
                ln = 6
            elif col_px >= 4:
                ln = 3
            else:
                continue
            x = int(round(x0 + i * col_px))
            dc.DrawLine(x, bot - 1, x, bot - 1 - ln)
            if i and i % 10 == 0 and i < cols:
                label = str(i // 10)
                tw, th = dc.GetTextExtent(label)
                dc.DrawText(label, x - tw // 2, top + 1)

        acc = wx.Colour(*self.ACCENT)
        dc.SetPen(wx.Pen(acc, 1))
        dc.SetBrush(wx.Brush(acc))
        for x in (xl, xr):
            x = int(round(x))
            dc.DrawLine(x, top, x, bot)
            dc.DrawPolygon([wx.Point(x - 5, top), wx.Point(x + 5, top), wx.Point(x, top + 8)])


class TitlePageView(wx.ScrolledWindow):

    def __init__(self, parent, frame):
        super().__init__(parent, style=wx.VSCROLL | wx.HSCROLL | wx.WANTS_CHARS | wx.NO_BORDER)
        self.frame = frame
        self.SetBackgroundStyle(wx.BG_STYLE_PAINT)
        self.Bind(wx.EVT_ERASE_BACKGROUND, lambda e: None)
        self.SetScrollRate(14, 14)

        self.zoom = 1.0
        self._zoom_base = 1.0
        self._ppi = wx.ScreenDC().GetPPI()[0] or 96
        self._fonts = {}
        self._mdc = None
        self._wcache = {}

        self.field = "title"
        self.caret = 0
        self.anchor = 0
        self.goal_x = None
        self.lines = []

        self._undo = []
        self._redo = []
        self._last_tag = ""
        self._last_time = 0.0
        self._base = None
        self._base_clean = False

        self._caret_on = True
        self._blink = wx.Timer(self)
        self._blink.Start(530)
        self._dragging = False
        self._word_drag = None
        self._cursor_ibeam = None

        self.Bind(wx.EVT_PAINT, self.on_paint)
        self.Bind(wx.EVT_SIZE, self.on_size)
        if hasattr(wx, "EVT_DPI_CHANGED"):
            self.Bind(wx.EVT_DPI_CHANGED, lambda e: (self.rebuild_fonts(), e.Skip()))
        self.Bind(wx.EVT_LEFT_DOWN, self.on_left_down)
        self.Bind(wx.EVT_LEFT_DCLICK, self.on_left_dclick)
        self.Bind(wx.EVT_LEFT_UP, self.on_left_up)
        self.Bind(wx.EVT_MOTION, self.on_motion)
        self.Bind(wx.EVT_MOUSE_CAPTURE_LOST, lambda e: self._end_drag())
        self.Bind(wx.EVT_MOUSEWHEEL, self.on_wheel)
        self.Bind(wx.EVT_KEY_DOWN, self.on_key_down)
        self.Bind(wx.EVT_CHAR, self.on_char)
        self.Bind(wx.EVT_SET_FOCUS, self.on_focus)
        self.Bind(wx.EVT_KILL_FOCUS, self.on_focus)
        self.Bind(wx.EVT_TIMER, self.on_blink, self._blink)
        try:
            self.EnableTouchEvents(wx.TOUCH_ZOOM_GESTURE)
            self.Bind(wx.EVT_GESTURE_ZOOM, self.on_gesture_zoom)
        except Exception:
            pass

        self.rebuild_fonts()
        self.relayout()

    def title_values(self):
        return {k: (self.frame.meta.get(k) or "") for k in sc.TITLE_FIELDS}

    def begin_session(self):
        self._undo.clear()
        self._redo.clear()
        self._last_tag = ""
        self._base = self.title_values()
        self._base_clean = not self.frame.view.is_modified()

    def commit_session(self):
        if self._base is None:
            return
        base, clean = self._base, self._base_clean
        now = self.title_values()
        self._undo.clear()
        self._redo.clear()
        self._last_tag = ""
        self._base, self._base_clean = now, False
        if now != base:
            self.frame.view.push_override(base, S('UI_TEXT', 'title_page_3'), clean)

    def end_session(self):
        self.commit_session()
        self._base = None

    def discard_session(self):
        self._base = None
        self._undo.clear()
        self._redo.clear()
        self._last_tag = ""

    def reset(self):
        self._undo.clear()
        self._redo.clear()
        self._last_tag = ""
        self._base = None
        self.field, self.caret, self.anchor, self.goal_x = "title", 0, 0, None
        self.rebuild_fonts()
        self.relayout()

    def rebuild_fonts(self):
        face, base_pt = script_font_spec(self.frame, self.frame.meta.get("title_font_family"))
        pt = max(5.0, base_pt * self.zoom)
        self._fonts = {False: make_wx_font(face, pt, False, False),
                       True: make_wx_font(face, pt, True, False)}
        self._wcache.clear()
        self._mdc = None
        self._update_virtual_size()
        self.Refresh(False)

    def relayout(self):
        self.lines = sc.title_layout(self.frame.meta, ghosts=True)
        v = self._val()
        self.caret = max(0, min(self.caret, len(v)))
        self.anchor = max(0, min(self.anchor, len(v)))
        self._update_virtual_size()
        self.Refresh(False)

    def set_zoom(self, z):
        self.zoom = max(0.5, min(3.0, z))
        self.rebuild_fonts()
        self.ensure_caret_visible()

    def focus_field(self, field="title"):
        self.field = field
        v = self._val()
        self.caret = self.anchor = len(v)
        self.goal_x = None
        self._reset_blink()
        self.Refresh(False)

    def _geom(self):
        s = (self._ppi / 72.0) * self.zoom
        pw = max(120, int(round(sc.PAGE_W * s)))
        ph = max(160, int(round(sc.PAGE_H * s)))
        pad = max(8, int(round(DESK_PAD_PT * s)))
        px = max(pad, (self.GetClientSize()[0] - pw) // 2)
        return s, pw, ph, px, pad

    def _update_virtual_size(self):
        s, pw, ph, px, pad = self._geom()
        self.SetVirtualSize((pw + pad * 2, ph + pad * 2))

    def _tw(self, text, bold=False):
        if not text:
            return 0
        key = (text, bold)
        w = self._wcache.get(key)
        if w is None:
            if self._mdc is None:
                self._mdc = wx.ClientDC(self)
            self._mdc.SetFont(self._fonts[bold])
            w = self._mdc.GetTextExtent(text)[0]
            if len(self._wcache) > 5000:
                self._wcache.clear()
            self._wcache[key] = w
        return w

    def _anchor_x(self, align, w, g):
        s, pw, ph, px, pad = g
        if align == "center":
            return px + (pw - w) / 2.0
        if align == "right":
            return px + sc.TITLE_RIGHT_X * s - w
        return px + sc.TITLE_LEFT_X * s

    def _line_x(self, ln, g):
        return self._anchor_x(ln.align, self._tw(ln.text.rstrip(), ln.bold), g)

    def _extent(self, ln, g):
        shown = ln.text.rstrip() or ln.hint
        w = self._tw(shown, ln.bold)
        x0 = self._anchor_x(ln.align, w, g)
        return x0, x0 + w

    def _line_top(self, ln, g):
        return g[4] + (ln.base - 9.0) * g[0]

    def _caret_line(self, field, off):
        best = None
        for ln in self.lines:
            if ln.field != field:
                continue
            if best is None or ln.start <= off:
                best = ln
        if best is None:
            return None, 0
        return best, max(0, min(off - best.start, len(best.text)))

    def _caret_x(self, ln, rel, g):
        return self._line_x(ln, g) + self._tw(ln.text[:rel], ln.bold)

    def _offset_at(self, ln, x, g):
        x0 = self._line_x(ln, g)
        t = ln.text
        best, bd = 0, abs(x - x0)
        for k in range(1, len(t) + 1):
            d = abs(x - (x0 + self._tw(t[:k], ln.bold)))
            if d < bd:
                best, bd = k, d
        return ln.start + best

    def _hit(self, cx, cy, only_field=None):
        vx, vy = self.CalcUnscrolledPosition(cx, cy)
        g = self._geom()
        s, pw, ph, px, pad = g
        if only_field is None and not (px <= vx <= px + pw and pad <= vy <= pad + ph):
            return None
        best, bscore = None, None
        for ln in self.lines:
            if only_field is not None and ln.field != only_field:
                continue
            top = self._line_top(ln, g)
            row = 12.0 * s
            dy = 0 if top <= vy <= top + row else min(abs(vy - top), abs(vy - top - row))
            x0, x1 = self._extent(ln, g)
            dx = 0 if x0 <= vx <= x1 else min(abs(vx - x0), abs(vx - x1))
            score = dy * 2.0 + dx
            if bscore is None or score < bscore:
                best, bscore = ln, score
        if best is None:
            return None
        return best, self._offset_at(best, vx, g)

    def _val(self, field=None):
        return self.frame.meta.get(field or self.field) or ""

    def has_selection(self):
        return self.caret != self.anchor

    def sel_range(self):
        return min(self.caret, self.anchor), max(self.caret, self.anchor)

    @staticmethod
    def _word_left(v, i):
        while i > 0 and v[i - 1].isspace():
            i -= 1
        while i > 0 and not v[i - 1].isspace():
            i -= 1
        return i

    @staticmethod
    def _word_right(v, i):
        n = len(v)
        while i < n and not v[i].isspace():
            i += 1
        while i < n and v[i].isspace():
            i += 1
        return i

    def _snapshot(self):
        return ({k: (self.frame.meta.get(k) or "") for k in sc.TITLE_FIELDS},
                self.field, self.caret, self.anchor)

    def _restore(self, snap):
        vals, self.field, self.caret, self.anchor = snap
        self.frame.meta.update(vals)
        self.goal_x = None
        self._last_tag = ""
        self.relayout()
        self.ensure_caret_visible()
        self._reset_blink()

    def can_undo(self):
        return bool(self._undo)

    def can_redo(self):
        return bool(self._redo)

    def _push_undo(self, tag, coalesce=False):
        self.frame.guard_edit()
        now = time.monotonic()
        self.frame.view._redo.clear()
        if coalesce and self._undo and tag == self._last_tag and (now - self._last_time) < 1.2:
            self._last_time = now
            self._redo.clear()
            return
        self._undo.append(self._snapshot())
        if len(self._undo) > 200:
            self._undo.pop(0)
        self._redo.clear()
        self._last_tag, self._last_time = tag, now

    def undo(self):
        if not self._undo:
            return False
        self._redo.append(self._snapshot())
        self._restore(self._undo.pop())
        self._changed()
        return True

    def redo(self):
        if not self._redo:
            return False
        self._undo.append(self._snapshot())
        self._restore(self._redo.pop())
        self._changed()
        return True

    def _changed(self):
        self.frame.view.mark_dirty()
        self.frame.update_title()
        self.frame.sync_ui()

    def _edit(self, new_val, caret, tag, coalesce=False, field=None):
        field = field or self.field
        old = self._val(field)
        if new_val == old:
            self.caret = self.anchor = caret
            return False
        if len(new_val) > len(old):
            probe = dict(self.frame.meta)
            probe[field] = new_val
            if not sc.title_fits(probe):
                wx.Bell()
                self.frame.SetStatusText(S('STATUS_TEXT', 'the_title_page_is_full'), 0)
                return False
        self._push_undo(tag + ":" + field, coalesce)
        self.frame.meta[field] = new_val
        self.field = field
        self.caret = self.anchor = caret
        self.goal_x = None
        self.relayout()
        self.ensure_caret_visible()
        self._reset_blink()
        self._changed()
        return True

    def insert_text(self, s, coalesce=True, tag="Typing"):
        s = s.replace("\r\n", "\n").replace("\r", "\n").replace("\t", " ")
        if self.field in sc.TITLE_SINGLE:
            s = " ".join(s.split("\n"))
        v = self._val()
        a, b = self.sel_range()
        return self._edit(v[:a] + s + v[b:], a + len(s), tag, coalesce and a == b)

    def _delete_selection(self, tag=S('UI_TEXT', 'delete')):
        v = self._val()
        a, b = self.sel_range()
        return self._edit(v[:a] + v[b:], a, tag)

    def _backspace(self, word=False):
        if self.has_selection():
            self._delete_selection()
            return
        v = self._val()
        if self.caret == 0:
            return
        i = self._word_left(v, self.caret) if word else self.caret - 1
        self._edit(v[:i] + v[self.caret:], i, S('UI_TEXT', 'backspace'), not word)

    def _delete(self, word=False):
        if self.has_selection():
            self._delete_selection()
            return
        v = self._val()
        if self.caret >= len(v):
            return
        j = self._word_right(v, self.caret) if word else self.caret + 1
        self._edit(v[:self.caret] + v[j:], self.caret, S('UI_TEXT', 'delete'), not word)

    def _set_caret(self, off, shift):
        self.caret = max(0, min(off, len(self._val())))
        if not shift:
            self.anchor = self.caret
        self._reset_blink()
        self.ensure_caret_visible()
        self.Refresh(False)

    def _goto_field(self, field, at_end):
        self.field = field
        v = self._val()
        self.caret = self.anchor = len(v) if at_end else 0
        self.goal_x = None
        self._reset_blink()
        self.ensure_caret_visible()
        self.Refresh(False)
        self.frame.sync_ui()

    def _neighbour(self, d):
        order = list(sc.title_visible(self.frame.meta))
        if self.field not in order:
            return order[0]
        i = order.index(self.field) + d
        return order[i] if 0 <= i < len(order) else None

    def _move_lr(self, d, shift=False, word=False):
        self.goal_x = None
        v = self._val()
        if self.has_selection() and not shift and not word:
            a, b = self.sel_range()
            self._set_caret(a if d < 0 else b, False)
            return
        if word:
            new = self._word_left(v, self.caret) if d < 0 else self._word_right(v, self.caret)
        else:
            new = self.caret + d
        if 0 <= new <= len(v) and not (new == self.caret and (self.caret in (0, len(v)))):
            self._set_caret(new, shift)
            return
        if shift:
            self._set_caret(0 if d < 0 else len(v), True)
            return
        nb = self._neighbour(d)
        if nb:
            self._goto_field(nb, at_end=d < 0)
        else:
            self._set_caret(new, False)

    def _move_home_end(self, to_end, shift=False, ctrl=False):
        self.goal_x = None
        v = self._val()
        if ctrl:
            self._set_caret(len(v) if to_end else 0, shift)
            return
        ln, rel = self._caret_line(self.field, self.caret)
        if ln is None:
            return
        self._set_caret(ln.start + (len(ln.text) if to_end else 0), shift)

    def _move_ud(self, d, shift=False):
        ln, rel = self._caret_line(self.field, self.caret)
        if ln is None:
            return
        g = self._geom()
        if self.goal_x is None:
            self.goal_x = self._caret_x(ln, rel, g)
        cands = [l for l in self.lines if (l.base < ln.base - 1 if d < 0 else l.base > ln.base + 1)]
        if not cands:
            self._set_caret(0 if d < 0 else len(self._val()), shift)
            return
        nb = max(l.base for l in cands) if d < 0 else min(l.base for l in cands)
        row = [l for l in cands if abs(l.base - nb) < 1]

        def gap(l):
            x0, x1 = self._extent(l, g)
            return 0 if x0 <= self.goal_x <= x1 else min(abs(self.goal_x - x0), abs(self.goal_x - x1))
        tgt = min(row, key=gap)
        goal = self.goal_x
        if shift and tgt.field != self.field:
            self._set_caret(0 if d < 0 else len(self._val()), True)
            self.goal_x = goal
            return
        if tgt.field != self.field:
            self.field = tgt.field
            self.anchor = 0
        self._set_caret(self._offset_at(tgt, goal, g), shift)
        self.goal_x = goal

    def ensure_caret_visible(self):
        ln, rel = self._caret_line(self.field, self.caret)
        if ln is None:
            return
        g = self._geom()
        x = self._caret_x(ln, rel, g)
        y = self._line_top(ln, g)
        h = 12.0 * g[0]
        cw, ch = self.GetClientSize()
        ux, uy = self.GetScrollPixelsPerUnit()
        ox, oy = self.GetViewStart()
        sx, sy = ox * ux, oy * uy
        nx, ny = sx, sy
        if y < sy:
            ny = y - 16
        elif y + h > sy + ch:
            ny = y + h - ch + 16
        if x < sx:
            nx = x - 24
        elif x > sx + cw - 12:
            nx = x - cw + 48
        if (nx, ny) != (sx, sy):
            self.Scroll(max(0, int(nx // ux)), max(0, int(ny // uy)))

    def select_all(self):
        self.anchor, self.caret = 0, len(self._val())
        self.Refresh(False)

    def copy(self):
        if not self.has_selection():
            return
        if not self.frame.can("copy"):
            return self.frame.deny("copying text")
        a, b = self.sel_range()
        if wx.TheClipboard.Open():
            try:
                wx.TheClipboard.SetData(wx.TextDataObject(self._val()[a:b]))
            finally:
                wx.TheClipboard.Close()

    def cut(self):
        if self.has_selection():
            self.frame.guard_edit()
            self.copy()
            self._delete_selection(S('UI_TEXT', 'cut'))

    def can_paste(self):
        if not wx.TheClipboard.Open():
            return False
        try:
            return (wx.TheClipboard.IsSupported(wx.DataFormat(wx.DF_TEXT))
                    or wx.TheClipboard.IsSupported(wx.DataFormat(wx.DF_UNICODETEXT)))
        finally:
            wx.TheClipboard.Close()

    def paste(self):
        data = wx.TextDataObject()
        ok = False
        if wx.TheClipboard.Open():
            try:
                ok = wx.TheClipboard.GetData(data)
            finally:
                wx.TheClipboard.Close()
        if ok and data.GetText():
            self.insert_text(data.GetText(), coalesce=False, tag="Paste")

    def on_key_down(self, evt):
        k = evt.GetKeyCode()
        ctrl = evt.ControlDown() or evt.MetaDown()
        alt = evt.AltDown()
        shift = evt.ShiftDown()

        if ctrl and not alt and k in (wx.WXK_ADD, wx.WXK_NUMPAD_ADD):
            self.frame.set_zoom(self.zoom + 0.1)
            return
        if ctrl and not alt and k in (wx.WXK_SUBTRACT, wx.WXK_NUMPAD_SUBTRACT):
            self.frame.set_zoom(self.zoom - 0.1)
            return
        if ctrl and not alt and k == ord("Z") and shift:
            self.frame.do_redo()
            return
        if ctrl and not alt:
            if k == wx.WXK_LEFT:
                self._move_lr(-1, shift, word=True)
            elif k == wx.WXK_RIGHT:
                self._move_lr(1, shift, word=True)
            elif k == wx.WXK_HOME:
                self._move_home_end(False, shift, ctrl=True)
            elif k == wx.WXK_END:
                self._move_home_end(True, shift, ctrl=True)
            elif k == wx.WXK_BACK:
                self._backspace(word=True)
            elif k == wx.WXK_DELETE:
                self._delete(word=True)
            else:
                evt.Skip()
            return
        if alt:
            evt.Skip()
            return

        if k == wx.WXK_LEFT:
            self._move_lr(-1, shift)
        elif k == wx.WXK_RIGHT:
            self._move_lr(1, shift)
        elif k == wx.WXK_UP:
            self._move_ud(-1, shift)
        elif k == wx.WXK_DOWN:
            self._move_ud(1, shift)
        elif k == wx.WXK_HOME:
            self._move_home_end(False, shift)
        elif k == wx.WXK_END:
            self._move_home_end(True, shift)
        elif k == wx.WXK_BACK:
            self._backspace()
        elif k == wx.WXK_DELETE:
            self._delete()
        elif k in (wx.WXK_RETURN, wx.WXK_NUMPAD_ENTER):
            if self.field in sc.TITLE_SINGLE:
                nb = self._neighbour(1)
                if nb:
                    self._goto_field(nb, at_end=True)
            else:
                self.insert_text("\n", coalesce=False, tag="Enter")
        elif k == wx.WXK_TAB:
            nb = self._neighbour(-1 if shift else 1)
            if nb:
                self._goto_field(nb, at_end=True)
        elif k == wx.WXK_ESCAPE:
            self.frame.show_title_page(False)
        else:
            evt.Skip()
            return
        self.frame.sync_ui()

    def on_char(self, evt):
        uc = evt.GetUnicodeKey()
        if uc < 32 or uc == 127 or evt.ControlDown() or evt.AltDown() or evt.MetaDown():
            return
        self.insert_text(chr(uc))

    def on_left_down(self, evt):
        safe_focus(self)
        hit = self._hit(*evt.GetPosition())
        if hit is None:
            return
        ln, off = hit
        if ln.field != self.field:
            self.field = ln.field
            self.anchor = off
        self.goal_x = None
        self.caret = off
        if not evt.ShiftDown():
            self.anchor = off
        self._dragging = True
        if not self.HasCapture():
            self.CaptureMouse()
        self._reset_blink()
        self.Refresh(False)
        self.frame.sync_ui()

    def on_left_dclick(self, evt):
        hit = self._hit(*evt.GetPosition())
        if hit is None:
            return
        ln, off = hit
        self.field = ln.field
        v = self._val()
        a, b = self._word_span(v, off)
        self.anchor, self.caret = a, b
        self._word_drag = (a, b)
        self._dragging = True
        if not self.HasCapture():
            self.CaptureMouse()
        self.Refresh(False)

    def _word_span(self, v, off):
        a = self._word_left(v, off)
        b = off
        while b < len(v) and not v[b].isspace():
            b += 1
        return a, b

    def on_motion(self, evt):
        pos = evt.GetPosition()
        g = self._geom()
        vx, vy = self.CalcUnscrolledPosition(*pos)
        over = g[3] <= vx <= g[3] + g[1] and g[4] <= vy <= g[4] + g[2]
        if over != self._cursor_ibeam:
            self._cursor_ibeam = over
            self.SetCursor(wx.Cursor(wx.CURSOR_IBEAM if over else wx.CURSOR_ARROW))
        if self._dragging and evt.LeftIsDown():
            hit = self._hit(pos[0], pos[1], only_field=self.field)
            if hit is not None and self._word_drag is not None:
                ws, we = self._word_drag
                off = hit[1]
                a, b = self._word_span(self._val(), off)
                if off < ws:
                    self.anchor, self.caret = we, a
                elif off > we:
                    self.anchor, self.caret = ws, b
                else:
                    self.anchor, self.caret = ws, we
                self.goal_x = None
                self.ensure_caret_visible()
                self.Refresh(False)
            elif hit is not None:
                self.caret = hit[1]
                self.goal_x = None
                self.ensure_caret_visible()
                self.Refresh(False)

    def on_left_up(self, evt):
        self._end_drag()

    def _end_drag(self):
        self._dragging = False
        self._word_drag = None
        if self.HasCapture():
            self.ReleaseMouse()
        self._cursor_ibeam = None
        self._reset_blink()
        self.Refresh(False)

    def on_wheel(self, evt):
        if evt.ControlDown():
            delta = float(evt.GetWheelDelta() or 120)
            self.frame.set_zoom(self.zoom * (1.1 ** (evt.GetWheelRotation() / delta)))
        elif evt.ShiftDown():
            delta = float(evt.GetWheelDelta() or 120)
            lines = evt.GetLinesPerAction() or 3
            steps = int(round(-evt.GetWheelRotation() / delta * lines * 3))
            if steps == 0:
                steps = -1 if evt.GetWheelRotation() > 0 else 1
            ox, oy = self.GetViewStart()
            self.Scroll(max(0, ox + steps), oy)
        else:
            evt.Skip()

    def on_gesture_zoom(self, evt):
        if evt.IsGestureStart():
            self._zoom_base = self.zoom
        self.frame.set_zoom(self._zoom_base * evt.GetZoomFactor())

    def on_size(self, evt):
        evt.Skip()
        self._update_virtual_size()
        self.Refresh(False)

    def on_focus(self, evt):
        evt.Skip()
        self._caret_on = True
        self.Refresh(False)

    def on_blink(self, evt):
        if self.IsShownOnScreen() and self.HasFocus():
            self._caret_on = not self._caret_on
            self.Refresh(False)

    def _reset_blink(self):
        self._caret_on = True
        self._blink.Start(530)

    def on_paint(self, evt):
        dc = wx.AutoBufferedPaintDC(self)
        ox, oy = self.GetViewStart()
        ux, uy = self.GetScrollPixelsPerUnit()
        dc.SetDeviceOrigin(-ox * ux, -oy * uy)

        desk = self.frame._tc("desk_bg")
        page_bg = self.frame._tc("page_bg")
        fg = self.frame._tc("page_fg")
        faint = blend(page_bg, fg, 0.55)
        dc.SetBackground(wx.Brush(desk))
        dc.Clear()

        g = self._geom()
        s, pw, ph, px, py = g
        shadow_off = max(2, int(round(4 * self.zoom)))
        dc.SetPen(wx.TRANSPARENT_PEN)
        dc.SetBrush(wx.Brush(blend(desk, wx.BLACK, 0.28)))
        dc.DrawRectangle(px + shadow_off, py + shadow_off, pw, ph)
        dc.SetPen(wx.Pen(blend(desk, fg, 0.25)))
        dc.SetBrush(wx.Brush(page_bg))
        dc.DrawRectangle(px, py, pw, ph)
        dc.SetClippingRegion(px + 1, py + 1, pw - 2, ph - 2)
        dc.SetBackgroundMode(wx.BRUSHSTYLE_TRANSPARENT)

        meta = self.frame.meta
        for im in sc.title_images_layout(meta):
            rec = (meta.get("images") or {}).get(im["id"])
            bmp = image_bitmap(rec, im["id"], max(1, int(round(im["w"] * s))), max(1, int(round(im["h"] * s)))) if rec else None
            if bmp:
                dc.DrawBitmap(bmp, int(round(px + im["x"] * s)), int(round(py + im["y"] * s)), True)

        row_px = 12.0 * s
        sel_bg = wx.Colour(180, 213, 255)
        has_sel = self.has_selection()
        sa, sb = self.sel_range()
        focused = self.HasFocus()

        for ln in self.lines:
            top = int(round(self._line_top(ln, g)))
            dc.SetFont(self._fonts[ln.bold])
            text = ln.text
            if text:
                x0 = self._line_x(ln, g)
                col = faint if ln.dim else fg
                if has_sel and ln.field == self.field:
                    k0 = max(sa, ln.start) - ln.start
                    k1 = min(sb, ln.start + len(text)) - ln.start
                    if k1 > k0:
                        xa = x0 + self._tw(text[:k0], ln.bold)
                        xb = x0 + self._tw(text[:k1], ln.bold)
                        if sb > ln.start + len(text):
                            xb += self._tw(" ", ln.bold)
                        dc.SetPen(wx.TRANSPARENT_PEN)
                        dc.SetBrush(wx.Brush(sel_bg))
                        dc.DrawRectangle(int(round(xa)), top, max(2, int(round(xb - xa))), int(round(row_px)) + 1)
                dc.SetTextForeground(col)
                dc.DrawText(text, int(round(x0)), top)
            elif ln.hint and not (focused and ln.field == self.field):
                x0, _x1 = self._extent(ln, g)
                dc.SetTextForeground(faint)
                dc.DrawText(ln.hint, int(round(x0)), top)

        if self._caret_on and focused:
            ln, rel = self._caret_line(self.field, self.caret)
            if ln is not None:
                cx = int(round(self._caret_x(ln, rel, g)))
                cy = self._line_top(ln, g)
                dc.SetPen(wx.Pen(fg, max(1, int(round(1.5 * self.zoom)))))
                dc.DrawLine(cx, int(round(cy + 1)), cx, int(round(cy + row_px - 1)))
        dc.DestroyClippingRegion()


class EmptyElementDialog(wx.Dialog):

    def __init__(self, frame):
        super().__init__(frame, title=S('DIALOG_TITLES', 'empty_element_finder'), style=wx.DEFAULT_DIALOG_STYLE | wx.STAY_ON_TOP)
        self.frame, self.view = frame, frame.view
        self.info = wx.StaticText(self, label="", size=(280, -1))
        f = self.info.GetFont()
        f.SetWeight(wx.FONTWEIGHT_BOLD)
        self.info.SetFont(f)
        self.where = wx.StaticText(self, label="")
        btns = wx.BoxSizer(wx.VERTICAL)
        self.buttons = {}
        for key, label, fn in (("prev", S('UI_TEXT', 'find_previous_2'), lambda e: self.step(False)),
                               ("next", S('UI_TEXT', 'find_next'), lambda e: self.step(True)),
                               ("del", S('UI_TEXT', 'delete_this'), self.on_delete),
                               ("all", S('UI_TEXT', 'delete_all_empty'), self.on_delete_all),
                               ("close", S('UI_TEXT', 'close'), lambda e: self.Close())):
            b = wx.Button(self, label=label)
            b.Bind(wx.EVT_BUTTON, fn)
            btns.Add(b, 0, wx.EXPAND | wx.BOTTOM, 4)
            self.buttons[key] = b
        left = wx.BoxSizer(wx.VERTICAL)
        left.Add(self.info, 0, wx.BOTTOM, 6)
        left.Add(self.where, 0)
        row = wx.BoxSizer(wx.HORIZONTAL)
        row.Add(left, 1, wx.EXPAND | wx.ALL, 10)
        row.Add(btns, 0, wx.TOP | wx.RIGHT | wx.BOTTOM, 10)
        self.SetSizerAndFit(row)
        theme_dialog(self, frame)
        self.Bind(wx.EVT_CLOSE, self.on_close)
        self.Bind(wx.EVT_ACTIVATE, lambda e: (self.update_state(), e.Skip()))

    def on_close(self, evt):
        self.frame._empty_dlg = None
        self.Destroy()

    def empties(self):
        els = self.view.elements
        return [i for i, e in enumerate(els)
                if not e.text.strip() and not e.img and not e.note and not e.synopsis
                and not (len(els) == 1)]

    def update_state(self):
        found = self.empties()
        cur = self.view.caret[0]
        on_one = cur in found
        if not found:
            self.info.SetLabel(S('DIALOG_LABELS', 'no_empty_elements_found'))
            self.where.SetLabel("")
        else:
            n = len(found)
            self.info.SetLabel(S('DIALOG_LABELS', 'empty_element_in_the_script', n=n, v1=None))
            if on_one:
                k = found.index(cur) + 1
                els = self.view.elements
                self.where.SetLabel(S('DIALOG_LABELS', 'empty_of', v1=sc.label(els[cur].kind), k=k, n=n))
            else:
                self.where.SetLabel(S('DIALOG_LABELS', 'use_find_next_to_jump_to_the_first_one'))
        for key in ("next", "prev", "all"):
            self.buttons[key].Enable(bool(found))
        self.buttons["del"].Enable(on_one)
        self.Layout()

    def step(self, forward, include_current=False):
        found = self.empties()
        if not found:
            self.update_state()
            return False
        cur = self.view.caret[0]
        if forward:
            cand = [i for i in found if (i >= cur if include_current else i > cur)]
            target = cand[0] if cand else found[0]
        else:
            cand = [i for i in found if i < cur]
            target = cand[-1] if cand else found[-1]
        self.frame._goto_element(target)
        self.update_state()
        return True

    def _remove(self, indices, tag):
        v = self.view
        els = v.elements
        drop = set(indices)
        if len(drop) >= len(els):
            drop.discard(max(drop))
        if not drop:
            return 0
        first = min(drop)
        v._push_undo(tag)
        v.elements = [e for i, e in enumerate(els) if i not in drop]
        v.caret = v._clamp_pos((min(first, len(v.elements) - 1), 0))
        v.anchor = v.caret
        v.goal_x = None
        v._after_edit()
        return len(drop)

    def on_delete(self, evt):
        cur = self.view.caret[0]
        if cur not in self.empties():
            return
        self._remove([cur], S('UI_TEXT', 'delete_empty_element'))
        self.frame.SetStatusText(S('STATUS_TEXT', 'empty_element_deleted'), 0)
        if not self.step(True, include_current=True):
            self.update_state()

    def on_delete_all(self, evt):
        found = self.empties()
        if not found:
            return
        n = len(found)
        if wx.MessageBox(S('DIALOG_MESSAGES', 'delete_all_empty_element_you_can_undo_this', n=n, v1=None),
                         S('DIALOG_TITLES', 'empty_element_finder'), wx.YES_NO | wx.ICON_QUESTION, self) != wx.YES:
            return
        done = self._remove(found, S('UI_TEXT', 'delete_empty_elements'))
        self.frame.SetStatusText(S('STATUS_TEXT', 'deleted_empty_element', done=done, v1=None), 0)
        self.update_state()


class FormatAssistantDialog(wx.Dialog):
    def __init__(self, frame):
        super().__init__(frame, title=S('UI_TEXT', 'format_assistant'),
                         style=wx.DEFAULT_DIALOG_STYLE | wx.RESIZE_BORDER | wx.STAY_ON_TOP)
        self.frame = frame
        self.issues = []
        self._quiet = False
        saved = [c for c in frame.config.Read("FormatAssistChecks", "").split(",") if c in xtra.ALL_CODES]
        self.codes = set(saved) if saved else set(xtra.ALL_CODES)
        d = self.FromDIP
        self.info = wx.StaticText(self, label="")
        f = self.info.GetFont()
        f.SetWeight(wx.FONTWEIGHT_BOLD)
        self.info.SetFont(f)
        self.list = _ReportList(self)
        for j, (name, w) in enumerate((("Scene", 60), (S('UI_TEXT', 'element'), 110), (S('UI_TEXT', 'problem'), 330), ("Text", 240))):
            self.list.InsertColumn(j, name, wx.LIST_FORMAT_RIGHT if j == 0 else wx.LIST_FORMAT_LEFT, d(w))
        self.list.SetMinSize(wx.Size(d(780), d(300)))
        self.list.Bind(wx.EVT_LIST_ITEM_SELECTED, self.on_select)
        self.list.Bind(wx.EVT_LIST_ITEM_ACTIVATED, lambda e: self.on_goto(e, True))
        btns = wx.BoxSizer(wx.VERTICAL)
        self.buttons = {}
        for key, label, fn in (("goto", "&Go To", lambda e: self.on_goto(e, True)), ("fix", S('UI_TEXT', 'fix_this'), self.on_fix),
                               ("all", S('UI_TEXT', 'fix_all'), self.on_fix_all), ("recheck", "&Re-check", lambda e: self.refresh()),
                               ("checks", S('UI_TEXT', 'checks'), self.on_checks), ("close", S('UI_TEXT', 'close'), lambda e: self.Close())):
            b = wx.Button(self, label=label)
            b.Bind(wx.EVT_BUTTON, fn)
            btns.Add(b, 0, wx.EXPAND | wx.BOTTOM, 4)
            self.buttons[key] = b
        row = wx.BoxSizer(wx.HORIZONTAL)
        row.Add(self.list, 1, wx.EXPAND | wx.RIGHT, 8)
        row.Add(btns, 0)
        s = wx.BoxSizer(wx.VERTICAL)
        s.Add(self.info, 0, wx.ALL, 10)
        s.Add(row, 1, wx.EXPAND | wx.LEFT | wx.RIGHT | wx.BOTTOM, 10)
        self.SetSizerAndFit(s)
        theme_dialog(self, frame)
        self.Bind(wx.EVT_CLOSE, self.on_close)
        self.Bind(wx.EVT_ACTIVATE, lambda e: (self.refresh() if e.GetActive() else None, e.Skip()))
        self.refresh()

    def on_close(self, evt):
        self.frame._fa_dlg = None
        self.Destroy()

    def _selected(self):
        r = self.list.GetFirstSelected()
        return self.issues[r] if 0 <= r < len(self.issues) else None

    def refresh(self):
        v = self.frame.view
        els = v.elements
        cur = self._selected()
        keep = (cur.i, cur.code) if cur else None
        self.issues = xtra.format_issues(els, self.frame.meta, self.codes)
        nums, _om, _runs = sc.analyze(els, sc.omit_thru(self.frame.meta))
        scene, scene_of = "", []
        for i, e in enumerate(els):
            if nums[i] is not None:
                scene = e.snum or str(nums[i])
            scene_of.append(scene)
        self._quiet = True
        try:
            self.list.DeleteAllItems()
            pick = 0
            for r, iss in enumerate(self.issues):
                e = els[iss.i]
                self.list.InsertItem(r, scene_of[iss.i] or "-")
                self.list.SetItem(r, 1, sc.label(e.kind))
                self.list.SetItem(r, 2, iss.msg + (S('UI_TEXT', 'can_be_fixed') if iss.fix else ""))
                self.list.SetItem(r, 3, " ".join(e.text.split())[:80])
                if keep == (iss.i, iss.code):
                    pick = r
            if self.issues:
                pick = min(pick, len(self.issues) - 1)
                self.list.Select(pick)
                self.list.EnsureVisible(pick)
        finally:
            self._quiet = False
        fixable = sum(1 for x in self.issues if x.fix)
        if not self.issues:
            self.info.SetLabel(S('UI_TEXT', 'no_formatting_problems_found'))
        else:
            self.info.SetLabel(S('UI_TEXT', 'v0_possible_problems_found_fixable_can_be', v0=len(self.issues), fixable=fixable))
        self._buttons()
        self.Layout()

    def _buttons(self):
        cur = self._selected()
        self.buttons["goto"].Enable(cur is not None)
        self.buttons["fix"].Enable(bool(cur and cur.fix))
        self.buttons["all"].Enable(any(x.fix for x in self.issues))

    def on_select(self, evt):
        self._buttons()
        if not self._quiet:
            self.on_goto(evt, focus=False)

    def on_goto(self, evt, focus=False):
        cur = self._selected()
        if cur is not None and cur.i < len(self.frame.view.elements):
            self.frame._goto_element(cur.i, focus=focus)

    def _after(self, tag, apply):
        v = self.frame.view
        v._push_undo(tag)
        changed = apply(v.elements)
        v.caret = v._clamp_pos(v.caret)
        v.anchor = v.caret
        v.goal_x = None
        v._after_edit()
        self.refresh()
        return changed

    def on_fix(self, evt):
        cur = self._selected()
        if cur is None or not cur.fix:
            return
        self._after(S('UI_TEXT', 'format_assistant'), lambda els: xtra.apply_fix(els, cur))
        self.frame.SetStatusText(S('UI_TEXT', 'fixed') + cur.msg, 0)

    def on_fix_all(self, evt):
        fixable = [x for x in self.issues if x.fix]
        if not fixable:
            return
        if wx.MessageBox(f"Fix {len(fixable)} problems automatically? You can undo this with Edit > Undo.",
                         S('UI_TEXT', 'format_assistant'), wx.YES_NO | wx.ICON_QUESTION, self) != wx.YES:
            return
        box = {}
        self._after(S('UI_TEXT', 'format_assistant'), lambda els: box.setdefault("n", xtra.fix_all(els, fixable)))
        self.frame.SetStatusText(S('UI_TEXT', 'format_assistant_fixed_v0_problems', v0=box.get('n', 0)), 0)

    def on_checks(self, evt):
        with wx.MultiChoiceDialog(self, S('UI_TEXT', 'look_for'), S('UI_TEXT', 'format_assistant_checks'), [lab for _c, lab in xtra.CHECKS]) as dlg:
            dlg.SetSelections([k for k, (c, _l) in enumerate(xtra.CHECKS) if c in self.codes])
            if dlg.ShowModal() != wx.ID_OK:
                return
            self.codes = {xtra.CHECKS[k][0] for k in dlg.GetSelections()}
        self.frame.config.Write("FormatAssistChecks", ",".join(sorted(self.codes)))
        self.frame.config.Flush()
        self.refresh()


class NameGeneratorDialog(wx.Dialog):
    def __init__(self, frame):
        super().__init__(frame, title=S('UI_TEXT', 'character_name_generator_2'), style=wx.DEFAULT_DIALOG_STYLE | wx.STAY_ON_TOP)
        self.frame = frame
        d = self.FromDIP
        grid = wx.FlexGridSizer(0, 2, 6, 8)
        grid.AddGrowableCol(1, 1)
        self.style_ch = wx.Choice(self, choices=xtra.NAME_STYLES)
        self.gender_ch = wx.Choice(self, choices=xtra.NAME_GENDERS)
        self.part_ch = wx.Choice(self, choices=[S('UI_TEXT', 'first_and_last_name'), S('UI_TEXT', 'first_name_only'), S('UI_TEXT', 'surname_only')])
        self.count = wx.SpinCtrl(self, min=1, max=60, initial=12)
        for ch in (self.style_ch, self.gender_ch, self.part_ch):
            ch.SetSelection(0)
        for label, ctrl in ((S('UI_TEXT', 'origin'), self.style_ch), (S('UI_TEXT', 'gender'), self.gender_ch), (S('UI_TEXT', 'names_2'), self.part_ch),
                            (S('UI_TEXT', 'how_many'), self.count)):
            grid.Add(wx.StaticText(self, label=label), 0, wx.ALIGN_CENTER_VERTICAL)
            grid.Add(ctrl, 1, wx.EXPAND)
        self.upper = wx.CheckBox(self, label=S('UI_TEXT', 'capitals_as_in_a_character_cue'))
        self.names = wx.ListBox(self, style=wx.LB_SINGLE, size=wx.Size(d(280), d(220)))
        self.names.Bind(wx.EVT_LISTBOX_DCLICK, self.on_insert)
        btns = wx.BoxSizer(wx.VERTICAL)
        self.buttons = {}
        for key, label, fn in (("gen", S('UI_TEXT', 'generate'), self.on_generate), ("ins", S('UI_TEXT', 'insert_at_cursor'), self.on_insert),
                               ("copy", S('UI_TEXT', 'copy'), self.on_copy), ("close", S('UI_TEXT', 'close'), lambda e: self.Close())):
            b = wx.Button(self, label=label)
            b.Bind(wx.EVT_BUTTON, fn)
            btns.Add(b, 0, wx.EXPAND | wx.BOTTOM, 4)
            self.buttons[key] = b
        self.buttons["gen"].SetDefault()
        left = wx.BoxSizer(wx.VERTICAL)
        left.Add(grid, 0, wx.EXPAND | wx.BOTTOM, 6)
        left.Add(self.upper, 0, wx.BOTTOM, 6)
        left.Add(self.names, 1, wx.EXPAND)
        row = wx.BoxSizer(wx.HORIZONTAL)
        row.Add(left, 1, wx.EXPAND | wx.ALL, 10)
        row.Add(btns, 0, wx.TOP | wx.RIGHT | wx.BOTTOM, 10)
        self.SetSizerAndFit(row)
        theme_dialog(self, frame)
        self.Bind(wx.EVT_CLOSE, self.on_close)
        self.on_generate(None)

    def on_close(self, evt):
        self.frame._names_dlg = None
        self.Destroy()

    def on_generate(self, evt):
        part = self.part_ch.GetSelection()
        self.names.Set(xtra.generate_names(
            xtra.NAME_STYLES[max(0, self.style_ch.GetSelection())],
            xtra.NAME_GENDERS[max(0, self.gender_ch.GetSelection())],
            self.count.GetValue(), upper=self.upper.GetValue(),
            first_only=(part == 1), last_only=(part == 2)))

    def on_insert(self, evt):
        k = self.names.GetSelection()
        if k != wx.NOT_FOUND:
            self.frame.insert_plain(self.names.GetString(k))

    def on_copy(self, evt):
        k = self.names.GetSelection()
        text = self.names.GetString(k) if k != wx.NOT_FOUND else "\n".join(self.names.GetStrings())
        if text and wx.TheClipboard.Open():
            try:
                wx.TheClipboard.SetData(wx.TextDataObject(text))
            finally:
                wx.TheClipboard.Close()


class SymbolDialog(wx.Dialog):
    def __init__(self, frame):
        super().__init__(frame, title=S('UI_TEXT', 'special_characters_2'), style=wx.DEFAULT_DIALOG_STYLE | wx.STAY_ON_TOP)
        self.frame = frame
        self.group = wx.Choice(self, choices=list(xtra.SYMBOL_GROUPS))
        self.group.SetSelection(0)
        self.group.Bind(wx.EVT_CHOICE, lambda e: self._fill())
        self.panel = wx.Panel(self)
        self.grid = wx.GridSizer(0, 9, 3, 3)
        self.panel.SetSizer(self.grid)
        hint = wx.StaticText(self, label=S('UI_TEXT', 'click_a_character_to_put_it_in'))
        s = wx.BoxSizer(wx.VERTICAL)
        s.Add(self.group, 0, wx.EXPAND | wx.ALL, 10)
        s.Add(self.panel, 0, wx.LEFT | wx.RIGHT, 10)
        s.Add(hint, 0, wx.ALL, 10)
        s.Add(wx.Button(self, wx.ID_CLOSE), 0, wx.ALIGN_RIGHT | wx.LEFT | wx.RIGHT | wx.BOTTOM, 10)
        self.SetSizer(s)
        self.Bind(wx.EVT_BUTTON, lambda e: self.Close(), id=wx.ID_CLOSE)
        self.Bind(wx.EVT_CLOSE, self.on_close)
        self._fill()

    def on_close(self, evt):
        self.frame._sym_dlg = None
        self.Destroy()

    def _fill(self):
        self.grid.Clear(True)
        chars = list(xtra.SYMBOL_GROUPS.values())[max(0, self.group.GetSelection())]
        for ch in chars:
            b = wx.Button(self.panel, label=ch, size=wx.Size(self.FromDIP(36), self.FromDIP(32)))
            b.Bind(wx.EVT_BUTTON, lambda e, c=ch: self.frame.insert_plain(c))
            self.grid.Add(b, 0)
        self.panel.Layout()
        self.Layout()
        self.Fit()
        theme_dialog(self, self.frame)


class BeatBoardDialog(wx.Dialog):
    MODES = (S('UI_TEXT', 'story_wall'), S('UI_TEXT', 'act_map'))

    def __init__(self, frame, mode=0):
        super().__init__(frame, title=S('UI_TEXT', 'story_wall'), size=wx.Size(frame.FromDIP(1000), frame.FromDIP(680)),
                         style=wx.DEFAULT_DIALOG_STYLE | wx.RESIZE_BORDER | wx.MAXIMIZE_BOX)
        self.frame = frame
        d = self.FromDIP
        self.cw, self.ch, self.gap = d(190), d(120), d(14)
        self.items, self.sel, self.drag = [], None, None
        self.mode = mode
        self.mode_ch = wx.Choice(self, choices=list(self.MODES))
        self.mode_ch.SetSelection(mode)
        self.mode_ch.Bind(wx.EVT_CHOICE, self.on_mode)
        top = wx.WrapSizer(wx.HORIZONTAL)
        top.Add(self.mode_ch, 0, wx.RIGHT | wx.BOTTOM, 10)
        self.buttons = {}
        for key, label, fn in (("add", S('UI_TEXT', 'add_beat'), self.on_add), ("edit", S('UI_TEXT', 'edit'), self.on_edit),
                               ("color", S('UI_TEXT', 'colour_2'), self.on_color), ("del", S('UI_TEXT', 'delete_beat'), self.on_delete),
                               ("send", S('UI_TEXT', 'send_beat_to_script'), self.on_send),
                               ("arrange", S('UI_TEXT', 'arrange_scenes'), self.on_arrange),
                               ("act2", S('UI_TEXT', 'act_ii_starts_here'), lambda e: self._set_act(2)),
                               ("act3", S('UI_TEXT', 'act_iii_starts_here'), lambda e: self._set_act(3)),
                               ("actreset", S('UI_TEXT', 'reset_acts'), self.on_act_reset),
                               ("close", S('UI_TEXT', 'close'), lambda e: self.Close())):
            b = wx.Button(self, label=label)
            b.Bind(wx.EVT_BUTTON, fn)
            top.Add(b, 0, wx.RIGHT | wx.BOTTOM, 4)
            self.buttons[key] = b
        self.canvas = wx.ScrolledWindow(self, style=wx.BORDER_SUNKEN | wx.HSCROLL | wx.VSCROLL)
        self.canvas.SetScrollRate(10, 10)
        self.canvas.SetBackgroundStyle(wx.BG_STYLE_PAINT)
        self.canvas.Bind(wx.EVT_PAINT, self.on_paint)
        self.canvas.Bind(wx.EVT_LEFT_DOWN, self.on_down)
        self.canvas.Bind(wx.EVT_LEFT_UP, self.on_up)
        self.canvas.Bind(wx.EVT_MOTION, self.on_motion)
        self.canvas.Bind(wx.EVT_LEFT_DCLICK, self.on_dclick)
        self.canvas.Bind(wx.EVT_SIZE, lambda e: (e.Skip(), self.rebuild() if self.mode == 1 else None))
        self.hint = wx.StaticText(self, label="")
        s = wx.BoxSizer(wx.VERTICAL)
        s.Add(top, 0, wx.EXPAND | wx.ALL, 8)
        s.Add(self.canvas, 1, wx.EXPAND | wx.LEFT | wx.RIGHT, 8)
        s.Add(self.hint, 0, wx.EXPAND | wx.ALL, 8)
        self.SetSizer(s)
        theme_dialog(self, frame)
        self.Bind(wx.EVT_CLOSE, self.on_close)
        self.rebuild()

    def on_close(self, evt):
        self.frame._board_dlg = None
        self.Destroy()

    def set_mode(self, mode):
        self.mode = mode
        self.mode_ch.SetSelection(mode)
        self.sel = None
        self.rebuild()

    def on_mode(self, evt):
        self.set_mode(self.mode_ch.GetSelection())

    def _elements(self):
        return self.frame.view.elements

    def rebuild(self):
        els = self._elements()
        meta = self.frame.meta
        self.items = []
        if self.mode == 0:
            b = xtra.board(meta)
            cols = 5
            for n, c in enumerate(sc.scene_cards(els, meta)):
                key = xtra.scene_key(els, c["head"])
                pos = b["pos"].get(key) or [self.gap + (n % cols) * (self.cw + self.gap),
                                            self.gap + (n // cols) * (self.ch + self.gap)]
                body = (c["synopsis"].strip() or c["auto"] or "")
                self.items.append({"key": key, "kind": "scene", "x": pos[0], "y": pos[1], "w": self.cw, "h": self.ch,
                                   "title": ((c["label"] or "-") + "  " + c["heading"].strip().upper()).strip(),
                                   "body": body, "color": c["color"], "head": c["head"], "omit": c["omit"]})
            for be in b["beats"]:
                self.items.append({"key": "b:" + be["id"], "kind": "beat", "x": be["x"], "y": be["y"],
                                   "w": self.cw, "h": self.ch, "title": "", "body": be["text"],
                                   "color": be["color"], "beat": be})
            w = max([it["x"] + it["w"] for it in self.items] + [0]) + self.gap
            h = max([it["y"] + it["h"] for it in self.items] + [0]) + self.gap
            self.hint.SetLabel(S('UI_TEXT', 'drag_cards_to_arrange_them_double_click'))
        else:
            sm_ = xtra.story_map(els, meta)
            total = float(sum(m["weight"] for m in sm_)) or 1.0
            avail = max(self.FromDIP(600), self.canvas.GetClientSize().width - 2 * self.gap)
            minw = self.FromDIP(14)
            x, y, h = self.gap, self.FromDIP(54), self.FromDIP(150)
            for m in sm_:
                w = max(minw, int(avail * m["weight"] / total))
                self.items.append({"key": xtra.scene_key(els, m["head"]), "kind": "scene", "x": x, "y": y, "w": w, "h": h,
                                   "title": m["label"], "body": m["heading"], "color": m["color"],
                                   "head": m["head"], "omit": m["omit"], "act": m["act"], "tip": m["synopsis"]})
                x += w
            w, h = x + self.gap, y + h + self.FromDIP(40)
            self.hint.SetLabel(S('UI_TEXT', 'each_block_is_a_scene_as_wide'))
        self.canvas.SetVirtualSize(wx.Size(w, h))
        self._buttons()
        self.canvas.Refresh(False)

    def _buttons(self):
        board = self.mode == 0
        it = self._selected()
        for k in ("add", "arrange"):
            self.buttons[k].Enable(board)
        self.buttons["edit"].Enable(board and it is not None)
        self.buttons["color"].Enable(board and it is not None)
        self.buttons["del"].Enable(board and it is not None and it["kind"] == "beat")
        self.buttons["send"].Enable(board and it is not None and it["kind"] == "beat")
        self.buttons["act2"].Enable(not board and it is not None)
        self.buttons["act3"].Enable(not board and it is not None)
        self.buttons["actreset"].Enable(not board)

    def _selected(self):
        return next((i for i in self.items if i["key"] == self.sel), None)

    def _colour(self, it):
        hexc = it.get("color") or ("#FFF7B0" if it["kind"] == "beat" else "#FFFFFF")
        return wx.Colour(hexc)

    def on_paint(self, evt):
        from wx.lib.wordwrap import wordwrap
        dc = wx.AutoBufferedPaintDC(self.canvas)
        self.canvas.DoPrepareDC(dc)
        dc.SetBackground(wx.Brush(wx.SystemSettings.GetColour(wx.SYS_COLOUR_WINDOW)))
        dc.Clear()
        gc_text = wx.Colour(30, 30, 30)
        base = dc.GetFont()
        bold = wx.Font(base)
        bold.SetWeight(wx.FONTWEIGHT_BOLD)
        if self.mode == 1:
            self._paint_acts(dc, bold)
        for it in self.items:
            x, y, w, h = it["x"], it["y"], it["w"], it["h"]
            selected = it["key"] == self.sel
            dc.SetPen(wx.Pen(wx.Colour(0, 90, 200) if selected else wx.Colour(120, 120, 120), 3 if selected else 1))
            dc.SetBrush(wx.Brush(self._colour(it), wx.BRUSHSTYLE_BDIAGONAL_HATCH if it.get("omit") else wx.BRUSHSTYLE_SOLID))
            if it.get("omit"):
                dc.SetBrush(wx.Brush(wx.Colour(215, 215, 215)))
            dc.DrawRectangle(x, y, w, h)
            if w < self.FromDIP(40):
                continue
            dc.SetClippingRegion(x + 4, y + 3, w - 8, h - 6)
            dc.SetTextForeground(gc_text)
            ty = y + 4
            if it["title"]:
                dc.SetFont(bold)
                dc.DrawText(wordwrap(it["title"], w - 10, dc), x + 5, ty)
                ty += dc.GetMultiLineTextExtent(wordwrap(it["title"], w - 10, dc))[1] + 3
            dc.SetFont(base)
            if self.mode == 0 or w > self.FromDIP(90):
                dc.DrawText(wordwrap(it["body"], w - 10, dc), x + 5, ty)
            dc.DestroyClippingRegion()
        dc.SetFont(base)

    def _paint_acts(self, dc, bold):
        first = {}
        for it in self.items:
            first.setdefault(it.get("act"), it)
        last = {}
        for it in self.items:
            last[it.get("act")] = it
        dc.SetTextForeground(wx.SystemSettings.GetColour(wx.SYS_COLOUR_WINDOWTEXT))
        dc.SetPen(wx.Pen(wx.Colour(120, 120, 120), 1))
        for act, a in first.items():
            z = last[act]
            x0, x1 = a["x"], z["x"] + z["w"]
            dc.SetFont(bold)
            dc.DrawText(S('UI_TEXT', 'act_d') % act, x0, self.FromDIP(14))
            dc.DrawLine(x0, self.FromDIP(40), x1, self.FromDIP(40))
            dc.DrawLine(x0, self.FromDIP(34), x0, self.FromDIP(40))
            dc.DrawLine(x1, self.FromDIP(34), x1, self.FromDIP(40))

    def _hit(self, pos):
        for it in reversed(self.items):
            if it["x"] <= pos.x <= it["x"] + it["w"] and it["y"] <= pos.y <= it["y"] + it["h"]:
                return it
        return None

    def on_down(self, evt):
        pos = self.canvas.CalcUnscrolledPosition(evt.GetPosition())
        it = self._hit(pos)
        self.sel = it["key"] if it else None
        self.drag = None
        if it is not None and self.mode == 0:
            self.drag = (pos.x - it["x"], pos.y - it["y"], it)
            self.items.remove(it)
            self.items.append(it)
        if it is not None and self.mode == 1:
            self.hint.SetLabel((it["tip"] or S('UI_TEXT', 'no_synopsis'))[:200])
        self._buttons()
        self.canvas.Refresh(False)
        self.canvas.SetFocus()

    def on_motion(self, evt):
        if not (self.drag and evt.Dragging() and evt.LeftIsDown()):
            return
        pos = self.canvas.CalcUnscrolledPosition(evt.GetPosition())
        dx, dy, it = self.drag
        it["x"], it["y"] = max(0, pos.x - dx), max(0, pos.y - dy)
        self.canvas.Refresh(False)

    def on_up(self, evt):
        if not self.drag:
            return
        it = self.drag[2]
        self.drag = None
        b = xtra.board(self.frame.meta)
        if it["kind"] == "beat":
            it["beat"]["x"], it["beat"]["y"] = int(it["x"]), int(it["y"])
        else:
            b["pos"][it["key"]] = [int(it["x"]), int(it["y"])]
        self.frame.board_changed()
        self.rebuild()

    def on_dclick(self, evt):
        pos = self.canvas.CalcUnscrolledPosition(evt.GetPosition())
        it = self._hit(pos)
        if it is None:
            return
        if it["kind"] == "scene" and self.mode == 1 or (it["kind"] == "scene" and self.mode == 0):
            self.frame._goto_element(it["head"], focus=True)
        else:
            self.on_edit(None)

    def on_add(self, evt):
        b = xtra.board(self.frame.meta)
        vx, vy = self.canvas.CalcUnscrolledPosition(0, 0)
        k = len(b["beats"]) % 8
        beat = xtra.new_beat(b, vx + self.gap + k * 22, vy + self.gap + k * 22)
        self.sel = "b:" + beat["id"]
        self.frame.board_changed()
        self.rebuild()
        self.on_edit(None)

    def on_edit(self, evt):
        it = self._selected()
        if it is None:
            return
        if it["kind"] == "beat":
            with wx.TextEntryDialog(self, S('UI_TEXT', 'beat'), S('UI_TEXT', 'edit_beat'), it["beat"]["text"],
                                    style=wx.OK | wx.CANCEL | wx.TE_MULTILINE) as dlg:
                if dlg.ShowModal() == wx.ID_OK:
                    it["beat"]["text"] = dlg.GetValue().strip() or S('UI_TEXT', 'new_beat')
                    self.frame.board_changed()
        else:
            els = self._elements()
            with wx.TextEntryDialog(self, S('UI_TEXT', 'synopsis_of_this_scene'), S('UI_TEXT', 'edit_scene_synopsis'), it["body"],
                                    style=wx.OK | wx.CANCEL | wx.TE_MULTILINE) as dlg:
                if dlg.ShowModal() == wx.ID_OK:
                    v = self.frame.view
                    v._push_undo(S('UI_TEXT', 'scene_synopsis'))
                    els[it["head"]].synopsis = dlg.GetValue().strip()
                    v._after_edit()
        self.rebuild()

    def on_color(self, evt):
        it = self._selected()
        if it is None:
            return
        cols = sc.CARD_COLORS
        cur = it.get("color") or ""
        nxt = cols[(cols.index(cur) + 1) % len(cols)] if cur in cols else cols[0]
        if it["kind"] == "beat":
            it["beat"]["color"] = nxt
            self.frame.board_changed()
        else:
            v = self.frame.view
            v._push_undo(S('UI_TEXT', 'card_colour'))
            self._elements()[it["head"]].card = nxt
            v._after_edit()
        self.rebuild()

    def on_delete(self, evt):
        it = self._selected()
        if it is None or it["kind"] != "beat":
            return
        if wx.MessageBox(S('UI_TEXT', 'delete_this_beat'), S('UI_TEXT', 'story_wall'), wx.YES_NO | wx.ICON_QUESTION, self) != wx.YES:
            return
        b = xtra.board(self.frame.meta)
        b["beats"] = [x for x in b["beats"] if x is not it["beat"]]
        self.sel = None
        self.frame.board_changed()
        self.rebuild()

    def on_send(self, evt):
        it = self._selected()
        if it is None or it["kind"] != "beat":
            return
        v = self.frame.view
        v._push_undo(S('UI_TEXT', 'beat_to_scene'))
        new = xtra.beat_to_scene(it["beat"])
        end = v.elements
        if len(end) == 1 and not end[0].text.strip() and not end[0].img:
            end[:] = new
        else:
            end.extend(new)
        sc.ensure_uids(end)
        v._after_edit()
        self.frame.SetStatusText(S('UI_TEXT', 'beat_added_to_the_end_of_the'), 0)
        self.rebuild()

    def _set_act(self, n):
        it = self._selected()
        if it is None or self.mode != 1:
            return
        xtra.board(self.frame.meta).setdefault("act_starts", {})[str(n)] = it["key"]
        self.frame.board_changed()
        self.rebuild()

    def on_act_reset(self, evt):
        xtra.board(self.frame.meta)["act_starts"] = {}
        self.frame.board_changed()
        self.rebuild()

    def on_arrange(self, evt):
        if wx.MessageBox(S('UI_TEXT', 'put_the_scene_cards_back_in_script'),
                         S('UI_TEXT', 'story_wall'), wx.YES_NO | wx.ICON_QUESTION, self) != wx.YES:
            return
        xtra.board(self.frame.meta)["pos"] = {}
        self.frame.board_changed()
        self.rebuild()


class VersionHistoryDialog(wx.Dialog):
    def __init__(self, frame):
        super().__init__(frame, title=S('UI_TEXT', 'version_history_2'), style=wx.DEFAULT_DIALOG_STYLE | wx.RESIZE_BORDER)
        self.frame = frame
        d = self.FromDIP
        self.info = wx.StaticText(self, label="")
        self.list = _ReportList(self)
        for j, (name, w) in enumerate(((S('UI_TEXT', 'saved'), 190), (S('UI_TEXT', 'name'), 260), (S('UI_TEXT', 'paragraphs'), 90), ("", 70))):
            self.list.InsertColumn(j, name, wx.LIST_FORMAT_RIGHT if j == 2 else wx.LIST_FORMAT_LEFT, d(w))
        self.list.SetMinSize(wx.Size(d(640), d(280)))
        self.list.Bind(wx.EVT_LIST_ITEM_SELECTED, lambda e: self._buttons())
        self.list.Bind(wx.EVT_LIST_ITEM_DESELECTED, lambda e: self._buttons())
        btns = wx.BoxSizer(wx.VERTICAL)
        self.buttons = {}
        for key, label, fn in (("save", S('UI_TEXT', 'save_version'), self.on_save), ("restore", S('UI_TEXT', 'restore_this_version'), self.on_restore),
                               ("merge", S('UI_TEXT', 'compare_and_merge'), self.on_merge), ("del", S('UI_TEXT', 'delete_2'), self.on_delete),
                               ("close", S('UI_TEXT', 'close'), lambda e: self.EndModal(wx.ID_CLOSE))):
            b = wx.Button(self, label=label)
            b.Bind(wx.EVT_BUTTON, fn)
            btns.Add(b, 0, wx.EXPAND | wx.BOTTOM, 4)
            self.buttons[key] = b
        row = wx.BoxSizer(wx.HORIZONTAL)
        row.Add(self.list, 1, wx.EXPAND | wx.RIGHT, 8)
        row.Add(btns, 0)
        s = wx.BoxSizer(wx.VERTICAL)
        s.Add(self.info, 0, wx.ALL, 10)
        s.Add(row, 1, wx.EXPAND | wx.LEFT | wx.RIGHT | wx.BOTTOM, 10)
        self.SetSizerAndFit(s)
        theme_dialog(self, frame)
        self.CenterOnParent()
        self.fill()

    def fill(self):
        vers = xtra.version_list(self.frame.meta)
        self.list.DeleteAllItems()
        for r, ver in enumerate(reversed(vers)):
            self.list.InsertItem(r, xtra.version_label(ver))
            self.list.SetItem(r, 1, ver.get("name") or ("(automatic)" if ver.get("auto") else ""))
            self.list.SetItem(r, 2, str(ver.get("n", "")))
        self.info.SetLabel(S('UI_TEXT', 'v0_saved_versions_the_newest_v1_are', v0=len(vers), v1=xtra.VERSION_LIMIT, v2=xtra.AUTO_VERSION_MINUTES))
        self._buttons()

    def _index(self):
        r = self.list.GetFirstSelected()
        n = len(xtra.version_list(self.frame.meta))
        return n - 1 - r if 0 <= r < n else None

    def _buttons(self):
        on = self._index() is not None
        for k in ("restore", "merge", "del"):
            self.buttons[k].Enable(on)

    def on_save(self, evt):
        with wx.TextEntryDialog(self, S('UI_TEXT', 'name_for_this_version_optional'), S('UI_TEXT', 'save_version_2'), "") as dlg:
            if dlg.ShowModal() != wx.ID_OK:
                return
            self.frame.save_version(dlg.GetValue().strip())
        self.fill()

    def on_restore(self, evt):
        k = self._index()
        if k is None:
            return
        if wx.MessageBox(S('UI_TEXT', 'replace_the_script_with_this_version_the'), S('UI_TEXT', 'version_history_2'),
                         wx.YES_NO | wx.ICON_QUESTION, self) != wx.YES:
            return
        self.frame.restore_version(k)
        self.EndModal(wx.ID_OK)

    def on_merge(self, evt):
        k = self._index()
        if k is None:
            return
        if self.frame.merge_version(k):
            self.EndModal(wx.ID_OK)

    def on_delete(self, evt):
        k = self._index()
        if k is not None and wx.MessageBox(S('UI_TEXT', 'delete_this_saved_version'), S('UI_TEXT', 'version_history_2'),
                                           wx.YES_NO | wx.ICON_QUESTION, self) == wx.YES:
            xtra.delete_version(self.frame.meta, k)
            self.frame.board_changed()
            self.fill()


class AlternateTakesDialog(wx.Dialog):
    def __init__(self, frame):
        super().__init__(frame, title=S('UI_TEXT', 'alternate_dialogue_2'), style=wx.DEFAULT_DIALOG_STYLE | wx.RESIZE_BORDER | wx.STAY_ON_TOP)
        self.frame = frame
        self._quiet = False
        self.rows = []
        d = self.FromDIP
        self.info = wx.StaticText(self, label="")
        self.paras = _ReportList(self)
        for j, (name, w) in enumerate((("Scene", 55), ("Character", 150), (S('UI_TEXT', 'live_text'), 330), (S('UI_TEXT', 'takes'), 55))):
            self.paras.InsertColumn(j, name, wx.LIST_FORMAT_RIGHT if j in (0, 3) else wx.LIST_FORMAT_LEFT, d(w))
        self.paras.SetMinSize(wx.Size(d(640), d(170)))
        self.takes = _ReportList(self)
        for j, (name, w) in enumerate(((S('UI_TEXT', 'take'), 90), ("Text", 540))):
            self.takes.InsertColumn(j, name, wx.LIST_FORMAT_LEFT, d(w))
        self.takes.SetMinSize(wx.Size(d(640), d(170)))
        self.paras.Bind(wx.EVT_LIST_ITEM_SELECTED, self.on_para)
        self.paras.Bind(wx.EVT_LIST_ITEM_ACTIVATED, lambda e: self.on_goto(e))
        self.takes.Bind(wx.EVT_LIST_ITEM_SELECTED, lambda e: self._buttons())
        self.takes.Bind(wx.EVT_LIST_ITEM_ACTIVATED, lambda e: self.on_use(e))
        btns = wx.BoxSizer(wx.VERTICAL)
        self.buttons = {}
        for key, label, fn in (("use", S('UI_TEXT', 'use_this_take'), self.on_use), ("edit", S('UI_TEXT', 'edit_take_2'), self.on_edit),
                               ("add", S('UI_TEXT', 'add_take_2'), self.on_add), ("del", S('UI_TEXT', 'delete_take'), self.on_delete),
                               ("goto", S('UI_TEXT', 'go_to_paragraph'), self.on_goto), ("clear", S('UI_TEXT', 'discard_all_other_takes_2'), self.on_clear),
                               ("close", S('UI_TEXT', 'close'), lambda e: self.Close())):
            b = wx.Button(self, label=label)
            b.Bind(wx.EVT_BUTTON, fn)
            btns.Add(b, 0, wx.EXPAND | wx.BOTTOM, 4)
            self.buttons[key] = b
        left = wx.BoxSizer(wx.VERTICAL)
        left.Add(self.paras, 1, wx.EXPAND | wx.BOTTOM, 6)
        left.Add(wx.StaticText(self, label=S('UI_TEXT', 'takes_of_the_selected_paragraph_the_first')), 0, wx.BOTTOM, 4)
        left.Add(self.takes, 1, wx.EXPAND)
        row = wx.BoxSizer(wx.HORIZONTAL)
        row.Add(left, 1, wx.EXPAND | wx.RIGHT, 8)
        row.Add(btns, 0)
        s = wx.BoxSizer(wx.VERTICAL)
        s.Add(self.info, 0, wx.ALL, 10)
        s.Add(row, 1, wx.EXPAND | wx.LEFT | wx.RIGHT | wx.BOTTOM, 10)
        self.SetSizerAndFit(s)
        theme_dialog(self, frame)
        self.Bind(wx.EVT_CLOSE, self.on_close)
        self.Bind(wx.EVT_ACTIVATE, lambda e: (self.refresh() if e.GetActive() else None, e.Skip()))
        self.refresh()

    def on_close(self, evt):
        self.frame._alt_dlg = None
        self.Destroy()

    def _para(self):
        r = self.paras.GetFirstSelected()
        return self.rows[r] if 0 <= r < len(self.rows) else None

    def _take(self):
        k = self.takes.GetFirstSelected()
        return k if k >= 0 else None

    def refresh(self, keep_uid=None):
        els = self.frame.view.elements
        cur = self._para()
        keep = keep_uid or (els[cur].uid if cur is not None and cur < len(els) else None)
        nums, _om, _r = sc.analyze(els, sc.omit_thru(self.frame.meta))
        scene, who, scene_of, who_of = "", "", [], []
        for i, e in enumerate(els):
            if nums[i] is not None:
                scene = e.snum or str(nums[i])
            if e.kind == sc.CHARACTER:
                who = sc.clean_name(e.text)
            elif e.kind not in sc.SPEECH:
                who = ""
            scene_of.append(scene)
            who_of.append(who)
        self.rows = xtra.alt_paragraphs(els)
        self._quiet = True
        try:
            self.paras.DeleteAllItems()
            pick = 0
            for r, i in enumerate(self.rows):
                e = els[i]
                self.paras.InsertItem(r, scene_of[i] or "-")
                self.paras.SetItem(r, 1, who_of[i] or sc.label(e.kind))
                self.paras.SetItem(r, 2, " ".join(e.text.split())[:90])
                self.paras.SetItem(r, 3, str(len(e.alts) + 1))
                if keep and e.uid == keep:
                    pick = r
            if self.rows:
                self.paras.Select(pick)
        finally:
            self._quiet = False
        self.info.SetLabel(S('UI_TEXT', 'v0_paragraphs_have_alternate_takes', v0=len(self.rows)) if self.rows else
                           S('UI_TEXT', 'no_paragraph_has_alternate_takes_yet_put'))
        self.fill_takes()

    def fill_takes(self, select=0):
        self.takes.DeleteAllItems()
        i = self._para()
        if i is not None and i < len(self.frame.view.elements):
            for k, t in enumerate(xtra.alt_takes(self.frame.view.elements[i])):
                self.takes.InsertItem(k, S('UI_TEXT', 'live') if k == 0 else f"Take {k + 1}")
                self.takes.SetItem(k, 1, " ".join(t.split()))
            if self.takes.GetItemCount():
                self.takes.Select(min(select, self.takes.GetItemCount() - 1))
        self._buttons()

    def _buttons(self):
        on, tk = self._para() is not None, self._take()
        self.buttons["use"].Enable(on and bool(tk))
        for k in ("edit", "del"):
            self.buttons[k].Enable(on and tk is not None)
        for k in ("add", "goto", "clear"):
            self.buttons[k].Enable(on)

    def on_para(self, evt):
        if self._quiet:
            return
        self.fill_takes()
        self.on_goto(evt, focus=False)

    def on_goto(self, evt, focus=True):
        i = self._para()
        if i is not None and i < len(self.frame.view.elements):
            self.frame._goto_element(i, focus=focus)

    def _edit(self, tag, fn, select=0):
        i = self._para()
        if i is None:
            return
        v = self.frame.view
        el = v.elements[i]
        uid = el.uid
        v._push_undo(tag)
        fn(el)
        v.caret = v._clamp_pos(v.caret)
        v.anchor = v.caret
        v.goal_x = None
        v._after_edit()
        self.refresh(uid)
        self.fill_takes(select)

    def on_use(self, evt):
        k = self._take()
        if k:
            self._edit(S('UI_TEXT', 'use_alternate'), lambda el: xtra.alt_use(el, k))

    def _ask(self, title, value=""):
        with wx.TextEntryDialog(self, S('UI_TEXT', 'text'), title, value, style=wx.OK | wx.CANCEL | wx.TE_MULTILINE) as dlg:
            return dlg.GetValue().strip() if dlg.ShowModal() == wx.ID_OK else None

    def on_edit(self, evt):
        k, i = self._take(), self._para()
        if k is None or i is None:
            return
        text = self._ask(S('UI_TEXT', 'edit_take'), xtra.alt_takes(self.frame.view.elements[i])[k])
        if text:
            self._edit(S('UI_TEXT', 'edit_alternate'), lambda el: xtra.alt_edit(el, k, text), k)

    def on_add(self, evt):
        i = self._para()
        if i is None:
            return
        text = self._ask(S('UI_TEXT', 'add_take'), self.frame.view.elements[i].text)
        if text:
            n = len(self.frame.view.elements[i].alts) + 1
            self._edit(S('UI_TEXT', 'add_alternate'), lambda el: el.alts.append(text), n)

    def on_delete(self, evt):
        k = self._take()
        i = self._para()
        if k is None or i is None:
            return
        if not self.frame.view.elements[i].alts:
            return
        self._edit(S('UI_TEXT', 'delete_alternate'), lambda el: xtra.alt_delete(el, k), max(0, k - 1))

    def on_clear(self, evt):
        if wx.MessageBox(S('UI_TEXT', 'keep_only_the_live_text_and_discard'),
                         S('UI_TEXT', 'alternate_dialogue_2'), wx.YES_NO | wx.ICON_QUESTION, self) == wx.YES:
            self._edit(S('UI_TEXT', 'discard_alternates'), xtra.alt_clear)


class SpellDialog(wx.Dialog):

    def __init__(self, frame):
        super().__init__(frame, title=S('DIALOG_TITLES', 'check_spelling'), style=wx.DEFAULT_DIALOG_STYLE | wx.STAY_ON_TOP)
        self.frame, self.view, self.sp = frame, frame.view, frame.speller
        self.hit = None
        self.pos = self.view.caret
        self.wrapped = False
        self.word = wx.StaticText(self, label="")
        f = self.word.GetFont()
        f.SetWeight(wx.FONTWEIGHT_BOLD)
        self.word.SetFont(f)
        self.edit = wx.TextCtrl(self)
        self.list = wx.ListBox(self, size=(260, 110))
        self.list.Bind(wx.EVT_LISTBOX, lambda e: self.edit.SetValue(self.list.GetStringSelection()))
        self.list.Bind(wx.EVT_LISTBOX_DCLICK, lambda e: self.on_change(None))
        btns = wx.BoxSizer(wx.VERTICAL)
        for label, fn in ((S('UI_TEXT', 'change'), self.on_change), (S('UI_TEXT', 'change_all'), self.on_change_all),
                          (S('UI_TEXT', 'ignore'), self.on_ignore), (S('UI_TEXT', 'ignore_all'), self.on_ignore_all),
                          (S('UI_TEXT', 'add_to_dictionary'), self.on_add), (S('UI_TEXT', 'close'), lambda e: self.Close())):
            b = wx.Button(self, label=label)
            b.Bind(wx.EVT_BUTTON, fn)
            btns.Add(b, 0, wx.EXPAND | wx.BOTTOM, 4)
        left = wx.BoxSizer(wx.VERTICAL)
        left.Add(wx.StaticText(self, label=S('DIALOG_LABELS', 'not_in_dictionary')), 0)
        left.Add(self.word, 0, wx.BOTTOM, 6)
        left.Add(wx.StaticText(self, label=S('DIALOG_LABELS', 'change_to')), 0)
        left.Add(self.edit, 0, wx.EXPAND | wx.BOTTOM, 6)
        left.Add(wx.StaticText(self, label=S('DIALOG_LABELS', 'suggestions')), 0)
        left.Add(self.list, 1, wx.EXPAND)
        row = wx.BoxSizer(wx.HORIZONTAL)
        row.Add(left, 1, wx.EXPAND | wx.ALL, 10)
        row.Add(btns, 0, wx.TOP | wx.RIGHT | wx.BOTTOM, 10)
        self.SetSizerAndFit(row)
        theme_dialog(self, frame)
        self.Bind(wx.EVT_CLOSE, self.on_close)

    def on_close(self, evt):
        self.frame._spell_dlg = None
        self.Destroy()

    def next(self):
        v = self.view
        hit = v.spell_next(*self.pos)
        if hit is None and not self.wrapped and self.pos != (0, 0):
            self.wrapped = True
            if wx.MessageBox(S('DIALOG_MESSAGES', 'reached_the_end_of_the_script_continue_from'),
                             S('DIALOG_TITLES', 'check_spelling'), wx.YES_NO | wx.ICON_QUESTION, self) == wx.YES:
                self.pos = (0, 0)
                hit = v.spell_next(0, 0)
        if hit is None:
            self.frame.SetStatusText(S('STATUS_TEXT', 'spell_check_complete'), 0)
            wx.MessageBox(S('DIALOG_MESSAGES', 'the_spelling_check_is_complete'), S('DIALOG_TITLES', 'check_spelling'), wx.OK | wx.ICON_INFORMATION, self)
            self.Close()
            return
        self.hit = hit
        ei, a, b, w = hit
        v.anchor, v.caret = (ei, a), (ei, b)
        v.goal_x = None
        v.ensure_caret_visible()
        v.Refresh(False)
        self.word.SetLabel(w)
        sug = self.sp.suggest(w)[:12]
        self.list.Set(sug)
        self.edit.SetValue(sug[0] if sug else w)
        if sug:
            self.list.SetSelection(0)
        self.Layout()

    def on_change(self, evt):
        if not self.hit:
            return
        ei, a, b, w = self.hit
        new = self.edit.GetValue()
        if new and new != w:
            self.view.replace_range(ei, a, b, new, "Spelling")
            self.pos = (ei, a + len(new))
        else:
            self.pos = (ei, b)
        self.next()

    def on_change_all(self, evt):
        if not self.hit:
            return
        ei, a, b, w = self.hit
        new = self.edit.GetValue()
        if not new or new == w:
            return
        i, off, n = 0, 0, 0
        while True:
            h = self.view.spell_next(i, off)
            if h is None:
                break
            hi, ha, hb, hw = h
            if hw == w:
                self.view.replace_range(hi, ha, hb, new, "Spelling")
                i, off, n = hi, ha + len(new), n + 1
            else:
                i, off = hi, hb
        self.frame.SetStatusText(S('STATUS_TEXT', 'changed_occurrence_s') % n, 0)
        self.pos = (ei, 0)
        self.next()

    def on_ignore(self, evt):
        if self.hit:
            self.pos = (self.hit[0], self.hit[2])
        self.next()

    def on_ignore_all(self, evt):
        if self.hit:
            self.sp.ignore(self.hit[3])
            self.view.spell_changed()
            self.pos = (self.hit[0], self.hit[2])
        self.next()

    def on_add(self, evt):
        if self.hit:
            self.sp.add(self.hit[3])
            self.view.spell_changed()
            self.pos = (self.hit[0], self.hit[2])
        self.next()


class TableReadDialog(wx.Dialog):
    def __init__(self, frame, opts):
        super().__init__(frame, title=S('DIALOG_TITLES', 'table_read_options'))
        self.boxes = {}
        col = wx.BoxSizer(wx.VERTICAL)
        for key, label in (("scene", S('UI_TEXT', 'read_scene_headings')), ("action", S('UI_TEXT', 'read_action_narrator_voice')),
                           ("paren", S('UI_TEXT', 'read_parentheticals')), ("transition", S('UI_TEXT', 'read_transitions')),
                           ("names", S('UI_TEXT', 'say_the_character_s_name_before_each'))):
            cb = wx.CheckBox(self, label=label)
            cb.SetValue(bool(opts[key]))
            self.boxes[key] = cb
            col.Add(cb, 0, wx.BOTTOM, 4)
        self.start = wx.Choice(self, choices=[S('UI_TEXT', 'start_at_the_caret'), S('UI_TEXT', 'start_at_the_beginning')])
        self.start.SetSelection(0 if opts["from"] == "caret" else 1)
        self.rate = wx.SpinCtrl(self, min=80, max=400, initial=int(opts["rate"]))
        r1 = wx.BoxSizer(wx.HORIZONTAL)
        r1.Add(wx.StaticText(self, label=S('DIALOG_LABELS', 'speed_words_per_minute')), 0, wx.ALIGN_CENTER_VERTICAL)
        r1.Add(self.rate, 0)
        col.Add(self.start, 0, wx.TOP | wx.BOTTOM, 6)
        col.Add(r1, 0, wx.BOTTOM, 6)
        col.Add(wx.StaticText(self, label=S('DIALOG_LABELS', 'each_character_gets_a_different_voice_from')), 0)
        box = wx.BoxSizer(wx.VERTICAL)
        box.Add(col, 0, wx.ALL, 12)
        box.Add(self.CreateStdDialogButtonSizer(wx.OK | wx.CANCEL), 0, wx.ALL | wx.ALIGN_RIGHT, 8)
        self.SetSizerAndFit(box)
        theme_dialog(self, frame)

    def values(self):
        d = {k: cb.GetValue() for k, cb in self.boxes.items()}
        d["from"] = "caret" if self.start.GetSelection() == 0 else "beginning"
        d["rate"] = self.rate.GetValue()
        return d


class TagSelectionDialog(wx.Dialog):
    NEW = "New Category..."

    def __init__(self, parent, text, book):
        super().__init__(parent, title=S('UI_TEXT', 'tag_selection_2'))
        self.book = book
        self.cats = list(book["cats"])
        s = wx.BoxSizer(wx.VERTICAL)
        shown = text if len(text) <= 70 else text[:69] + "\u2026"
        s.Add(wx.StaticText(self, label=S('UI_TEXT', 'selected_text')), 0, wx.LEFT | wx.RIGHT | wx.TOP, 12)
        st = wx.StaticText(self, label=shown.replace("&", "&&"))
        st.SetFont(st.GetFont().Bold())
        s.Add(st, 0, wx.ALL, 12)
        grid = wx.FlexGridSizer(3, 2, 8, 8)
        grid.AddGrowableCol(1, 1)
        grid.Add(wx.StaticText(self, label="&Category:"), 0, wx.ALIGN_CENTER_VERTICAL)
        row = wx.BoxSizer(wx.HORIZONTAL)
        self.cat_ch = wx.Choice(self, choices=[c["name"] for c in self.cats] + [self.NEW])
        row.Add(self.cat_ch, 1, wx.ALIGN_CENTER_VERTICAL)
        self.swatch = wx.Panel(self, size=(22, 22))
        row.Add(self.swatch, 0, wx.LEFT | wx.ALIGN_CENTER_VERTICAL, 8)
        grid.Add(row, 1, wx.EXPAND)
        self.newcat_lbl = wx.StaticText(self, label=S('UI_TEXT', 'new_category'))
        grid.Add(self.newcat_lbl, 0, wx.ALIGN_CENTER_VERTICAL)
        self.newcat = wx.TextCtrl(self)
        grid.Add(self.newcat, 1, wx.EXPAND)
        grid.Add(wx.StaticText(self, label="&Tag:"), 0, wx.ALIGN_CENTER_VERTICAL)
        self.name = wx.ComboBox(self, style=wx.CB_DROPDOWN)
        grid.Add(self.name, 1, wx.EXPAND)
        s.Add(grid, 0, wx.EXPAND | wx.LEFT | wx.RIGHT, 12)
        self.all_cb = wx.CheckBox(self, label=S('UI_TEXT', 'tag_all_occurrences_of_this_text_in'))
        s.Add(self.all_cb, 0, wx.ALL, 12)
        btns = wx.StdDialogButtonSizer()
        ok = wx.Button(self, wx.ID_OK)
        ok.SetDefault()
        btns.AddButton(ok)
        btns.AddButton(wx.Button(self, wx.ID_CANCEL))
        btns.Realize()
        s.Add(btns, 0, wx.EXPAND | wx.ALL, 12)
        self.SetSizerAndFit(s)
        self.SetMinSize((420, -1))
        self.SetSize((max(420, self.GetSize().width), self.GetSize().height))

        name = text if not text.isupper() else text.title()
        sel_cat = 0
        for t in book["items"]:
            if t["name"].casefold() == text.casefold():
                name = t["name"]
                sel_cat = next((i for i, c in enumerate(self.cats) if c["id"] == t["cat"]), 0)
                break
        if not self.cats:
            sel_cat = 0
        self.cat_ch.SetSelection(sel_cat)
        self._cat_changed(None)
        self.name.SetValue(name)
        self.cat_ch.Bind(wx.EVT_CHOICE, self._cat_changed)
        self.swatch.Bind(wx.EVT_PAINT, self._paint_swatch)
        self.Bind(wx.EVT_BUTTON, self._ok, id=wx.ID_OK)
        theme_dialog(self, getattr(parent, "frame", parent))
        self.CenterOnParent()
        safe_focus(self.name)

    def _is_new(self):
        return self.cat_ch.GetSelection() >= len(self.cats)

    def _cat_changed(self, _evt):
        new = self._is_new() or not self.cats
        self.newcat.Enable(new)
        self.newcat_lbl.Enable(new)
        keep = self.name.GetValue() if self.name.GetCount() or self.name.GetValue() else ""
        self.name.Clear()
        if not new:
            cid = self.cats[self.cat_ch.GetSelection()]["id"]
            for t in sorted(self.book["items"], key=lambda t: t["name"].casefold()):
                if t["cat"] == cid:
                    self.name.Append(t["name"])
        self.name.SetValue(keep)
        self.swatch.Refresh()

    def _paint_swatch(self, _evt):
        dc = wx.PaintDC(self.swatch)
        i = self.cat_ch.GetSelection()
        col = self.cats[i]["color"] if 0 <= i < len(self.cats) else "#FFF08A"
        dc.SetBrush(wx.Brush(wx.Colour(col)))
        dc.SetPen(wx.Pen(wx.Colour(120, 120, 120)))
        dc.DrawRectangle(0, 0, 22, 22)

    def _ok(self, evt):
        if not self.name.GetValue().strip():
            safe_focus(self.name)
            return
        if (self._is_new() or not self.cats) and not self.newcat.GetValue().strip():
            safe_focus(self.newcat)
            return
        evt.Skip()

    def result(self):
        new = self._is_new() or not self.cats
        return {"cat": "" if new else self.cats[self.cat_ch.GetSelection()]["id"],
                "new_cat": self.newcat.GetValue().strip() if new else "",
                "name": " ".join(self.name.GetValue().split()),
                "all": self.all_cb.GetValue()}


class TagManagerDialog(wx.Dialog):

    def __init__(self, parent, frame):
        super().__init__(parent, title=S('UI_TEXT', 'tag_manager_2'), size=(560, 520), style=wx.DEFAULT_DIALOG_STYLE | wx.RESIZE_BORDER)
        self.frame = frame
        self.goto = None
        s = wx.BoxSizer(wx.VERTICAL)
        s.Add(wx.StaticText(self, label=S('UI_TEXT', 'categories_and_the_tags_in_them_number')), 0,
              wx.ALL, 10)
        body = wx.BoxSizer(wx.HORIZONTAL)
        self.tree = wx.TreeCtrl(self, style=wx.TR_HIDE_ROOT | wx.TR_HAS_BUTTONS | wx.TR_LINES_AT_ROOT | wx.TR_SINGLE)
        body.Add(self.tree, 1, wx.EXPAND | wx.LEFT | wx.BOTTOM, 10)
        col = wx.BoxSizer(wx.VERTICAL)
        self.btns = {}
        for key, label in (("newcat", S('UI_TEXT', 'new_category_2')), ("newitem", S('UI_TEXT', 'new_tag')), ("rename", S('UI_TEXT', 'rename')),
                           ("color", "Colo&ur..."), ("merge", S('UI_TEXT', 'merge_into')),
                           ("tagall", S('UI_TEXT', 'tag_all_occurrences')), ("goto", "&Go To"), ("delete", S('UI_TEXT', 'delete_3'))):
            b = wx.Button(self, label=label)
            col.Add(b, 0, wx.EXPAND | wx.BOTTOM, 6)
            b.Bind(wx.EVT_BUTTON, lambda e, k=key: self._act(k))
            self.btns[key] = b
        body.Add(col, 0, wx.ALL, 10)
        s.Add(body, 1, wx.EXPAND)
        self.show_cb = wx.CheckBox(self, label=S('UI_TEXT', 'show_tags_in_the_script_2'))
        self.show_cb.SetValue(bool((frame.meta.get("tags") or {}).get("show", True)))
        self.show_cb.Bind(wx.EVT_CHECKBOX, lambda e: frame.set_tags_shown(self.show_cb.GetValue()))
        s.Add(self.show_cb, 0, wx.LEFT | wx.RIGHT, 10)
        row = wx.BoxSizer(wx.HORIZONTAL)
        row.AddStretchSpacer(1)
        close = wx.Button(self, wx.ID_CLOSE)
        close.SetDefault()
        row.Add(close, 0)
        s.Add(row, 0, wx.EXPAND | wx.ALL, 10)
        self.SetSizer(s)
        close.Bind(wx.EVT_BUTTON, lambda e: self._end())
        self.Bind(wx.EVT_CLOSE, lambda e: self._end())
        self.tree.Bind(wx.EVT_TREE_SEL_CHANGED, lambda e: self._sync())
        self.tree.Bind(wx.EVT_TREE_ITEM_ACTIVATED, lambda e: self._act("goto"))
        theme_dialog(self, frame)
        self.CenterOnParent()
        self._fill()
        safe_focus(self.tree)

    def _book(self):
        return sc.tag_book(self.frame.meta)

    def _fill(self, keep=None):
        tb = self._book()
        counts = sc.tag_occurrences(self.frame.view.elements, tb)
        self.tree.DeleteAllItems()
        root = self.tree.AddRoot("")
        pick = None
        for cat in tb["cats"]:
            items = sorted((t for t in tb["items"] if t["cat"] == cat["id"]), key=lambda t: t["name"].casefold())
            total = sum(counts.get(t["id"], 0) for t in items)
            node = self.tree.AppendItem(root, f"{cat['name']}  ({total})")
            self.tree.SetItemData(node, ("cat", cat["id"]))
            if keep == ("cat", cat["id"]):
                pick = node
            for t in items:
                leaf = self.tree.AppendItem(node, f"{t['name']}  ({counts.get(t['id'], 0)})")
                self.tree.SetItemData(leaf, ("item", t["id"]))
                if keep == ("item", t["id"]):
                    pick = leaf
            self.tree.Expand(node)
        if pick is not None:
            self.tree.SelectItem(pick)
        self._sync()

    def _sel(self):
        if not self or not self.tree:
            return None
        node = self.tree.GetSelection()
        return self.tree.GetItemData(node) if node.IsOk() else None

    def _sync(self):
        if not self or not self.tree:
            return
        sel = self._sel()
        kind = sel[0] if sel else ""
        for k, on in (("newitem", kind != ""), ("rename", kind != ""), ("color", kind == "cat"),
                      ("merge", kind == "item"), ("tagall", kind == "item"), ("goto", kind == "item"),
                      ("delete", kind != "")):
            btn = self.btns.get(k)
            if btn:
                btn.Enable(on)

    def _end(self):
        if self.tree:
            self.tree.Unbind(wx.EVT_TREE_SEL_CHANGED)
        self.EndModal(wx.ID_CLOSE)

    def _ask(self, prompt, value=""):
        with wx.TextEntryDialog(self, prompt, S('UI_TEXT', 'tag_manager_2'), value) as dlg:
            theme_dialog(dlg, self.frame)
            if dlg.ShowModal() == wx.ID_OK:
                return " ".join(dlg.GetValue().split())
        return ""

    def _cat_of(self, sel):
        tb = self._book()
        if sel[0] == "cat":
            return sel[1]
        t = sc.tag_item(tb, sel[1])
        return t["cat"] if t else None

    def _act(self, key):
        try:
            self._do_act(key)
        except sc.ReadOnlyError:
            self.frame.deny("changing tags", box=True)

    def _do_act(self, key):
        v, tb = self.frame.view, self._book()
        sel = self._sel()
        keep = sel
        if key == "newcat":
            name = self._ask(S('UI_TEXT', 'name_of_the_new_category'))
            if not name:
                return
            v.edit_tags(S('UI_TEXT', 'add_tag_category'), lambda: sc.tag_new_cat(self._book(), name))
            keep = ("cat", sc.tag_new_cat(self._book(), name)["id"])
        elif key == "newitem" and sel:
            cid = self._cat_of(sel)
            name = self._ask(S('UI_TEXT', 'name_of_the_new_tag'))
            if not name or not cid:
                return
            v.edit_tags(S('UI_TEXT', 'add_tag'), lambda: sc.tag_new_item(self._book(), name, cid))
            keep = ("item", sc.tag_new_item(self._book(), name, cid)["id"])
        elif key == "rename" and sel:
            obj = sc.tag_cat(tb, sel[1]) if sel[0] == "cat" else sc.tag_item(tb, sel[1])
            name = self._ask(S('UI_TEXT', 'new_name'), obj["name"])
            if not name or name == obj["name"]:
                return
            v.edit_tags(S('UI_TEXT', 'rename_tag'), lambda: self._book_set(sel, "name", name))
        elif key == "color" and sel and sel[0] == "cat":
            cat = sc.tag_cat(tb, sel[1])
            data = wx.ColourData()
            data.SetColour(wx.Colour(cat["color"]))
            with wx.ColourDialog(self, data) as dlg:
                if dlg.ShowModal() != wx.ID_OK:
                    return
                col = dlg.GetColourData().GetColour().GetAsString(wx.C2S_HTML_SYNTAX)
            v.edit_tags(S('UI_TEXT', 'tag_colour'), lambda: self._book_set(sel, "color", col))
        elif key == "merge" and sel and sel[0] == "item":
            others = [t for t in tb["items"] if t["id"] != sel[1]]
            if not others:
                return
            names = [f"{sc.tag_cat(tb, t['cat'])['name']}: {t['name']}" for t in others]
            with wx.SingleChoiceDialog(self, S('UI_TEXT', 'move_every_place_tagged_with_this_tag'), S('UI_TEXT', 'merge_tags_2'), names) as dlg:
                theme_dialog(dlg, self.frame)
                if dlg.ShowModal() != wx.ID_OK:
                    return
                dst = others[dlg.GetSelection()]["id"]
            v.edit_tags(S('UI_TEXT', 'merge_tags'), lambda: sc.tag_merge_items(v.elements, self._book(), sel[1], dst))
            keep = ("item", dst)
        elif key == "tagall" and sel and sel[0] == "item":
            item = sc.tag_item(tb, sel[1])
            found = sc.tag_find_text(v.elements, item["name"], skip=v.omitted)
            if not found:
                self.frame.SetStatusText(S('UI_TEXT', 'the_text_s_is_not_in_the') % item["name"], 0)
                return

            def run():
                for ei, a, z in found:
                    sc.tag_apply(v.elements[ei], a, z, sel[1])
            v.edit_tags(S('UI_TEXT', 'tag_all_occurrences_3'), run)
        elif key == "goto" and sel and sel[0] == "item":
            self.goto = sel[1]
            self.EndModal(wx.ID_OK)
            return
        elif key == "delete" and sel:
            obj = sc.tag_cat(tb, sel[1]) if sel[0] == "cat" else sc.tag_item(tb, sel[1])
            what = S('UI_TEXT', 'the_category_s_and_all_its_tags') % obj["name"] if sel[0] == "cat" else S('UI_TEXT', 'the_tag_s') % obj["name"]
            if wx.MessageBox(S('UI_TEXT', 'delete_s_the_words_stay_in_the') % what,
                             APP_NAME, wx.YES_NO | wx.ICON_QUESTION, self) != wx.YES:
                return
            if sel[0] == "cat":
                v.edit_tags(S('UI_TEXT', 'delete_tag_category'), lambda: sc.tag_delete_cat(v.elements, self._book(), sel[1]))
            else:
                v.edit_tags(S('UI_TEXT', 'delete_tag'), lambda: sc.tag_delete_items(v.elements, self._book(), [sel[1]]))
            keep = None
        self._fill(keep)

    def _book_set(self, sel, field, value):
        tb = self._book()
        obj = sc.tag_cat(tb, sel[1]) if sel[0] == "cat" else sc.tag_item(tb, sel[1])
        obj[field] = value


class TagModePanel(wx.Frame):

    NEW = "New Category..."

    def __init__(self, frame):
        super().__init__(frame, title=S('UI_TEXT', 'tag_mode'), style=wx.CAPTION | wx.CLOSE_BOX | wx.FRAME_FLOAT_ON_PARENT
                         | wx.FRAME_TOOL_WINDOW | wx.RESIZE_BORDER)
        self.frame = frame
        self.book = sc.tag_book(frame.meta)
        s = wx.BoxSizer(wx.VERTICAL)
        s.Add(wx.StaticText(self, label=S('UI_TEXT', 'select_words_in_the_script_or_double')), 0,
              wx.ALL, 10)
        grid = wx.FlexGridSizer(3, 2, 6, 8)
        grid.AddGrowableCol(1, 1)
        grid.Add(wx.StaticText(self, label="&Category:"), 0, wx.ALIGN_CENTER_VERTICAL)
        self.cat_ch = wx.Choice(self)
        grid.Add(self.cat_ch, 1, wx.EXPAND)
        self.newcat_lbl = wx.StaticText(self, label=S('UI_TEXT', 'new_category'))
        grid.Add(self.newcat_lbl, 0, wx.ALIGN_CENTER_VERTICAL)
        self.newcat = wx.TextCtrl(self)
        grid.Add(self.newcat, 1, wx.EXPAND)
        grid.Add(wx.StaticText(self, label="&Tag:"), 0, wx.ALIGN_CENTER_VERTICAL)
        self.name = wx.ComboBox(self, style=wx.CB_DROPDOWN)
        self.name.SetHint(S('UI_TEXT', 'empty_use_the_selected_words'))
        grid.Add(self.name, 1, wx.EXPAND)
        s.Add(grid, 0, wx.EXPAND | wx.LEFT | wx.RIGHT, 10)
        self.all_cb = wx.CheckBox(self, label=S('UI_TEXT', 'tag_all_occurrences_2'))
        s.Add(self.all_cb, 0, wx.ALL, 10)
        done = wx.Button(self, wx.ID_CLOSE, S('UI_TEXT', 'done'))
        s.Add(done, 0, wx.ALIGN_RIGHT | wx.LEFT | wx.RIGHT | wx.BOTTOM, 10)
        self.SetSizerAndFit(s)
        self.SetSize((max(380, self.GetSize().width), self.GetSize().height))
        self.fill()
        self.cat_ch.Bind(wx.EVT_CHOICE, lambda e: self._cat_changed())
        done.Bind(wx.EVT_BUTTON, lambda e: self.Close())
        self.Bind(wx.EVT_CLOSE, self._on_close)
        theme_dialog(self, frame)
        r = frame.GetScreenRect()
        self.SetPosition((r.right - self.GetSize().width - 40, r.top + 120))

    def fill(self):
        self.book = sc.tag_book(self.frame.meta)
        keep = self.cat_ch.GetStringSelection()
        self.cats = list(self.book["cats"])
        self.cat_ch.Set([c["name"] for c in self.cats] + [self.NEW])
        i = self.cat_ch.FindString(keep) if keep else wx.NOT_FOUND
        self.cat_ch.SetSelection(i if i != wx.NOT_FOUND else 0)
        self._cat_changed()

    def _is_new(self):
        return self.cat_ch.GetSelection() >= len(self.cats)

    def _cat_changed(self):
        self.newcat.Enable(self._is_new())
        self.newcat_lbl.Enable(self._is_new())
        self.name.Clear()
        if not self._is_new():
            cid = self.cats[self.cat_ch.GetSelection()]["id"]
            for t in sorted(self.book["items"], key=lambda t: t["name"].casefold()):
                if t["cat"] == cid:
                    self.name.Append(t["name"])

    def choice(self, selected):
        name = " ".join(self.name.GetValue().split()) or (selected if not selected.isupper() else selected.title())
        new = self._is_new()
        return {"cat": "" if new else self.cats[self.cat_ch.GetSelection()]["id"],
                "new_cat": self.newcat.GetValue().strip() if new else "", "name": name,
                "all": self.all_cb.GetValue()}

    def _on_close(self, evt):
        self.frame.end_tag_mode()
        evt.Skip()


class NoteDialog(wx.Dialog):

    def __init__(self, parent, title, text, heading="", hint="", delete_label=S('UI_TEXT', 'delete_note')):
        super().__init__(parent, title=title, size=(540, 380),
                         style=wx.DEFAULT_DIALOG_STYLE | wx.RESIZE_BORDER)
        s = wx.BoxSizer(wx.VERTICAL)
        if heading:
            s.Add(wx.StaticText(self, label=heading, style=wx.ST_ELLIPSIZE_END), 0, wx.ALL | wx.EXPAND, 10)
        self.tc = wx.TextCtrl(self, value=text, style=wx.TE_MULTILINE | wx.TE_WORDWRAP)
        if hint:
            self.tc.SetHint(hint)
        s.Add(self.tc, 1, wx.EXPAND | wx.LEFT | wx.RIGHT, 10)
        row = wx.BoxSizer(wx.HORIZONTAL)
        self.del_btn = wx.Button(self, label=delete_label)
        self.del_btn.Show(bool(text.strip()))
        row.Add(self.del_btn, 0)
        row.AddStretchSpacer(1)
        ok = wx.Button(self, wx.ID_OK, S('DIALOG_LABELS', 'save'))
        ok.SetDefault()
        row.Add(ok, 0, wx.RIGHT, 6)
        row.Add(wx.Button(self, wx.ID_CANCEL), 0)
        s.Add(row, 0, wx.EXPAND | wx.ALL, 10)
        self.SetSizer(s)
        self.del_btn.Bind(wx.EVT_BUTTON, self._on_delete)
        self.tc.Bind(wx.EVT_KEY_DOWN, self._on_key)
        theme_dialog(self, getattr(parent, "frame", parent))
        self.CenterOnParent()
        safe_focus(self.tc)
        self.tc.SetInsertionPointEnd()

    def _on_delete(self, evt):
        self.tc.SetValue("")
        self.EndModal(wx.ID_OK)

    def _on_key(self, evt):
        if evt.GetKeyCode() in (wx.WXK_RETURN, wx.WXK_NUMPAD_ENTER) and (evt.ControlDown() or evt.MetaDown()):
            self.EndModal(wx.ID_OK)
            return
        evt.Skip()

    def value(self):
        return self.tc.GetValue()


class NotesDialog(wx.Dialog):

    def __init__(self, parent, frame):
        super().__init__(parent, title=S('DIALOG_TITLES', 'script_notes'), size=(860, 520),
                         style=wx.DEFAULT_DIALOG_STYLE | wx.RESIZE_BORDER)
        self.frame = frame
        self.goto = None
        self.rows = []
        s = wx.BoxSizer(wx.VERTICAL)
        self.lc = wx.ListCtrl(self, style=wx.LC_REPORT | wx.LC_SINGLE_SEL)
        for i, (title, w) in enumerate((("Scene", 60), (S('UI_TEXT', 'element'), 110), ("Paragraph", 240), (S('UI_TEXT', 'note'), 400))):
            self.lc.InsertColumn(i, title, width=w)
        s.Add(self.lc, 1, wx.EXPAND | wx.ALL, 10)
        row = wx.BoxSizer(wx.HORIZONTAL)
        self.b_go = wx.Button(self, label=S('DIALOG_LABELS', 'go_to'))
        self.b_edit = wx.Button(self, label=S('DIALOG_LABELS', 'edit'))
        self.b_del = wx.Button(self, label=S('DIALOG_LABELS', 'delete'))
        for b in (self.b_go, self.b_edit, self.b_del):
            row.Add(b, 0, wx.RIGHT, 6)
        row.AddStretchSpacer(1)
        row.Add(wx.Button(self, wx.ID_CLOSE, S('DIALOG_LABELS', 'close_2')), 0)
        s.Add(row, 0, wx.EXPAND | wx.LEFT | wx.RIGHT | wx.BOTTOM, 10)
        self.SetSizer(s)
        self.SetEscapeId(wx.ID_CLOSE)
        self.Bind(wx.EVT_BUTTON, lambda e: self.EndModal(wx.ID_CLOSE), id=wx.ID_CLOSE)
        self.b_go.Bind(wx.EVT_BUTTON, lambda e: self._go())
        self.b_edit.Bind(wx.EVT_BUTTON, lambda e: self._edit())
        self.b_del.Bind(wx.EVT_BUTTON, lambda e: self._delete())
        self.lc.Bind(wx.EVT_LIST_ITEM_ACTIVATED, lambda e: self._go())
        self.lc.Bind(wx.EVT_LIST_ITEM_SELECTED, lambda e: self._sync())
        self.lc.Bind(wx.EVT_LIST_ITEM_DESELECTED, lambda e: self._sync())
        theme_dialog(self, parent)
        self.fill()
        self.CenterOnParent()

    def fill(self, select=0):
        self.rows = sc.collect_notes(self.frame.view.elements)
        self.lc.DeleteAllItems()
        for r, (_ei, scene, kind, text, note) in enumerate(self.rows):
            self.lc.InsertItem(r, str(scene) if scene is not None else "-")
            self.lc.SetItem(r, 1, kind)
            self.lc.SetItem(r, 2, sc.note_oneline(text, 60))
            self.lc.SetItem(r, 3, sc.note_oneline(note, 140))
        if self.rows:
            select = max(0, min(select, len(self.rows) - 1))
            self.lc.Select(select)
            self.lc.Focus(select)
        self._sync()

    def _row(self):
        i = self.lc.GetFirstSelected()
        return i if 0 <= i < len(self.rows) else None

    def _sync(self):
        on = self._row() is not None
        for b in (self.b_go, self.b_edit, self.b_del):
            b.Enable(on)

    def _go(self):
        i = self._row()
        if i is not None:
            self.goto = self.rows[i][0]
            self.EndModal(wx.ID_OK)

    def _edit(self):
        i = self._row()
        if i is None:
            return
        ei, _scene, kind, text, note = self.rows[i]
        with NoteDialog(self, S('UI_TEXT', 'script_note_2'), note, heading=f"{kind}: {sc.note_oneline(text, 70)}",
                        hint=S('UI_TEXT', 'private_note_never_printed_ctrl_enter_to')) as dlg:
            if dlg.ShowModal() != wx.ID_OK:
                return
            text = dlg.value()
        self.frame.view.set_note(ei, text)
        self.fill(i)

    def _delete(self):
        i = self._row()
        if i is not None:
            self.frame.view.set_note(self.rows[i][0], "")
            self.fill(i)


class CardsDialog(wx.Dialog):

    CARD_W = 262
    GAP = 10

    def __init__(self, parent, frame, select_head=None):
        area = wx.Display(0).GetClientArea()
        super().__init__(parent, title=S('DIALOG_TITLES', 'index_cards'),
                         size=(min(1200, area.width - 60), min(780, area.height - 80)),
                         style=wx.DEFAULT_DIALOG_STYLE | wx.RESIZE_BORDER | wx.MAXIMIZE_BOX)
        self.frame = frame
        self.cards = [dict(c) for c in sc.scene_cards(frame.view.elements, frame.meta)]
        self.sel = 0
        for i, c in enumerate(self.cards):
            if c["head"] == select_head:
                self.sel = i
        self.goto = None
        self.widgets = []
        self._busy = False

        s = wx.BoxSizer(wx.VERTICAL)
        top = wx.BoxSizer(wx.HORIZONTAL)
        for label, handler, tip in (
                (S('UI_TEXT', 'new_card'), self.on_new, S('UI_TEXT', 'add_a_new_scene_after_the_selected')),
                (S('UI_TEXT', 'fill_empty_cards'), self.on_fill, S('UI_TEXT', 'fill_cards_that_have_no_summary_with')),
                (S('UI_TEXT', 'print_cards_pdf'), self.on_pdf, S('UI_TEXT', 'six_4_x_3_inch_cards_to'))):
            b = wx.Button(self, label=label)
            b.SetToolTip(tip)
            b.Bind(wx.EVT_BUTTON, handler)
            top.Add(b, 0, wx.RIGHT, 6)
        top.AddStretchSpacer(1)
        self.count = wx.StaticText(self, label="")
        top.Add(self.count, 0, wx.ALIGN_CENTER_VERTICAL)
        s.Add(top, 0, wx.EXPAND | wx.ALL, 10)

        self.board = wx.ScrolledWindow(self, style=wx.VSCROLL)
        self.board.SetScrollRate(0, 20)
        self.grid = wx.FlexGridSizer(cols=max(1, (self.GetClientSize()[0] - 40) // (self.CARD_W + 6 + self.GAP)),
                                     vgap=self.GAP, hgap=self.GAP)
        self.board.SetSizer(self.grid)
        s.Add(self.board, 1, wx.EXPAND | wx.LEFT | wx.RIGHT, 10)

        bottom = wx.BoxSizer(wx.HORIZONTAL)
        bottom.Add(wx.StaticText(self, label=S('DIALOG_LABELS', 'changes_reach_the_script_when_you_press')),
                   0, wx.ALIGN_CENTER_VERTICAL)
        bottom.AddStretchSpacer(1)
        ok = wx.Button(self, wx.ID_OK, S('DIALOG_LABELS', 'apply'))
        ok.SetDefault()
        bottom.Add(ok, 0, wx.RIGHT, 6)
        bottom.Add(wx.Button(self, wx.ID_CANCEL), 0)
        s.Add(bottom, 0, wx.EXPAND | wx.ALL, 10)
        self.SetSizer(s)
        self.SetAffirmativeId(wx.ID_OK)
        self.SetEscapeId(wx.ID_CANCEL)
        theme_dialog(self, frame)
        self.build()
        self.Bind(wx.EVT_SIZE, self.on_size)
        self.CenterOnParent()
        wx.CallAfter(self.relayout)

    def _label(self, c):
        return c.get("label") or (str(c["num"]) if c["num"] is not None else "-")

    def build(self, scroll_to=None):
        self.Freeze()
        try:
            self.grid.Clear(True)
            self.widgets = []
            for i in range(len(self.cards)):
                self.widgets.append(self._make_card(i))
            self.relayout(scroll_to=scroll_to)
        finally:
            self.Thaw()
        n = len(self.cards)
        self.count.SetLabel(S('DIALOG_LABELS', 'card', n=n, v1=None))

    def _make_card(self, i):
        c = self.cards[i]
        outer = wx.Panel(self.board)
        card = wx.Panel(outer)
        o = wx.BoxSizer(wx.VERTICAL)
        o.Add(card, 1, wx.EXPAND | wx.ALL, 3)
        outer.SetSizer(o)
        v = wx.BoxSizer(wx.VERTICAL)

        head_row = wx.BoxSizer(wx.HORIZONTAL)
        num = wx.StaticText(card, label=self._label(c))
        num.SetFont(num.GetFont().Bold())
        head_row.Add(num, 0, wx.ALIGN_CENTER_VERTICAL | wx.RIGHT, 6)
        info = wx.StaticText(card, label="")
        head_row.Add(info, 1, wx.ALIGN_CENTER_VERTICAL)
        v.Add(head_row, 0, wx.EXPAND | wx.ALL, 6)

        heading = wx.TextCtrl(card, value=c["heading"], style=wx.BORDER_SIMPLE)
        heading.SetHint(S('UI_TEXT', 'scene_heading'))
        v.Add(heading, 0, wx.EXPAND | wx.LEFT | wx.RIGHT, 6)
        syn = wx.TextCtrl(card, value=c["synopsis"], size=(-1, 104),
                          style=wx.TE_MULTILINE | wx.TE_WORDWRAP | wx.BORDER_SIMPLE)
        syn.SetHint(c["auto"] or S('UI_TEXT', 'summary_of_the_scene'))
        v.Add(syn, 1, wx.EXPAND | wx.ALL, 6)

        btns = wx.BoxSizer(wx.HORIZONTAL)
        w = {"outer": outer, "card": card, "num": num, "info": info, "heading": heading, "syn": syn}
        for key, label, tip, handler in (
                ("left", "\u2190", S('UI_TEXT', 'move_this_scene_earlier'), lambda e, i=i: self.move(i, -1)),
                ("right", "\u2192", S('UI_TEXT', 'move_this_scene_later'), lambda e, i=i: self.move(i, 1)),
                ("color", S('UI_TEXT', 'colour_3'), S('UI_TEXT', 'change_the_colour_label'), lambda e, i=i: self.cycle_color(i)),
                ("go", "Go to", S('UI_TEXT', 'apply_and_jump_to_this_scene_in'), lambda e, i=i: self.go(i)),
                ("del", "\u2715", S('UI_TEXT', 'remove_this_scene_when_you_press_apply'), lambda e, i=i: self.remove(i))):
            b = wx.Button(card, label=label, style=wx.BU_EXACTFIT)
            b.SetToolTip(tip)
            b.Bind(wx.EVT_BUTTON, handler)
            btns.Add(b, 0, wx.RIGHT, 4)
            w[key] = b
        w["left"].Enable(i > 0)
        w["right"].Enable(i < len(self.cards) - 1)
        v.Add(btns, 0, wx.LEFT | wx.RIGHT | wx.BOTTOM, 6)
        card.SetSizer(v)

        heading.Bind(wx.EVT_TEXT, lambda e, i=i: self._set(i, "heading", e.GetEventObject().GetValue()))
        syn.Bind(wx.EVT_TEXT, lambda e, i=i: self._set(i, "synopsis", e.GetEventObject().GetValue()))
        for ctl in (heading, syn):
            ctl.Bind(wx.EVT_SET_FOCUS, lambda e, i=i: (self.select(i), e.Skip()))
        outer.SetMinSize((self.CARD_W + 6, 232))
        self.grid.Add(outer, 0, wx.EXPAND)
        self.paint_card(i, w)
        return w

    def paint_card(self, i, w=None):
        w = w or self.widgets[i]
        c = self.cards[i]
        f = self.frame
        if c["color"]:
            bg, fg = parse_colour(c["color"]), wx.Colour(20, 20, 20)
        else:
            bg, fg = f._tc("field_bg"), f._tc("field_fg")
        accent = wx.Colour(255, 170, 0) if i == self.sel else blend(f._tc("window_bg"), f._tc("window_fg"), 0.18)
        w["outer"].SetBackgroundColour(accent)
        for key in ("card", "num", "info"):
            w[key].SetBackgroundColour(bg)
            w[key].SetForegroundColour(fg)
        for key in ("heading", "syn"):
            w[key].SetBackgroundColour(bg)
            w[key].SetForegroundColour(fg)
        bits = []
        if c["page"]:
            bits.append(f"p. {c['page']}")
        if c["omit"]:
            bits.append("omitted")
        if c["head"] is None:
            bits.append("new")
        if c["notes"]:
            bits.append(f"{c['notes']} note{'s' if c['notes'] != 1 else ''}")
        w["info"].SetLabel("   ".join(bits))
        w["outer"].Refresh()

    def relayout(self, scroll_to=None):
        if self._busy:
            return
        self._busy = True
        try:
            avail = max(self.CARD_W, self.board.GetClientSize()[0] - 6)
            cols = max(1, (avail + self.GAP) // (self.CARD_W + 6 + self.GAP))
            if cols != self.grid.GetCols():
                self.grid.SetCols(cols)
            self.board.Layout()
            self.board.FitInside()
            if scroll_to is not None and 0 <= scroll_to < len(self.widgets):
                self.scroll_to(scroll_to)
        finally:
            self._busy = False

    def on_size(self, evt):
        evt.Skip()
        wx.CallAfter(self.relayout)

    def scroll_to(self, i):
        pos = self.widgets[i]["outer"].GetPosition()
        y = self.board.CalcUnscrolledPosition(pos.x, pos.y)[1]
        ppu = self.board.GetScrollPixelsPerUnit()[1] or 20
        self.board.Scroll(0, max(0, y // ppu - 1))

    def _set(self, i, key, value):
        if 0 <= i < len(self.cards):
            self.cards[i][key] = value

    def select(self, i):
        if i == self.sel or not (0 <= i < len(self.cards)):
            return
        old, self.sel = self.sel, i
        for k in (old, i):
            if 0 <= k < len(self.widgets):
                self.paint_card(k)

    def move(self, i, d):
        j = i + d
        if 0 <= j < len(self.cards):
            self.cards[i], self.cards[j] = self.cards[j], self.cards[i]
            self.sel = j
            self.renumber()
            self.build(scroll_to=j)
            safe_focus(self.widgets[j]["right" if d > 0 else "left"])

    def renumber(self):
        n = 0
        for c in self.cards:
            if c["heading"].strip():
                n += 1
                c["num"] = n
            else:
                c["num"] = None

    def cycle_color(self, i):
        cols = sc.CARD_COLORS
        cur = self.cards[i]["color"]
        self.cards[i]["color"] = cols[(cols.index(cur) + 1) % len(cols)] if cur in cols else cols[1]
        self.select(i)
        self.paint_card(i)
        self.frame.SetStatusText(S('STATUS_TEXT', 'card_colour', v1=sc.CARD_COLOR_NAMES[sc.CARD_COLORS.index(self.cards[i]["color"])]), 0)

    def remove(self, i):
        c = self.cards[i]
        if c["head"] is not None and c["words"] > 0:
            if wx.MessageBox(S('DIALOG_MESSAGES', 'remove_this_scene_and_its_words_from_the', v1=c['words']),
                             S('DIALOG_TITLES', 'remove_card'), wx.YES_NO | wx.ICON_QUESTION, self) != wx.YES:
                return
        del self.cards[i]
        if self.sel > i:
            self.sel -= 1
        self.sel = max(0, min(self.sel, len(self.cards) - 1))
        self.renumber()
        self.build(scroll_to=self.sel)

    def go(self, i):
        self.goto = i
        self.EndModal(wx.ID_OK)

    def on_new(self, evt):
        at = self.sel + 1 if self.cards else 0
        self.cards.insert(at, {"head": None, "num": None, "heading": "", "synopsis": "", "auto": "",
                               "color": "", "omit": False, "page": None, "notes": 0, "words": 0})
        self.sel = at
        self.renumber()
        self.build(scroll_to=at)
        safe_focus(self.widgets[at]["heading"])

    def on_fill(self, evt):
        n = 0
        for c in self.cards:
            if not c["synopsis"].strip() and c["auto"]:
                c["synopsis"] = c["auto"]
                n += 1
        self.build(scroll_to=self.sel)
        self.frame.SetStatusText(S('STATUS_TEXT', 'filled_card_s', n=n), 0)

    def on_pdf(self, evt):
        els = sc.apply_cards(self.frame.view.elements, self.cards)
        self.frame.ensure_font_index()
        warnings = []
        self.frame.export_as(S('UI_TEXT', 'index_cards_pdf'), ".pdf", lambda: sc.cards_pdf(els, self.frame.meta, warnings))
        if warnings:
            wx.MessageBox("\n\n".join(dict.fromkeys(warnings)), APP_NAME, wx.ICON_WARNING, self)

    def focus_card(self):
        return self.goto if self.goto is not None else self.sel


class FormatDialog(wx.Dialog):
    ALIGNS = [("left", S('UI_TEXT', 'left')), ("center", S('UI_TEXT', 'centred')), ("right", S('UI_TEXT', 'right')), ("justify", S('UI_TEXT', 'justified'))]
    SAMPLE = [(sc.ACT, S('UI_TEXT', 'act_one')), (sc.SCENE, S('UI_TEXT', 'int_kitchen_day')),
              (sc.ACTION, S('UI_TEXT', 'sam_stirs_a_pot_and_glances_at')),
              (sc.CHARACTER, "SAM"), (sc.PAREN, "(quietly)"),
              (sc.DIALOGUE, S('UI_TEXT', 'is_it_ready_yet_i_ve_been')),
              (sc.SHOT, S('UI_TEXT', 'angle_on_the_pot')), (sc.GENERAL, S('UI_TEXT', 'a_note_to_the_reader')), (sc.TRANSITION, S('UI_TEXT', 'cut_to')),
              (sc.MONTAGE, S('UI_TEXT', 'montage_sam_s_day')), (sc.MONTAGE_ITEM, S('UI_TEXT', 'he_wakes_he_cooks_he_waits')),
              (sc.CHARACTER, "SAM"), (sc.LYRICS, S('UI_TEXT', 'oh_the_pot_is_boiling_over')),
              (sc.INTERCUT, S('UI_TEXT', 'intercut_kitchen_hallway')), (sc.SUPER, S('UI_TEXT', 'super_three_years_later')),
              (sc.SOUND, S('UI_TEXT', 'sfx_a_door_slams')), (sc.END_ACT, S('UI_TEXT', 'end_of_act_one')),
              (sc.VISUAL, S('UI_TEXT', 'sam_stirs_a_pot_on_the_stove')),
              (sc.BROLL, S('UI_TEXT', 'archive_footage_a_busy_restaurant_kitchen')),
              (sc.AUDIO, S('UI_TEXT', 'natural_sound_water_bubbling')),
              (sc.NARRATION, S('UI_TEXT', 'every_great_meal_starts_with_patience')),
              (sc.MUSIC, S('UI_TEXT', 'music_gentle_guitar_up_and_under'))]
    SAMPLE_AV = [(sc.SCENE, S('UI_TEXT', 'section_1_the_kitchen')),
                 (sc.VISUAL, S('UI_TEXT', 'wide_shot_sam_stirs_a_pot_on')),
                 (sc.NARRATION, S('UI_TEXT', 'every_great_meal_starts_with_patience')),
                 (sc.BROLL, S('UI_TEXT', 'archive_footage_a_busy_restaurant_kitchen')),
                 (sc.SUPER, S('UI_TEXT', 'sam_cook_head_chef')),
                 (sc.CHARACTER, "SAM"), (sc.PAREN, "(quietly)"), (sc.DIALOGUE, S('UI_TEXT', 'is_it_ready_yet')),
                 (sc.MUSIC, S('UI_TEXT', 'music_gentle_guitar_up_and_under')),
                 (sc.SOUND, S('UI_TEXT', 'sfx_water_bubbling')), (sc.AUDIO, S('UI_TEXT', 'natural_sound_a_door_slams')),
                 (sc.GENERAL, S('UI_TEXT', 'production_note_confirm_the_music_licence'))]
    SAMPLE_RADIO = [(sc.ACT, S('UI_TEXT', 'act_one')), (sc.SCENE, S('UI_TEXT', 'segment_1_the_kitchen')),
                    (sc.SOUND, S('UI_TEXT', 'sfx_a_pot_bubbling_a_door_slams')),
                    (sc.ACTION, S('UI_TEXT', 'sam_is_alone_waiting_close_to_microphone')),
                    (sc.NARRATION, S('UI_TEXT', 'every_great_meal_starts_with_patience')),
                    (sc.CHARACTER, "SAM"), (sc.PAREN, "(quietly)"), (sc.DIALOGUE, S('UI_TEXT', 'is_it_ready_yet')),
                    (sc.MUSIC, S('UI_TEXT', 'music_gentle_guitar_up_and_under')), (sc.TRANSITION, S('UI_TEXT', 'fade_out'))]
    COLUMN_CHOICES = [S('UI_TEXT', 'full_width_outside_the_table'), S('UI_TEXT', 'video_column_right_picture'), S('UI_TEXT', 'audio_column_left_sound')]
    TWOCOL_CHOICES = [S('UI_TEXT', 'full_width_headings_whole_page'), S('UI_TEXT', 'right_column_speech_directions'),
                      S('UI_TEXT', 'left_column_names_cues')]
    TWOCOL_BOX = {0: (15, 60), 1: (30, 45), 2: (15, 15)}
    ROLE_CHOICES = [S('UI_TEXT', 'plain_text_a_heading_direction_or_cue'), S('UI_TEXT', 'speech_dialogue_like_follows_its_speaker')]

    def __init__(self, parent, current=None):
        super().__init__(parent, title=S('DIALOG_TITLES', 'script_formats'), size=(1340, 860),
                         style=wx.DEFAULT_DIALOG_STYLE | wx.RESIZE_BORDER)
        self.host = parent
        self.changed = False
        self.chosen = None
        self.fmt = None
        self.orig_name = None
        self.dirty = False
        self._loading = False
        self.names = []
        self.kind = sc.SCENE
        self.kinds = [k for k in sc.ELEMENTS if k != sc.IMAGE]

        self.lb = wx.ListBox(self, size=(240, -1))
        self.b_new = wx.Button(self, label=S('DIALOG_LABELS', 'new'))
        self.b_new.SetToolTip(S('DIALOG_LABELS', 'make_a_new_editable_format_as_a_copy_of_the'))
        self.b_del = wx.Button(self, label=S('DIALOG_LABELS', 'delete_2'))
        self.b_imp = wx.Button(self, label=S('DIALOG_LABELS', 'import'))
        self.b_exp = wx.Button(self, label=S('DIALOG_LABELS', 'export'))
        left = wx.BoxSizer(wx.VERTICAL)
        left.Add(self.lb, 1, wx.EXPAND)
        grid = wx.GridSizer(2, 2, 4, 4)
        for b in (self.b_new, self.b_del, self.b_imp, self.b_exp):
            grid.Add(b, 0, wx.EXPAND)
        left.Add(grid, 0, wx.EXPAND | wx.TOP, 6)

        fp = self.form_sw = wx.ScrolledWindow(self, style=wx.VSCROLL)
        self.note = wx.StaticText(fp, label="")
        self.name_tc = wx.TextCtrl(fp)
        self.desc_tc = wx.TextCtrl(fp)
        self.lines_sp = wx.SpinCtrl(fp, min=sc.LINES_MIN, max=sc.LINES_MAX, initial=55, size=(80, -1))
        self.header_tc = wx.TextCtrl(fp)
        self.footer_tc = wx.TextCtrl(fp)
        self.av_cb = wx.CheckBox(fp, label=S('DIALOG_LABELS', 'ruled_two_column_a_v_table_audio_video'))
        self.flip_cb = wx.CheckBox(fp, label=S('DIALOG_LABELS', 'video_column_on_the_left_audio_on_the_right'))
        self.twocol_cb = wx.CheckBox(fp, label=S('DIALOG_LABELS', 'two_columns_a_left_column_for_names_cues_a'))
        self.twocol_cb.SetToolTip(S('DIALOG_LABELS', 'marks_this_format_as_two_column_like_a_bbc'))
        self.actbreak_cb = wx.CheckBox(fp, label=S('DIALOG_LABELS', 'start_each_new_act_on_a_new_page'))
        self.actbreak_cb.SetToolTip(S('DIALOG_LABELS', 'an_end_of_act_paragraph_ends_the_page_run'))
        self.vt_tc = wx.TextCtrl(fp, size=(110, -1))
        self.at_tc = wx.TextCtrl(fp, size=(110, -1))
        heads = wx.BoxSizer(wx.HORIZONTAL)
        heads.Add(self.vt_tc, 0)
        heads.Add(wx.StaticText(fp, label="  |  "), 0, wx.ALIGN_CENTER_VERTICAL)
        heads.Add(self.at_tc, 0)
        top = wx.FlexGridSizer(0, 2, 6, 8)
        top.AddGrowableCol(1, 1)
        for label, ctrl in ((S('UI_TEXT', 'name'), self.name_tc), ("Description", self.desc_tc),
                            (S('UI_TEXT', 'lines_per_page'), self.lines_sp),
                            (S('UI_TEXT', 'two_column_layout_bbc_style'), self.twocol_cb),
                            (S('DIALOG_LABELS', 'act_page_break_row'), self.actbreak_cb),
                            (S('UI_TEXT', 'a_v_columns'), self.flip_cb),
                            (S('UI_TEXT', 'a_v_table'), self.av_cb),
                            (S('UI_TEXT', 'a_v_column_headings'), heads),
                            (S('UI_TEXT', 'new_scripts_start_with_page_header'), self.header_tc),
                            (S('UI_TEXT', 'and_page_footer'), self.footer_tc)):
            top.Add(wx.StaticText(fp, label=label), 0, wx.ALIGN_CENTER_VERTICAL)
            top.Add(ctrl, 1, wx.EXPAND)

        bs = wx.StaticBoxSizer(wx.VERTICAL, fp, S('UI_TEXT', 'element_type'))
        sb = bs.GetStaticBox()
        self.kind_ch = wx.Choice(sb, choices=[str(k) for k in self.kinds])
        self.kind_ch.SetSelection(0)
        self.label_tc = wx.TextCtrl(sb, size=(200, -1))
        self.col_ch = wx.Choice(sb, choices=self.COLUMN_CHOICES)
        self.col_ch.SetSelection(0)
        self.role_ch = wx.Choice(sb, choices=self.ROLE_CHOICES)
        self.role_ch.SetSelection(0)
        self.inc_cb = wx.CheckBox(sb, label=S('DIALOG_LABELS', 'offer_this_element_type_in_this_script_type'))
        self.c_add = wx.Button(sb, label=S('DIALOG_LABELS', 'add_custom_element'))
        self.c_add.SetToolTip(S('DIALOG_LABELS', 'define_an_element_type_of_your_own_for_this'))
        self.c_del = wx.Button(sb, label=S('DIALOG_LABELS', 'remove_custom_element'))
        self.col_sp = wx.SpinCtrlDouble(sb, min=0.0, max=8.0, initial=1.5, inc=0.1, size=(90, -1))
        self.width_sp = wx.SpinCtrlDouble(sb, min=0.5, max=8.0, initial=6.0, inc=0.1, size=(90, -1))
        for sp in (self.col_sp, self.width_sp):
            sp.SetDigits(1)
        self.before_sp = wx.SpinCtrl(sb, min=0, max=4, initial=1, size=(70, -1))
        self.align_ch = wx.Choice(sb, choices=[lbl for _k, lbl in self.ALIGNS])
        self.next_ch = wx.Choice(sb, choices=[str(k) for k in self.kinds])
        self.space_ch = wx.Choice(sb, choices=[S('UI_TEXT', 'single'), S('UI_TEXT', 'double')])
        tip = (S('UI_TEXT', 'printed_automatically_every_paragraph_of_this_el'))
        self.pre_tc = wx.TextCtrl(sb, size=(110, -1))
        self.post_tc = wx.TextCtrl(sb, size=(110, -1))
        self.pre_tc.SetToolTip(tip.format("before"))
        self.post_tc.SetToolTip(tip.format("after"))
        for tc in (self.pre_tc, self.post_tc):
            tc.SetMaxLength(sc.AFFIX_MAX)
        self.caps_cb = wx.CheckBox(sb, label=S('DIALOG_LABELS', 'all_caps'))
        self.bold_cb = wx.CheckBox(sb, label=S('DIALOG_LABELS', 'bold'))
        self.italic_cb = wx.CheckBox(sb, label=S('DIALOG_LABELS', 'italic'))
        self.ul_cb = wx.CheckBox(sb, label=S('DIALOG_LABELS', 'underline'))
        form = wx.FlexGridSizer(0, 2, 6, 8)
        form.AddGrowableCol(1, 1)
        for label, ctrl in ((S('UI_TEXT', 'element'), self.kind_ch),
                            (S('UI_TEXT', 'shown_in_menus_as'), self.label_tc),
                            (S('UI_TEXT', 'column_two_column_a_v'), self.col_ch),
                            (S('UI_TEXT', 'behaves_like_custom_only'), self.role_ch),
                            (S('UI_TEXT', 'left_edge_inches_from_page_edge'), self.col_sp),
                            (S('UI_TEXT', 'width_inches'), self.width_sp),
                            (S('UI_TEXT', 'blank_lines_before'), self.before_sp),
                            ("Alignment", self.align_ch),
                            (S('UI_TEXT', 'line_spacing'), self.space_ch),
                            (S('UI_TEXT', 'text_added_before_it'), self.pre_tc),
                            (S('UI_TEXT', 'text_added_after_it_e_g_a'), self.post_tc),
                            (S('UI_TEXT', 'pressing_enter_creates'), self.next_ch)):
            form.Add(wx.StaticText(sb, label=label), 0, wx.ALIGN_CENTER_VERTICAL)
            form.Add(ctrl, 0)
        bs.Add(form, 0, wx.EXPAND | wx.ALL, 8)
        styles = wx.BoxSizer(wx.HORIZONTAL)
        for cb in (self.caps_cb, self.bold_cb, self.italic_cb, self.ul_cb):
            styles.Add(cb, 0, wx.RIGHT, 14)
        bs.Add(styles, 0, wx.LEFT | wx.RIGHT | wx.BOTTOM, 8)
        bs.Add(self.inc_cb, 0, wx.LEFT | wx.RIGHT | wx.BOTTOM, 8)
        cbtn = wx.BoxSizer(wx.HORIZONTAL)
        cbtn.Add(self.c_add, 0, wx.RIGHT, 8)
        cbtn.Add(self.c_del, 0)
        bs.Add(cbtn, 0, wx.LEFT | wx.RIGHT | wx.BOTTOM, 8)

        tb = wx.StaticBoxSizer(wx.VERTICAL, fp, S('UI_TEXT', 'tab_shift_tab_rotation'))
        tsb = tb.GetStaticBox()
        tab_note = wx.StaticText(tsb, label=S('DIALOG_LABELS', 'tab_steps_down_this_list_and_shift_tab_steps'))
        tab_note.Wrap(self.FromDIP(480))
        self.tab_lb = wx.CheckListBox(tsb, size=(self.FromDIP(260), self.FromDIP(150)))
        self.tab_up = wx.Button(tsb, label=S('DIALOG_LABELS', 'move_up_2'))
        self.tab_dn = wx.Button(tsb, label=S('DIALOG_LABELS', 'move_down_2'))
        self.tab_reset = wx.Button(tsb, label=S('DIALOG_LABELS', 'reset'))
        self.tab_reset.SetToolTip(S('DIALOG_LABELS', 'tab_rotates_through_every_element_type_the'))
        self._tab_order = []
        tbtn = wx.BoxSizer(wx.VERTICAL)
        for b in (self.tab_up, self.tab_dn, self.tab_reset):
            tbtn.Add(b, 0, wx.EXPAND | wx.BOTTOM, 4)
        trow = wx.BoxSizer(wx.HORIZONTAL)
        trow.Add(self.tab_lb, 1, wx.EXPAND | wx.RIGHT, 8)
        trow.Add(tbtn, 0)
        tb.Add(tab_note, 0, wx.ALL, 8)
        tb.Add(trow, 0, wx.EXPAND | wx.LEFT | wx.RIGHT | wx.BOTTOM, 8)

        self.preview = wx.TextCtrl(self, style=wx.TE_MULTILINE | wx.TE_READONLY | wx.HSCROLL
                                   | wx.TE_DONTWRAP | wx.TE_RICH2)
        self.preview.SetFont(wx.Font(10, wx.FONTFAMILY_TELETYPE, wx.FONTSTYLE_NORMAL, wx.FONTWEIGHT_NORMAL))
        self.pv_bar = wx.Panel(self)
        self.pv_lbl = wx.StaticText(self.pv_bar, label="")
        self.pv_lbl.SetFont(self.pv_lbl.GetFont().Bold())
        bar_sz = wx.BoxSizer(wx.VERTICAL)
        bar_sz.Add(self.pv_lbl, 0, wx.EXPAND | wx.ALL, 6)
        self.pv_bar.SetSizer(bar_sz)
        hint = wx.StaticText(self, label=S('DIALOG_LABELS', 'live_preview_of_the_whole_script_the'))
        hint.Wrap(self.FromDIP(520))
        self.edit_ctrls = [self.name_tc, self.desc_tc, self.lines_sp, self.header_tc, self.footer_tc,
                           self.col_sp, self.width_sp, self.before_sp, self.align_ch, self.next_ch,
                           self.space_ch, self.caps_cb, self.bold_cb, self.italic_cb, self.ul_cb,
                           self.av_cb, self.flip_cb, self.twocol_cb, self.actbreak_cb, self.vt_tc, self.at_tc, self.label_tc, self.col_ch, self.role_ch,
                           self.inc_cb, self.c_add, self.c_del, self.pre_tc, self.post_tc,
                           self.tab_lb, self.tab_up, self.tab_dn, self.tab_reset]

        form_sz = wx.BoxSizer(wx.VERTICAL)
        form_sz.Add(self.note, 0, wx.BOTTOM, 6)
        form_sz.Add(top, 0, wx.EXPAND)
        form_sz.Add(bs, 0, wx.EXPAND | wx.TOP, 10)
        form_sz.Add(tb, 0, wx.EXPAND | wx.TOP, 10)
        fp.SetSizer(form_sz)
        fp.SetScrollRate(0, 12)
        fp.EnableScrolling(False, True)
        fp.SetMinSize(wx.Size(self.FromDIP(540), -1))
        fp.FitInside()

        right = wx.BoxSizer(wx.VERTICAL)
        right.Add(self.pv_bar, 0, wx.EXPAND)
        right.Add(hint, 0, wx.TOP | wx.BOTTOM, 6)
        right.Add(self.preview, 1, wx.EXPAND)

        body = wx.BoxSizer(wx.HORIZONTAL)
        body.Add(left, 0, wx.EXPAND | wx.RIGHT, 12)
        body.Add(fp, 1, wx.EXPAND | wx.RIGHT, 12)
        body.Add(right, 1, wx.EXPAND)
        self.b_use = wx.Button(self, label=S('DIALOG_LABELS', 'use_for_this_script'))
        self.b_close = wx.Button(self, wx.ID_CANCEL, S('DIALOG_LABELS', 'close'))
        btns = wx.BoxSizer(wx.HORIZONTAL)
        btns.AddStretchSpacer(1)
        btns.Add(self.b_use, 0, wx.RIGHT, 8)
        btns.Add(self.b_close, 0)
        s = wx.BoxSizer(wx.VERTICAL)
        s.Add(body, 1, wx.EXPAND | wx.ALL, 12)
        s.Add(btns, 0, wx.EXPAND | wx.LEFT | wx.RIGHT | wx.BOTTOM, 12)
        self.SetSizer(s)
        self.SetMinSize(self.FromDIP(wx.Size(1100, 520)))

        self.lb.Bind(wx.EVT_LISTBOX, self._on_list)
        self.kind_ch.Bind(wx.EVT_CHOICE, self._on_kind)
        for c in (self.name_tc, self.desc_tc, self.header_tc, self.footer_tc, self.lines_sp,
                  self.col_sp, self.width_sp, self.before_sp, self.vt_tc, self.at_tc, self.label_tc,
                  self.pre_tc, self.post_tc):
            c.Bind(wx.EVT_TEXT, self._edited)
        for c in (self.lines_sp, self.before_sp):
            c.Bind(wx.EVT_SPINCTRL, self._edited)
        for c in (self.col_sp, self.width_sp):
            c.Bind(wx.EVT_SPINCTRLDOUBLE, self._edited)
        for c in (self.align_ch, self.next_ch, self.space_ch, self.col_ch, self.role_ch):
            c.Bind(wx.EVT_CHOICE, self._edited)
        for c in (self.caps_cb, self.bold_cb, self.italic_cb, self.ul_cb, self.inc_cb, self.av_cb, self.flip_cb):
            c.Bind(wx.EVT_CHECKBOX, self._edited)
        self.twocol_cb.Bind(wx.EVT_CHECKBOX, self._on_twocol)
        self.c_add.Bind(wx.EVT_BUTTON, self._on_add_custom)
        self.tab_lb.Bind(wx.EVT_CHECKLISTBOX, self._on_tab_check)
        self.tab_up.Bind(wx.EVT_BUTTON, lambda e: self._on_tab_move(-1))
        self.tab_dn.Bind(wx.EVT_BUTTON, lambda e: self._on_tab_move(1))
        self.tab_reset.Bind(wx.EVT_BUTTON, self._on_tab_reset)
        self.c_del.Bind(wx.EVT_BUTTON, self._on_del_custom)
        self.b_new.Bind(wx.EVT_BUTTON, self._on_new)
        self.b_del.Bind(wx.EVT_BUTTON, self._on_delete)
        self.b_imp.Bind(wx.EVT_BUTTON, self._on_import)
        self.b_exp.Bind(wx.EVT_BUTTON, self._on_export)
        self.b_use.Bind(wx.EVT_BUTTON, self._on_use)
        self.b_close.Bind(wx.EVT_BUTTON, self._on_close)
        self.Bind(wx.EVT_CLOSE, self._on_close)

        self._fill(current if current in sc.format_names() else sc.DEFAULT_FORMAT)
        theme_dialog(self, parent)
        self.CenterOnParent()

    def _fill(self, select):
        self.names = sc.format_names()
        self.lb.Set([n if sc.is_builtin_name(n) else n + "   (yours)" for n in self.names])
        if select not in self.names:
            select = sc.DEFAULT_FORMAT
        self.lb.SetSelection(self.names.index(select))
        self._load(select)

    def _on_list(self, evt):
        sel = evt.GetSelection()
        if sel < 0 or sel >= len(self.names):
            return
        target = self.names[sel]
        self._commit()
        self._fill(target)

    def _commit(self):
        if self.dirty and self.fmt is not None and not self.fmt["builtin"]:
            saved = sc.save_custom_format(self.fmt, old_name=self.orig_name)
            self.fmt, self.orig_name = saved, saved["name"]
            self.changed = True
        self.dirty = False

    def _load(self, name):
        self.fmt = sc.get_format(name)
        self.orig_name = name
        self.dirty = False
        f = self.fmt
        self._loading = True
        try:
            self.name_tc.SetValue(f["name"])
            self.desc_tc.SetValue(f["description"])
            self.lines_sp.SetValue(f["lines"])
            self.header_tc.SetValue(f["meta"].get("header", ""))
            self.footer_tc.SetValue(f["meta"].get("footer", ""))
            self.av_cb.SetValue(bool(f.get("av")))
            self.twocol_cb.SetValue(bool(f.get("twocol")))
            self.actbreak_cb.SetValue(f.get("endact_break") is not False)
            self.flip_cb.SetValue(sc.av_video_left_fmt(f))
            self.vt_tc.SetValue(f["av_titles"][0])
            self.at_tc.SetValue(f["av_titles"][1])
        finally:
            self._loading = False
        ro = f["builtin"]
        self._make_kinds()
        self.b_del.Enable(not ro)
        self.note.SetLabel(S('DIALOG_LABELS', 'built_in_format_read_only_press_new_to_make') if ro else S('DIALOG_LABELS', 'your_own_format_changes_are_saved_when_you'))
        self._load_kind()
        self._preview()

    def _lab(self, k):
        return (self.fmt["labels"].get(k) or k) if self.fmt else k

    def _make_kinds(self, select=None):
        f = self.fmt
        names = {c["name"] for c in f["custom"]}
        self.kinds = [k for k in sc.ELEMENTS if k != sc.IMAGE and (k in sc.BUILTIN_KINDS or k in names)]
        used = set(f["elements"])
        shown = [self._lab(k) + ("" if k in used else S('UI_TEXT', 'not_used')) for k in self.kinds]
        self._loading = True
        try:
            self.kind_ch.Set(shown)
            self.next_ch.Set([self._lab(k) for k in self.kinds])
        finally:
            self._loading = False
        if select in self.kinds:
            self.kind = select
        elif self.kind not in self.kinds:
            self.kind = (f["elements"] or [sc.SCENE])[0]
        self._load_kind()
        self._load_tab()

    def _on_kind(self, evt=None):
        self.kind = self.kinds[max(0, self.kind_ch.GetSelection())]
        self._load_kind()
        self._preview()

    def _load_kind(self):
        f, k = self.fmt, self.kind
        col, width, before, align = f["layout"][k]
        cust = next((c for c in f["custom"] if c["name"] == k), None)
        ro = f["builtin"]
        self._loading = True
        try:
            self.kind_ch.SetSelection(self.kinds.index(k))
            self.label_tc.SetValue(f["labels"].get(k, ""))
            two = self.twocol_cb.GetValue() and not f.get("av")
            want = self.TWOCOL_CHOICES if two else self.COLUMN_CHOICES
            if list(self.col_ch.GetStrings()) != want:
                self.col_ch.Set(want)
            if two:
                self.col_ch.SetSelection(2 if col + width <= 30 else (1 if col >= 30 else 0))
            else:
                side = "video" if k in f["av_video"] else ("audio" if k in f["av_audio"] else "")
                self.col_ch.SetSelection({"": 0, "video": 1, "audio": 2}[side])
            self.role_ch.SetSelection(1 if cust and cust["role"] == "speech" else 0)
            self.inc_cb.SetValue(k in f["elements"])
            self.col_sp.SetValue(col / 10.0)
            self.width_sp.SetRange(0.5, max(0.5, (sc.PAGE_COLS - col) / 10.0))
            self.width_sp.SetValue(width / 10.0)
            self.before_sp.SetValue(before)
            self.align_ch.SetSelection([a for a, _l in self.ALIGNS].index(align))
            nk = f["next"].get(k, k)
            self.next_ch.SetSelection(self.kinds.index(nk) if nk in self.kinds else 0)
            self.space_ch.SetSelection(1 if f["spacing"].get(k) == 2 else 0)
            self.pre_tc.SetValue(f.get("pre", {}).get(k, ""))
            self.post_tc.SetValue(f.get("post", {}).get(k, ""))
            self.caps_cb.SetValue(k in f["caps"])
            fl = f["style"].get(k, 0)
            self.bold_cb.SetValue(bool(fl & sc.BOLD))
            self.italic_cb.SetValue(bool(fl & sc.ITALIC))
            self.ul_cb.SetValue(bool(fl & sc.UNDERLINE))
        finally:
            self._loading = False
        for c in self.edit_ctrls:
            c.Enable(not ro)
        if not ro:
            self.role_ch.Enable(cust is not None)
            self.c_del.Enable(cust is not None)
            self.inc_cb.Enable(cust is None)
            self.col_ch.Enable(self.av_cb.GetValue() or self.twocol_cb.GetValue())
            self.flip_cb.Enable(self.av_cb.GetValue())
            self.vt_tc.Enable(self.av_cb.GetValue())
            self.at_tc.Enable(self.av_cb.GetValue())

    def _edited(self, evt=None):
        if evt is not None:
            evt.Skip()
        if self._loading or self.fmt is None or self.fmt["builtin"]:
            return
        f, k = self.fmt, self.kind
        f["name"] = self.name_tc.GetValue()
        f["description"] = self.desc_tc.GetValue()
        f["lines"] = self.lines_sp.GetValue()
        f["runin"] = True if (self.twocol_cb.GetValue() and not self.av_cb.GetValue()) else sc.suggest_runin(f["layout"])
        f["meta"] = {key: v for key, v in (("header", self.header_tc.GetValue()),
                                           ("footer", self.footer_tc.GetValue())) if v}
        col = int(round(self.col_sp.GetValue() * 10))
        width = int(round(self.width_sp.GetValue() * 10))
        width = max(5, min(width, sc.PAGE_COLS - col))
        f["layout"][k] = [col, width, self.before_sp.GetValue(),
                          self.ALIGNS[max(0, self.align_ch.GetSelection())][0]]
        if evt is not None and evt.GetEventObject() is self.flip_cb:
            if self.flip_cb.GetValue() != sc.av_video_left_fmt(f):
                sc.av_flip(f)
                self._loading = True
                try:
                    self.vt_tc.SetValue(f["av_titles"][0])
                    self.at_tc.SetValue(f["av_titles"][1])
                finally:
                    self._loading = False
                self._load_kind()
                self.dirty = True
                self._preview()
            return
        two = self.twocol_cb.GetValue() and not self.av_cb.GetValue()
        picked_col = evt is not None and evt.GetEventObject() is self.col_ch
        if two and picked_col:
            col, width = self.TWOCOL_BOX[max(0, self.col_ch.GetSelection())]
            f["layout"][k][0], f["layout"][k][1] = col, width
            self._loading = True
            try:
                self.col_sp.SetValue(col / 10.0)
                self.width_sp.SetRange(0.5, max(0.5, (sc.PAGE_COLS - col) / 10.0))
                self.width_sp.SetValue(width / 10.0)
            finally:
                self._loading = False
        f["runin"] = True if (self.twocol_cb.GetValue() and not self.av_cb.GetValue()) else sc.suggest_runin(f["layout"])
        caps = set(f["caps"])
        (caps.add if self.caps_cb.GetValue() else caps.discard)(k)
        f["caps"] = [e for e in sc.ELEMENTS if e in caps]
        flags = (sc.BOLD if self.bold_cb.GetValue() else 0) | (sc.ITALIC if self.italic_cb.GetValue() else 0) \
            | (sc.UNDERLINE if self.ul_cb.GetValue() else 0)
        if flags:
            f["style"][k] = flags
        else:
            f["style"].pop(k, None)
        if self.space_ch.GetSelection() == 1:
            f["spacing"][k] = 2
        else:
            f["spacing"].pop(k, None)
        for key, tc in (("pre", self.pre_tc), ("post", self.post_tc)):
            d = f.setdefault(key, {})
            v = sc._affix_text(tc.GetValue())
            if v:
                d[k] = v
            else:
                d.pop(k, None)
        f["next"][k] = self.kinds[max(0, self.next_ch.GetSelection())]

        f["av"] = self.av_cb.GetValue()
        f["twocol"] = self.twocol_cb.GetValue()
        f["endact_break"] = self.actbreak_cb.GetValue()
        left_video = sc.av_video_left_fmt(f)
        f["av_titles"] = [self.vt_tc.GetValue().strip() or ("VIDEO" if left_video else "AUDIO"),
                          self.at_tc.GetValue().strip() or ("AUDIO" if left_video else "VIDEO")]
        lab = " ".join(self.label_tc.GetValue().split())
        if lab and lab != k:
            f["labels"][k] = lab
        else:
            f["labels"].pop(k, None)
        cust = next((c for c in f["custom"] if c["name"] == k), None)
        if cust is None:
            els = [e for e in f["elements"] if e != k]
            if self.inc_cb.GetValue():
                if k in f["elements"]:
                    els = list(f["elements"])
                else:
                    els.append(k)
            f["elements"] = els
            if evt is not None and evt.GetEventObject() is self.inc_cb:
                if f.get("tab"):
                    f["tab"] = [e for e in f["tab"] if e in f["elements"]] + ([k] if k in f["elements"] and k not in f["tab"] else [])
                self._load_tab()
        else:
            cust["role"] = "speech" if self.role_ch.GetSelection() == 1 else "text"
        side = ("", "video", "audio")[max(0, self.col_ch.GetSelection())]
        toggled_av = evt is not None and evt.GetEventObject() is self.av_cb
        if f["av"] and not toggled_av:
            f["av_video"] = [e for e in f["av_video"] if e != k] + ([k] if side == "video" else [])
            f["av_audio"] = [e for e in f["av_audio"] if e != k] + ([k] if side == "audio" else [])
            if cust is not None:
                cust["col"] = side
        self.dirty = True
        self.av_cb.Enable(True)
        if toggled_av:
            if f["av"]:
                f["twocol"] = False
                self._loading = True
                try:
                    self.twocol_cb.SetValue(False)
                finally:
                    self._loading = False
            self._load_kind()
        self.col_ch.Enable(f["av"] or self.twocol_cb.GetValue())
        self.vt_tc.Enable(f["av"])
        self.at_tc.Enable(f["av"])
        self._preview()

    def _on_twocol(self, evt):
        evt.Skip()
        f = self.fmt
        if self._loading or f is None or f["builtin"]:
            return
        on = self.twocol_cb.GetValue()
        if on and self.av_cb.GetValue():
            self.av_cb.SetValue(False)
        self._load_kind()
        self._edited()

    def _load_tab(self):
        f = self.fmt
        if f is None:
            return
        els = [k for k in f["elements"] if k != sc.IMAGE]
        tab = [k for k in f.get("tab", []) if k in els]
        self._tab_fill((tab + [k for k in els if k not in tab]) if tab else els, set(tab) if tab else set(els), -1)
        for c in (self.tab_lb, self.tab_up, self.tab_dn, self.tab_reset):
            c.Enable(not f["builtin"])

    def _tab_fill(self, order, on, sel):
        self._tab_order = list(order)
        was, self._loading = self._loading, True
        try:
            self.tab_lb.Set([self._lab(k) for k in order])
            for i, k in enumerate(order):
                self.tab_lb.Check(i, k in on)
            if 0 <= sel < len(order):
                self.tab_lb.SetSelection(sel)
        finally:
            self._loading = was

    def _tab_store(self):
        f = self.fmt
        if self._loading or f is None or f["builtin"]:
            return
        on = [k for i, k in enumerate(self._tab_order) if self.tab_lb.IsChecked(i)]
        f["tab"] = [] if on == [k for k in f["elements"] if k != sc.IMAGE] else on
        self.dirty = True

    def _on_tab_check(self, evt):
        if self._loading or self.fmt is None or self.fmt["builtin"]:
            return
        if not any(self.tab_lb.IsChecked(i) for i in range(self.tab_lb.GetCount())):
            self.tab_lb.Check(evt.GetInt(), True)
            wx.Bell()
        self._tab_store()

    def _on_tab_move(self, delta):
        i = self.tab_lb.GetSelection()
        j = i + delta
        if self._loading or self.fmt is None or self.fmt["builtin"] or i < 0 or not (0 <= j < len(self._tab_order)):
            return
        order = list(self._tab_order)
        on = {k for n, k in enumerate(order) if self.tab_lb.IsChecked(n)}
        order[i], order[j] = order[j], order[i]
        self._tab_fill(order, on, j)
        self._tab_store()

    def _on_tab_reset(self, evt):
        if self.fmt is None or self.fmt["builtin"]:
            return
        self.fmt["tab"] = []
        self.dirty = True
        self._load_tab()

    def _on_add_custom(self, evt):
        f = self.fmt
        if f is None or f["builtin"]:
            return
        name = " ".join(wx.GetTextFromUser(
            S('UI_TEXT', 'name_of_the_new_element_type_for'),
            S('UI_TEXT', 'add_custom_element'), "", self).split())[:30]
        if not name:
            return
        taken = {str(k).lower() for k in sc.BUILTIN_KINDS} | {c["name"].lower() for c in f["custom"]} \
            | {str(v).lower() for v in f["labels"].values()}
        if name.lower() in taken:
            wx.MessageBox(S('DIALOG_MESSAGES', 'is_already_an_element_type_of_this_format', name=name), APP_NAME, wx.ICON_WARNING, self)
            return
        with wx.SingleChoiceDialog(self, S('DIALOG_MESSAGES', 'how_does_it_behave'), S('DIALOG_TITLES', 'add_custom_element'), self.ROLE_CHOICES) as dlg:
            if dlg.ShowModal() != wx.ID_OK:
                return
            role = "speech" if dlg.GetSelection() == 1 else "text"
        side = ""
        if f.get("av"):
            with wx.SingleChoiceDialog(self, S('DIALOG_MESSAGES', 'where_does_it_go_in_the_a_v_table'), S('DIALOG_TITLES', 'add_custom_element'),
                                       self.COLUMN_CHOICES) as dlg:
                if dlg.ShowModal() != wx.ID_OK:
                    return
                side = ("", "video", "audio")[dlg.GetSelection()]
        f["custom"] = list(f["custom"]) + [{"name": name, "role": role, "col": side}]
        f["elements"] = list(f["elements"]) + [name]
        if f.get("tab"):
            f["tab"] = list(f["tab"]) + [name]
        self.fmt = sc.normalize_format(f, builtin=False)
        self.dirty = True
        self._make_kinds(select=name)
        self._preview()

    def _on_del_custom(self, evt):
        f, k = self.fmt, self.kind
        if f is None or f["builtin"] or not any(c["name"] == k for c in f["custom"]):
            return
        if wx.MessageBox(S('DIALOG_MESSAGES', 'remove_the_element_type_from_this_format', k=k), S('DIALOG_TITLES', 'remove_custom_element'), wx.YES_NO | wx.ICON_QUESTION, self) != wx.YES:
            return
        f["custom"] = [c for c in f["custom"] if c["name"] != k]
        f["elements"] = [e for e in f["elements"] if e != k]
        f["av_video"] = [e for e in f["av_video"] if e != k]
        f["av_audio"] = [e for e in f["av_audio"] if e != k]
        f["labels"].pop(k, None)
        f["next"] = {a: (b if b != k else sc.ACTION) for a, b in f["next"].items() if a != k}
        self.fmt = sc.normalize_format(f, builtin=False)
        self.dirty = True
        self._make_kinds(select=sc.SCENE)
        self._preview()

    def _sample_for(self, f):
        used = set(f["elements"])
        base = self.SAMPLE_AV if f.get("av") else (self.SAMPLE_RADIO if sc.NARRATION in used else self.SAMPLE)
        seq = [(k, t) for k, t in base if k in used]
        known = {k for k, _t in base}
        for k in f["elements"]:
            if k not in known and k != sc.IMAGE:
                if any(c["name"] == k and c["role"] == "speech" for c in f["custom"]) and sc.CHARACTER in used:
                    seq.append((sc.CHARACTER, "SAM"))
                seq.append((k, S('UI_TEXT', 'sample') + (f["labels"].get(k) or k).lower() + " text."))
        return seq

    HL_BG = wx.Colour(255, 232, 140)
    HL_FG = wx.Colour(0, 0, 0)

    def _preview(self):
        marks = []
        kinds = {}
        spans = {}
        try:
            f = self.fmt
            sc.apply_format(f)
            try:
                seq = self._sample_for(f)
                els = [sc.Element(k, t.upper() if k in sc.CAPS else t) for k, t in seq]
                meta = {"runin": bool(f.get("runin")) or bool(f.get("twocol") and not f.get("av"))}
                try:
                    full = dict(meta, header=f["meta"].get("header", ""), footer=f["meta"].get("footer", ""))
                    text = sc.to_text(els, full, self.kind, marks, kinds, spans).rstrip()
                except Exception:
                    del marks[:]
                    kinds.clear()
                    spans.clear()
                    text = sc.to_text(els, meta, self.kind, marks, kinds, spans).rstrip()
            finally:
                sc.apply_meta_format(self.host.meta, remember=False)
        except Exception as ex:
            text = S('UI_TEXT', 'no_preview_ex', ex=ex)
            marks = []
            kinds = {}
            spans = {}
        pv = self.preview
        fg, bg = pv.GetForegroundColour(), pv.GetBackgroundColour()
        if not fg.IsOk():
            fg = wx.SystemSettings.GetColour(wx.SYS_COLOUR_WINDOWTEXT)
        if not bg.IsOk():
            bg = wx.SystemSettings.GetColour(wx.SYS_COLOUR_WINDOW)
        plain = wx.TextAttr(fg, bg)
        hl = wx.TextAttr(self.HL_FG, self.HL_BG)
        pv.Freeze()
        try:
            pv.SetDefaultStyle(plain)
            pv.SetValue(text)
            pv.SetStyle(0, pv.GetLastPosition(), plain)
            first = None
            nlines = pv.GetNumberOfLines()
            marked = set(marks)
            base_font = pv.GetFont()
            styles = (self.fmt or {}).get("style", {})
            for ln in sorted(set(kinds) | marked | set(spans)):
                if ln >= nlines:
                    continue
                n = pv.GetLineLength(ln)
                if n <= 0:
                    continue
                line_start = pv.XYToPosition(0, ln)
                for s0, e0, kind, on in (spans.get(ln) or [(0, n, kinds.get(ln), ln in marked)]):
                    e0 = min(e0, n)
                    if e0 <= s0:
                        continue
                    flags = styles.get(kind, 0)
                    if not flags and not on:
                        continue
                    font = wx.Font(base_font)
                    if flags & sc.BOLD:
                        font.SetWeight(wx.FONTWEIGHT_BOLD)
                    if flags & sc.ITALIC:
                        font.SetStyle(wx.FONTSTYLE_ITALIC)
                    if flags & sc.UNDERLINE:
                        font.SetUnderlined(True)
                    pv.SetStyle(line_start + s0, line_start + e0,
                                wx.TextAttr(self.HL_FG if on else fg, self.HL_BG if on else bg, font))
                    if on and first is None:
                        first = line_start + s0
            pv.SetInsertionPoint(0)
            pv.ShowPosition(first if first is not None else 0)
        finally:
            pv.Thaw()
        self._update_banner(bool(marks))

    def _update_banner(self, shown):
        f = self.fmt
        name = self._lab(self.kind)
        verb = S('UI_TEXT', 'viewing') if (f and f["builtin"]) else S('UI_TEXT', 'editing')
        if shown:
            msg = S('UI_TEXT', 'verb_name_highlighted_in_the_preview', verb=verb, name=name)
        elif f and self.kind not in f["elements"]:
            msg = S('UI_TEXT', 'verb_name_not_offered_in_this_script', verb=verb, name=name)
        else:
            msg = S('UI_TEXT', 'verb_name_no_sample_of_it_in', verb=verb, name=name)
        self.pv_bar.SetBackgroundColour(self.HL_BG)
        self.pv_lbl.SetBackgroundColour(self.HL_BG)
        self.pv_lbl.SetForegroundColour(self.HL_FG)
        self.pv_lbl.SetLabel(msg)
        self.pv_bar.Layout()
        self.pv_bar.Refresh()

    def _on_new(self, evt):
        self._commit()
        base = self.fmt or sc.get_format(sc.DEFAULT_FORMAT)
        name = wx.GetTextFromUser(S('UI_TEXT', 'name_for_the_new_format'), S('UI_TEXT', 'new_script_format'),
                                  sc.unique_format_name(base["name"] + " copy"), self)
        if not name.strip():
            return
        saved = sc.save_custom_format(dict(copy.deepcopy(base), name=name.strip(), builtin=False))
        self.changed = True
        self._fill(saved["name"])

    def _on_delete(self, evt):
        if self.fmt is None or self.fmt["builtin"]:
            return
        if wx.MessageBox(S('DIALOG_MESSAGES', 'delete_the_format_scripts_that_use_it_keep', orig_name=self.orig_name),
                         S('DIALOG_TITLES', 'delete_format'), wx.YES_NO | wx.ICON_QUESTION, self) != wx.YES:
            return
        self.dirty = False
        sc.delete_custom_format(self.orig_name)
        self.changed = True
        self._fill(sc.DEFAULT_FORMAT)

    def _on_import(self, evt):
        self._commit()
        with wx.FileDialog(self, S('DIALOG_TITLES', 'import_script_format'), wildcard=S('UI_TEXT', 'script_format_json_json_all_files'),
                           style=wx.FD_OPEN | wx.FD_FILE_MUST_EXIST) as dlg:
            if dlg.ShowModal() != wx.ID_OK:
                return
            path = dlg.GetPath()
        try:
            with open(path, "r", encoding="utf-8") as fh:
                f = sc.import_format_text(fh.read())
        except Exception as ex:
            wx.MessageBox(S('DIALOG_MESSAGES', 'could_not_import_2', v1=os.path.basename(path), ex=ex), APP_NAME, wx.ICON_ERROR, self)
            return
        saved = sc.save_custom_format(dict(f, builtin=False))
        self.changed = True
        self._fill(saved["name"])

    def _on_export(self, evt):
        self._commit()
        if self.fmt is None:
            return
        with wx.FileDialog(self, S('DIALOG_TITLES', 'export_script_format'), defaultFile=re.sub(r"[^\w\- ]", "", self.fmt["name"]) + sc.TEMPLATE_EXT,
                           wildcard=S('UI_TEXT', 'script_format_json_json'),
                           style=wx.FD_SAVE | wx.FD_OVERWRITE_PROMPT) as dlg:
            if dlg.ShowModal() != wx.ID_OK:
                return
            path = dlg.GetPath()
        try:
            if not path.lower().endswith(sc.TEMPLATE_EXT):
                path += sc.TEMPLATE_EXT
            with open(path, "w", encoding="utf-8") as fh:
                fh.write(sc.export_format_text(self.fmt))
        except OSError as ex:
            wx.MessageBox(S('DIALOG_MESSAGES', 'could_not_save_the_file', ex=ex), APP_NAME, wx.ICON_ERROR, self)

    def _on_use(self, evt):
        self._commit()
        self.chosen = self.orig_name
        self.EndModal(wx.ID_OK)

    def _on_close(self, evt):
        self._commit()
        self.EndModal(wx.ID_CANCEL)


class DocTab:
    _count = 0

    def __init__(self):
        DocTab._count += 1
        self.serial = DocTab._count
        self.path = None
        self.meta = dict(sc.DEFAULT_META)
        self.elements = [sc.Element(sc.SCENE, "")]
        self.caret = self.anchor = (0, 0)
        self.undo, self.redo = [], []
        self.version = self.saved = 0
        self.revision_mode = False
        self.scroll = (0, 0)
        self.password = None
        self.restrictions = None

    @property
    def modified(self):
        return self.version != self.saved

    def name(self, path):
        if path:
            return os.path.basename(path)
        return S('UI_TEXT', 'untitled') if self.serial == 1 else S('UI_TEXT', 'untitled_d') % self.serial

    def take(self, f):
        v = f.view
        self.path, self.meta, self.revision_mode = f.path, f.meta, f.revision_mode
        self.password = f.file_password
        self.restrictions = f.restrictions
        self.elements, self.caret, self.anchor = v.elements, v.caret, v.anchor
        self.undo, self.redo = v._undo, v._redo
        self.version, self.saved = v._version, v._saved_version
        self.scroll = tuple(v.GetViewStart())

    def give(self, f):
        v = f.view
        v.margin.reset()
        f.path, f.meta, f.revision_mode = self.path, self.meta, self.revision_mode
        f.file_password = self.password
        f.restrictions = self.restrictions
        sc.apply_meta_format(f.meta, remember=False)
        v.elements, v.caret, v.anchor = self.elements, self.caret, self.anchor
        v._undo, v._redo = self.undo, self.redo
        v._version, v._saved_version = self.version, self.saved
        v._last_undo_tag, v._last_undo_time = "", 0.0
        v.goal_x = None
        v._ac = None
        v._rebuild_fonts()
        v.relayout()
        v._sync_typing_style()
        v.Scroll(*self.scroll)
        tv = f.title_view
        tv.discard_session()
        tv.rebuild_fonts()
        tv.relayout()
        f.rev_item.Check(f.revision_mode)
        f.tb.ToggleTool(f.ids["revision"], f.revision_mode)
        f._fill_format_menu()
        f.update_title()
        f.refresh_side()
        f.sync_ui()
        v.Refresh(False)
        safe_focus(v)


class DocTabBar(wx.Panel):
    MAXW, MINW, NEWW = 230, 96, 34

    def __init__(self, parent, frame):
        super().__init__(parent, style=wx.BORDER_NONE)
        self.frame = frame
        self.SetBackgroundStyle(wx.BG_STYLE_PAINT)
        self.Bind(wx.EVT_ERASE_BACKGROUND, lambda e: None)
        dip = getattr(self, "FromDIP", lambda v: v)
        self.H = dip(32)
        self.SetMinSize((-1, self.H))
        self._rects, self._new = [], wx.Rect()
        self._hover, self._drag, self._sig, self._off, self._tip = None, None, None, 0, None
        self._avail = 0
        for ev, fn in ((wx.EVT_PAINT, self.on_paint), (wx.EVT_SIZE, self.on_size),
                       (wx.EVT_LEFT_DOWN, self.on_down), (wx.EVT_LEFT_UP, self.on_up),
                       (wx.EVT_MIDDLE_DOWN, self.on_middle), (wx.EVT_RIGHT_DOWN, self.on_right),
                       (wx.EVT_MOTION, self.on_motion), (wx.EVT_LEAVE_WINDOW, self.on_leave)):
            self.Bind(ev, fn)

    def _items(self):
        f = self.frame
        out = []
        for i, d in enumerate(f.docs):
            act = i == f.doc_i
            out.append((d.name(f.path if act else d.path), f.view.is_modified() if act else d.modified, act))
        return out

    def refresh(self):
        sig = (tuple(self._items()), self.GetClientSize().width)
        if sig != self._sig:
            if self._sig is None or len(sig[0]) != len(self._sig[0]):
                self._rects, self._hover, self._drag = [], None, None
                self._set_tip(None)
            self._sig = sig
            self.Refresh(False)

    def on_size(self, evt):
        self.Refresh(False)
        evt.Skip()

    def _geometry(self, n):
        W, H = self.GetClientSize()
        avail = max(60, W - self.NEWW - 8)
        tw = max(self.MINW, min(self.MAXW, avail // max(1, n)))
        total = tw * n
        a = self.frame.doc_i
        off = self._off
        if a * tw < off:
            off = a * tw
        elif (a + 1) * tw > off + avail:
            off = (a + 1) * tw - avail
        self._off = off = max(0, min(off, max(0, total - avail)))
        rects = [wx.Rect(4 + i * tw - off, 4, tw, H - 4) for i in range(n)]
        newx = 4 + min(total, avail) + 2
        return rects, wx.Rect(newx, 6, self.NEWW - 6, H - 10), avail

    @staticmethod
    def _close_box(r):
        return wx.Rect(r.x + r.width - 24, r.y + (r.height - 16) // 2 + 1, 16, 16)

    def _hit(self, pt):
        for i, r in enumerate(self._rects[:len(self.frame.docs)]):
            if r.Contains(pt) and pt.x < 4 + self._avail:
                return ("close" if self._close_box(r).Contains(pt) else "tab", i)
        if self._new.Contains(pt):
            return ("new", None)
        return None

    def on_paint(self, evt):
        dc = wx.AutoBufferedPaintDC(self)
        f = self.frame
        wbg, wfg = f._tc("window_bg"), f._tc("window_fg")
        strip = blend(wbg, wx.BLACK, 0.07)
        active_bg = f._tc("field_bg")
        idle_bg = blend(wbg, wx.BLACK, 0.02)
        border = blend(wbg, wfg, 0.28)
        accent, dot = wx.Colour(52, 108, 200), wx.Colour(214, 112, 20)
        W, H = self.GetClientSize()
        dc.SetBackground(wx.Brush(strip))
        dc.Clear()
        items = self._items()
        self._rects, self._new, self._avail = self._geometry(len(items))
        dc.SetPen(wx.Pen(border))
        dc.DrawLine(0, H - 1, W, H - 1)
        dc.SetFont(self.GetFont())
        dc.SetClippingRegion(0, 0, 4 + self._avail, H)
        for i, ((name, mod, act), r) in enumerate(zip(items, self._rects)):
            hov = self._hover is not None and self._hover[1] == i and self._hover[0] != "new"
            dc.SetPen(wx.TRANSPARENT_PEN)
            dc.SetBrush(wx.Brush(active_bg if act else (blend(idle_bg, wx.WHITE, 0.5) if hov else idle_bg)))
            dc.DrawRectangle(r.x, r.y, r.width, r.height - (0 if act else 1))
            if act:
                dc.SetBrush(wx.Brush(accent))
                dc.DrawRectangle(r.x, r.y, r.width, 2)
            else:
                dc.SetPen(wx.Pen(border))
                dc.DrawLine(r.x + r.width - 1, r.y + 6, r.x + r.width - 1, r.y + r.height - 6)
            cb = self._close_box(r)
            dc.SetTextForeground(wfg if act else blend(wfg, wbg, 0.3))
            label = wx.Control.Ellipsize(name, dc, wx.ELLIPSIZE_END, max(20, r.width - 14 - 28))
            th = dc.GetTextExtent(label)[1]
            dc.DrawText(label, r.x + 10, r.y + (r.height - th) // 2 + 1)
            over_close = hov and self._hover[0] == "close"
            cx, cy = cb.x + 8, cb.y + 8
            if over_close:
                dc.SetPen(wx.TRANSPARENT_PEN)
                dc.SetBrush(wx.Brush(blend(idle_bg, wx.BLACK, 0.14)))
                dc.DrawRoundedRectangle(cb.x, cb.y, 16, 16, 3)
            if mod and not hov:
                dc.SetPen(wx.TRANSPARENT_PEN)
                dc.SetBrush(wx.Brush(dot))
                dc.DrawCircle(cx, cy, 4)
            elif act or hov:
                dc.SetPen(wx.Pen(dot if mod else wfg, 2))
                dc.DrawLine(cx - 3, cy - 3, cx + 3, cy + 3)
                dc.DrawLine(cx - 3, cy + 3, cx + 3, cy - 3)
        dc.DestroyClippingRegion()
        nr = self._new
        if self._hover is not None and self._hover[0] == "new":
            dc.SetPen(wx.TRANSPARENT_PEN)
            dc.SetBrush(wx.Brush(blend(strip, wx.BLACK, 0.12)))
            dc.DrawRoundedRectangle(nr.x, nr.y, nr.width, nr.height, 3)
        dc.SetPen(wx.Pen(wfg, 2))
        cx, cy = nr.x + nr.width // 2, nr.y + nr.height // 2
        dc.DrawLine(cx - 5, cy, cx + 5, cy)
        dc.DrawLine(cx, cy - 5, cx, cy + 5)

    def _set_tip(self, tip):
        if tip != self._tip:
            self._tip = tip
            self.SetToolTip(tip or "")

    def on_motion(self, evt):
        hit = self._hit(evt.GetPosition())
        if hit != self._hover:
            self._hover = hit
            self.Refresh(False)
        tip = None
        if hit and hit[0] in ("tab", "close") and hit[1] < len(self.frame.docs):
            f = self.frame
            i = hit[1]
            act = i == f.doc_i
            path = f.path if act else f.docs[i].path
            mod = f.view.is_modified() if act else f.docs[i].modified
            tip = (path or S('UI_TEXT', 'not_saved_yet')) + "\n" + (S('UI_TEXT', 'unsaved_changes') if mod else S('UI_TEXT', 'all_changes_saved'))
        elif hit and hit[0] == "new":
            tip = S('UI_TEXT', 'new_script_ctrl_n')
        self._set_tip(tip)
        if evt.LeftIsDown() and self._drag is not None:
            for j, r in enumerate(self._rects):
                if r.x <= evt.GetX() < r.x + r.width:
                    if j != self._drag:
                        self.frame.move_doc(self._drag, j)
                        self._drag = j
                    break
        evt.Skip()

    def on_leave(self, evt):
        self._hover = None
        self._set_tip(None)
        self.Refresh(False)
        evt.Skip()

    def on_down(self, evt):
        hit = self._hit(evt.GetPosition())
        if not hit:
            return
        kind, i = hit
        if kind == "new":
            self.frame.on_new(None)
        elif kind == "close":
            wx.CallAfter(self.frame.close_tab, i)
        else:
            self.frame.switch_tab(i)
            self._drag = i

    def on_up(self, evt):
        self._drag = None
        evt.Skip()

    def on_middle(self, evt):
        hit = self._hit(evt.GetPosition())
        if hit and hit[0] in ("tab", "close"):
            wx.CallAfter(self.frame.close_tab, hit[1])

    def on_right(self, evt):
        hit = self._hit(evt.GetPosition())
        if not hit or hit[0] == "new":
            return
        i = hit[1]
        f = self.frame
        menu = wx.Menu()
        items = ((S('UI_TEXT', 'save_2'), lambda: (f.switch_tab(i), f.on_save(None))),
                 (S('UI_TEXT', 'save_all'), f.on_save_all),
                 (S('UI_TEXT', 'close'), lambda: f.close_tab(i)),
                 (S('UI_TEXT', 'close_other_tabs'), lambda: f.close_other_tabs(i)))
        for label, fn in items:
            it = menu.Append(wx.ID_ANY, label)
            self.Bind(wx.EVT_MENU, lambda e, fn=fn: wx.CallAfter(fn), it)
        self.PopupMenu(menu)
        menu.Destroy()


TOOLBAR_SEP = "|"
TOOLBAR_CHOICE = "@kind"
TOOLBAR_DEFAULT = ["new", "open", "save", "|", "exp_pdf", "print", "|", "undo", "redo", "cut", "copy", "paste", "|",
                   "find", "replace", "|", "@kind", "dual", "|", "align:left", "align:center", "align:right",
                   "align:justify", "|", "bold", "italic", "underline", "strike", "text_color", "highlight", "|",
                   "scene_up", "scene_down", "|", "note_edit", "note_prev", "note_next", "note_list", "|",
                   "view:normal", "view:page", "view:continuous", "view:side", "|",
                   "navigator", "revision", "title_page", "rep:stats"]


RIBBON_PAGES = [
    ("Home", [(S('UI_TEXT', 'undo_clipboard'), ["undo", "redo", "cut", "copy", "paste"]),
              (S('UI_TEXT', 'element'), [TOOLBAR_CHOICE, "dual"]),
              ("Text", ["bold", "italic", "underline", "strike"]),
              (S('UI_TEXT', 'color'), ["text_color", "highlight"]),
              (S('UI_TEXT', 'find_2'), ["find", "replace", "find_kind"])]),
    (S('UI_TEXT', 'structure'), [("Scenes", ["scene_up", "scene_down", "scene_dup", "scene_del", "scene_select", "subscene_add"]),
                   (S('UI_TEXT', 'index_cards'), ["cards_show", "scene_syn", "cards_pdf"]),
                   (S('UI_TEXT', 'boards'), ["beat_board", "story_map"]),
                   (S('UI_TEXT', 'write'), ["name_gen"]),
                   ("Go", ["goto"])]),
    (S('UI_TEXT', 'review'), [("Notes", ["note_edit", "note_prev", "note_next", "note_list", "note_del"]),
                (S('UI_TEXT', 'proofing'), ["spell_check", "format_assist"]),
                (S('UI_TEXT', 'compare'), ["merge_copy", "version_history"]),
                (S('UI_TEXT', 'alternate_dialogue_2'), ["alt_add", "alt_prev", "alt_next", "alt_manage"]),
                (S('UI_TEXT', 'table_read'), ["tr_start", "tr_begin", "tr_opts"])]),
    (S('UI_TEXT', 'layout'), [("Page", ["page_setup", "hdr_edit", "ftr_edit", "watermark"]),
                (S('UI_TEXT', 'title_page'), ["title_page", "title_setup", "image_insert"]),
                ("Alignment", ["align:left", "align:center", "align:right", "align:justify"]),
                (S('UI_TEXT', 'font_breaks'), ["script_font", "more_contd"])]),
    (S('UI_TEXT', 'view'), [(S('UI_TEXT', 'page_view_3'), ["view:normal", "view:page", "view:continuous", "view:side"]),
              (S('UI_TEXT', 'show'), ["navigator"]),
              (S('UI_TEXT', 'zoom_screen'), ["zoom_in", "zoom_out", "fullscreen"])]),
    ("Production", [(S('UI_TEXT', 'numbering'), ["lock_scenes", "lock_pages", "relock_pages"]),
                    (S('UI_TEXT', 'omitted_scenes_2'), ["omit_scene", "restore_all", "omit_thru"]),
                    (S('UI_TEXT', 'revisions'), ["revision", "rev_lock", "rev_color"]),
                    (S('UI_TEXT', 'marks'), ["rev_mark", "rev_unmark", "rev_clear"]),
                    (S('POST_TEXT', 'ts_group'), ["timestamps"])]),
    (S('UI_TEXT', 'tags_reports'), [(S('UI_TEXT', 'tags_2'), ["tag_mode", "tag_sel", "tag_untag", "tag_prev", "tag_next", "tag_show", "tag_mgr"]),
                        (S('UI_TEXT', 'reports'), ["rep:cast", "rep:sets", "rep:daynight", "rep:scenelist", "rep:stats",
                                     "rep:dialogue", "rep:revisions", "rep_export"])]),
    (S('UI_TEXT', 'file'), [(S('UI_TEXT', 'file'), ["new", "open", "save", "save_as", "save_all"]),
              (S('UI_TEXT', 'export'), ["exp_pdf", "print", "exp_fdx", "exp_fountain", "exp_docx"]),
              (S('UI_TEXT', 'import_2'), ["imp_fdx", "imp_fountain"]),
              (S('UI_TEXT', 'security'), ["protect"])]),
]
RIBBON_START_PAGE = "Home"
RIBBON_LABELS = {
    "timestamps": S('POST_TEXT', 'ts_ribbon'),
    "save_as": S('UI_TEXT', 'save_as'), "save_all": S('UI_TEXT', 'save_all'),
    "exp_pdf": "PDF", "print": S('UI_TEXT', 'print'), "exp_fdx": S('UI_TEXT', 'final_draft'), "exp_fountain": S('UI_TEXT', 'fountain'), "exp_docx": S('UI_TEXT', 'word'),
    "imp_fdx": S('UI_TEXT', 'final_draft'), "imp_fountain": S('UI_TEXT', 'fountain_text'), "protect": S('UI_TEXT', 'password'),
    "replace": S('UI_TEXT', 'replace'), "dual": S('UI_TEXT', 'dual_dialogue'),
    "align:left": S('UI_TEXT', 'left'), "align:center": S('UI_TEXT', 'center'), "align:right": S('UI_TEXT', 'right'), "align:justify": S('UI_TEXT', 'justify'),
    "strike": S('UI_TEXT', 'strike'), "scene_up": S('UI_TEXT', 'scene_up'), "scene_down": S('UI_TEXT', 'scene_down'), "scene_dup": S('UI_TEXT', 'duplicate'),
    "scene_del": S('UI_TEXT', 'delete_scene'), "scene_select": S('UI_TEXT', 'select_scene'), "subscene_add": "Sub-Scene",
    "cards_show": S('UI_TEXT', 'index_cards'), "scene_syn": S('UI_TEXT', 'synopsis'), "cards_pdf": S('UI_TEXT', 'cards_pdf'), "goto": "Go To",
    "note_edit": S('UI_TEXT', 'new_note'), "note_next": S('UI_TEXT', 'next'), "note_prev": S('UI_TEXT', 'back'), "note_list": S('UI_TEXT', 'list'), "note_del": S('UI_TEXT', 'delete'),
    "spell_check": "Spelling", "merge_copy": S('UI_TEXT', 'compare_merge'),
    "format_assist": S('UI_TEXT', 'format_assistant'), "find_kind": S('UI_TEXT', 'find_in_type'), "version_history": S('UI_TEXT', 'versions'),
    "beat_board": S('UI_TEXT', 'story_wall'), "story_map": S('UI_TEXT', 'act_map'), "name_gen": S('UI_TEXT', 'names'),
    "alt_manage": S('UI_TEXT', 'manage_takes'), "alt_add": S('UI_TEXT', 'add_take'), "alt_next": S('UI_TEXT', 'next_take'), "alt_prev": S('UI_TEXT', 'previous_take'),
    "rep:dialogue": "Dialogue", "rep:revisions": S('UI_TEXT', 'revisions'),
    "page_setup": S('UI_TEXT', 'page_setup'), "hdr_edit": S('UI_TEXT', 'header'), "ftr_edit": S('UI_TEXT', 'footer'), "watermark": S('UI_TEXT', 'watermark'),
    "title_setup": S('UI_TEXT', 'title_setup'), "image_insert": S('UI_TEXT', 'insert_image'), "script_font": S('UI_TEXT', 'script_font'),
    "more_contd": S('UI_TEXT', 'more_cont_d'),
    "zoom_in": S('UI_TEXT', 'zoom_in'), "zoom_out": S('UI_TEXT', 'zoom_out'), "fullscreen": S('UI_TEXT', 'full_screen'), "navigator": S('UI_TEXT', 'navigator'),
    "revision": S('UI_TEXT', 'revision_mode'), "title_page": S('UI_TEXT', 'title_page'), "rep:stats": S('UI_TEXT', 'stats'),
    "rev_lock": S('UI_TEXT', 'lock_and_next'), "rev_color": S('UI_TEXT', 'color'), "rev_mark": S('UI_TEXT', 'mark'), "rev_unmark": S('UI_TEXT', 'unmark'),
    "rev_clear": S('UI_TEXT', 'clear_all'), "lock_scenes": S('UI_TEXT', 'lock_scenes'), "lock_pages": S('UI_TEXT', 'lock_pages'),
    "relock_pages": S('UI_TEXT', 're_lock_pages'), "omit_scene": S('UI_TEXT', 'omit_restore'), "restore_all": S('UI_TEXT', 'restore_all'),
    "omit_thru": "THRU", "tag_mode": S('UI_TEXT', 'tag_mode'), "tag_sel": S('UI_TEXT', 'tag'), "tag_untag": S('UI_TEXT', 'untag'),
    "tag_prev": S('UI_TEXT', 'prev_tag'), "tag_next": S('UI_TEXT', 'next_tag'), "tag_show": S('UI_TEXT', 'show_tags'), "tag_mgr": S('UI_TEXT', 'manager'),
    "rep:cast": S('UI_TEXT', 'cast'), "rep:sets": S('UI_TEXT', 'sets'), "rep:daynight": S('UI_TEXT', 'day_night'), "rep:scenelist": S('UI_TEXT', 'scene_list'),
    "rep_export": S('UI_TEXT', 'export_pdf'), "tr_start": S('UI_TEXT', 'start_stop'), "tr_begin": S('UI_TEXT', 'from_start'), "tr_opts": S('UI_TEXT', 'options'),
    "view:normal": S('UI_TEXT', 'normal'), "view:page": "Page", "view:continuous": S('UI_TEXT', 'continuous'), "view:side": S('UI_TEXT', 'side_by_side'),
}
RIBBON_LARGE, RIBBON_SMALL = 30, 16
RIBBON_EXTRA_H = 6
RIBBON_SCROLL_FRACTION = 0.6
RIBBON_SCROLL_MIN_DIP = 160
RIBBON_ART = "aui"

if RB is not None:
    class PPButtonBar(RB.RibbonButtonBar):
        def MakeLayouts(self):
            super().MakeLayouts()
            try:
                if len(self._layouts) > 1:
                    self._layouts = self._layouts[:1]
                if hasattr(self, "_current_layout"):
                    self._current_layout = 0
            except Exception:
                pass

        def OnSize(self, event):
            try:
                size = event.GetSize()
                lay = self._layouts[0]
                self._current_layout = 0
                self._layout_offset.x = max(0, (size.x - lay.overall_size.x) // 2)
                self._layout_offset.y = max(0, (size.y - lay.overall_size.y) // 2)
                self._hovered_button = lay.FindSimilarInstance(self._hovered_button)
                self.Refresh()
            except Exception:
                super().OnSize(event)

        def _pad(self, size):
            try:
                return wx.Size(size.GetWidth(), size.GetHeight() + self.FromDIP(RIBBON_EXTRA_H))
            except Exception:
                return size

        def DoGetBestSize(self):
            return self._pad(super().DoGetBestSize())

        def GetMinSize(self):
            return self._pad(super().GetMinSize())

    class PPPage(RB.RibbonPage):
        def ScrollLines(self, lines):
            try:
                size = self.GetClientSize()
                span = size.GetWidth() if self.GetMajorAxis() == wx.HORIZONTAL else size.GetHeight()
            except Exception:
                span = 0
            dip = getattr(self, "FromDIP", lambda v: v)
            step = max(dip(RIBBON_SCROLL_MIN_DIP), int(span * RIBBON_SCROLL_FRACTION))
            moved = self.ScrollPixels(int(lines) * step)
            if moved and not self._settling:
                self._settling = True
                try:
                    self._settle(True)
                except Exception:
                    pass
                finally:
                    self._settling = False
            return moved

        _settling = False

        def _content_overflow(self):
            horiz = self.GetMajorAxis() == wx.HORIZONTAL
            size = self.GetSize()
            span = size.GetWidth() if horiz else size.GetHeight()
            end = 0
            for child in self.GetChildren():
                pos, csz = child.GetPosition(), child.GetSize()
                end = max(end, (pos.x + csz.GetWidth()) if horiz else (pos.y + csz.GetHeight()))
            name = "RIBBON_ART_PAGE_BORDER_RIGHT_SIZE" if horiz else "RIBBON_ART_PAGE_BORDER_BOTTOM_SIZE"
            try:
                border = self._art.GetMetric(getattr(RB, name))
            except Exception:
                border = 0
            return end + border - span

        def _settle(self, was_visible):
            if was_visible and not self._scroll_buttons_visible:
                self._scroll_amount = 0
                self._scroll_amount_limit = 0
                RB.RibbonPage.Layout(self)
                return
            if not self._scroll_buttons_visible:
                return
            for _ in range(3):
                limit = self._scroll_amount + max(0, self._content_overflow())
                if limit == getattr(self, "_scroll_amount_limit", None):
                    break
                self._scroll_amount_limit = limit
                self.ShowScrollButtons()
                if not self._scroll_buttons_visible:
                    break

        def Layout(self):
            if self._settling:
                return super().Layout()
            was_visible = bool(self._scroll_buttons_visible)
            ok = super().Layout()
            self._settling = True
            try:
                self._settle(was_visible)
            except Exception:
                pass
            finally:
                self._settling = False
            return ok

    class PPRibbon(RB.RibbonBar):
        def __init__(self, parent):
            super().__init__(parent, wx.ID_ANY, agwStyle=RB.RIBBON_BAR_DEFAULT_STYLE)
            self._tools = {}
            self._state = {}
            self._enabled = {}
            self._group = {}
            self._last_ui = 0.0
            self.on_context = None
            self._fix_pending = False
            self._fix_reset = False
            self.Bind(wx.EVT_IDLE, self._on_idle)
            self.Bind(wx.EVT_SIZE, self._on_size_fix)
            self.Bind(wx.EVT_SHOW, self._on_show_fix)

        def _on_size_fix(self, evt):
            evt.Skip()
            self._queue_fix(True)

        def _on_show_fix(self, evt):
            evt.Skip()
            if evt.IsShown():
                self._queue_fix(True)

        def _queue_fix(self, reset):
            self._fix_reset = self._fix_reset or bool(reset)
            call = getattr(self, "_fix_call", None)
            try:
                if call is not None and call.IsRunning():
                    call.Stop()
            except RuntimeError:
                pass
            self._fix_pending = True
            self._fix_call = wx.CallLater(140, self._run_fix)

        def _run_fix(self):
            self._fix_pending = False
            reset, self._fix_reset = self._fix_reset, False
            try:
                if self.IsShownOnScreen():
                    self.refresh_layout(reset)
            except RuntimeError:
                pass

        def refresh_layout(self, reset=False):
            idx = getattr(self, "_current_page", -1)
            if idx is None or idx < 0 or idx >= len(self._pages):
                return
            page = self._pages[idx].page
            if reset:
                try:
                    page._settling = True
                    page.HideScrollButtons()
                finally:
                    page._settling = False
                try:
                    self.Realize()
                except Exception:
                    pass
            self.RepositionPage(page)
            page.Layout()
            self.Refresh()

        def new_toolbar(self, panel):
            bb = PPButtonBar(panel, wx.ID_ANY)
            bb.Bind(RB.EVT_RIBBONBUTTONBAR_CLICKED, self._on_tool)
            return bb

        def add_tool(self, bb, wid, large, small, label, kind="tool", group=None, help=""):
            toggle = kind in ("check", "radio")
            large, small = ribbon_bitmap(large), ribbon_bitmap(small)
            bb.AddButton(wid, label, large, small, ribbon_disabled(large), ribbon_disabled(small),
                         kind=RB.RIBBON_BUTTON_TOGGLE if toggle else RB.RIBBON_BUTTON_NORMAL,
                         help_string=help or label)
            self._tools[wid] = bb
            if toggle:
                self._state[wid] = False
                if kind == "radio":
                    self._group[wid] = group

        def _on_tool(self, evt):
            wid = evt.GetId()
            on = False
            if wid in self._state:
                if wid in self._group:
                    on = True
                    for other, g in self._group.items():
                        if g == self._group[wid]:
                            self.ToggleTool(other, other == wid)
                else:
                    on = not self._state[wid]
                    self.ToggleTool(wid, on)
            ce = wx.CommandEvent(wx.wxEVT_MENU, wid)
            ce.SetInt(1 if on else 0)
            ce.SetEventObject(self)
            self.GetParent().GetEventHandler().ProcessEvent(ce)

        def _on_idle(self, evt):
            evt.Skip()
            now = time.time()
            if now - self._last_ui < 0.15 or not self.IsShownOnScreen():
                return
            self._last_ui = now
            frame = self.GetParent()
            for wid in list(self._tools):
                ue = wx.UpdateUIEvent(wid)
                ue.SetEventObject(self)
                if frame.GetEventHandler().ProcessEvent(ue) and ue.GetSetEnabled():
                    en = bool(ue.GetEnabled())
                    if self._enabled.get(wid, True) != en:
                        self.EnableTool(wid, en)

        def ToggleTool(self, wid, on):
            bb = self._tools.get(wid)
            if bb is not None and wid in self._state:
                self._state[wid] = bool(on)
                try:
                    bb.ToggleButton(wid, bool(on))
                except Exception:
                    pass

        def GetToolState(self, wid):
            return self._state.get(wid, False)

        def EnableTool(self, wid, on):
            bb = self._tools.get(wid)
            if bb is not None:
                self._enabled[wid] = bool(on)
                try:
                    bb.EnableButton(wid, bool(on))
                except Exception:
                    pass

        def SetToolNormalBitmap(self, wid, bmp):
            bb = self._tools.get(wid)
            try:
                bmp = ribbon_bitmap(bmp)
                for b in bb._buttons:
                    if b.id == wid:
                        b.bitmap_large = bmp
                        b.bitmap_large_disabled = ribbon_disabled(bmp)
                bb.Refresh()
            except Exception:
                pass

        def GetToolRect(self, wid):
            raise AttributeError(S('UI_TEXT', 'ribbon_buttons_have_no_rect_menus_pop'))


class ToolbarCustomizeDialog(wx.Dialog):

    def __init__(self, parent, catalog, layout, default=None, title=S('UI_TEXT', 'customize_toolbar'),
                 avail_label=S('UI_TEXT', 'available_buttons'), cur_label=S('UI_TEXT', 'on_the_toolbar_left_to_right')):
        super().__init__(parent, title=title, style=wx.DEFAULT_DIALOG_STYLE | wx.RESIZE_BORDER)
        self.default = list(default) if default is not None else list(TOOLBAR_DEFAULT)
        self.cat = catalog
        self.layout = [k for k in layout if k == TOOLBAR_SEP or k in catalog]
        dip = self.FromDIP
        self.avail = wx.ListBox(self, size=(dip(230), dip(340)), style=wx.LB_SINGLE)
        self.cur = wx.ListBox(self, size=(dip(230), dip(340)), style=wx.LB_SINGLE)
        self.b_add = wx.Button(self, label=S('DIALOG_LABELS', 'add'))
        self.b_rem = wx.Button(self, label=S('DIALOG_LABELS', 'remove_2'))
        self.b_up = wx.Button(self, label=S('DIALOG_LABELS', 'move_up_2'))
        self.b_dn = wx.Button(self, label=S('DIALOG_LABELS', 'move_down_2'))
        self.b_reset = wx.Button(self, label=S('DIALOG_LABELS', 'reset_to_default'))
        mid = wx.BoxSizer(wx.VERTICAL)
        for b in (self.b_add, self.b_rem, self.b_up, self.b_dn):
            mid.Add(b, 0, wx.EXPAND | wx.BOTTOM, 6)
        mid.AddSpacer(dip(14))
        mid.Add(self.b_reset, 0, wx.EXPAND)
        left = wx.BoxSizer(wx.VERTICAL)
        left.Add(wx.StaticText(self, label=avail_label), 0, wx.BOTTOM, 4)
        left.Add(self.avail, 1, wx.EXPAND)
        right = wx.BoxSizer(wx.VERTICAL)
        right.Add(wx.StaticText(self, label=cur_label), 0, wx.BOTTOM, 4)
        right.Add(self.cur, 1, wx.EXPAND)
        row = wx.BoxSizer(wx.HORIZONTAL)
        row.Add(left, 1, wx.EXPAND)
        row.Add(mid, 0, wx.ALIGN_CENTER_VERTICAL | wx.LEFT | wx.RIGHT, 10)
        row.Add(right, 1, wx.EXPAND)
        s = wx.BoxSizer(wx.VERTICAL)
        s.Add(row, 1, wx.EXPAND | wx.ALL, 10)
        note = wx.StaticText(self, label=S('DIALOG_LABELS', 'add_a_separator_as_often_as_you_like_double'))
        note.Wrap(dip(500))
        s.Add(note, 0, wx.LEFT | wx.RIGHT | wx.BOTTOM, 12)
        s.Add(self.CreateButtonSizer(wx.OK | wx.CANCEL), 0, wx.EXPAND | wx.ALL, 8)
        self.SetSizerAndFit(s)
        self.b_add.Bind(wx.EVT_BUTTON, lambda e: self._add())
        self.b_rem.Bind(wx.EVT_BUTTON, lambda e: self._remove())
        self.b_up.Bind(wx.EVT_BUTTON, lambda e: self._move(-1))
        self.b_dn.Bind(wx.EVT_BUTTON, lambda e: self._move(1))
        self.b_reset.Bind(wx.EVT_BUTTON, lambda e: self._reset())
        self.avail.Bind(wx.EVT_LISTBOX_DCLICK, lambda e: self._add())
        self.cur.Bind(wx.EVT_LISTBOX_DCLICK, lambda e: self._remove())
        self._fill()
        theme_dialog(self, parent)
        self.CenterOnParent()

    def _name(self, k):
        return S('UI_TEXT', 'separator') if k == TOOLBAR_SEP else self.cat[k][0]

    def _free(self):
        return [TOOLBAR_SEP] + [k for k in self.cat if k not in self.layout]

    def _fill(self, avail_sel=0, cur_sel=-1):
        self._free_keys = self._free()
        self.avail.Set([self._name(k) for k in self._free_keys])
        self.cur.Set([self._name(k) for k in self.layout])
        if self._free_keys:
            self.avail.SetSelection(max(0, min(avail_sel, len(self._free_keys) - 1)))
        if self.layout and cur_sel >= 0:
            self.cur.SetSelection(min(cur_sel, len(self.layout) - 1))

    def _add(self):
        i = self.avail.GetSelection()
        if i < 0:
            return
        k = self._free_keys[i]
        at = self.cur.GetSelection() + 1 if self.cur.GetSelection() >= 0 else len(self.layout)
        self.layout.insert(at, k)
        self._fill(i, at)

    def _remove(self):
        i = self.cur.GetSelection()
        if i < 0:
            return
        del self.layout[i]
        self._fill(0, i)

    def _move(self, d):
        i = self.cur.GetSelection()
        j = i + d
        if i < 0 or not (0 <= j < len(self.layout)):
            return
        self.layout[i], self.layout[j] = self.layout[j], self.layout[i]
        self._fill(self.avail.GetSelection(), j)

    def _reset(self):
        self.layout = [k for k in self.default if k == TOOLBAR_SEP or k in self.cat]
        self._fill()


class ElementBar(wx.Panel):

    def __init__(self, parent, on_pick, on_menu):
        super().__init__(parent, style=wx.BORDER_NONE)
        self._pick, self._menu = on_pick, on_menu
        self.vertical = True
        self._parts = []
        self._btns = {}
        self._off = 0
        self._prev = self._next = None
        self.Bind(wx.EVT_SIZE, self._on_size)
        self.Bind(wx.EVT_CONTEXT_MENU, lambda e: self._menu())
        self.Bind(wx.EVT_MOUSEWHEEL, self._on_wheel)

    def set_items(self, items, vertical):
        for w in self._parts + [self._prev, self._next]:
            if w is not None:
                w.Destroy()
        self._parts, self._btns, self.vertical = [], {}, vertical
        self._off = 0
        head = wx.Button(self, label="\u25be", style=wx.BU_EXACTFIT)
        head.SetToolTip(S('DIALOG_LABELS', 'element_bar_move_it_or_customize_it'))
        head.Bind(wx.EVT_BUTTON, lambda e: self._menu())
        self._parts.append(head)
        for k in items:
            if k == TOOLBAR_SEP:
                self._parts.append(None)
                continue
            if icon_file_exists(k):
                b = wx.BitmapToggleButton(self, wx.ID_ANY, icon(k, TB_ICON))
            else:
                b = wx.ToggleButton(self, label=(sc.label(k)[:1] or "?").upper(), style=wx.BU_EXACTFIT)
            b.SetToolTip(sc.label(k))
            b.Bind(wx.EVT_TOGGLEBUTTON, lambda e, k=k: self._pick(k))
            b.Bind(wx.EVT_RIGHT_UP, lambda e: self._menu())
            self._btns[k] = b
            self._parts.append(b)
        if vertical:
            lp, ln, tp, tn = "\u25b2", "\u25bc", S('UI_TEXT', 'scroll_up'), S('UI_TEXT', 'scroll_down')
        else:
            lp, ln, tp, tn = "\u25c0", "\u25b6", S('UI_TEXT', 'scroll_left'), S('UI_TEXT', 'scroll_right')
        self._prev = wx.Button(self, label=lp, style=wx.BU_EXACTFIT)
        self._next = wx.Button(self, label=ln, style=wx.BU_EXACTFIT)
        self._prev.SetToolTip(tp)
        self._next.SetToolTip(tn)
        self._prev.Bind(wx.EVT_BUTTON, lambda e: self._scroll(-1))
        self._next.Bind(wx.EVT_BUTTON, lambda e: self._scroll(1))
        for w in (self._prev, self._next):
            w.Bind(wx.EVT_MOUSEWHEEL, self._on_wheel)
            w.Hide()
        for w in self._parts:
            if w is not None:
                w.Bind(wx.EVT_MOUSEWHEEL, self._on_wheel)
        self._flow()

    def mark(self, kind):
        for k, b in self._btns.items():
            if b.GetValue() != (k == kind):
                b.SetValue(k == kind)

    def _on_size(self, evt):
        evt.Skip()
        self._flow()

    def _scroll(self, direction):
        self._off += direction * 3 * (self.FromDIP(30) + 2)
        self._flow()

    def _on_wheel(self, evt):
        if self._next is not None and self._next.IsShown():
            self._scroll(-1 if evt.GetWheelRotation() > 0 else 1)
        else:
            evt.Skip()

    def _flow(self):
        if not self._parts:
            return
        pad, gap = self.FromDIP(4), self.FromDIP(8)
        S = self.FromDIP(30)
        step = S + 2
        vert = self.vertical
        cs = self.GetClientSize()
        axis = cs.height if vert else cs.width

        def put(w, a):
            w.SetSize((pad, a, S, S) if vert else (a, pad, S, S))

        items, p = [], 0
        for w in self._parts[1:]:
            if w is None:
                p += gap
                continue
            items.append((w, p))
            p += step
        total = p
        start = pad + step
        avail = axis - start - pad
        overflow = axis > 0 and total > avail
        if overflow:
            region0 = start + step
            region = max(step, avail - 2 * step)
            self._off = max(0, min(self._off, total - region))
        else:
            region0, region, self._off = start, avail, 0

        put(self._parts[0], pad)
        for w, o in items:
            a = region0 + o - self._off
            if not overflow or (a >= region0 and a + S <= region0 + region):
                put(w, a)
                if not w.IsShown():
                    w.Show()
            elif w.IsShown():
                w.Hide()
        for w in (self._prev, self._next):
            if w.IsShown() != overflow:
                w.Show(overflow)
        if overflow:
            put(self._prev, start)
            put(self._next, region0 + region)
            self._prev.Enable(self._off > 0)
            self._next.Enable(self._off < total - region)

        want = (S + 2 * pad, step * 3 + 2 * pad) if vert else (step * 4 + 2 * pad, S + 2 * pad)
        ms = self.GetMinSize()
        if (ms.width, ms.height) != want:
            self.SetMinSize(wx.Size(*want))
            wx.CallAfter(self._relayout)

    def _relayout(self):
        try:
            self.GetParent().Layout()
        except RuntimeError:
            pass


class WrapToolBar(wx.Panel):
    GAP = 11

    def __init__(self, parent, icon_size):
        super().__init__(parent, style=wx.BORDER_NONE)
        self._icon = icon_size
        self._groups = []
        self._seps = []
        self._cur = None
        self._h = 0
        self.on_context = None
        self._ctx_pending = False
        self.Bind(wx.EVT_CONTEXT_MENU, self._ctx)
        self.Bind(wx.EVT_SIZE, self._on_size)
        self.Bind(wx.EVT_PAINT, self._on_paint)

    def current_group(self):
        if self._cur is None:
            g = wx.ToolBar(self, style=wx.TB_HORIZONTAL | wx.TB_FLAT | wx.TB_NODIVIDER)
            g.SetToolBitmapSize(self._icon)
            g.Bind(wx.EVT_TOOL_RCLICKED, self._ctx)
            self._groups.append(g)
            self._cur = g
        return self._cur

    def _ctx(self, evt):
        if self.on_context and not self._ctx_pending:
            self._ctx_pending = True
            wx.CallAfter(self._fire_ctx)

    def _fire_ctx(self):
        self._ctx_pending = False
        if self.on_context:
            self.on_context()

    def AddTool(self, *a, **k):
        return self.current_group().AddTool(*a, **k)

    def AddCheckTool(self, *a, **k):
        return self.current_group().AddCheckTool(*a, **k)

    def AddRadioTool(self, *a, **k):
        return self.current_group().AddRadioTool(*a, **k)

    def AddControl(self, *a, **k):
        return self.current_group().AddControl(*a, **k)

    def AddSeparator(self):
        self._close_group()

    def _close_group(self):
        if self._cur is not None:
            self._cur.Realize()
            self._cur = None

    def Realize(self):
        self._close_group()
        self._flow(self.GetClientSize().width)

    def _owner(self, wid):
        for g in self._groups:
            if g.FindById(wid) is not None:
                return g
        return None

    def ToggleTool(self, wid, on):
        g = self._owner(wid)
        if g:
            g.ToggleTool(wid, on)

    def GetToolState(self, wid):
        g = self._owner(wid)
        return g.GetToolState(wid) if g else False

    def EnableTool(self, wid, on):
        g = self._owner(wid)
        if g:
            g.EnableTool(wid, on)

    def SetToolNormalBitmap(self, wid, bmp):
        g = self._owner(wid)
        if g:
            g.SetToolNormalBitmap(wid, bmp)

    def GetToolRect(self, wid):
        g = self._owner(wid)
        if not g:
            return wx.Rect()
        r = g.GetToolRect(wid)
        r.Offset(g.GetPosition())
        return r

    def _on_size(self, evt):
        evt.Skip()
        self._flow(self.GetClientSize().width)

    def _on_paint(self, evt):
        dc = wx.PaintDC(self)
        dc.SetPen(wx.Pen(wx.SystemSettings.GetColour(wx.SYS_COLOUR_BTNSHADOW), 1))
        inset = self.FromDIP(4)
        for x, y0, y1 in self._seps:
            dc.DrawLine(x, y0 + inset, x, y1 - inset)

    def _flow(self, width):
        if not self._groups or width <= 0:
            return
        gap = self.FromDIP(self.GAP)
        x = y = row_h = 0
        seps = []
        for g in self._groups:
            w, h = g.GetBestSize()
            if x and x + w > width:
                x, y, row_h = 0, y + row_h, 0
            elif x:
                seps.append([x - gap // 2 - 1, y, h])
            g.SetSize(x, y, w, h)
            x += w + gap
            row_h = max(row_h, h)
        self._seps = []
        for sx, sy, sh in seps:
            rh = max([g.GetSize().height for g in self._groups if g.GetPosition().y == sy] or [sh])
            self._seps.append((sx, sy, sy + rh))
        self.Refresh()
        total = y + row_h
        if total != self._h:
            self._h = total
            self.SetMinSize((-1, total))
            wx.CallAfter(self._relayout_parent)

    def _relayout_parent(self):
        p = self.GetParent()
        if p:
            p.Layout()


class DocWorkspace(wx.Panel):
    MAX, FLOAT, MIN = "max", "float", "min"
    SIDE, TOP, BTN_W, MIN_W, MIN_H, MINI_W = 5, 26, 34, 380, 220, 230

    def __init__(self, parent, frame):
        super().__init__(parent, style=wx.CLIP_CHILDREN)
        self.SetBackgroundStyle(wx.BG_STYLE_PAINT)
        self.frame = frame
        self.client = None
        self.mode = self.MAX
        self._before_min = self.FLOAT
        self.rect = wx.Rect(0, 0, 0, 0)
        self._title = ""
        self._hot = self._down = None
        self._drag = None
        self._icon = None
        self._pending = False
        self.Bind(wx.EVT_PAINT, self._on_paint)
        self.Bind(wx.EVT_ERASE_BACKGROUND, lambda e: None)
        self.Bind(wx.EVT_SIZE, self._on_size)
        self.Bind(wx.EVT_LEFT_DOWN, self._on_down)
        self.Bind(wx.EVT_LEFT_UP, self._on_up)
        self.Bind(wx.EVT_LEFT_DCLICK, self._on_dclick)
        self.Bind(wx.EVT_MOTION, self._on_motion)
        self.Bind(wx.EVT_LEAVE_WINDOW, self._on_leave)
        self.Bind(wx.EVT_MOUSE_CAPTURE_LOST, self._on_capture_lost)

    def attach(self, client):
        self.client = client
        c = self.frame.config
        m = c.Read("DocWinMode", self.MAX)
        self.mode = m if m in (self.MAX, self.FLOAT) else self.MAX
        try:
            x, y, w, h = [int(v) for v in c.Read("DocWinRect", "").split(",")]
            self.rect = wx.Rect(x, y, w, h)
        except Exception:
            self.rect = wx.Rect(0, 0, 0, 0)
        self._layout()

    def set_title(self, text):
        if text != self._title:
            self._title = text
            if self.mode != self.MAX:
                self.Refresh(False)

    def set_mode(self, mode):
        if mode == self.mode or mode not in (self.MAX, self.FLOAT, self.MIN):
            return
        if mode == self.MIN:
            self._before_min = self.mode if self.mode != self.MIN else self.FLOAT
        self.mode = mode
        self._hot = self._down = None
        self._save()
        self._layout()
        cb = getattr(self.frame, "sync_docwin_ui", None)
        if cb:
            cb()
        if mode != self.MIN:
            safe_focus(self.frame.view)

    def _save(self):
        c = self.frame.config
        c.Write("DocWinMode", self.MAX if self.mode == self.MAX else self.FLOAT)
        r = self.rect
        c.Write("DocWinRect", "%d,%d,%d,%d" % (r.x, r.y, r.width, r.height))
        c.Flush()

    def _d(self, v):
        return self.FromDIP(v)

    def _fit(self, r):
        W, H = self.GetClientSize()
        d = self._d
        w = max(min(d(self.MIN_W), W), min(r.width, W))
        h = max(min(d(self.MIN_H), H), min(r.height, H))
        keep = d(80)
        x = max(keep - w, min(r.x, W - keep))
        y = max(0, min(r.y, H - d(self.TOP)))
        return wx.Rect(x, y, w, h)

    def _frame_rect(self):
        W, H = self.GetClientSize()
        d = self._d
        if self.mode == self.MIN:
            h = d(self.TOP + self.SIDE)
            return wx.Rect(d(6), H - h - d(6), min(d(self.MINI_W), max(d(120), W - d(12))), h)
        if self.rect.width < 50 or self.rect.height < 50:
            if W < 200 or H < 120:
                return wx.Rect(0, 0, W, H)
            m = d(24)
            self.rect = wx.Rect(m, m, max(d(self.MIN_W), W - 2 * m), max(d(self.MIN_H), H - 2 * m))
        return self._fit(self.rect)

    def _client_rect(self):
        fr, d = self._frame_rect(), self._d
        return wx.Rect(fr.x + d(self.SIDE), fr.y + d(self.TOP),
                       max(1, fr.width - 2 * d(self.SIDE)), max(1, fr.height - d(self.TOP) - d(self.SIDE)))

    def _on_size(self, evt):
        self._layout()
        evt.Skip()

    def _schedule_layout(self):
        if not self._pending:
            self._pending = True
            wx.CallAfter(self._run_pending)

    def _run_pending(self):
        self._pending = False
        try:
            self._layout()
        except RuntimeError:
            pass

    def _layout(self):
        st = self.client
        if st is None:
            return
        W, H = self.GetClientSize()
        if W < 2 or H < 2:
            return
        if self.mode == self.MAX:
            target = wx.Rect(0, 0, W, H)
        elif self.mode == self.FLOAT:
            target = self._client_rect()
        else:
            target = None
        if target is None:
            if st.IsShown():
                st.Hide()
        else:
            if st.GetRect() != target:
                st.SetSize(target)
            if not st.IsShown():
                st.Show()
        self.Refresh(False)

    def _buttons(self):
        fr, d = self._frame_rect(), self._d
        w, h = d(self.BTN_W), d(self.TOP) - d(2)
        y = fr.y + d(1)
        x = fr.right - d(1) - 3 * w + 1
        first = "restore" if self.mode == self.MIN else "min"
        return [(first, wx.Rect(x, y, w, h)), ("max", wx.Rect(x + w, y, w, h)),
                ("close", wx.Rect(x + 2 * w, y, w, h))]

    def _hit(self, pt):
        if self.mode == self.MAX:
            return None
        fr, d = self._frame_rect(), self._d
        if not fr.Contains(pt):
            return None
        for name, r in self._buttons():
            if r.Contains(pt):
                return name
        if self.mode == self.FLOAT:
            e, c = d(self.SIDE), d(14)
            l, r = pt.x < fr.x + e, pt.x > fr.right - e
            t, b = pt.y < fr.y + e, pt.y > fr.bottom - e
            if (l or r) and pt.y < fr.y + c:
                t = True
            if (l or r) and pt.y > fr.bottom - c:
                b = True
            if (t or b) and pt.x < fr.x + c:
                l = True
            if (t or b) and pt.x > fr.right - c:
                r = True
            if l or r or t or b:
                return "size:" + ("L" if l else "") + ("R" if r else "") + ("T" if t else "") + ("B" if b else "")
        return "title" if pt.y < fr.y + d(self.TOP) else "frame"

    _CURSORS = {"LT": wx.CURSOR_SIZENWSE, "RB": wx.CURSOR_SIZENWSE, "RT": wx.CURSOR_SIZENESW,
                "LB": wx.CURSOR_SIZENESW, "L": wx.CURSOR_SIZEWE, "R": wx.CURSOR_SIZEWE,
                "T": wx.CURSOR_SIZENS, "B": wx.CURSOR_SIZENS}

    def _on_down(self, evt):
        hit = self._hit(evt.GetPosition())
        if hit is None:
            evt.Skip()
            return
        if hit in ("min", "restore", "max", "close"):
            self._down = hit
        elif self.mode == self.FLOAT and hit == "title":
            self._drag = ("move", evt.GetPosition(), wx.Rect(self._frame_rect()))
        elif hit.startswith("size:"):
            self._drag = (hit[5:], evt.GetPosition(), wx.Rect(self._frame_rect()))
        if (self._down or self._drag) and not self.HasCapture():
            self.CaptureMouse()
        self.Refresh(False)

    def _on_motion(self, evt):
        pt = evt.GetPosition()
        if self._drag:
            if not evt.LeftIsDown():
                return
            kind, p0, r0 = self._drag
            dx, dy = pt.x - p0.x, pt.y - p0.y
            if kind == "move":
                self.rect = self._fit(wx.Rect(r0.x + dx, r0.y + dy, r0.width, r0.height))
            else:
                mw, mh = self._d(self.MIN_W), self._d(self.MIN_H)
                x1, y1, x2, y2 = r0.x, r0.y, r0.x + r0.width, r0.y + r0.height
                if "L" in kind:
                    x1 = min(x1 + dx, x2 - mw)
                if "R" in kind:
                    x2 = max(x2 + dx, x1 + mw)
                if "T" in kind:
                    y1 = min(max(0, y1 + dy), y2 - mh)
                if "B" in kind:
                    y2 = max(y2 + dy, y1 + mh)
                self.rect = wx.Rect(x1, y1, x2 - x1, y2 - y1)
            self._schedule_layout()
            return
        hit = self._hit(pt)
        hot = hit if hit in ("min", "restore", "max", "close") else None
        if hot != self._hot:
            self._hot = hot
            self.Refresh(False)
        cur = wx.CURSOR_ARROW
        if hit and hit.startswith("size:"):
            cur = self._CURSORS.get(hit[5:], wx.CURSOR_ARROW)
        self.SetCursor(wx.Cursor(cur))
        evt.Skip()

    def _on_leave(self, evt):
        if self._hot and not self._down:
            self._hot = None
            self.Refresh(False)
        evt.Skip()

    def _on_up(self, evt):
        down, drag = self._down, self._drag
        self._down = self._drag = None
        if self.HasCapture():
            self.ReleaseMouse()
        if drag:
            self._layout()
            self._save()
            safe_focus(self.frame.view)
        elif down and self._hit(evt.GetPosition()) == down:
            self._press(down)
        else:
            self.Refresh(False)

    def _on_capture_lost(self, evt):
        self._down = self._drag = None
        self.Refresh(False)

    def _on_dclick(self, evt):
        if self._hit(evt.GetPosition()) == "title":
            self.set_mode(self._before_min if self.mode == self.MIN else self.MAX)
        else:
            self._on_down(evt)

    def _press(self, name):
        self._hot = None
        if name == "min":
            self.set_mode(self.MIN)
        elif name == "restore":
            self.set_mode(self._before_min)
        elif name == "max":
            self.set_mode(self.MAX)
        elif name == "close":
            wx.CallAfter(self.frame.close_tab, self.frame.doc_i)

    def _app_bitmap(self):
        if self._icon is None:
            try:
                img = wx.Bitmap(self.frame._app_icon()).ConvertToImage()
                s = self._d(16)
                self._icon = wx.Bitmap(img.Rescale(s, s, wx.IMAGE_QUALITY_HIGH))
            except Exception:
                self._icon = wx.NullBitmap
        return self._icon

    def _on_paint(self, evt):
        dc = wx.AutoBufferedPaintDC(self)
        f = self.frame
        wbg, wfg = f._tc("window_bg"), f._tc("window_fg")
        dc.SetBackground(wx.Brush(f._tc("desk_bg")))
        dc.Clear()
        if self.mode == self.MAX:
            return
        d, fr = self._d, self._frame_rect()
        border = blend(wbg, wfg, 0.28)
        dc.SetPen(wx.Pen(border))
        dc.SetBrush(wx.Brush(wbg))
        dc.DrawRectangle(fr)
        if self.mode == self.FLOAT:
            cr = self._client_rect()
            dc.SetBrush(wx.TRANSPARENT_BRUSH)
            dc.DrawRectangle(cr.x - 1, cr.y - 1, cr.width + 2, cr.height + 2)
        btns = self._buttons()
        tx = fr.x + d(8)
        bmp = self._app_bitmap()
        if bmp.IsOk():
            dc.DrawBitmap(bmp, tx, fr.y + (d(self.TOP) - bmp.GetHeight()) // 2, True)
            tx += bmp.GetWidth() + d(6)
        dc.SetFont(self.GetFont())
        dc.SetTextForeground(wfg)
        text = wx.Control.Ellipsize(self._title or "", dc, wx.ELLIPSIZE_END, max(0, btns[0][1].x - tx - d(8)))
        dc.DrawText(text, tx, fr.y + (d(self.TOP) - dc.GetCharHeight()) // 2)
        for name, r in btns:
            active = self._hot == name or self._down == name
            fg = wfg
            if active:
                if name == "close":
                    dc.SetBrush(wx.Brush(wx.Colour(196, 43, 28)))
                    fg = wx.Colour(255, 255, 255)
                else:
                    dc.SetBrush(wx.Brush(blend(wbg, wfg, 0.22 if self._down == name else 0.12)))
                dc.SetPen(wx.TRANSPARENT_PEN)
                dc.DrawRectangle(r)
            self._glyph(dc, name, r, fg)

    def _glyph(self, dc, name, r, fg):
        d = self._d
        cx, cy = r.x + r.width // 2, r.y + r.height // 2
        s = d(5)
        dc.SetPen(wx.Pen(fg, max(1, d(1))))
        dc.SetBrush(wx.TRANSPARENT_BRUSH)
        if name == "min":
            dc.DrawLine(cx - s, cy + d(3), cx + s + 1, cy + d(3))
        elif name == "max":
            dc.DrawRectangle(cx - s, cy - s + d(1), 2 * s + 1, 2 * s - d(1))
        elif name == "restore":
            dc.DrawRectangle(cx - s + d(2), cy - s + d(1), 2 * s - d(1), 2 * s - d(2))
            dc.SetBrush(wx.Brush(self.frame._tc("window_bg")))
            dc.DrawRectangle(cx - s, cy - d(1), 2 * s - d(1), 2 * s - d(2))
        else:
            dc.DrawLine(cx - s, cy - s, cx + s + 1, cy + s + 1)
            dc.DrawLine(cx - s, cy + s, cx + s + 1, cy - s - 1)


class TimelineBar(wx.Panel):
    ACCENT = (52, 108, 200)

    def __init__(self, parent, frame):
        super().__init__(parent, style=wx.BORDER_NONE)
        self.frame = frame
        self.SetMinSize((-1, self.FromDIP(46)))
        self.SetBackgroundStyle(wx.BG_STYLE_PAINT)
        self._font = wx.Font(8, wx.FONTFAMILY_SWISS, wx.FONTSTYLE_NORMAL, wx.FONTWEIGHT_NORMAL)
        self.n = 1
        self.scenes = []
        self.cur = None
        self.cur_scene = -1
        self.off = 0.0
        self._sig = None
        self._layout_sig = None
        self._timer = wx.Timer(self)
        self.Bind(wx.EVT_TIMER, lambda e: self.update_state(), self._timer)
        self.Bind(wx.EVT_PAINT, self._on_paint)
        self.Bind(wx.EVT_ERASE_BACKGROUND, lambda e: None)
        self.Bind(wx.EVT_SIZE, lambda e: (self.Refresh(False), e.Skip()))
        self.Bind(wx.EVT_LEFT_DOWN, self._on_click)
        self.Bind(wx.EVT_MOUSEWHEEL, self._on_wheel)
        self.Bind(wx.EVT_SHOW, lambda e: (self._timer.Start(200) if e.IsShown() else self._timer.Stop(), e.Skip()))
        self._timer.Start(200)

    def _pos_of(self, ei, off=0):
        v = self.frame.view
        ls = v.el_to_lines.get(ei)
        if not ls:
            return None
        best = ls[0]
        for t in ls:
            if t[2].c0 <= off:
                best = t
        pi, li, _ln = best
        return pi + li / float(max(1, len(v.layout.pages[pi])))

    def update_state(self):
        if not self.IsShownOnScreen():
            return
        v = self.frame.view
        try:
            lsig = (id(v.layout), len(v.elements), v.frame.meta.get("script_format"))
            if lsig != self._layout_sig:
                self._layout_sig = lsig
                self.n = max(1, len(v.layout.pages))
                self.scenes = []
                for ei, e in enumerate(v.elements):
                    if e.kind == sc.SCENE and (e.text or "").strip():
                        p = self._pos_of(ei)
                        if p is not None:
                            self.scenes.append((p, ei, e.text.strip().upper(), bool(e.omit)))
                self._sig = None
            ei, off = v.caret
            sig = (ei, off, lsig)
            if sig == self._sig:
                return
            self._sig = sig
            self.cur = self._pos_of(ei, off)
            self.cur_scene = -1
            for k, s in enumerate(self.scenes):
                if s[1] <= ei:
                    self.cur_scene = k
            self._scroll_to_cur()
            self.Refresh(False)
        except (RuntimeError, AttributeError, IndexError):
            pass

    def _metrics(self):
        W = self.GetClientSize()[0]
        pad = self.FromDIP(8)
        avail = max(40, W - 2 * pad)
        ppp = max(self.FromDIP(34), avail / float(self.n)) if self.n * self.FromDIP(34) > avail else avail / float(self.n)
        return pad, avail, ppp

    def _clamp_off(self):
        _pad, avail, ppp = self._metrics()
        self.off = max(0.0, min(self.off, max(0.0, ppp * self.n - avail)))

    def _scroll_to_cur(self):
        if self.cur is None:
            return
        _pad, avail, ppp = self._metrics()
        x = self.cur * ppp
        m = self.FromDIP(24)
        if x < self.off + m:
            self.off = x - m
        elif x > self.off + avail - m:
            self.off = x - avail + m
        self._clamp_off()

    def _on_wheel(self, evt):
        self.off += -evt.GetWheelRotation() / float(max(1, evt.GetWheelDelta())) * self.FromDIP(60)
        self._clamp_off()
        self.Refresh(False)

    def _on_click(self, evt):
        pad, _avail, ppp = self._metrics()
        v = self.frame.view
        pos = (evt.GetX() - pad + self.off) / ppp
        if pos < 0 or pos >= self.n:
            return
        if evt.GetY() >= self.FromDIP(18):
            for k, s in enumerate(self.scenes):
                end = self.scenes[k + 1][0] if k + 1 < len(self.scenes) else self.n
                if s[0] <= pos < end:
                    v.goto_element(s[1])
                    safe_focus(v)
                    return
        v.goto_page(int(pos) + 1)
        safe_focus(v)

    def _on_paint(self, evt):
        dc = wx.AutoBufferedPaintDC(self)
        f = self.frame
        wbg, wfg = f._tc("window_bg"), f._tc("window_fg")
        d = self.FromDIP
        W, H = self.GetClientSize()
        dc.SetBackground(wx.Brush(wbg))
        dc.Clear()
        border = blend(wbg, wfg, 0.28)
        dc.SetPen(wx.Pen(border))
        dc.DrawLine(0, H - 1, W, H - 1)
        pad, avail, ppp = self._metrics()
        self._clamp_off()
        x0 = pad - self.off
        dc.SetFont(self._font)
        muted = blend(wbg, wfg, 0.6)
        accent = wx.Colour(*self.ACCENT)
        dc.SetClippingRegion(pad, 0, avail, H)
        dc.SetPen(wx.Pen(blend(wbg, wfg, 0.35)))
        dc.SetTextForeground(muted)
        step = 1
        while ppp * step < d(26):
            step += 1
        lay, meta = f.view.layout, f.meta
        for pi in range(self.n):
            x = int(x0 + pi * ppp)
            if x < pad - ppp or x > pad + avail:
                continue
            dc.DrawLine(x, d(12), x, d(17))
            if pi % step == 0:
                try:
                    lbl = str(sc.page_number(meta, pi + 1, lay))
                except Exception:
                    lbl = str(pi + 1)
                dc.DrawText(lbl, x + d(3), d(1))
        dc.DrawLine(pad, d(17), pad + avail, d(17))
        ty, th = d(20), H - d(20) - d(5)
        for k, (start, ei, label, omitted) in enumerate(self.scenes):
            end = self.scenes[k + 1][0] if k + 1 < len(self.scenes) else float(self.n)
            xa, xb = int(x0 + start * ppp), int(x0 + end * ppp)
            if xb < pad or xa > pad + avail:
                continue
            w = max(d(3), xb - xa - 1)
            is_cur = k == self.cur_scene
            dc.SetBrush(wx.Brush(blend(wbg, accent, 0.28) if is_cur else blend(wbg, wfg, 0.07 if omitted else 0.12)))
            dc.SetPen(wx.Pen(accent if is_cur else border))
            dc.DrawRectangle(xa, ty, w, th)
            if w > d(26):
                dc.SetTextForeground(muted if omitted else wfg)
                dc.DrawText(wx.Control.Ellipsize(label, dc, wx.ELLIPSIZE_END, w - d(8)),
                            xa + d(4), ty + (th - dc.GetCharHeight()) // 2)
        if self.cur is not None:
            x = int(x0 + self.cur * ppp)
            dc.SetPen(wx.Pen(accent, max(2, d(2))))
            dc.DrawLine(x, d(2), x, H - d(2))
            dc.SetPen(wx.TRANSPARENT_PEN)
            dc.SetBrush(wx.Brush(accent))
            dc.DrawPolygon([wx.Point(x - d(4), d(1)), wx.Point(x + d(5), d(1)), wx.Point(x, d(8))])


class MainFrame(wx.Frame):
    def __init__(self, path=None):
        area = wx.Display(0).GetClientArea()
        width = max(400, min(1320, area.width - 40))
        height = max(300, min(880, area.height - 60))
        super().__init__(None, title=APP_NAME, size=(width, height))
        self.SetMinSize((min(760, width), min(520, height)))
        self.ids = {}
        self.path = None
        self.file_password = None
        self.restrictions = None
        self._pdf_prefs = {}
        self.meta = dict(sc.DEFAULT_META)
        self.revision_mode = False
        self.num_items = {}
        self._nav_items = None
        self._scene_el_idx = []
        self._nav_parents, self._nav_labels, self._nav_item = None, [], []
        self._nav_el, self._nav_keys, self._nav_scene_k = [], [], []
        self._nav_collapsed = set()
        self._nav_busy, self._nav_sel_k = False, None
        self._nav_filter = ""
        self._nav_show_syn = True
        self._nav_colors = []
        self._nav_bold_k = None
        self._title = None
        self.title_mode = False
        self.menubar = None
        self.statusbar = None
        self.theme = LIGHT_THEME
        self.docs = [DocTab()]
        self.doc_i = 0
        self.characters, self.headings = [], []
        self.locations, self.times = [], []
        self._refresh_call = None
        self._sug_call = None
        self._sug = None
        self._autosave_timer = wx.Timer(self)
        self._as_tick = wx.Timer(self)
        self._recovery_timer = wx.Timer(self)
        self._rec_ver = {}
        self._clock_timer = wx.Timer(self)
        self._find_data = wx.FindReplaceData(wx.FR_DOWN)
        self._find_dlg = None

        try:
            fdir = wx.StandardPaths.Get().GetUserDataDir()
            os.makedirs(fdir, exist_ok=True)
            sc.FONT_CACHE_PATH = os.path.join(fdir, "fontindex.json")
        except Exception:
            pass
        try:
            sc.FORMATS_PATH = os.path.join(wx.StandardPaths.Get().GetUserDataDir(), "formats.json")
            sc.load_custom_formats()
        except Exception:
            pass
        try:
            sc.TEMPLATES_DIR = os.path.join(wx.StandardPaths.Get().GetUserDataDir(), "templates")
            os.makedirs(sc.TEMPLATES_DIR, exist_ok=True)
        except Exception:
            pass
        self.config = wx.Config("Kinowright")
        self.suggest_on = self.config.ReadBool(S('UI_TEXT', 'suggest'), True)
        self.suggest_names = self.config.ReadBool("SuggestNames", True)
        load_suggest_lists(self.config)
        self.autosave_on = self.config.ReadBool("AutosaveOn", False)
        self.autosave_secs = max(AUTOSAVE_MIN_SECS, min(AUTOSAVE_MAX_SECS, self.config.ReadInt("AutosaveSecs", 120)))
        self._autosave_next = 0.0
        self.note_marks = self.config.ReadBool("NoteMarkers", True)
        self._load_layout_prefs()
        vm0 = self.config.Read("ViewMode", DEFAULT_VIEW_MODE)
        self.view_mode_pref = vm0 if vm0 in VIEW_MODE_KEYS else DEFAULT_VIEW_MODE
        self.typewriter_pref = self.config.ReadBool(S('UI_TEXT', 'typewriter'), False)
        self.zoom_fit_pref = self.config.ReadBool("ZoomFit", False)
        self.speller = SpellChecker(self.config)
        self.spell_on = self.config.ReadBool("SpellCheck", True) and self.speller.available
        self.table_reader = None
        self.autocap_on = self.config.ReadBool("AutoCapitalize", True)
        self.smartq_on = self.config.ReadBool("SmartQuotes", True)
        self._spell_dlg = None
        self._empty_dlg = None
        self._fa_dlg = None
        self._names_dlg = None
        self._sym_dlg = None
        self._board_dlg = None
        self._alt_dlg = None
        self._find_kind = None
        self.history = wx.FileHistory(8)
        self.history.Load(self.config)

        self.SetIcon(self._app_icon())
        self._build_editor()
        self._build_menu()
        self._build_toolbar()
        self.sug = SuggestPopup(self, self.on_sug_pick)
        self.statusbar = ThemedStatusBar(self)
        self._apply_status_items(refresh=False)
        self._build_layout()
        self._apply_bars()
        self._bind_events()
        self.SetDropTarget(FileDrop(self))
        self.apply_theme()

        self.new_document(force=True)
        if path:
            wx.CallAfter(self.open_path, path)
        self.Centre()
        pos = self.GetPosition()
        self.Move(max(area.x, pos.x), max(area.y, pos.y))

    def _app_icon(self):
        ic = wx.Icon()
        p = resource_path(os.path.join("icons", "app.png"))
        if os.path.exists(p):
            ic.CopyFromBitmap(wx.Bitmap(p, wx.BITMAP_TYPE_PNG))
        else:
            ic.CopyFromBitmap(_placeholder("PP", 64))
        return ic

    def _build_editor(self):
        self.splitter = wx.SplitterWindow(self, style=wx.SP_LIVE_UPDATE)
        self.splitter.SetMinimumPaneSize(150)
        self.splitter.Bind(wx.EVT_PAINT, self._paint_sash)

        self.nav_panel = wx.Panel(self.splitter)
        ns = wx.BoxSizer(wx.VERTICAL)
        self.nav_tabs = wx.Notebook(self.nav_panel)

        def tab(label):
            pnl = wx.Panel(self.nav_tabs)
            lb = wx.ListBox(pnl, style=wx.LB_SINGLE)
            sz = wx.BoxSizer(wx.VERTICAL)
            sz.Add(lb, 1, wx.EXPAND | wx.ALL, 4)
            pnl.SetSizer(sz)
            self.nav_tabs.AddPage(pnl, label)
            return lb, pnl
        outline_pnl = wx.Panel(self.nav_tabs)
        self.nav_outline = wx.TreeCtrl(outline_pnl, style=wx.TR_HAS_BUTTONS | wx.TR_LINES_AT_ROOT | wx.TR_HIDE_ROOT | wx.TR_SINGLE)
        outline_sz = wx.BoxSizer(wx.VERTICAL)
        outline_sz.Add(self.nav_outline, 1, wx.EXPAND)
        outline_pnl.SetSizer(outline_sz)
        self.nav_tabs.AddPage(outline_pnl, S('UI_TEXT', 'outline'))
        self.nav, _p = tab("Scenes")
        self.nav_chars, _p = tab(S('UI_TEXT', 'chars'))
        self.nav_locs, _p = tab(S('UI_TEXT', 'places'))
        self.nav_notes, _p = tab("Notes")
        self.cards_btn = wx.Button(outline_pnl, label=S('DIALOG_LABELS', 'index_cards'))
        outline_pnl.GetSizer().Add(self.cards_btn, 0, wx.EXPAND | wx.ALL, 4)
        self.nav_filter = wx.SearchCtrl(outline_pnl, style=wx.TE_PROCESS_ENTER)
        self.nav_filter.SetDescriptiveText(S('DIALOG_LABELS', 'outline_filter'))
        self.nav_filter.ShowCancelButton(True)
        outline_pnl.GetSizer().Insert(0, self.nav_filter, 0, wx.EXPAND | wx.ALL, 4)
        tools = wx.BoxSizer(wx.HORIZONTAL)
        self.nav_syn_chk = wx.CheckBox(outline_pnl, label=S('DIALOG_LABELS', 'outline_show_summaries'))
        self.nav_syn_chk.SetValue(True)
        self.nav_copy_btn = wx.Button(outline_pnl, label=S('DIALOG_LABELS', 'outline_copy'))
        tools.Add(self.nav_syn_chk, 1, wx.ALIGN_CENTER_VERTICAL)
        tools.Add(self.nav_copy_btn, 0, wx.LEFT, 6)
        outline_pnl.GetSizer().Add(tools, 0, wx.EXPAND | wx.LEFT | wx.RIGHT | wx.BOTTOM, 4)
        self._cast_names, self._loc_names, self._note_idx = [], [], []
        self._tab_cache = {}
        ns.Add(self.nav_tabs, 1, wx.EXPAND | wx.ALL, 2)
        self.nav_panel.SetSizer(ns)

        self.workspace = DocWorkspace(self.splitter, self)
        self.stage = wx.Panel(self.workspace)
        self.view = ScriptView(self.stage, self)
        self.view.view_mode = self.view_mode_pref
        self.view.typewriter = self.typewriter_pref
        self.view.zoom_fit = self.zoom_fit_pref
        if self.zoom_fit_pref:
            self.view.ShowScrollbars(wx.SHOW_SB_NEVER, wx.SHOW_SB_DEFAULT)
        self.view.spell_on = self.spell_on
        self.view._update_virtual_size()
        self.title_view = TitlePageView(self.stage, self)
        self.title_view.Hide()
        self.ruler_on = self.config.ReadBool(S('UI_TEXT', 'ruler'), True)
        self.ruler = RulerBar(self.stage, self)
        self.ruler.Show(self.ruler_on)
        self.timeline_on = self.config.ReadBool(S('UI_TEXT', 'timeline'), True)
        self.timeline = TimelineBar(self.stage, self)
        self.timeline.Show(self.timeline_on)
        ss = wx.BoxSizer(wx.VERTICAL)
        ss.Add(self.timeline, 0, wx.EXPAND)
        ss.Add(self.ruler, 0, wx.EXPAND)
        ss.Add(self.view, 1, wx.EXPAND)
        ss.Add(self.title_view, 1, wx.EXPAND)
        self.stage.SetSizer(ss)
        self.workspace.attach(self.stage)
        self._split_nav()
        if not self.show_nav:
            self.splitter.Unsplit(self.nav_panel)

    def _build_layout(self):
        s = wx.BoxSizer(wx.VERTICAL)
        if self.menubar:
            s.Add(self.menubar, 0, wx.EXPAND)
        s.Add(self.tb, 0, wx.EXPAND)
        self.tabbar = DocTabBar(self, self)
        s.Add(self.tabbar, 0, wx.EXPAND)
        self.elembar = ElementBar(self, self._on_elembar_pick, self._elembar_menu)
        self.body = wx.BoxSizer(wx.HORIZONTAL)
        self._place_elembar()
        s.Add(self.body, 1, wx.EXPAND)
        s.Add(self.statusbar, 0, wx.EXPAND)
        self.SetSizer(s)

    def SetStatusText(self, text, number=0):
        if self.statusbar:
            self.statusbar.SetStatusText(text, _STATUS_NUM_KEYS.get(number, "msg"))

    def _load_layout_prefs(self):
        c = self.config
        self.show_toolbar = c.ReadBool("ShowToolbar", True)
        self.classic_toolbar = c.ReadBool("ClassicToolbar", False)
        self.show_tabbar = c.ReadBool("ShowTabBar", True)
        self.show_statusbar = c.ReadBool("ShowStatusBar", True)
        self.show_nav = c.ReadBool("ShowNavigator", True)
        side = c.Read("NavSide", "left")
        self.nav_side = side if side in ("left", "right") else "left"
        self.nav_w = max(150, min(600, c.ReadInt("NavWidth", NAV_W)))
        self.status_timeout = max(0, min(60, c.ReadInt("StatusTimeout", STATUS_TIMEOUT_DEFAULT)))
        if c.HasEntry("StatusItems"):
            raw = [k for k in c.Read("StatusItems", "").split(",") if k in STATUS_ITEMS]
        else:
            raw = list(STATUS_DEFAULT)
        self._status_keys = list(dict.fromkeys(raw))

    def _save_layout_prefs(self):
        c = self.config
        c.WriteBool("ShowToolbar", self.show_toolbar)
        c.WriteBool("ClassicToolbar", self.classic_toolbar)
        c.WriteBool("ShowTabBar", self.show_tabbar)
        c.WriteBool("ShowStatusBar", self.show_statusbar)
        sp = getattr(self, "splitter", None)
        if sp is not None:
            self.show_nav = sp.IsSplit()
        c.WriteBool("ShowNavigator", self.show_nav)
        c.Write("NavSide", self.nav_side)
        c.WriteInt("NavWidth", self.nav_w)
        c.WriteInt("StatusTimeout", self.status_timeout)
        c.Write("StatusItems", ",".join(self._status_keys))
        c.Flush()

    def _apply_status_items(self, refresh=True):
        keys = self._status_keys
        self.statusbar.configure(["msg"] + keys, [-1] + [STATUS_ITEMS[k][1] for k in keys])
        self.statusbar.set_timeout(self.status_timeout * 1000)
        if "clock" in keys:
            self._clock_timer.Start(15000)
        else:
            self._clock_timer.Stop()
        item = getattr(self, "autosave_timer_item", None)
        if item is not None:
            item.Check("autosave" in keys)
        self._sync_autosave_tick()
        if refresh:
            self.refresh_side()

    def _on_clock(self, evt):
        if self.statusbar:
            self.statusbar.set_text(time.strftime("%H:%M"), "clock")

    def _bar_wins(self):
        return ((self.show_toolbar, getattr(self, "tb", None)),
                (self.show_tabbar, getattr(self, "tabbar", None)),
                (self.show_statusbar, self.statusbar),
                (getattr(self, "show_elembar", True), getattr(self, "elembar", None)))

    def _apply_bars(self):
        full = self.IsFullScreen()
        for flag, w in self._bar_wins():
            if w:
                w.Show(bool(flag) and not full)
        for item, flag in ((self.toolbar_item, self.show_toolbar), (self.tabbar_item, self.show_tabbar),
                           (self.statusbar_item, self.show_statusbar)):
            item.Check(bool(flag))
        self.Layout()

    def on_toggle_bar(self, which):
        attr = "show_" + which
        setattr(self, attr, not getattr(self, attr))
        self._save_layout_prefs()
        self._apply_bars()

    def _remember_nav_width(self):
        sp = self.splitter
        if sp.IsSplit():
            pos = sp.GetSashPosition()
            w = pos if self.nav_side == "left" else sp.GetClientSize().width - pos - sp.GetSashSize()
            if w >= 150:
                self.nav_w = min(600, w)

    def _split_nav(self):
        sp = self.splitter
        if sp.IsSplit():
            sp.Unsplit(self.nav_panel)
        self.nav_panel.Show()
        self.workspace.Show()
        if self.nav_side == "right":
            sp.SetSashGravity(1.0)
            sp.SplitVertically(self.workspace, self.nav_panel, -self.nav_w)
        else:
            sp.SetSashGravity(0.0)
            sp.SplitVertically(self.nav_panel, self.workspace, self.nav_w)

    def on_customize(self, page=0):
        self._remember_nav_width()
        with StatusLayoutDialog(self, page) as dlg:
            if dlg.ShowModal() != wx.ID_OK:
                return
            r = dlg.result()
        self._status_keys = r["status_keys"]
        self.status_timeout = r["timeout"]
        self.show_toolbar, self.show_tabbar, self.show_statusbar = r["toolbar"], r["tabbar"], r["statusbar"]
        self.nav_side, self.nav_w = r["side"], r["navw"]
        self._save_layout_prefs()
        self._apply_status_items(refresh=False)
        self._apply_bars()
        was_split = self.splitter.IsSplit()
        if was_split:
            self._split_nav()
        if r["nav"] != was_split:
            self.on_toggle_nav(None)
        if r["ruler"] != self.ruler_on:
            self.on_toggle_ruler(None)
        self.Layout()
        self.refresh_side()
        self.SetStatusText(S('STATUS_TEXT', 'status_bar_and_layout_updated'), 0)

    def toggle_fullscreen(self):
        on = not self.IsFullScreen()
        if self.menubar:
            self.menubar.Show(not on)
        for flag, w in self._bar_wins():
            if w:
                w.Show(bool(flag) and not on)
        self.ShowFullScreen(on)
        self.Layout()
        tb = getattr(self, "tb", None)
        if tb is not None and hasattr(tb, "refresh_layout"):
            wx.CallLater(200, tb.refresh_layout, True)

    def _install_menubar(self, mb):
        if isinstance(mb, wx.MenuBar):
            self.SetMenuBar(mb)
            return
        self.menubar = ThemedMenuBar(self, mb.items)
        entries = []

        def collect(menu):
            for it in menu.GetMenuItems():
                label = it.GetItemLabel()
                if "\t" in label:
                    e = parse_accel(label.split("\t", 1)[1].strip(), it.GetId())
                    if e:
                        entries.append(e)
                sub = it.GetSubMenu()
                if sub:
                    collect(sub)
        for menu, title in mb.items:
            collect(menu)
        for i, (menu, title) in enumerate(mb.items):
            text, mn = ThemedMenuBar.split(title)
            if mn >= 0:
                wid = wx.Window.NewControlId()
                self.Bind(wx.EVT_MENU, lambda e, i=i: self.menubar.popup(i), id=wid)
                entries.append(wx.AcceleratorEntry(wx.ACCEL_ALT, ord(text[mn].upper()), wid))
        self.SetAcceleratorTable(wx.AcceleratorTable(entries))
        self.Bind(wx.EVT_CHAR_HOOK, self._on_char_hook)

    def _on_char_hook(self, evt):
        if self.menubar:
            self.menubar.set_mnemonics(evt.GetKeyCode() == wx.WXK_ALT)
        evt.Skip()

    def mi(self, menu, key, label, handler, accel="", icon_key=None, help="", kind=wx.ITEM_NORMAL, wid=None,
           check_icon=False, dot=False):
        _t = strings.MENU_ITEMS.get(key)
        if _t:
            label, help = _t.get("label", label), _t.get("help", help)
        wid = wid or self.ids.setdefault(key, wx.Window.NewControlId())
        self.ids[key] = wid
        if icon_key:
            self.__dict__.setdefault("menu_tools", {})[key] = (
                label.replace("&", "").rstrip(".").strip(), icon_key, "check" if kind == wx.ITEM_CHECK else "tool")
        item = wx.MenuItem(menu, wid, label + (("\t" + accel) if accel else ""), help, kind)
        if dot and kind == wx.ITEM_CHECK:
            item.SetBitmaps(*menu_dot_bitmaps())
        elif icon_key and (kind == wx.ITEM_NORMAL or check_icon):
            item.SetBitmap(icon(icon_key, MENU_ICON))
        menu.Append(item)
        self.Bind(wx.EVT_MENU, handler, id=wid)
        return item

    def _build_menu(self):
        mb = wx.MenuBar() if NATIVE_MENUBAR else MenuCollector()
        mi = self.mi
        self.meta_items = {}
        self.format_menu = wx.Menu()
        self.template_menu = wx.Menu()
        self._format_item_ids = []

        def sub(parent, menu, label, icon_key=None):
            item = parent.AppendSubMenu(menu, T(label))
            if icon_key:
                item.SetBitmap(icon(icon_key, MENU_ICON))
            return item

        def meta_check(menu, key, label, default, help=""):
            it = mi(menu, "meta:" + key, label, (lambda e, key=key, d=default: self.on_toggle_meta(key, d)),
                    kind=wx.ITEM_CHECK, help=help)
            it.Check(bool(self.meta.get(key, default)))
            self.meta_items[key] = (it, default)
            return it

        m = wx.Menu()
        mi(m, "new", S('UI_TEXT', 'new'), self.on_new, "Ctrl+N", "new", S('UI_TEXT', 'start_a_new_script'))
        sub(m, self.template_menu, S('UI_TEXT', 'new_from_template'))
        mi(m, "open", S('UI_TEXT', 'open'), self.on_open, "Ctrl+O", "open", S('UI_TEXT', 'open_a_script'))
        mi(m, "start_screen", S('UI_TEXT', 'start_screen'), lambda e: self.show_start_screen(),
           help=S('UI_TEXT', 'start_a_new_script_open_one_or'))
        recent = wx.Menu()
        self.history.UseMenu(recent)
        self.history.AddFilesToMenu()
        m.AppendSubMenu(recent, T("Open &Recent"))
        m.AppendSeparator()
        mi(m, "save", S('UI_TEXT', 'save'), self.on_save, "Ctrl+S", "save")
        mi(m, "save_as", S('UI_TEXT', 'save_as_2'), self.on_save_as, "Ctrl+Shift+S", "save_as")
        mi(m, "save_all", S('UI_TEXT', 'save_all_2'), self.on_save_all, "Ctrl+Alt+S", "autosave",
           S('UI_TEXT', 'save_every_open_script_that_has_unsaved'))
        mi(m, "version_history", S('UI_TEXT', 'version_history'), self.on_version_history, "", "autosave",
           help=S('UI_TEXT', 'go_back_to_an_earlier_version_of'))
        mi(m, "save_version", S('UI_TEXT', 'save_a_version'), self.on_save_version,
           help=S('UI_TEXT', 'keep_a_named_snapshot_of_the_script'))
        mi(m, "save_template", S('UI_TEXT', 'save_as_template'), self.on_save_template,
           help=S('UI_TEXT', 'keep_this_script_s_format_page_setup'))
        m.AppendSeparator()
        mi(m, "close_tab", S('UI_TEXT', 'close_tab'), lambda e: self.close_tab(self.doc_i), "Ctrl+W", "close_tab", help=S('UI_TEXT', 'close_this_script_the_others_stay_open'))
        mi(m, "new_tab", S('UI_TEXT', 'new_tab'), self.on_new, icon_key="new_tab", help=S('UI_TEXT', 'start_a_new_script_in_a_new'))
        mi(m, "prev_tab", S('UI_TEXT', 'previous_tab'), lambda e: self.next_tab(-1), "Ctrl+Shift+Tab", "prev_tab")
        mi(m, "next_tab", S('UI_TEXT', 'next_tab'), lambda e: self.next_tab(1), "Ctrl+Tab", "next_tab")
        m.AppendSeparator()
        imp = wx.Menu()
        mi(imp, "imp_fdx", S('UI_TEXT', 'final_draft_fdx'), lambda e: self.import_file("fdx"), icon_key="finaldraft")
        mi(imp, "imp_fountain", S('UI_TEXT', 'fountain_plain_text'), lambda e: self.import_file("fountain"), icon_key="fountain")
        for key, label, which, hlp in (
                ("imp_celtx", S('UI_TEXT', 'celtx_celtx'), "celtx", S('UI_TEXT', 'import_a_celtx_script_its_styles_become')),
                ("imp_highland", S('UI_TEXT', 'highland_highland'), "highland", S('UI_TEXT', 'import_a_highland_script')),
                ("imp_html", S('UI_TEXT', 'html_html'), "html", S('UI_TEXT', 'import_an_html_script_celtx_fade_in')),
                ("imp_docx", S('UI_TEXT', 'word_docx'), "docx", S('UI_TEXT', 'import_a_word_script_styles_indents_tabs')),
                ("imp_odt", "OpenDocument (.odt)...", "odt", S('UI_TEXT', 'import_a_libreoffice_openoffice_script_styles_in')),
                ("imp_rtf", S('UI_TEXT', 'rich_text_rtf'), "rtf", S('UI_TEXT', 'import_an_rtf_script')),
                ("imp_pdf", S('UI_TEXT', 'screenplay_pdf_pdf'), "pdf", S('UI_TEXT', 'import_a_screenplay_pdf_that_has_a')),
                ("imp_scriv", S('UI_TEXT', 'scrivener_scriv'), "scriv", S('UI_TEXT', 'import_the_draft_folder_of_a_scrivener')),
                ("imp_sbx", "StudioBinder (.sbx)...", "sbx", "Import a StudioBinder .sbx file"),
                ("imp_fadein", S('UI_TEXT', 'fade_in_fadein'), "fadein", S('UI_TEXT', 'import_a_fade_in_script'))):
            mi(imp, key, label, (lambda e, w=which: self.import_file(w)), icon_key=key, help=hlp)
        sub(m, imp, S('UI_TEXT', 'import'), "import")
        exp = wx.Menu()
        mi(exp, "exp_pdf", "PDF...", self.on_export_pdf, "Ctrl+E", "pdf")
        mi(exp, "exp_fdx", S('UI_TEXT', 'final_draft_fdx'), lambda e: self.export_as(S('UI_TEXT', 'final_draft'), ".fdx", lambda: sc.to_fdx(self.get_elements(), self.meta)), icon_key="finaldraft")
        mi(exp, "exp_fountain", S('UI_TEXT', 'fountain_fountain'), lambda e: self.export_as(S('UI_TEXT', 'fountain'), ".fountain", lambda: sc.to_fountain(self.get_elements(), self.meta)), icon_key="fountain")
        mi(exp, "exp_html", "HTML...", lambda e: self.export_as("HTML", ".html", lambda: sc.to_html(self.get_elements(), self.meta)), icon_key="html")
        mi(exp, "exp_txt", S('UI_TEXT', 'plain_text'), lambda e: self.export_as("Text", ".txt", lambda: sc.to_text(self.get_elements(), self.meta)), icon_key="plaintext")
        mi(exp, "exp_avid", S('UI_TEXT', 'avid_script_based_editing_txt'),
           lambda e: self.export_as(S('UI_TEXT', 'avid_script_based_editing'), ".txt", lambda: sx.to_avid_txt(self.get_elements(), self.meta), suffix=" (Avid)"),
           icon_key="exp_avid", help=S('UI_TEXT', 'plain_courier_text_without_page_headers_or'))
        mi(exp, "exp_epub", S('UI_TEXT', 'ebook_epub'),
           lambda e: self.export_as(S('UI_TEXT', 'ebook'), ".epub", lambda: sx.to_epub(self.get_elements(), self.meta)),
           icon_key="exp_epub", help=S('UI_TEXT', 'an_epub_3_ebook_with_a_title'))
        mi(exp, "exp_docx", S('UI_TEXT', 'word_docx'),
           lambda e: self.export_as(S('UI_TEXT', 'word'), ".docx", lambda: sx.to_docx(self.get_elements(), self.meta)),
           icon_key="exp_docx", help=S('UI_TEXT', 'a_word_document_with_one_paragraph_style'))
        mi(exp, "exp_rtf", S('UI_TEXT', 'rich_text_rtf'),
           lambda e: self.export_as(S('UI_TEXT', 'rich_text'), ".rtf", lambda: sx.to_rtf(self.get_elements(), self.meta)),
           icon_key="exp_rtf")
        mi(exp, "exp_scriv", S('UI_TEXT', 'scrivener_import_and_split_rtf'),
           lambda e: self.export_as(S('UI_TEXT', 'scrivener_import_and_split'), ".rtf", lambda: sx.to_scriv_rtf(self.get_elements(), self.meta),
                                    suffix=" (Scrivener)",
                                    note=S('UI_TEXT', 'in_scrivener_choose_file_import_import_and')),
           icon_key="exp_scriv", help=S('UI_TEXT', 'an_rtf_with_a_line_before_every'))
        mi(exp, "exp_sbx", "StudioBinder (.sbx)...",
           lambda e: self.export_as("StudioBinder", ".sbx", lambda: sx.to_sbx(self.get_elements(), self.meta),
                                    note=S('UI_TEXT', 'studiobinder_does_not_publish_the_sbx_layout')),
           icon_key="exp_sbx")
        mi(exp, "exp_sched", S('UI_TEXT', 'open_scheduling_format_xml'),
           lambda e: self.export_as(S('UI_TEXT', 'open_scheduling_format'), ".xml", lambda: sx.to_open_scheduling_xml(self.get_elements(), self.meta),
                                    suffix=" (schedule)",
                                    note="The scene list is written with each scene's number, INT/EXT, location, time of day, length in "
                                         "eighths, characters and description. Cast, props and other elements are not guessed."),
           icon_key="exp_sched", help=S('UI_TEXT', 'scene_breakdown_for_scheduling_programs'))
        for _k, _ext, _fn in (("exp_post_pdf", ".pdf", spost.to_post_pdf), ("exp_post_txt", ".txt", spost.to_post_txt), ("exp_post_csv", ".csv", spost.to_post_csv),
                              ("exp_post_srt", ".srt", spost.to_post_srt)):
            _lab = strings.MENU_ITEMS[_k]["label"]
            mi(exp, _k, _lab, (lambda e, f=_fn, x=_ext, l=_lab: self.on_export_post(l, x, f)))
        mi(exp, "exp_fadein", S('UI_TEXT', 'fade_in_fadein'),
           lambda e: self.export_as(S('UI_TEXT', 'fade_in_2'), ".fadein", lambda: sx.to_fadein(self.get_elements(), self.meta)),
           icon_key="exp_fadein")
        sub(m, exp, "E&xport", "export")
        shr = wx.Menu()
        for key, label, kind, icn, hlp in (
                ("share_pdf", S('UI_TEXT', 'email_as_pdf'), "pdf", "pdf", S('UI_TEXT', 'make_a_pdf_and_start_an_email')),
                ("share_docx", S('UI_TEXT', 'email_as_word_docx'), "docx", "exp_docx", S('UI_TEXT', 'make_a_word_file_and_start_an')),
                ("share_fdx", S('UI_TEXT', 'email_as_final_draft_fdx'), "fdx", "finaldraft", S('UI_TEXT', 'make_a_final_draft_file_and_start')),
                ("share_fountain", S('UI_TEXT', 'email_as_fountain_fountain'), "fountain", "fountain", S('UI_TEXT', 'make_a_fountain_file_and_start_an')),
                ("share_kwx", S('UI_TEXT', 'email_as_kinowright_script_kwx'), "kwx", "share_kwx", S('UI_TEXT', 'send_the_editable_kinowright_file_so_a'))):
            mi(shr, key, label, (lambda e, k=kind: self.share_script(k)), icon_key=icn, help=hlp)
        shr.AppendSeparator()
        mi(shr, "share_copy_text", S('UI_TEXT', 'copy_script_as_text'), self.on_copy_script_text, icon_key="copy_text",
           help=S('UI_TEXT', 'copy_the_whole_script_as_plain_text'))
        mi(shr, "share_show_folder", S('UI_TEXT', 'show_script_file_in_folder'), self.on_show_in_folder, icon_key="show_folder",
           help=S('UI_TEXT', 'open_the_folder_that_holds_this_script'))
        sub(m, shr, "S&hare", "share")
        mi(m, "merge_copy", S('UI_TEXT', 'compare_merge_with_another_copy'), self.on_compare_merge, "", "compare",
           help=S('UI_TEXT', 'compare_this_script_with_a_collaborator_s'))
        mi(m, "export_ro", S('UI_TEXT', 'export_as_read_only_kwx'), self.on_export_readonly, "", "export_ro",
           S('UI_TEXT', 'make_a_locked_script_that_others_can'))
        mi(m, "print", S('UI_TEXT', 'print_preview'), self.on_print, "Ctrl+P", "print", S('UI_TEXT', 'open_a_pdf_in_your_viewer_to'))
        m.AppendSeparator()
        mi(m, "pdf_props", S('UI_TEXT', 'pdf_properties'), self.on_pdf_props, "", "pdf")
        mi(m, "protect", S('UI_TEXT', 'password_protect_script'), self.on_protect_file, "", "protect",
           S('UI_TEXT', 'encrypt_this_script_file_with_a_password'))
        m.AppendSeparator()
        mi(m, "exit", "E&xit", lambda e: self.Close(), "Ctrl+Q", "exit", wid=wx.ID_EXIT)
        mb.Append(m, T("&File"))

        m = wx.Menu()
        mi(m, "undo", S('UI_TEXT', 'undo_2'), lambda e: self.do_undo(), "Ctrl+Z", "undo")
        mi(m, "redo", S('UI_TEXT', 'redo_2'), lambda e: self.do_redo(), "Ctrl+Y", "redo")
        m.AppendSeparator()
        mi(m, "cut", "Cu&t", lambda e: self.cur.cut(), "Ctrl+X", "cut")
        mi(m, "copy", S('UI_TEXT', 'copy'), lambda e: self.cur.copy(), "Ctrl+C", "copy")
        mi(m, "paste", S('UI_TEXT', 'paste'), lambda e: self.cur.paste(), "Ctrl+V", "paste")
        mi(m, "select_all", S('UI_TEXT', 'select_all'), lambda e: self.cur.select_all(), "Ctrl+A", "select_all")
        m.AppendSeparator()
        mi(m, "find", S('UI_TEXT', 'find'), lambda e: self.open_find(False), "Ctrl+F", "find")
        mi(m, "replace", S('UI_TEXT', 'replace_2'), lambda e: self.open_find(True), "Ctrl+H", "replace")
        mi(m, "find_prev", S('UI_TEXT', 'find_previous'), lambda e: self.do_find(False), "Shift+F3", "find_prev")
        mi(m, "find_next", S('UI_TEXT', 'find_next'), lambda e: self.do_find(True), "F3", "find_next")
        mi(m, "find_kind", S('UI_TEXT', 'find_in_element_type'), self.on_find_kind, "", "find",
           help=S('UI_TEXT', 'limit_find_and_replace_to_one_kind'))
        mi(m, "goto", S('UI_TEXT', 'go_to_page_scene'), self.on_goto, "Ctrl+G", "goto", help=S('UI_TEXT', 'jump_to_a_page_scene_number_or'))
        mi(m, "empty_finder", S('UI_TEXT', 'find_empty_elements'), lambda e: self.on_empty_finder(), "Ctrl+Alt+E", "empty_finder",
           help=S('UI_TEXT', 'step_through_blank_paragraphs_in_the_script'))
        mi(m, "format_assist", S('UI_TEXT', 'format_assistant_2'), self.on_format_assistant, "", "format_assist",
           help="Look for formatting slips (missing INT./EXT., cues with no dialogue, name typos, extra spaces ...) and fix them")
        m.AppendSeparator()
        cm = wx.Menu()
        for key, label in (("upper", S('UI_TEXT', 'uppercase')), ("lower", S('UI_TEXT', 'lowercase')),
                           ("title", S('UI_TEXT', 'title_case')), ("toggle", S('UI_TEXT', 'toggle_case'))):
            mi(cm, "case:" + key, label, (lambda e, key=key: self.on_change_case(key)))
        sub(m, cm, S('UI_TEXT', 'change_case_2'), None)
        ins = wx.Menu()
        mi(ins, "ins_date", S('UI_TEXT', 'date'), self.on_insert_date, help=S('UI_TEXT', 'put_today_s_date_in_the_script'))
        mi(ins, "ins_time", S('UI_TEXT', 'time'), self.on_insert_time, help=S('UI_TEXT', 'put_the_time_in_the_script_at'))
        mi(ins, "ins_datetime", S('UI_TEXT', 'date_and_time'), self.on_insert_datetime)
        ins.AppendSeparator()
        mi(ins, "ins_symbols", S('UI_TEXT', 'special_characters'), self.on_insert_symbols,
           help=S('UI_TEXT', 'accented_letters_dashes_quotes_currency_and_othe'))
        mi(ins, "name_gen", S('UI_TEXT', 'character_name_generator'), self.on_name_generator, "", "name_gen",
           help=S('UI_TEXT', 'made_up_names_from_many_backgrounds_that'))
        sub(m, ins, S('UI_TEXT', 'insert'), None)
        m.AppendSeparator()
        mi(m, "spell_check", S('UI_TEXT', 'check_spelling'), lambda e: self.on_check_spelling(), "F9", "spell_check",
           help=S('UI_TEXT', 'step_through_the_misspelled_words_in_the'))
        self.spell_item = mi(m, "spell_live", S('UI_TEXT', 'spell_check_as_you_type'), self.on_toggle_spell, kind=wx.ITEM_CHECK,
                             help=S('UI_TEXT', 'red_wavy_lines_under_misspelled_words'))
        self.spell_item.Check(self.spell_on)
        self.autocap_item = mi(m, "autocap", S('UI_TEXT', 'auto_capitalize_sentences'), self.on_toggle_autocap, kind=wx.ITEM_CHECK,
                               help=S('UI_TEXT', 'capitalize_the_first_letter_of_each_line'))
        self.autocap_item.Check(self.autocap_on)
        self.smartq_item = mi(m, "smartquotes", S('UI_TEXT', 'smart_quotes'), self.on_toggle_smartq, kind=wx.ITEM_CHECK,
                              help=S('UI_TEXT', 'turn_straight_and_into_curly_quotes_as'))
        self.smartq_item.Check(self.smartq_on)
        sm = wx.Menu()
        self.spell_menu = sm
        self.spell_lang_items = {}
        for name in sorted(self.speller.dicts):
            it = mi(sm, "splang:" + name, name, (lambda e, n=name: self.on_spell_lang(n)), kind=wx.ITEM_CHECK)
            it.Check(name == self.speller.current)
            self.spell_lang_items[name] = it
        if self.spell_lang_items:
            sm.AppendSeparator()
        mi(sm, "spell_pick", S('UI_TEXT', 'choose_dictionary_file_dic'), lambda e: self.on_spell_pick())
        sub(m, sm, S('UI_TEXT', 'spelling_language'), None)
        m.AppendSeparator()
        self.autosave_item = mi(m, "autosave", S('UI_TEXT', 'autosave'), self.on_toggle_autosave, kind=wx.ITEM_CHECK)
        self.autosave_item.Check(self.autosave_on)
        mi(m, "autosave_options", S('UI_TEXT', 'autosave_options'), self.on_autosave_options)
        self.autosave_timer_item = mi(m, "autosave_timer", S('UI_TEXT', 'show_autosave_timer_in_status_bar'),
                                      self.on_toggle_autosave_timer, kind=wx.ITEM_CHECK)
        self.autosave_timer_item.Check("autosave" in self._status_keys)
        self.suggest_item = mi(m, "suggest", S('UI_TEXT', 'auto_suggest_lists_scene_headings_names_shots'), self.on_toggle_suggest, kind=wx.ITEM_CHECK)
        self.suggest_item.Check(self.suggest_on)
        self.suggest_names_item = mi(m, "suggest_names", S('UI_TEXT', 'suggest_names_in_action_lines'),
                                     self.on_toggle_suggest_names, kind=wx.ITEM_CHECK)
        self.suggest_names_item.Check(self.suggest_names)
        mi(m, "suggest_lists", S('UI_TEXT', 'customize_auto_suggest_lists'), self.on_suggest_lists,
           help=S('UI_TEXT', 'edit_the_suggestion_lists_scene_intros_times'))
        mb.Append(m, T("&Edit"))

        m = wx.Menu()
        self.nav_item = mi(m, "navigator", S('UI_TEXT', 'scene_navigator'), self.on_toggle_nav, "F4", kind=wx.ITEM_CHECK)
        self.nav_item.Check(self.show_nav)
        self.ruler_item = mi(m, "ruler", S('UI_TEXT', 'show_ruler'), self.on_toggle_ruler, kind=wx.ITEM_CHECK)
        self.ruler_item.Check(self.ruler_on)
        self.timeline_item = mi(m, "show_timeline", S('UI_TEXT', 'show_timeline'), self.on_toggle_timeline, kind=wx.ITEM_CHECK)
        self.timeline_item.Check(self.timeline_on)
        self.docwin_item = mi(m, "floating_docwin", S('UI_TEXT', 'floating_document_window'), self.on_toggle_docwin,
                              kind=wx.ITEM_CHECK)
        self.docwin_item.Check(self.workspace.mode != DocWorkspace.MAX)
        self.toolbar_item = mi(m, "show_toolbar", S('UI_TEXT', 'show_toolbar'), lambda e: self.on_toggle_bar("toolbar"),
                               kind=wx.ITEM_CHECK)
        self.classic_toolbar_item = mi(m, "classic_toolbar", "Classic Toolbar", self.on_toggle_classic_toolbar,
                                       kind=wx.ITEM_CHECK,
                                       help="Use a customizable toolbar instead of the ribbon")
        self.customize_toolbar_item = mi(m, "customize_toolbar", S('UI_TEXT', 'customize_toolbar_2'), self.on_customize_toolbar,
                                         help=S('UI_TEXT', 'choose_the_toolbar_buttons_and_separators_and'))
        self._sync_toolbar_style_items()
        self._load_elembar_prefs()
        em = wx.Menu()
        self.elembar_item = mi(em, "show_elembar", S('UI_TEXT', 'show_element_bar'), lambda e: self.set_elembar(show=not self.show_elembar),
                               kind=wx.ITEM_CHECK, help=S('UI_TEXT', 'show_a_bar_of_element_types_click'))
        self.elembar_item.Check(self.show_elembar)
        em.AppendSeparator()
        self.elembar_pos_items = {}
        for pos, label in (("top", S('UI_TEXT', 'move_to_top')), ("left", S('UI_TEXT', 'move_to_left')), ("right", S('UI_TEXT', 'move_to_right')),
                           ("bottom", S('UI_TEXT', 'move_to_bottom'))):
            it = mi(em, "elembar_" + pos, label, lambda e, p=pos: self.set_elembar(pos=p), kind=wx.ITEM_RADIO)
            it.Check(self.elembar_pos == pos)
            self.elembar_pos_items[pos] = it
        em.AppendSeparator()
        mi(em, "customize_elembar", S('UI_TEXT', 'customize_element_bar'), self.on_customize_elembar)
        sub(m, em, S('UI_TEXT', 'element_bar'))
        self.tabbar_item = mi(m, "show_tabbar", S('UI_TEXT', 'show_document_tabs'), lambda e: self.on_toggle_bar("tabbar"),
                              kind=wx.ITEM_CHECK)
        self.statusbar_item = mi(m, "show_statusbar", S('UI_TEXT', 'show_status_bar'), lambda e: self.on_toggle_bar("statusbar"),
                                 kind=wx.ITEM_CHECK)
        mi(m, "cust_status", S('UI_TEXT', 'customize_status_bar'), lambda e: self.on_customize(0),
           help=S('UI_TEXT', 'choose_what_the_status_bar_shows_in'))
        mi(m, "cust_layout", S('UI_TEXT', 'customize_layout'), lambda e: self.on_customize(1),
           help=S('UI_TEXT', 'show_or_hide_parts_of_the_window'))
        m.AppendSeparator()
        vm_menu = wx.Menu()
        self.view_mode_items = {}
        for key, label, hint in VIEW_MODES:
            it = mi(vm_menu, "view:" + key, label, (lambda e, key=key: self.on_view_mode(key)),
                    icon_key="view_" + key, help=hint, kind=wx.ITEM_RADIO)
            it.Check(key == self.view_mode_pref)
            self.view_mode_items[key] = it
        sub(m, vm_menu, S('UI_TEXT', 'page_view_2'), "view_page")
        m.AppendSeparator()
        mi(m, "zoom_in", S('UI_TEXT', 'zoom_in_2'), lambda e: self.set_zoom(self.view.zoom + 0.1), "Ctrl+=", "zoom_in")
        mi(m, "zoom_out", S('UI_TEXT', 'zoom_out_2'), lambda e: self.set_zoom(self.view.zoom - 0.1), "Ctrl+-", "zoom_out")
        mi(m, "zoom_reset", S('UI_TEXT', 'reset_zoom'), lambda e: self.set_zoom(1.0), "Ctrl+0")
        self.zoomfit_item = mi(m, "zoom_fit", S('UI_TEXT', 'zoom_to_fit'), self.on_toggle_zoom_fit, "Ctrl+Shift+0",
                               help=S('UI_TEXT', 'resize_the_page_to_the_window_width'),
                               kind=wx.ITEM_CHECK)
        self.zoomfit_item.Check(self.zoom_fit_pref)
        m.AppendSeparator()
        self.typewriter_item = mi(m, "typewriter", S('UI_TEXT', 'typewriter_scrolling'), self.on_toggle_typewriter,
                                  help=S('UI_TEXT', 'keep_the_line_you_are_typing_in'), kind=wx.ITEM_CHECK)
        self.typewriter_item.Check(self.typewriter_pref)
        m.AppendSeparator()
        mi(m, "tune_caret", S('UI_TEXT', 'tune_in_to_character_at_cursor'), lambda e: self.on_tune_caret(),
           help=S('UI_TEXT', 'highlight_the_name_and_every_speech_of'))
        mi(m, "tune_pick", S('UI_TEXT', 'tune_in_to_character'), lambda e: self.on_tune_pick(),
           help=S('UI_TEXT', 'choose_a_character_to_highlight_temporary_never'))
        mi(m, "tune_out", S('UI_TEXT', 'tune_out_clear_character_highlight'), lambda e: self.tune_out())
        m.AppendSeparator()
        mi(m, "fullscreen", S('UI_TEXT', 'full_screen_2'), lambda e: self.toggle_fullscreen(), "F11", "fullscreen")
        mb.Append(m, T("&View"))

        m = wx.Menu()
        sub(m, self.format_menu, S('UI_TEXT', 'script_type_2'))
        m.AppendSeparator()
        self.element_menu = wx.Menu()
        self._element_item_ids = []
        self._element_items = {}
        self._kinds_shown = []
        sub(m, self.element_menu, S('UI_TEXT', 'element_types'))
        m.AppendSeparator()
        am = wx.Menu()
        for key, label, acc in (("left", S('UI_TEXT', 'left_2'), "Ctrl+Shift+L"), ("center", S('UI_TEXT', 'center_2'), "Ctrl+Shift+E"),
                                ("right", S('UI_TEXT', 'right_2'), "Ctrl+Shift+R"), ("justify", S('UI_TEXT', 'justify_2'), "Ctrl+Shift+J")):
            mi(am, "align:" + key, label, (lambda e, key=key: self.view.set_align(key)), acc, "align_" + key,
               S('UI_TEXT', 'align_the_text_inside_the_indents_of'))
        am.AppendSeparator()
        mi(am, "align:default", S('UI_TEXT', 'default_for_element_type'), lambda e: self.view.set_align(None), "", None,
           S('UI_TEXT', 'use_the_alignment_of_the_element_type'))
        m.AppendSubMenu(am, T("&Alignment"))
        m.AppendSeparator()
        self.dual_item = mi(m, "dual", S('UI_TEXT', 'dual_dialogue_2'), lambda e: self.view.toggle_dual(), "Ctrl+Shift+D", "dual",
                            help=S('UI_TEXT', 'show_this_dialogue_block_side_by_side'),
                            kind=wx.ITEM_CHECK)
        mi(m, "reply", S('UI_TEXT', 'reply_2'), lambda e: self.view.reply(), "Ctrl+Shift+Y",
           help=S('UI_TEXT', 'start_the_other_speaker_s_next_line'))
        m.AppendSeparator()
        mi(m, "bold", S('UI_TEXT', 'bold'), lambda e: self.view.apply_char("bold"), "Ctrl+B", "bold")
        mi(m, "italic", S('UI_TEXT', 'italic'), lambda e: self.view.apply_char("italic"), "Ctrl+I", "italic")
        mi(m, "underline", S('UI_TEXT', 'underline'), lambda e: self.view.apply_char("underline"), "Ctrl+U", "underline")
        mi(m, "strike", S('UI_TEXT', 'strikethrough'), lambda e: self.view.apply_char("strike"), "Ctrl+Shift+X", "strike")
        m.AppendSeparator()
        it = m.AppendSubMenu(self.make_color_menu("fg"), T("Text &Color"))
        it.SetBitmap(color_tool_icon("fg", None, MENU_ICON))
        it = m.AppendSubMenu(self.make_color_menu("bg"), T("&Highlight"))
        it.SetBitmap(color_tool_icon("bg", None, MENU_ICON))
        m.AppendSeparator()
        mi(m, "script_font", S('UI_TEXT', 'script_font_2'), self.on_script_font, "", "script_font",
           S('UI_TEXT', 'choose_the_font_of_this_script_from'))
        mb.Append(m, T("F&ormat"))

        m = wx.Menu()
        self.title_item = mi(m, "title_page", S('UI_TEXT', 'title_page_2'), self.on_title_page, "Ctrl+Shift+T", None,
                             help=S('UI_TEXT', 'edit_the_title_page_where_it_prints'), kind=wx.ITEM_CHECK)
        mi(m, "title_setup", S('UI_TEXT', 'title_page_setup'), self.on_title_setup, "", "title_setup",
           S('UI_TEXT', 'feature_or_tv_series_title_page_season'))
        m.AppendSeparator()
        mi(m, "image_insert", S('UI_TEXT', 'insert_image_2'), self.on_insert_image, "", "image_insert",
           S('UI_TEXT', 'put_a_picture_on_the_script_page'))
        mi(m, "image_size", S('UI_TEXT', 'image_size'), self.on_image_size, "", "image_size",
           S('UI_TEXT', 'change_the_width_of_the_picture_at'))
        m.AppendSeparator()
        mi(m, "hdr_edit", S('UI_TEXT', 'page_header'), lambda e: self.on_edit_margin("header"), "", "header",
           S('UI_TEXT', 'text_printed_at_the_top_of_every'))
        mi(m, "ftr_edit", S('UI_TEXT', 'page_footer'), lambda e: self.on_edit_margin("footer"), "", "footer",
           S('UI_TEXT', 'text_printed_at_the_bottom_of_every'))
        m.AppendSeparator()
        mi(m, "page_setup", S('UI_TEXT', 'page_size_and_numbers'), self.on_page_setup, "", "page_setup",
           S('UI_TEXT', 'us_letter_us_legal_a4_or_your'))
        mi(m, "watermark", S('UI_TEXT', 'watermark_2'), self.on_watermark, "", "watermark",
           S('UI_TEXT', 'text_printed_across_every_page_of_the'))
        self.pbreak_item = mi(m, "pbreak", S('UI_TEXT', 'page_break_before'), lambda e: self.view.toggle_pbreak(), "", None,
                              S('UI_TEXT', 'the_paragraph_at_the_caret_always_starts'), kind=wx.ITEM_CHECK)
        m.AppendSeparator()
        mi(m, "more_contd", S('UI_TEXT', 'more_cont_d_2'), self.on_more_contd, "", "more",
           S('UI_TEXT', 'dialogue_and_scenes_that_go_on_over'))
        m.AppendSeparator()
        mi(m, "scene_up", S('UI_TEXT', 'move_scene_up'), lambda e: self.move_scene(-1), "Alt+Up", "scene_up")
        mi(m, "scene_down", S('UI_TEXT', 'move_scene_down'), lambda e: self.move_scene(1), "Alt+Down", "scene_down")
        mi(m, "scene_select", S('UI_TEXT', 'select_scene_2'), lambda e: self.on_scene_op("select"), icon_key="scene_select")
        mi(m, "scene_dup", S('UI_TEXT', 'duplicate_scene_2'), lambda e: self.on_scene_op("duplicate"), icon_key="scene_dup")
        mi(m, "scene_del", S('UI_TEXT', 'delete_scene_3'), lambda e: self.on_scene_op("delete"), icon_key="scene_del")
        mi(m, "subscene_add", S('UI_TEXT', 'add_sub_scene'), lambda e: self.on_add_subscene(), "", "subscene_add",
           S('UI_TEXT', 'add_a_sub_scene_under_the_scene'))
        self.subscene_item = mi(m, "subscene_toggle", S('UI_TEXT', 'scene_is_a_sub_scene'), lambda e: self.on_toggle_subscene(), "", None,
                                S('UI_TEXT', 'make_the_scene_at_the_caret_a'),
                                kind=wx.ITEM_CHECK)
        mb.Append(m, T("&Document"))

        m = wx.Menu()
        am2 = wx.Menu()
        mi(am2, "alt_add", S('UI_TEXT', 'add_alternate_keep_this_wording_as_a'), self.on_alt_add, "", "dual",
           help=S('UI_TEXT', 'keep_the_paragraph_as_it_is_as'))
        mi(am2, "alt_manage", S('UI_TEXT', 'manage_alternates'), self.on_alt_manage, "", "note_list",
           help=S('UI_TEXT', 'see_every_paragraph_with_alternate_takes_and'))
        am2.AppendSeparator()
        mi(am2, "alt_next", S('UI_TEXT', 'next_alternate'), self.on_alt_cycle, "", "note_next")
        mi(am2, "alt_prev", S('UI_TEXT', 'previous_alternate'), self.on_alt_prev, "", "note_prev")
        mi(am2, "alt_drop", S('UI_TEXT', 'delete_this_take'), self.on_alt_drop, "", "note_del")
        mi(am2, "alt_clear", S('UI_TEXT', 'discard_all_other_takes'), self.on_alt_clear)
        sub(m, am2, S('UI_TEXT', 'alternate_dialogue'), None)
        m.AppendSeparator()
        mi(m, "note_edit", S('UI_TEXT', 'add_edit_script_note'), lambda e: self.edit_note(), "Ctrl+Shift+M", "note_edit",
           S('UI_TEXT', 'a_private_note_on_the_paragraph_at'))
        mi(m, "note_del", S('UI_TEXT', 'delete_script_note'), lambda e: self.delete_note(), "", "note_del",
           S('UI_TEXT', 'remove_the_note_on_the_paragraph_at'))
        m.AppendSeparator()
        mi(m, "note_next", S('UI_TEXT', 'next_note'), lambda e: self.goto_note(1), "F7", "note_next")
        mi(m, "note_prev", S('UI_TEXT', 'previous_note'), lambda e: self.goto_note(-1), "Shift+F7", "note_prev")
        mi(m, "note_list", S('UI_TEXT', 'script_notes_list'), lambda e: self.show_notes_list(), "Ctrl+Shift+F7", "note_list",
           S('UI_TEXT', 'every_script_note_in_one_list'))
        self.note_marks_item = mi(m, "note_marks", S('UI_TEXT', 'show_note_markers_on_the_page'), self.on_toggle_note_marks,
                                  kind=wx.ITEM_CHECK, help=S('UI_TEXT', 'yellow_tags_in_the_right_margin_they'))
        self.note_marks_item.Check(self.note_marks)
        m.AppendSeparator()
        mi(m, "cards_show", S('UI_TEXT', 'index_cards_3'), lambda e: self.show_cards(), "F6", "cards_show",
           S('UI_TEXT', 'one_card_per_scene_summaries_colour_labels'))
        mi(m, "scene_syn", S('UI_TEXT', 'scene_synopsis_2'), lambda e: self.edit_synopsis(), "", "scene_syn",
           S('UI_TEXT', 'the_short_summary_of_the_scene_at'))
        mi(m, "beat_board", S('UI_TEXT', 'story_wall_2'), self.on_beat_board, "", "cards_show",
           help=S('UI_TEXT', 'free_form_board_of_your_scenes_and'))
        mi(m, "story_map", S('UI_TEXT', 'act_map_2'), self.on_story_map, "", "cards_show",
           help=S('UI_TEXT', 'every_scene_as_a_block_as_wide'))
        mi(m, "cards_pdf", S('UI_TEXT', 'print_index_cards_pdf'), lambda e: self.export_cards_pdf(), "", "pdf",
           S('UI_TEXT', 'six_4_x_3_inch_cards_to'))
        mb.Append(m, T("&Notes"))

        m = wx.Menu()
        nm = wx.Menu()
        for mode, label in (("off", S('UI_TEXT', 'off')), ("both", S('UI_TEXT', 'both_sides')), ("left", S('UI_TEXT', 'left_margin_only')),
                            ("right", S('UI_TEXT', 'right_margin_only'))):
            self.num_items[mode] = mi(nm, "num:" + mode, label,
                                      (lambda e, mode=mode: self.set_number_mode(mode)), kind=wx.ITEM_RADIO)
        sub(m, nm, S('UI_TEXT', 'scene_numbers'), "scene_numbers")
        lm = wx.Menu()
        self.lock_scenes_item = mi(lm, "lock_scenes", S('UI_TEXT', 'lock_scene_numbers'), self.on_toggle_lock_scenes,
                                   icon_key="lock_scenes", dot=True, kind=wx.ITEM_CHECK,
                                   help=S('UI_TEXT', 'scenes_keep_their_numbers_a_new_scene'))
        self.lock_pages_item = mi(lm, "lock_pages", S('UI_TEXT', 'lock_pages_2'), self.on_toggle_lock_pages, icon_key="lock_pages", dot=True,
                                  kind=wx.ITEM_CHECK,
                                  help=S('UI_TEXT', 'pages_keep_their_breaks_and_numbers_extra'))
        lm.AppendSeparator()
        mi(lm, "relock_pages", S('UI_TEXT', 're_lock_pages_make_12a_12b_permanent'), self.on_relock_pages,
           icon_key="relock_pages", help=S('UI_TEXT', 'pin_the_page_breaks_as_they_are'))
        sub(m, lm, S('UI_TEXT', 'locking'), "scene_numbers")
        om = wx.Menu()
        mi(om, "omit_scene", S('UI_TEXT', 'omit_restore_scene_2'), self.on_toggle_omit, "Ctrl+Shift+O", "omit",
           help=S('UI_TEXT', 'omit_the_scene_s_at_the_caret'))
        mi(om, "restore_all", S('UI_TEXT', 'restore_all_omitted_scenes_2'), self.on_restore_all_omitted, "", "restore")
        om.AppendSeparator()
        self.thru_item = mi(om, "omit_thru", S('UI_TEXT', 'combine_omitted_scenes_thru'), self.on_toggle_thru,
                            kind=wx.ITEM_CHECK,
                            help=S('UI_TEXT', 'show_consecutive_omitted_scenes_as_one_scenes'))
        self.thru_item.Check(True)
        sub(m, om, S('UI_TEXT', 'omitted_scenes'), "omit")
        m.AppendSeparator()
        rm = wx.Menu()
        self.rev_item = mi(rm, "revision", S('UI_TEXT', 'start_stop_revisions'), self.on_toggle_revision, "Ctrl+R", "revision", kind=wx.ITEM_CHECK)
        mi(rm, "rev_lock", S('UI_TEXT', 'lock_revision_start_next'), self.on_rev_lock, "Ctrl+Shift+K", "rev_lock")
        rm.AppendSeparator()
        mi(rm, "rev_color", S('UI_TEXT', 'revision_colour'), self.on_rev_color, "", "rev_color")
        mi(rm, "rev_mark", S('UI_TEXT', 'mark_selection_as_revised'), self.on_rev_mark, "", "rev_mark")
        mi(rm, "rev_unmark", S('UI_TEXT', 'unmark_selection_as_revised'), self.on_rev_unmark, "", "rev_unmark")
        mi(rm, "rev_clear", S('UI_TEXT', 'clear_all_revision_marks'), self.on_rev_clear, "", "rev_clear")
        sub(m, rm, S('UI_TEXT', 'revisions_2'), "revision")
        m.AppendSeparator()
        tg = wx.Menu()
        self.tag_mode_item = mi(tg, "tag_mode", S('UI_TEXT', 'tag_mode_2'), self.on_toggle_tag_mode, "Ctrl+Shift+G", "tag_mode",
                                S('UI_TEXT', 'pick_a_tag_then_select_words_or'),
                                kind=wx.ITEM_CHECK)
        mi(tg, "tag_sel", S('UI_TEXT', 'tag_selection'), self.on_tag_selection, "Ctrl+Alt+T", "tag_sel",
           S('UI_TEXT', 'tag_the_selected_words_a_prop_a'))
        mi(tg, "tag_untag", S('UI_TEXT', 'remove_tag_2'), self.on_untag, "", "tag_untag",
           S('UI_TEXT', 'remove_the_tag_from_the_selected_words'))
        tg.AppendSeparator()
        mi(tg, "tag_next", S('UI_TEXT', 'next_tag_2'), lambda e: self.on_goto_tag(1), "", "tag_next")
        mi(tg, "tag_prev", S('UI_TEXT', 'previous_tag'), lambda e: self.on_goto_tag(-1), "", "tag_prev")
        self.tag_show_item = mi(tg, "tag_show", S('UI_TEXT', 'show_tags_in_the_script'), self.on_toggle_tags_shown,
                                icon_key="tag_show", kind=wx.ITEM_CHECK, help=S('UI_TEXT', 'colour_the_tagged_words_on_the_page'))
        self.tag_show_item.Check(bool((self.meta.get("tags") or {}).get("show", True)))
        tg.AppendSeparator()
        mi(tg, "tag_mgr", S('UI_TEXT', 'tag_manager'), self.on_tag_manager, "", "tag_mgr",
           S('UI_TEXT', 'categories_and_tags_add_rename_recolour_merge'))
        mi(tg, "tag_report", S('UI_TEXT', 'tag_report'), lambda e: self.show_report("tags", S('UI_TEXT', 'tag_report_2')), "", "tag_report",
           S('UI_TEXT', 'every_tag_by_category_and_by_scene'))
        sub(m, tg, S('UI_TEXT', 'tags'), "tag_mode")
        rp = wx.Menu()
        for key, label in (("cast", "Cast List"), ("sets", S('UI_TEXT', 'set_list_int_ext')),
                           ("daynight", S('UI_TEXT', 'day_night_breakdown')), ("scenelist", S('UI_TEXT', 'scene_list')),
                           ("stats", S('UI_TEXT', 'script_statistics')), ("characters", S('UI_TEXT', 'character_report')),
                           ("scenes", S('UI_TEXT', 'scene_report')), ("locations", S('UI_TEXT', 'location_report')),
                           ("notes", S('UI_TEXT', 'script_notes_report')), ("cards", S('UI_TEXT', 'index_card_report')),
                           ("tags", S('UI_TEXT', 'tag_report_2')), ("dialogue", S('UI_TEXT', 'dialogue_by_character')),
                           ("revisions", S('UI_TEXT', 'revision_report'))):
            mi(rp, "rep:" + key, label, (lambda e, key=key, label=label: self.show_report(key, label)),
               icon_key="rep_" + key)
        rp.AppendSeparator()
        mi(rp, "rep_export", S('UI_TEXT', 'export_reports_as_pdf'), self.on_export_reports, "", "pdf",
           S('UI_TEXT', 'cast_list_set_list_day_night_breakdown'))
        sub(m, rp, "Re&ports", "report")
        mi(m, "timestamps", S('POST_TEXT', 'ts_title') + "...", self.on_timestamps, "", "timestamps",
           help="Add or edit the timing (start timecode and length) of every cue in one place")
        m.AppendSeparator()
        mi(m, "tr_start", S('UI_TEXT', 'table_read_start_stop'), lambda e: self.on_table_read(), "F8", "tr_start",
           help=S('UI_TEXT', 'have_the_script_read_aloud_a_different'))
        mi(m, "tr_begin", S('UI_TEXT', 'table_read_from_beginning'), lambda e: self.on_table_read(from_start=True), icon_key="tr_begin")
        mi(m, "tr_opts", S('UI_TEXT', 'table_read_options'), lambda e: self.on_table_read_options(), icon_key="tr_opts")
        mb.Append(m, T("&Production"))

        m = wx.Menu()
        mi(m, "shortcuts", S('UI_TEXT', 'keyboard_shortcuts'), self.on_shortcuts, "F1", "help")
        mi(m, "homepage", S('UI_TEXT', 'homepage'), self.on_open_homepage, "", "homepage", help=S('UI_TEXT', 'open_the_homepage_for_kinowright'))
        mi(m, "dictionaries", S('UI_TEXT', 'download_spellcheck_dictionaries'), self.on_open_dictionaries, "", "dictionaries", help=S('UI_TEXT', 'open_a_github_repo_with_dictionaries_for'))
        mi(m, "update", S('UI_TEXT', 'check_for_updates'), self.on_open_updates, "", "updates", help=S('UI_TEXT', 'check_for_the_newest_version_of_kinowright'))
        mi(m, "about", S('UI_TEXT', 'about') + APP_NAME, self.on_about, "", "about", wid=wx.ID_ABOUT)
        mb.Append(m, T("&Help"))
        self._fill_format_menu()
        self._install_menubar(mb)

    def _tool_catalog(self):
        cat = {}

        def add(key, label, icon_key=None, kind="tool"):
            cat[key] = (label, icon_key or key, kind)
        for k, lbl in (("new", S('UI_TEXT', 'new_2')), ("open", S('UI_TEXT', 'open_2')), ("save", S('UI_TEXT', 'save_2'))):
            add(k, lbl)
        add("exp_pdf", S('UI_TEXT', 'export_pdf'), "pdf")
        add("print", S('UI_TEXT', 'print_preview_2'))
        for k, lbl in (("undo", S('UI_TEXT', 'undo')), ("redo", S('UI_TEXT', 'redo')), ("cut", S('UI_TEXT', 'cut')), ("copy", S('UI_TEXT', 'copy_2')), ("paste", "Paste"),
                       ("find", S('UI_TEXT', 'find_2')), ("replace", S('UI_TEXT', 'replace'))):
            add(k, lbl)
        add(TOOLBAR_CHOICE, S('UI_TEXT', 'element_type_drop_down'), None, "choice")
        add("dual", S('UI_TEXT', 'dual_dialogue'), kind="check")
        for key, label in (("left", S('UI_TEXT', 'align_left')), ("center", S('UI_TEXT', 'align_center')),
                           ("right", S('UI_TEXT', 'align_right')), ("justify", S('UI_TEXT', 'justify'))):
            add("align:" + key, label, "align_" + key, "radio")
        for k, lbl in (("bold", S('UI_TEXT', 'bold_2')), ("italic", S('UI_TEXT', 'italic_2')), ("underline", S('UI_TEXT', 'underline_2')), ("strike", S('UI_TEXT', 'strikethrough_2'))):
            add(k, lbl, kind="check")
        add("text_color", S('UI_TEXT', 'text_color'), None, "fg")
        add("highlight", S('UI_TEXT', 'highlight'), None, "bg")
        for k, lbl in (("scene_up", S('UI_TEXT', 'move_scene_up_2')), ("scene_down", S('UI_TEXT', 'move_scene_down_2')),
                       ("note_edit", S('UI_TEXT', 'add_edit_script_note_2')), ("note_prev", S('UI_TEXT', 'previous_note_2')),
                       ("note_next", S('UI_TEXT', 'next_note_2')), ("note_list", S('UI_TEXT', 'script_notes_list_2'))):
            add(k, lbl)
        for key, label, _hint in VIEW_MODES:
            add("view:" + key, label.replace("&", "") + (S('UI_TEXT', 'view_2') if key == "normal" else ""), "view_" + key, "radio")
        add("navigator", S('UI_TEXT', 'scene_navigator_2'), kind="check")
        add("revision", S('UI_TEXT', 'revision_mode'), kind="check")
        add("title_page", S('UI_TEXT', 'title_page'), kind="check")
        add("rep:stats", S('UI_TEXT', 'script_statistics'), "rep_stats")
        for k, lbl, ik in (("rev_lock", S('UI_TEXT', 'lock_revision_and_start_next'), "rev_lock"),
                           ("rev_color", S('UI_TEXT', 'revision_colour_2'), "rev_color"),
                           ("rev_mark", S('UI_TEXT', 'mark_selection_as_revised_2'), "rev_mark"),
                           ("rev_unmark", S('UI_TEXT', 'unmark_selection_as_revised_2'), "rev_unmark"),
                           ("rev_clear", S('UI_TEXT', 'clear_all_revision_marks_2'), "rev_clear"),
                           ("lock_scenes", S('UI_TEXT', 'lock_scene_numbers_2'), "lock_scenes"),
                           ("lock_pages", S('UI_TEXT', 'lock_pages'), "lock_pages"),
                           ("relock_pages", S('UI_TEXT', 're_lock_pages'), "relock_pages"),
                           ("omit_scene", S('UI_TEXT', 'omit_restore_scene_3'), "omit"),
                           ("restore_all", S('UI_TEXT', 'restore_all_omitted_scenes_4'), "restore"),
                           ("omit_thru", S('UI_TEXT', 'combine_omitted_scenes_thru_2'), "thru"),
                           ("tag_mode", S('UI_TEXT', 'tag_mode'), "tag_mode"),
                           ("tag_sel", S('UI_TEXT', 'tag_selection_2'), "tag_sel"),
                           ("tag_untag", S('UI_TEXT', 'remove_tag_3'), "tag_untag"),
                           ("tag_prev", S('UI_TEXT', 'previous_tag_2'), "tag_prev"),
                           ("tag_next", S('UI_TEXT', 'next_tag'), "tag_next"),
                           ("tag_mgr", S('UI_TEXT', 'tag_manager_2'), "tag_mgr"),
                           ("rep:cast", "Cast List", "rep_cast"),
                           ("rep:sets", S('UI_TEXT', 'set_list_int_ext'), "rep_sets"),
                           ("rep:daynight", S('UI_TEXT', 'day_night_breakdown'), "rep_daynight"),
                           ("rep:scenelist", S('UI_TEXT', 'scene_list'), "rep_scenelist"),
                           ("rep_export", S('UI_TEXT', 'export_reports_as_pdf_2'), "pdf"),
                           ("tr_start", S('UI_TEXT', 'table_read_start_stop_2'), "tr_start"),
                           ("tr_begin", S('UI_TEXT', 'table_read_from_beginning_2'), "tr_begin"),
                           ("tr_opts", S('UI_TEXT', 'table_read_options_2'), "tr_opts")):
            add(k, lbl, ik, "check" if k in ("lock_scenes", "lock_pages", "omit_thru") else "tool")
        for key, (label, ik, kind) in getattr(self, "menu_tools", {}).items():
            if key not in cat and key in self.ids and not key.startswith(("meta:", "el:")):
                cat[key] = (label, ik, kind)
        return {k: v for k, v in cat.items() if k in (TOOLBAR_CHOICE, "text_color", "highlight") or k in self.ids}

    def _toolbar_layout(self):
        try:
            v = json.loads(self.config.Read("ToolbarLayout", ""))
            if isinstance(v, list) and all(isinstance(k, str) for k in v):
                return v
        except Exception:
            pass
        return list(TOOLBAR_DEFAULT)

    def _fgbg_id(self, key):
        refs = self.__dict__.setdefault("_fgbg_refs", {})
        if key not in refs:
            refs[key] = wx.NewIdRef()
            self.ids[key] = int(refs[key])
        return self.ids[key]

    def _use_classic_toolbar(self):
        return RB is None or bool(getattr(self, "classic_toolbar", False))

    def _build_toolbar(self):
        if self._use_classic_toolbar():
            return self._build_toolbar_classic()
        dip = getattr(self, "FromDIP", lambda v: v)
        cat = self._tool_catalog()
        old = getattr(self, "kind_choice", None)
        self._kinds_shown = getattr(self, "_kinds_shown", None) or list(sc.format_elements())
        sel = old.GetSelection() if old is not None else 0
        bar = PPRibbon(self)
        self.tb = bar
        self.kind_choice = None
        placed = set()

        def build_panel(page, title, keys):
            keys = [k for k in keys if k in cat and k not in placed]
            if not keys:
                return
            panel = RB.RibbonPanel(page, wx.ID_ANY, title, wx.NullBitmap, wx.DefaultPosition, wx.DefaultSize,
                                   agwStyle=RB.RIBBON_PANEL_NO_AUTO_MINIMISE)
            has_choice = any(cat[k][2] == "choice" for k in keys)
            sizer = wx.BoxSizer(wx.HORIZONTAL) if has_choice else None
            bb = None
            for key in keys:
                placed.add(key)
                label, ik, kind = cat[key]
                if kind == "choice":
                    ch = wx.Choice(panel, choices=[sc.label(k) for k in self._kinds_shown], size=(dip(170), -1))
                    ch.SetSelection(sel if 0 <= sel < len(self._kinds_shown) else 0)
                    ch.SetToolTip(S('DIALOG_LABELS', 'current_element_type'))
                    self.kind_choice = ch
                    sizer.Add(ch, 0, wx.ALL | wx.ALIGN_CENTER_VERTICAL, dip(6))
                    bb = None
                    continue
                if bb is None:
                    bb = bar.new_toolbar(panel)
                    if sizer is not None:
                        sizer.Add(bb, 0, wx.ALL, dip(2))
                short = RIBBON_LABELS.get(key, label)
                if kind in ("fg", "bg"):
                    wid = self._fgbg_id(key)
                    big = color_tool_icon(kind, None, RIBBON_LARGE, True)
                    small = color_tool_icon(kind, None, RIBBON_SMALL, True)
                    bar.add_tool(bb, wid, big, small, short, help=label)
                else:
                    bar.add_tool(bb, self.ids[key], ribbon_icon(ik, RIBBON_LARGE), ribbon_icon(ik, RIBBON_SMALL), short, kind,
                                 key.split(":")[0] if kind == "radio" else None, label)
            if sizer is not None:
                panel.SetSizer(sizer)

        made = {}
        for page_title, panels in RIBBON_PAGES:
            if not any(k in cat for _t, ks in panels for k in ks):
                continue
            page = PPPage(bar, wx.ID_ANY, page_title)
            made[page_title] = page
            for title, keys in panels:
                build_panel(page, title, keys)
        if self.kind_choice is None:
            self.kind_choice = wx.Choice(self, choices=[sc.label(k) for k in self._kinds_shown])
            self.kind_choice.SetSelection(sel if 0 <= sel < len(self._kinds_shown) else 0)
            self.kind_choice.Hide()
        for key, on in (("navigator", bool(getattr(self, "show_nav", True))), ("view:" + self.view_mode_pref, True),
                        ("lock_scenes", bool(getattr(self, "meta", {}).get("scenes_locked"))),
                        ("lock_pages", bool(getattr(self, "meta", {}).get("pages_locked"))),
                        ("omit_thru", bool(sc.omit_thru(getattr(self, "meta", {}) or {}))),
                        ("tag_show", bool(((getattr(self, "meta", {}) or {}).get("tags") or {}).get("show", True)))):
            if key in self.ids:
                bar.ToggleTool(self.ids[key], on)
        bar.Realize()
        first = made.get(RIBBON_START_PAGE) or next(iter(made.values()), None)
        if first is not None:
            try:
                bar.SetActivePage(first)
            except Exception:
                pass

    def _build_toolbar_classic(self):
        dip = getattr(self, "FromDIP", lambda v: v)
        tb = WrapToolBar(self, dip(wx.Size(TB_ICON, TB_ICON)))
        self.tb = tb
        tb.on_context = self._toolbar_context_menu
        cat = self._tool_catalog()
        old = getattr(self, "kind_choice", None)
        self._kinds_shown = getattr(self, "_kinds_shown", None) or list(sc.format_elements())
        sel = old.GetSelection() if old is not None else 0

        def make_choice(parent):
            ch = wx.Choice(parent, choices=[sc.label(k) for k in self._kinds_shown], size=(dip(170), -1))
            ch.SetSelection(sel if 0 <= sel < len(self._kinds_shown) else 0)
            ch.SetToolTip(S('DIALOG_LABELS', 'current_element_type'))
            return ch

        used, fresh = set(), True
        self.kind_choice = None
        for key in self._toolbar_layout():
            if key == TOOLBAR_SEP:
                if not fresh:
                    tb.AddSeparator()
                    fresh = True
                continue
            if key not in cat or key in used:
                continue
            label, ik, kind = cat[key]
            used.add(key)
            if kind == "choice":
                self.kind_choice = make_choice(tb.current_group())
                tb.AddControl(self.kind_choice)
                fresh = False
                continue
            if kind in ("fg", "bg"):
                self._fgbg_id(key)
                tb.AddTool(self.ids[key], label, color_tool_icon(kind), shortHelp=label)
                fresh = False
                continue
            wid = self.ids[key]
            bmp = icon(ik, TB_ICON)
            if kind == "radio":
                tb.AddRadioTool(wid, label, bmp, shortHelp=label)
            elif kind == "check":
                tb.AddCheckTool(wid, label, bmp, shortHelp=label)
            else:
                tb.AddTool(wid, label, bmp, shortHelp=label)
            fresh = False
        if self.kind_choice is None:
            self.kind_choice = make_choice(self)
            self.kind_choice.Hide()
        meta = getattr(self, "meta", None) or {}
        for key, on in (("navigator", bool(getattr(self, "show_nav", True))), ("view:" + self.view_mode_pref, True),
                        ("lock_scenes", bool(meta.get("scenes_locked"))),
                        ("lock_pages", bool(meta.get("pages_locked"))),
                        ("omit_thru", bool(sc.omit_thru(meta))),
                        ("tag_show", bool((meta.get("tags") or {}).get("show", True)))):
            if key in used and key in self.ids:
                tb.ToggleTool(self.ids[key], on)
        tb.Realize()

    def _on_dpi_changed(self, evt):
        evt.Skip()
        wx.CallAfter(self._refresh_dpi)

    def _refresh_dpi(self):
        try:
            if not self.IsShown() or self.GetSizer() is None or getattr(self, "tb", None) is None:
                _ui_scale_cache.clear()
                _dpi_scale_cache.clear()
                _icon_cache.clear()
                return
            before = _ui_scale_cache[0] if _ui_scale_cache else None
            _ui_scale_cache.clear()
            _dpi_scale_cache.clear()
            _icon_cache.clear()
            now = ui_scale(self)
            if before is not None and abs(before - now) < 0.01 and not getattr(self, "_force_icon_rebuild", False):
                return
            self._force_icon_rebuild = False
            self.rebuild_toolbar()
        except RuntimeError:
            pass

    def rebuild_toolbar(self):
        old_tb, old_choice = self.tb, self.kind_choice
        hidden_old = old_choice.GetParent() is self
        self._build_toolbar()
        self.kind_choice.Bind(wx.EVT_CHOICE, self._on_kind_choice)
        self.GetSizer().Replace(old_tb, self.tb)
        old_tb.Destroy()
        if hidden_old:
            old_choice.Destroy()
        self.apply_theme_to(self.tb)
        self.apply_ribbon_theme()
        self._apply_bars()
        ids = self.ids
        for key, on in (("navigator", self.splitter.IsSplit()), ("revision", self.revision_mode),
                        ("title_page", self.title_mode), ("view:" + self.view_mode_pref, True)):
            if key in ids:
                self.tb.ToggleTool(ids[key], bool(on))
        self.Layout()
        self.sync_ui()
        self.sync_thru_menu()

    def on_toggle_classic_toolbar(self, evt=None):
        self.classic_toolbar = not self._use_classic_toolbar() if RB is not None else True
        self._save_layout_prefs()
        self.rebuild_toolbar()
        self._sync_toolbar_style_items()

    def _sync_toolbar_style_items(self):
        classic = self._use_classic_toolbar()
        item = getattr(self, "classic_toolbar_item", None)
        if item is not None:
            item.Check(classic)
            if RB is None:
                item.Enable(False)
        cust = getattr(self, "customize_toolbar_item", None)
        if cust is not None:
            cust.Enable(classic)

    def _toolbar_context_menu(self):
        menu = wx.Menu()
        a = menu.Append(wx.ID_ANY, S('UI_TEXT', 'customize_toolbar_3'))
        b = menu.Append(wx.ID_ANY, S('UI_TEXT', 'reset_toolbar_to_default'))
        self.Bind(wx.EVT_MENU, lambda e: wx.CallAfter(self.on_customize_toolbar), a)
        self.Bind(wx.EVT_MENU, lambda e: wx.CallAfter(self._save_toolbar_layout, list(TOOLBAR_DEFAULT)), b)
        self.PopupMenu(menu)
        menu.Destroy()

    def _save_toolbar_layout(self, layout):
        if layout == TOOLBAR_DEFAULT:
            self.config.DeleteEntry("ToolbarLayout")
        else:
            self.config.Write("ToolbarLayout", json.dumps(layout))
        self.config.Flush()
        self.rebuild_toolbar()

    def on_customize_toolbar(self, evt=None):
        with ToolbarCustomizeDialog(self, self._tool_catalog(), self._toolbar_layout()) as dlg:
            if dlg.ShowModal() != wx.ID_OK:
                return
            layout = list(dlg.layout)
        self._save_toolbar_layout(layout)

    def _bind_events(self):
        self.Bind(wx.EVT_ACTIVATE, self.on_activate)
        self.nav.Bind(wx.EVT_LISTBOX, self.on_nav_select)
        self._nav_fold_gesture = False
        self.nav_outline.Bind(wx.EVT_LEFT_DOWN, self.on_outline_mouse_down)
        self.nav_outline.Bind(wx.EVT_KEY_DOWN, self.on_outline_key_down)
        self.nav_outline.Bind(wx.EVT_TREE_SEL_CHANGED, self.on_outline_select)
        self.nav_outline.Bind(wx.EVT_TREE_ITEM_ACTIVATED, self.on_outline_select)
        self.nav_outline.Bind(wx.EVT_TREE_ITEM_COLLAPSED, lambda e: self.on_outline_fold(e, True))
        self.nav_outline.Bind(wx.EVT_TREE_ITEM_EXPANDED, lambda e: self.on_outline_fold(e, False))
        self.nav.Bind(wx.EVT_CONTEXT_MENU, self.on_nav_context)
        for lb in (self.nav_chars, self.nav_locs, self.nav_notes):
            lb.Bind(wx.EVT_LISTBOX, lambda e, lb=lb: self.on_tab_select(lb, e.GetSelection(), False))
            lb.Bind(wx.EVT_LISTBOX_DCLICK, lambda e, lb=lb: self.on_tab_select(lb, e.GetSelection(), True))
        self.nav_outline.Bind(wx.EVT_CONTEXT_MENU, self.on_outline_context)
        self.nav_chars.Bind(wx.EVT_CONTEXT_MENU, self.on_chars_context)
        self.cards_btn.Bind(wx.EVT_BUTTON, lambda e: self.show_cards())
        self.nav_filter.Bind(wx.EVT_TEXT, self.on_outline_filter)
        self.nav_filter.Bind(wx.EVT_SEARCHCTRL_CANCEL_BTN, self.on_outline_filter_clear)
        self.nav_syn_chk.Bind(wx.EVT_CHECKBOX, self.on_outline_summaries)
        self.nav_copy_btn.Bind(wx.EVT_BUTTON, lambda e: self.copy_outline())
        self._outline_hide_idle_selection()
        self._outline_scroll_left(later=True)
        self.view.Bind(wx.EVT_CONTEXT_MENU, self.on_view_context)
        self.kind_choice.Bind(wx.EVT_CHOICE, self._on_kind_choice)
        self._pop_menus = {}
        self.Bind(wx.EVT_MENU, lambda e: self.popup_color_menu("fg"), id=self.ids["text_color"])
        self.Bind(wx.EVT_MENU, lambda e: self.popup_color_menu("bg"), id=self.ids["highlight"])
        self.Bind(wx.EVT_CLOSE, self.on_close)
        if hasattr(wx, "EVT_DPI_CHANGED"):
            self.Bind(wx.EVT_DPI_CHANGED, self._on_dpi_changed)
        self.Bind(wx.EVT_TIMER, self.on_autosave, self._autosave_timer)
        self.Bind(wx.EVT_TIMER, self.on_recovery_tick, self._recovery_timer)
        self._recovery_timer.Start(self.RECOVERY_MS)
        self.Bind(wx.EVT_TIMER, self._on_clock, self._clock_timer)
        self.Bind(wx.EVT_TIMER, lambda e: self._update_autosave_label(), self._as_tick)
        self._apply_autosave()
        self.Bind(wx.EVT_MENU_RANGE, self.on_recent, id=wx.ID_FILE1, id2=wx.ID_FILE9)

        self.Bind(wx.EVT_FIND, lambda e: self.do_find(bool(self._find_data.GetFlags() & wx.FR_DOWN)))
        self.Bind(wx.EVT_FIND_NEXT, lambda e: self.do_find(bool(self._find_data.GetFlags() & wx.FR_DOWN)))
        self.Bind(wx.EVT_FIND_REPLACE, lambda e: self.do_replace(False))
        self.Bind(wx.EVT_FIND_REPLACE_ALL, lambda e: self.do_replace(True))
        self.Bind(wx.EVT_FIND_CLOSE, self.on_find_close)

        ids = self.ids
        self.Bind(wx.EVT_UPDATE_UI, lambda e: e.Enable(self.can_undo_any()), id=ids["undo"])
        self.Bind(wx.EVT_UPDATE_UI, lambda e: e.Enable(self.can_redo_any()), id=ids["redo"])
        self.Bind(wx.EVT_UPDATE_UI, lambda e: e.Enable(self.menu_allowed("cut") and self.cur.has_selection()), id=ids["cut"])
        self.Bind(wx.EVT_UPDATE_UI, lambda e: e.Enable(self.menu_allowed("copy") and self.cur.has_selection()), id=ids["copy"])
        self.Bind(wx.EVT_UPDATE_UI, lambda e: e.Enable(self.menu_allowed("paste") and self.cur.can_paste()), id=ids["paste"])
        script_only = {"bold", "italic", "underline", "strike", "pbreak", "text_color", "highlight", "dual",
                       "scene_up", "scene_down", "subscene_add", "subscene_toggle", "omit_scene", "omit_thru",
                       "restore_all", "rev_clear", "rev_lock", "rev_mark", "rev_unmark",
                       "find", "replace", "find_next", "find_prev", "empty_finder",
                       "note_edit", "note_del", "note_next", "note_prev", "note_list", "cards_show",
                       "scene_syn", "cards_pdf", "tag_mode", "tag_sel", "tag_untag", "tag_next", "tag_prev", "tag_mgr",
                       "tag_show", "tag_report"}
        for key, wid in list(ids.items()):
            if key in script_only or key.startswith(("el:", "align:")):
                self.Bind(wx.EVT_UPDATE_UI, lambda e, k=key: e.Enable(
                    not self.title_mode and self.menu_allowed(k)
                    and (k not in ("rev_mark", "rev_unmark") or self.revision_mode)), id=wid)
        handled = script_only | {"undo", "redo", "cut", "copy", "paste"}
        for key in list(self._MENU_PERMS) + sorted(self._MENU_EDIT):
            wid = ids.get(key)
            if wid is not None and key not in handled and not key.startswith(("el:", "align:")):
                self.Bind(wx.EVT_UPDATE_UI, lambda e, k=key: e.Enable(self.menu_allowed(k)), id=wid)

    def get_elements(self):
        return self.view.get_elements()

    def set_elements(self, els):
        self.title_view.discard_session()
        self.show_title_page(False)
        self.view.set_elements(els, reset_undo=True)
        self.title_view.reset()

    def current_rev(self):
        return sc.rev_active(self.meta) if self.revision_mode else 0

    def set_kind(self, kind):
        self.view.set_kind(kind)

    @property
    def cur(self):
        if self.title_mode:
            return self.title_view
        return self.view.margin if self.view.margin.active else self.view

    def can_undo_any(self):
        return self.cur.can_undo() or self.view.can_undo()

    def can_redo_any(self):
        return self.cur.can_redo() or self.view.can_redo()

    def do_undo(self):
        self.hide_suggest()
        c = self.cur
        done = c.undo() if (c is not self.view and c.can_undo()) else self.view.undo()
        if done:
            self.on_document_changed()

    def do_redo(self):
        self.hide_suggest()
        c = self.cur
        done = c.redo() if (c is not self.view and c.can_redo()) else self.view.redo()
        if done:
            self.on_document_changed()

    def history_applied(self, settings_changed, before, after, verb, tag):
        tv = self.title_view
        title_changed = any((before.get(k) or "") != (after.get(k) or "") for k in sc.TITLE_META_KEYS)
        tv.discard_session()
        if settings_changed:
            tv.rebuild_fonts()
            tv.relayout()
            wx.CallAfter(self._fill_format_menu)
        if title_changed != self.title_mode:
            self.show_title_page(title_changed)
        if self.title_mode:
            tv.begin_session()
        if tag:
            self.SetStatusText("%s: %s" % (verb, tag), 0)

    def on_document_changed(self):
        self.update_title()
        self.sync_ui()
        if self._refresh_call is None:
            self._refresh_call = wx.CallLater(150, self.refresh_side)
        else:
            self._refresh_call.Start(150)

    def make_color_menu(self, kind):
        menu = wx.Menu()
        for name, hexc in (COLOR_CHOICES if kind == "fg" else HILITE_CHOICES):
            it = wx.MenuItem(menu, wx.ID_ANY, name)
            it.SetBitmap(swatch_icon(hexc))
            menu.Append(it)
            self.Bind(wx.EVT_MENU, lambda e, hexc=hexc: self.apply_color(kind, hexc), it)
        menu.AppendSeparator()
        more = menu.Append(wx.ID_ANY, S('UI_TEXT', 'more_colors'))
        self.Bind(wx.EVT_MENU, lambda e: self.pick_custom_color(kind), more)
        none = menu.Append(wx.ID_ANY, S('UI_TEXT', 'automatic') if kind == "fg" else S('UI_TEXT', 'no_highlight'))
        self.Bind(wx.EVT_MENU, lambda e: self.apply_color(kind, None), none)
        return menu

    def popup_color_menu(self, kind):
        menu = self._pop_menus.get(kind)
        if menu is None:
            menu = self._pop_menus[kind] = self.make_color_menu(kind)
        pos = wx.DefaultPosition
        try:
            r = self.tb.GetToolRect(self.ids["text_color" if kind == "fg" else "highlight"])
            pos = wx.Point(r.GetLeft(), r.GetBottom())
        except Exception:
            pass
        self.tb.PopupMenu(menu, pos)

    def pick_custom_color(self, kind):
        data = wx.ColourData()
        data.SetChooseFull(True)
        with wx.ColourDialog(self, data) as dlg:
            if dlg.ShowModal() == wx.ID_OK:
                self.apply_color(kind, colour_hex(dlg.GetColourData().GetColour()))

    def apply_color(self, kind, hexc):
        self.view.apply_color(kind, hexc)
        try:
            wid = self.ids["text_color" if kind == "fg" else "highlight"]
            if RB is not None and isinstance(self.tb, RB.RibbonBar):
                self.tb.SetToolNormalBitmap(wid, color_tool_icon(kind, hexc, RIBBON_LARGE, True))
            else:
                self.tb.SetToolNormalBitmap(wid, color_tool_icon(kind, hexc))
        except Exception:
            pass

    def sync_toggles(self, kind):
        tb = getattr(self, "tb", None)
        if tb is None:
            return
        def put(key, on):
            if bool(tb.GetToolState(self.ids[key])) != bool(on):
                tb.ToggleTool(self.ids[key], bool(on))
        for k, it in self._element_items.items():
            if it.IsChecked() != (k == kind):
                it.Check(k == kind)
        for key, on in zip(("bold", "italic", "underline", "strike"), self.view.char_state()):
            put(key, on)
        dual_on = self.view.dual_state()
        put("dual", dual_on)
        if self.dual_item.IsChecked() != dual_on:
            self.dual_item.Check(dual_on)

    def sync_align(self, el):
        tb = getattr(self, "tb", None)
        if tb is None:
            return
        mg = self.view.margin
        cur = mg.align_key() if mg.active else sc.eff_align(el)
        for key in sc.ALIGN_KEYS:
            wid = self.ids.get("align:" + key)
            if wid is not None and bool(tb.GetToolState(wid)) != (key == cur):
                tb.ToggleTool(wid, key == cur)

    def can(self, perm):
        return self.restrictions is None or bool(self.restrictions.get(perm))

    def deny(self, what="", box=False):
        msg = (S('UI_TEXT', 'the_author_of_this_script_has_not', what=what) if what
               else S('UI_TEXT', 'this_script_is_a_read_only_file'))
        self.SetStatusText(msg, 0)
        wx.Bell()
        if box:
            wx.MessageBox(msg, APP_NAME, wx.ICON_INFORMATION)

    def guard_edit(self):
        if self.restrictions is not None:
            raise sc.ReadOnlyError(S('UI_TEXT', 'this_script_is_a_read_only_file_2'))

    _MENU_PERMS = {"copy": "copy", "save_as": "save_as", "save_template": "save_as", "print": "print",
                   "exp_pdf": "export", "exp_fdx": "export", "exp_fountain": "export", "exp_html": "export",
                   "exp_txt": "export", "cards_pdf": "export", "pdf_props": "export",
                   "tr_start": "table_read", "tr_begin": "table_read", "tr_opts": "table_read"}
    _MENU_EDIT = {"cut", "paste", "save", "save_all", "protect", "bold", "italic", "underline", "strike", "pbreak",
                  "text_color", "highlight", "dual", "reply", "scene_up", "scene_down", "scene_dup", "scene_del",
                  "subscene_add", "subscene_toggle",
                  "omit_scene", "omit_thru", "restore_all", "rev_clear", "rev_lock", "rev_mark", "rev_unmark", "replace", "note_edit", "note_del",
                  "scene_syn", "tag_mode", "tag_sel", "tag_untag", "tag_mgr", "image_insert", "image_size", "hdr_edit", "ftr_edit", "page_setup", "watermark",
                  "title_setup", "script_font", "revision", "merge_copy", "timestamps"}

    def menu_allowed(self, key):
        ro = self.restrictions
        if ro is None:
            return True
        if key in self._MENU_PERMS:
            return bool(ro.get(self._MENU_PERMS[key]))
        return not (key in self._MENU_EDIT or key.startswith(("el:", "align:")))

    def sync_ui(self):
        if self.title_mode:
            self.SetStatusText(S('STATUS_TEXT', 'title_page_2'), 1)
            self.SetStatusText("", 2)
            for k in ("scene", "position", "selection", "runtime"):
                self._status_set(k, "")
            self._status_misc()
            return
        els = self.view.elements
        if not els:
            return
        ei = max(0, min(self.view.caret[0], len(els) - 1))
        el = els[ei]
        self._show_kind(el.kind)
        self.sync_toggles(el.kind)
        self.sync_align(el)
        pb = getattr(self, "pbreak_item", None)
        if pb is not None and pb.IsChecked() != bool(el.pbreak):
            pb.Check(bool(el.pbreak))
        si = getattr(self, "subscene_item", None)
        if si is not None:
            sh = self.view.scene_head_at(ei)
            is_sub = sh is not None and els[sh].sub
            if si.IsChecked() != is_sub:
                si.Check(is_sub)
        omit = self.view.is_omitted_pos()
        rev = el.rev
        text = sc.label(el.kind) + ("  [DUAL]" if self.view.dual_state() else "") + ("  [OMITTED]" if omit else "") + (S('UI_TEXT', 'rev_v0_2', v0=sc.rev_name(rev)) if rev else "")
        if self.revision_mode:
            text += S('UI_TEXT', 'rev_v0', v0=sc.rev_name(sc.rev_active(self.meta)))
        self.SetStatusText(text, 1)

        res = self.view._find_caret_line(self.view.caret)
        cur_pg = (res[0] + 1) if res is not None else 1
        total_pg = max(1, len(self.view.layout.pages))
        self.SetStatusText(S('STATUS_TEXT', 'page', cur_pg=cur_pg, total_pg=total_pg), 2)
        self._status_caret(els, ei, total_pg)
        self._status_misc()

    def _status_set(self, key, text):
        if self.statusbar and key in self._status_keys:
            self.statusbar.set_text(text, key)

    def _status_caret(self, els, ei, total_pg):
        keys = self._status_keys
        if not self.statusbar or not keys:
            return
        if "scene" in keys:
            n = len(self._scene_el_idx)
            cur = bisect.bisect_right(self._scene_el_idx, ei)
            self._status_set("scene", S('UI_TEXT', 'scene_cur_n', cur=cur, n=n) if n else S('UI_TEXT', 'no_scenes'))
        if "position" in keys:
            self._status_set("position", S('UI_TEXT', 'para_v0_v1_col_v2', v0=ei + 1, v1=len(els), v2=self.view.caret[1] + 1))
        if "selection" in keys:
            text = ""
            try:
                if self.view.has_selection():
                    a, b = self.view.sel_bounds()
                    if a[0] == b[0]:
                        n = b[1] - a[1]
                    else:
                        n = (len(els[a[0]].text) - a[1] + 1 + b[1]
                             + sum(len(els[i].text) + 1 for i in range(a[0] + 1, b[0])))
                    text = S('UI_TEXT', 'selected_n_chars', n=n)
            except Exception:
                text = ""
            self._status_set("selection", text)
        if "runtime" in keys:
            self._status_set("runtime", S('UI_TEXT', 'runtime_s') % (f"{total_pg} min" if total_pg < 60
                                                         else f"{total_pg // 60}h {total_pg % 60:02d}m"))

    def _status_misc(self):
        keys = self._status_keys
        if not self.statusbar or not keys:
            return
        if "zoom" in keys:
            self._status_set("zoom", S('UI_TEXT', 'zoom_v0', v0=int(round(self.view.zoom * 100))))
        if "save" in keys:
            self._status_set("save", S('UI_TEXT', 'modified') if self.view.is_modified() else S('UI_TEXT', 'saved'))
        if "format" in keys:
            self._status_set("format", str(self.meta.get("script_format", sc.DEFAULT_FORMAT)))
        if "revision" in keys:
            self._status_set("revision", (S('UI_TEXT', 'revision') + sc.rev_name(sc.rev_active(self.meta)))
                             if self.revision_mode else S('UI_TEXT', 'revisions_off'))
        if "clock" in keys:
            self._status_set("clock", time.strftime("%H:%M"))

    def refresh_side(self):
        els = self.view.elements
        cur_ei = self.view.caret[0]
        others = [e for i, e in enumerate(els) if i != cur_ei]
        self.characters, self.headings = sc.collect_lists(others)
        self.locations, self.times = self._collect_places(others)

        items, self._scene_el_idx, n = [], [], 0
        for i, e in enumerate(els):
            if e.kind == sc.SCENE and e.text.strip():
                n += 1
                items.append(f"{(e.snum or str(n)):>4}  " + ("(omitted) " if e.omit else "") + e.text.strip().upper())
                self._scene_el_idx.append(i)
        if items != self._nav_items:
            self._nav_items = items
            self.nav.Freeze()
            try:
                self.nav.Set(items)
            finally:
                self.nav.Thaw()

        _nn, om, _rr = sc.analyze(els)
        self._refresh_tabs(els, _nn, om)
        words = sum(len(e.text.split()) for e, is_om in zip(els, om) if not is_om)
        self.SetStatusText(S('STATUS_TEXT', 'words', words=words), 3)
        if "chars" in self._status_keys:
            chars = sum(len(e.text) for e, is_om in zip(els, om) if not is_om)
            self._status_set("chars", f"Chars: {chars:,}")
        self.sync_ui()
        self.sync_numbers_menu()
        self.sync_lock_menu()
        self.sync_thru_menu()
        self.sync_meta_menu()
        self._sync_nav_selection()

    @contextlib.contextmanager
    def _keep_focus(self):
        had = wx.Window.FindFocus()
        box, sel = self._filter_box_of(had), None
        if box is not None:
            try:
                sel = box.GetSelection()
            except Exception:
                sel = None
        try:
            yield
        finally:
            if had is not None and had is not wx.Window.FindFocus():
                had.SetFocus()
            if box is not None and sel is not None:
                try:
                    box.SetSelection(sel[0], sel[1])
                except Exception:
                    pass

    def _filter_box_of(self, win):
        box = getattr(self, "nav_filter", None)
        while win is not None:
            if win is box:
                return box
            win = win.GetParent()
        return None

    def _outline_scroll_left(self, later=False):
        if later:
            wx.CallAfter(self._outline_scroll_left)
            return
        tree = getattr(self, "nav_outline", None)
        if not tree:
            return
        try:
            if sys.platform == "win32":
                import ctypes
                from ctypes import wintypes
                fn = ctypes.windll.user32.SendMessageW
                fn.argtypes = [wintypes.HWND, wintypes.UINT, wintypes.WPARAM, wintypes.LPARAM]
                fn.restype = ctypes.c_ssize_t
                fn(tree.GetHandle(), 0x0114, 6, 0)
            else:
                tree.Scroll(0, -1)
        except Exception:
            pass

    def _outline_nodes(self, els, nums):
        nodes, seen = [], {}
        act = scene = cur = -1

        def key(kind, text):
            base = (kind, text)
            seen[base] = seen.get(base, 0) + 1
            return base + (seen[base],)

        for i, e in enumerate(els):
            if e.kind == sc.ACT:
                label = " ".join(e.text.split()).upper() or "ACT"
                nodes.append([-1, label, i, key("act", label)])
                act, scene, cur = len(nodes) - 1, -1, -1
            elif e.kind == sc.END_ACT:
                act = scene = cur = -1
            elif e.kind == sc.SUBHEADING and e.text.strip():
                head = " ".join(e.text.split()).upper()
                nodes.append([cur if cur >= 0 else act, head, i, key("sub", head)])
            elif e.kind == sc.SCENE and e.text.strip():
                head = e.text.strip().upper()
                syn = (" ".join(e.synopsis.split()) or sc.auto_synopsis(els, i, 90)) if self._nav_show_syn else ""
                label = f"{e.snum or nums[i]}  {head}" + (f"  -  {syn}" if syn else "")
                is_sub = e.sub and scene >= 0
                nodes.append([scene if is_sub else act, label, i, key("scene", head), e.card])
                if not is_sub:
                    scene = len(nodes) - 1
                cur = len(nodes) - 1
        return self._filter_outline(nodes, els)

    def _filter_outline(self, nodes, els):
        q = self._nav_filter.strip().lower()
        if not q:
            return nodes
        keep = set()
        for k, nd in enumerate(nodes):
            e = els[nd[2]]
            hay = " ".join((nd[1], e.text, e.synopsis, e.note if isinstance(e.note, str) else "")).lower()
            if q in hay:
                keep.add(k)
                p = nd[0]
                while p >= 0 and p not in keep:
                    keep.add(p)
                    p = nodes[p][0]
        remap, out = {}, []
        for k, nd in enumerate(nodes):
            if k in keep:
                remap[k] = len(out)
                out.append([remap.get(nd[0], -1)] + nd[1:])
        return out

    def _update_outline_tree(self, nodes):
        if not self.nav_outline:
            return
        parents = [nd[0] for nd in nodes]
        labels = [nd[1] for nd in nodes]
        self._nav_el = [nd[2] for nd in nodes]
        self._nav_keys = [nd[3] for nd in nodes]
        colors = [(nd[4] if len(nd) > 4 else "") or "" for nd in nodes]
        tree = self.nav_outline
        if parents == self._nav_parents:
            for k, (old, new) in enumerate(zip(self._nav_labels, labels)):
                if old != new:
                    tree.SetItemText(self._nav_item[k], new)
            for k, (old, new) in enumerate(zip(self._nav_colors, colors)):
                if old != new:
                    self._paint_outline_item(self._nav_item[k], new)
            self._nav_labels, self._nav_colors = labels, colors
            self._outline_scroll_left()
            return
        self._nav_busy = True
        tree.Freeze()
        try:
            tree.DeleteAllItems()
            root = tree.AddRoot("")
            items = []
            for k, (p, label) in enumerate(zip(parents, labels)):
                it = tree.AppendItem(items[p] if p >= 0 else root, label)
                tree.SetItemData(it, k)
                if colors[k]:
                    self._paint_outline_item(it, colors[k])
                items.append(it)
            for k in sorted(set(p for p in parents if p >= 0)):
                if self._nav_keys[k] not in self._nav_collapsed:
                    tree.Expand(items[k])
        finally:
            tree.Thaw()
            self._nav_busy = False
        self._nav_parents, self._nav_labels, self._nav_item = parents, labels, items
        self._nav_colors = colors
        self._nav_bold_k = None
        self._nav_sel_k = None
        self._outline_scroll_left(later=True)

    def _fill_tab(self, key, lb, items):
        if self._tab_cache.get(key) != items:
            self._tab_cache[key] = items
            lb.Freeze()
            try:
                lb.Set(items)
            finally:
                lb.Thaw()

    def _refresh_tabs(self, els, nums, om):
        speeches, places = {}, {}
        for e, is_om in zip(els, om):
            if is_om or not e.text.strip():
                continue
            if e.kind == sc.CHARACTER:
                n = sc.clean_name(e.text)
                if n:
                    speeches[n] = speeches.get(n, 0) + 1
            elif e.kind == sc.SCENE:
                loc = sc.parse_heading(e.text)[1]
                if loc:
                    places[loc] = places.get(loc, 0) + 1
        cast = sorted(speeches, key=lambda n: (-speeches[n], n))
        locs = sorted(places)
        self._cast_names, self._loc_names = cast, locs
        self._fill_tab("cast", self.nav_chars, [f"{n}  ({speeches[n]})" for n in cast])
        self._fill_tab("locs", self.nav_locs, [f"{n}  ({places[n]})" for n in locs])
        notes = sc.collect_notes(els)
        self._note_idx = [r[0] for r in notes]
        self._fill_tab("notes", self.nav_notes,
                       [(f"{r[1]:>3}  " if r[1] is not None else "  -  ") + sc.note_oneline(r[4], 70) for r in notes])
        with self._keep_focus():
            self._update_outline_tree(self._outline_nodes(els, nums))

    def _goto_next(self, pred, what):
        els, cur = self.view.elements, (self.view.caret[0] if not self.title_mode else -1)
        n = len(els)
        for k in range(1, n + 1):
            j = (cur + k) % n
            if pred(els[j]) and not (j < len(self.view.omitted) and self.view.omitted[j]):
                self._goto_element(j)
                return
        self.SetStatusText(S('STATUS_TEXT', 'no_more_of', what=what), 0)

    def on_tab_select(self, lb, i, dbl):
        if i is None or i < 0:
            return
        if lb is self.nav_chars and i < len(self._cast_names):
            name = self._cast_names[i]
            self._goto_next(lambda e: e.kind == sc.CHARACTER and sc.clean_name(e.text) == name, name)
        elif lb is self.nav_locs and i < len(self._loc_names):
            loc = self._loc_names[i]
            self._goto_next(lambda e: e.kind == sc.SCENE and sc.parse_heading(e.text)[1] == loc, loc)
        elif lb is self.nav_notes and i < len(self._note_idx):
            ei = self._note_idx[i]
            if dbl:
                self.edit_note(ei)
            else:
                self._goto_element(ei)

    def tune_in(self, name):
        name = (name or "").strip().upper()
        if not name:
            self.SetStatusText(S('STATUS_TEXT', 'there_is_no_character_here_to_tune_in_to'), 0)
            return
        self.view.set_tuned_char(name)
        self.SetStatusText(S('STATUS_TEXT', 'tuned_in_to_a_temporary_highlight_never', name=name), 0)

    def tune_out(self):
        if self.view.tuned_char:
            self.view.set_tuned_char(None)
            self.SetStatusText(S('STATUS_TEXT', 'tuned_out_character_highlight_cleared'), 0)

    def on_tune_caret(self):
        if self.title_mode:
            return
        self.tune_in(self.view.speaker_at(self.view.caret[0]))

    def on_tune_pick(self):
        names = list(getattr(self, "_cast_names", []))
        if not names:
            self.SetStatusText(S('STATUS_TEXT', 'there_are_no_characters_in_this_script_yet'), 0)
            return
        dlg = wx.SingleChoiceDialog(self, S('DIALOG_MESSAGES', 'highlight_this_character_s_name_and_dialogue'),
                                    S('DIALOG_TITLES', 'tune_in_to_character'), names)
        cur = self.view.tuned_char or (None if self.title_mode else self.view.speaker_at(self.view.caret[0]))
        if cur in names:
            dlg.SetSelection(names.index(cur))
        if dlg.ShowModal() == wx.ID_OK:
            self.tune_in(names[dlg.GetSelection()])
        dlg.Destroy()

    def on_chars_context(self, evt):
        lb = self.nav_chars
        i = lb.GetSelection()
        pos = evt.GetPosition()
        if pos != wx.DefaultPosition and pos != wx.Point(-1, -1):
            hit = lb.HitTest(lb.ScreenToClient(pos))
            if hit != wx.NOT_FOUND:
                i = hit
                lb.SetSelection(i)
        name = self._cast_names[i] if 0 <= i < len(self._cast_names) else None
        menu = wx.Menu()
        it = menu.Append(wx.ID_ANY, S('UI_TEXT', 'tune_in_to') + name.replace("&", "&&") if name else S('UI_TEXT', 'tune_in'))
        it.Enable(name is not None)
        self.Bind(wx.EVT_MENU, lambda e: self.tune_in(name), it)
        it = menu.Append(wx.ID_ANY, S('UI_TEXT', 'tune_out'))
        it.Enable(bool(self.view.tuned_char))
        self.Bind(wx.EVT_MENU, lambda e: self.tune_out(), it)
        menu.AppendSeparator()
        it = menu.Append(wx.ID_ANY, S('UI_TEXT', 'go_to_next_cue'))
        it.Enable(name is not None)
        self.Bind(wx.EVT_MENU, lambda e: self.on_tab_select(lb, i, False), it)
        lb.PopupMenu(menu)
        menu.Destroy()

    def on_outline_context(self, evt):
        tree = self.nav_outline
        pos = evt.GetPosition()
        if pos == wx.DefaultPosition or pos == wx.Point(-1, -1):
            item, pt = tree.GetSelection(), wx.Point(12, 12)
        else:
            pt = tree.ScreenToClient(pos)
            item = tree.HitTest(pt)[0]
        k = self._outline_node(item)
        head = self._nav_el[k] if k is not None else None
        if k is not None:
            self._nav_busy = True
            try:
                tree.SelectItem(self._nav_item[k])
            finally:
                self._nav_busy = False
            self._nav_sel_k = k
        els = self.view.elements
        is_scene = head is not None and 0 <= head < len(els) and els[head].kind == sc.SCENE
        is_act = head is not None and 0 <= head < len(els) and els[head].kind == sc.ACT
        menu = wx.Menu()

        def add(label, action, enabled=True):
            it = menu.Append(wx.ID_ANY, label)
            it.Enable(enabled)
            tree.Bind(wx.EVT_MENU, lambda e, a=action: self.outline_action(a, head), it)

        add(S('DIALOG_LABELS', 'outline_go_to_act') if is_act else S('DIALOG_LABELS', 'outline_go_to_scene'), "goto", head is not None)
        add(S('DIALOG_LABELS', 'outline_scene_synopsis'), "synopsis", is_scene)
        menu.AppendSeparator()
        add(S('DIALOG_LABELS', 'outline_move_scene_up'), "up", is_scene)
        add(S('DIALOG_LABELS', 'outline_move_scene_down'), "down", is_scene)
        add(S('DIALOG_LABELS', 'outline_add_sub_scene'), "add_sub", is_scene)
        add(S('DIALOG_LABELS', 'outline_make_main_scene') if (is_scene and els[head].sub) else S('DIALOG_LABELS', 'outline_make_sub_scene'), "toggle_sub", is_scene)
        add(S('DIALOG_LABELS', 'outline_restore_scene') if (is_scene and els[head].omit) else S('DIALOG_LABELS', 'outline_omit_scene'), "omit", is_scene)
        menu.AppendSeparator()
        add(S('DIALOG_LABELS', 'outline_index_cards'), "cards", is_scene)
        colmenu = wx.Menu()
        for ci, cname in enumerate(sc.CARD_COLOR_NAMES):
            ci_item = colmenu.AppendRadioItem(wx.ID_ANY, cname)
            ci_item.Check(bool(is_scene and els[head].card == sc.CARD_COLORS[ci]))
            tree.Bind(wx.EVT_MENU, lambda e, a="color:%d" % ci: self.outline_action(a, head), ci_item)
        col_it = menu.AppendSubMenu(colmenu, S('DIALOG_LABELS', 'outline_scene_color'))
        col_it.Enable(is_scene)
        menu.AppendSeparator()
        add(S('DIALOG_LABELS', 'outline_expand_all'), "expand_all")
        add(S('DIALOG_LABELS', 'outline_collapse_all'), "collapse_all")
        add(S('DIALOG_LABELS', 'outline_collapse_to_acts'), "collapse_acts")
        add(S('DIALOG_LABELS', 'outline_collapse_to_scenes'), "collapse_scenes")
        menu.AppendSeparator()
        add(S('DIALOG_LABELS', 'outline_copy'), "copy")
        tree.PopupMenu(menu, pt)
        menu.Destroy()

    def on_view_context(self, evt):
        if self.title_mode:
            return
        v = self.view
        pos = evt.GetPosition()
        if pos == wx.DefaultPosition or pos == wx.Point(-1, -1):
            pt = v.caret_screen_point()
        else:
            pt = v.ScreenToClient(pos)
        ei = max(0, min(v.caret[0], len(v.elements) - 1))
        el = v.elements[ei]
        menu = wx.Menu()

        def add(m, label, fn, enabled=True, check=None, radio=False):
            if check is not None:
                it = m.AppendRadioItem(wx.ID_ANY, label) if radio else m.AppendCheckItem(wx.ID_ANY, label)
                it.Check(bool(check))
            else:
                it = m.Append(wx.ID_ANY, label)
            it.Enable(enabled)
            self.Bind(wx.EVT_MENU, lambda e: fn(), it)
            return it

        if v.spell_active():
            hit = v.spell_word_at(v.caret)
            if hit:
                sei, sa, sb, sw = hit
                sugg = self.speller.suggest(sw)[:6]
                for s in sugg:
                    add(menu, s.replace("&", "&&"), lambda s=s: v.replace_range(sei, sa, sb, s, "Spelling"))
                if not sugg:
                    add(menu, S('UI_TEXT', 'no_suggestions'), lambda: None, False)
                menu.AppendSeparator()
                add(menu, S('UI_TEXT', 'ignore_all'), lambda: (self.speller.ignore(sw), v.spell_changed()))
                add(menu, S('UI_TEXT', 'add_to_dictionary_2'), lambda: (self.speller.add(sw), v.spell_changed()))
                menu.AppendSeparator()

        sel = v.has_selection()
        add(menu, "Cu&t\tCtrl+X", v.cut, sel)
        add(menu, "&Copy\tCtrl+C", v.copy, sel)
        add(menu, "&Paste\tCtrl+V", v.paste, v.can_paste())
        add(menu, S('UI_TEXT', 'select_all_ctrl_a'), v.select_all)
        menu.AppendSeparator()
        add(menu, S('UI_TEXT', 'tag_selection_ctrl_alt_t'), self.on_tag_selection, sel and self.menu_allowed("tag_sel"))
        tagged = v.tag_spans_at_caret()
        if tagged:
            tb = self.meta.get("tags") or {}
            names = []
            for _ei, sp in tagged:
                t = sc.tag_item(tb, sp[2]) if tb.get("items") is not None else None
                if t and t["name"] not in names:
                    names.append(t["name"])
            add(menu, (S('UI_TEXT', 'remove_tag_s') if len(names) == 1 else S('UI_TEXT', 'remove_tags_s')) % ", ".join(names).replace("&", "&&"),
                self.on_untag, self.menu_allowed("tag_untag"))
        menu.AppendSeparator()

        km = wx.Menu()
        for k in self._kind_list(el.kind):
            add(km, sc.label(k), lambda k=k: self.set_kind(k), True, el.kind == k, radio=True)
        menu.AppendSubMenu(km, T("&Element Type"))

        fm = wx.Menu()
        b, i, u, x = v.char_state()
        add(fm, "&Bold\tCtrl+B", lambda: v.apply_char("bold"), True, b)
        add(fm, "&Italic\tCtrl+I", lambda: v.apply_char("italic"), True, i)
        add(fm, "&Underline\tCtrl+U", lambda: v.apply_char("underline"), True, u)
        add(fm, "&Strikethrough\tCtrl+Shift+X", lambda: v.apply_char("strike"), True, x)
        fm.AppendSeparator()
        am = wx.Menu()
        cur = sc.eff_align(el)
        for key, label in (("left", S('UI_TEXT', 'left_2')), ("center", S('UI_TEXT', 'center_2')), ("right", S('UI_TEXT', 'right_2')), ("justify", S('UI_TEXT', 'justify_2'))):
            add(am, label, lambda key=key: v.set_align(key), True, cur == key, radio=True)
        am.AppendSeparator()
        add(am, S('UI_TEXT', 'default_for_element_type'), lambda: v.set_align(None))
        fm.AppendSubMenu(am, T("&Alignment"))
        fm.AppendSubMenu(self.make_color_menu("fg"), T("Text &Color"))
        fm.AppendSubMenu(self.make_color_menu("bg"), T("&Highlight"))
        menu.AppendSubMenu(fm, T("&Format"))
        add(menu, S('UI_TEXT', 'dual_dialogue_2'), v.toggle_dual, True, v.dual_state())
        menu.AppendSeparator()

        has_note = bool(el.note.strip())
        add(menu, S('UI_TEXT', 'edit_script_note') if has_note else S('UI_TEXT', 'add_script_note'), self.edit_note)
        if has_note:
            add(menu, S('UI_TEXT', 'delete_script_note_2'), self.delete_note)
        head = self._scene_head_at(ei)
        add(menu, S('UI_TEXT', 'scene_synopsis_3'), self.edit_synopsis, head is not None)
        add(menu, S('UI_TEXT', 'index_cards_4'), self.show_cards)
        spk = v.speaker_at(ei)
        if v.tuned_char:
            add(menu, S('UI_TEXT', 'tune_out_of') + v.tuned_char.replace("&", "&&"), self.tune_out)
        if spk and spk != v.tuned_char:
            add(menu, S('UI_TEXT', 'tune_in_to_2') + spk.replace("&", "&&"), lambda: self.tune_in(spk))
        menu.AppendSeparator()
        omitted = v.is_omitted_pos()
        add(menu, S('UI_TEXT', 'restore_scene') if omitted else S('UI_TEXT', 'omit_scene'), lambda: self.on_toggle_omit(None), head is not None)
        add(menu, S('UI_TEXT', 'move_scene_up'), lambda: self.move_scene(-1), head is not None)
        add(menu, S('UI_TEXT', 'move_scene_down'), lambda: self.move_scene(1), head is not None)
        add(menu, S('DIALOG_LABELS', 'editor_add_sub_scene'), self.on_add_subscene, head is not None)
        add(menu, S('DIALOG_LABELS', 'editor_make_main_scene') if (head is not None and v.elements[head].sub) else S('DIALOG_LABELS', 'editor_make_sub_scene'),
            self.on_toggle_subscene, head is not None)
        menu.AppendSeparator()
        add(menu, "&Find...\tCtrl+F", lambda: self.open_find(False))
        v.PopupMenu(menu, pt)
        menu.Destroy()

    def _sync_nav_selection(self):
        idx, cur = -1, self.view.caret[0]
        for i, ei in enumerate(self._scene_el_idx):
            if ei <= cur:
                idx = i
            else:
                break
        lb = self.nav
        sel = lb.GetSelection()
        if idx < 0 or idx >= lb.GetCount():
            if sel != wx.NOT_FOUND:
                lb.Deselect(sel)
        elif sel != idx:
            lb.SetSelection(idx)
        if not self.nav_outline:
            return
        tree, parents, items = self.nav_outline, self._nav_parents or [], self._nav_item
        k = bisect.bisect_right(self._nav_el, cur) - 1
        if k < 0 or k >= len(items):
            if self._nav_sel_k is not None:
                self._nav_busy = True
                try:
                    tree.UnselectAll()
                finally:
                    self._nav_busy = False
                self._nav_sel_k = None
            return
        top, p = k, parents[k]
        while p >= 0:
            if not tree.IsExpanded(items[p]):
                top = p
            p = parents[p]
        if top != self._nav_sel_k:
            self._nav_busy = True
            try:
                with self._keep_focus():
                    tree.SelectItem(items[top])
                    tree.EnsureVisible(items[top])
                    self._mark_current(top)
                    self._outline_scroll_left()
            finally:
                self._nav_busy = False
            self._nav_sel_k = top

    def on_nav_context(self, evt):
        pos = evt.GetPosition()
        if pos == wx.DefaultPosition or pos == wx.Point(-1, -1):
            i, pt = self.nav.GetSelection(), wx.Point(12, 12)
        else:
            pt = self.nav.ScreenToClient(pos)
            i = self.nav.HitTest(pt)
        n = len(self._scene_el_idx)
        head = self._scene_el_idx[i] if (i != wx.NOT_FOUND and 0 <= i < n) else None
        if head is not None:
            self.nav.SetSelection(i)
        els = self.view.elements
        omitted = head is not None and els[head].omit
        any_omitted = any(e.kind == sc.SCENE and e.omit for e in els)

        menu = wx.Menu()
        items = []

        def add(label, action, enabled=True, icon_key=None, check=None):
            if check is not None:
                it = menu.AppendCheckItem(wx.ID_ANY, label)
                it.Check(check)
            else:
                it = wx.MenuItem(menu, wx.ID_ANY, label)
                if icon_key:
                    it.SetBitmap(icon(icon_key, MENU_ICON))
                menu.Append(it)
            it.Enable(enabled)
            self.nav.Bind(wx.EVT_MENU, lambda e, a=action: self.nav_action(a, head), it)
            items.append(it)

        has = head is not None
        add(S('UI_TEXT', 'go_to_scene'), "goto", has)
        menu.AppendSeparator()
        add(S('UI_TEXT', 'move_scene_up'), "up", has and i > 0, "scene_up")
        add(S('UI_TEXT', 'move_scene_down'), "down", has and i < n - 1, "scene_down")
        menu.AppendSeparator()
        add(S('UI_TEXT', 'scene_synopsis_2'), "synopsis", has)
        menu.AppendSeparator()
        add(S('UI_TEXT', 'restore_scene') if omitted else S('UI_TEXT', 'omit_scene'), "omit", has)
        add(S('UI_TEXT', 'restore_all_omitted_scenes_3'), "restore_all", any_omitted)
        add(S('UI_TEXT', 'combine_omitted_scenes_thru'), "thru", True, check=sc.omit_thru(self.meta))
        menu.AppendSeparator()
        add(S('UI_TEXT', 'duplicate_scene_3'), "dup", has)
        add(S('UI_TEXT', 'delete_scene_4'), "del", has)
        self.nav.PopupMenu(menu, pt)
        menu.Destroy()

    def nav_action(self, action, head):
        v = self.view
        if action == "thru":
            self.on_toggle_thru()
            return
        if action == "restore_all":
            n = v.restore_all_omitted()
            self.SetStatusText(S('STATUS_TEXT', 'restored_scene_s') % n, 0)
        elif head is None or not (0 <= head < len(v.elements)):
            return
        elif action == "goto":
            self._goto_element(head)
            return
        elif action == "synopsis":
            self.edit_synopsis(head)
            return
        elif action in ("up", "down"):
            if v.move_scene(-1 if action == "up" else 1, at=head):
                self.SetStatusText(S('STATUS_TEXT', 'scene_moved'), 0)
        elif action == "omit":
            v.toggle_omit(at=head)
        elif action == "dup":
            if v.duplicate_scene(head):
                self.SetStatusText(S('STATUS_TEXT', 'scene_duplicated'), 0)
        elif action == "del":
            if v.delete_scene(head):
                self.SetStatusText(S('STATUS_TEXT', 'scene_deleted_ctrl_z_to_undo'), 0)
        safe_focus(v)

    def _goto_element(self, ei, focus=True):
        self.show_title_page(False)
        self.view.margin.end()
        self.view.caret = self.view._clamp_pos((ei, 0))
        self.view.anchor = self.view.caret
        self.view.goal_x = None
        self.view._reset_blink()
        self.view.ensure_caret_visible()
        if focus:
            self.view.idle_caret = False
            self.view.Refresh(False)
            safe_focus(self.view)
        else:
            self.view.idle_caret = True
            self.view.Refresh(False)
        self.sync_ui()

    def on_nav_select(self, evt):
        i = evt.GetSelection()
        if 0 <= i < len(self._scene_el_idx):
            self.show_title_page(False)
            self.view.margin.end()
            ei = self._scene_el_idx[i]
            self.view.caret = self.view._clamp_pos((ei, 0))
            self.view.anchor = self.view.caret
            self.view.goal_x = None
            self.view._reset_blink()
            self.view.ensure_caret_visible()
            self.view.Refresh(False)
            safe_focus(self.view)
            self.sync_ui()

    def _nav_under(self, anc, k):
        parents = self._nav_parents or []
        p = parents[k] if 0 <= k < len(parents) else -1
        while p >= 0:
            if p == anc:
                return True
            p = parents[p]
        return False

    def _outline_node(self, item):
        if not self.nav_outline:
            return None
        k = self.nav_outline.GetItemData(item) if (item is not None and item.IsOk()) else None
        return k if isinstance(k, int) and 0 <= k < len(self._nav_el) else None

    def _mark_fold_gesture(self):
        self._nav_fold_gesture = True
        wx.CallAfter(setattr, self, "_nav_fold_gesture", False)

    def on_outline_mouse_down(self, evt):
        try:
            _item, flags = self.nav_outline.HitTest(evt.GetPosition())
            if flags & wx.TREE_HITTEST_ONITEMBUTTON:
                self._mark_fold_gesture()
        except Exception:
            pass
        evt.Skip()

    def on_outline_key_down(self, evt):
        if evt.GetKeyCode() in (wx.WXK_LEFT, wx.WXK_RIGHT, wx.WXK_NUMPAD_ADD, wx.WXK_NUMPAD_SUBTRACT, wx.WXK_ADD, wx.WXK_SUBTRACT):
            self._mark_fold_gesture()
        evt.Skip()

    def on_outline_select(self, evt):
        if self._nav_busy or not self.nav_outline:
            return
        k = self._outline_node(evt.GetItem())
        if k is None:
            return
        prev, self._nav_sel_k = self._nav_sel_k, k
        self._mark_current(k)
        if wx.Window.FindFocus() is not self.nav_outline:
            return
        dbl = evt.GetEventType() == wx.EVT_TREE_ITEM_ACTIVATED.typeId
        if not dbl and self._nav_fold_gesture and prev is not None and self._nav_under(k, prev):
            return
        ei = self._nav_el[k]
        if dbl and self.view.elements[ei].kind == sc.SCENE:
            self.edit_synopsis(ei)
        else:
            self._goto_element(ei, focus=False)
            self._outline_scroll_left(later=True)

    def on_outline_fold(self, evt, collapsed):
        if not self._nav_busy and self.nav_outline:
            k = self._outline_node(evt.GetItem())
            if k is not None:
                if collapsed:
                    self._nav_collapsed.add(self._nav_keys[k])
                else:
                    self._nav_collapsed.discard(self._nav_keys[k])
        evt.Skip()

    def _outline_fold_all(self, collapse):
        parents = self._nav_parents or []
        with_kids = sorted(set(p for p in parents if p >= 0), reverse=collapse)
        self._nav_busy = True
        self.nav_outline.Freeze()
        try:
            for k in with_kids:
                if collapse:
                    self._nav_collapsed.add(self._nav_keys[k])
                    self.nav_outline.Collapse(self._nav_item[k])
                else:
                    self._nav_collapsed.discard(self._nav_keys[k])
                    self.nav_outline.Expand(self._nav_item[k])
        finally:
            self.nav_outline.Thaw()
            self._nav_busy = False
        self._nav_sel_k = None
        self._sync_nav_selection()

    def _mark_current(self, k):
        tree = self.nav_outline
        try:
            old = self._nav_bold_k
            if old is not None and old != k and old < len(self._nav_item):
                tree.SetItemBold(self._nav_item[old], False)
            if k is not None and k < len(self._nav_item):
                tree.SetItemBold(self._nav_item[k], True)
            self._nav_bold_k = k
        except Exception:
            pass

    def _outline_hide_idle_selection(self):
        if sys.platform != "win32":
            return
        try:
            import ctypes
            hwnd = self.nav_outline.GetHandle()
            u32 = ctypes.windll.user32
            style = u32.GetWindowLongW(hwnd, -16)
            u32.SetWindowLongW(hwnd, -16, style & ~0x0020)
            self.nav_outline.Refresh()
        except Exception:
            pass

    def _paint_outline_item(self, item, color):
        tree = self.nav_outline
        if color:
            tree.SetItemBackgroundColour(item, wx.Colour(color))
            tree.SetItemTextColour(item, wx.BLACK)
        else:
            tree.SetItemBackgroundColour(item, tree.GetBackgroundColour())
            tree.SetItemTextColour(item, tree.GetForegroundColour())

    def _outline_fold_to(self, mode):
        parents, els = self._nav_parents or [], self.view.elements
        with_kids = sorted(set(p for p in parents if p >= 0))
        self._nav_busy = True
        self.nav_outline.Freeze()
        try:
            for k in with_kids:
                is_act = 0 <= self._nav_el[k] < len(els) and els[self._nav_el[k]].kind == sc.ACT
                if mode == "collapse_acts" or not is_act:
                    self._nav_collapsed.add(self._nav_keys[k])
                    self.nav_outline.Collapse(self._nav_item[k])
                else:
                    self._nav_collapsed.discard(self._nav_keys[k])
                    self.nav_outline.Expand(self._nav_item[k])
        finally:
            self.nav_outline.Thaw()
            self._nav_busy = False
        self._nav_sel_k = None
        self._sync_nav_selection()

    def on_outline_filter(self, evt):
        call = getattr(self, "_nav_filter_call", None)
        if call is None:
            self._nav_filter_call = wx.CallLater(200, self._apply_outline_filter)
        else:
            call.Start(200)

    def _apply_outline_filter(self):
        self._nav_filter_call = None
        try:
            text = self.nav_filter.GetValue()
        except (RuntimeError, AttributeError):
            return
        self._nav_filter = text
        self._nav_parents = None
        with self._keep_focus():
            self.refresh_side()

    def on_outline_filter_clear(self, evt):
        self.nav_filter.ChangeValue("")
        self._apply_outline_filter()

    def on_outline_summaries(self, evt):
        self._nav_show_syn = self.nav_syn_chk.GetValue()
        self.refresh_side()

    def outline_text(self):
        els = self.view.elements
        nums = sc.analyze(els)[0]
        saved, self._nav_filter = self._nav_filter, ""
        try:
            nodes = self._outline_nodes(els, nums)
        finally:
            self._nav_filter = saved
        depth, lines = [], []
        for nd in nodes:
            d = 0 if nd[0] < 0 else depth[nd[0]] + 1
            depth.append(d)
            e = els[nd[2]]
            if e.kind == sc.SCENE:
                head = f"{e.snum or nums[nd[2]]}  {e.text.strip().upper()}"
                syn = " ".join(e.synopsis.split()) or sc.auto_synopsis(els, nd[2], 160)
                lines.append("    " * d + head + ("\n" + "    " * (d + 1) + syn if syn else ""))
            else:
                lines.append("    " * d + nd[1])
        return "\n".join(lines)

    def copy_outline(self):
        text = self.outline_text()
        if not text.strip():
            self.SetStatusText(S('STATUS_TEXT', 'outline_empty'), 0)
            return
        if wx.TheClipboard.Open():
            try:
                wx.TheClipboard.SetData(wx.TextDataObject(text))
            finally:
                wx.TheClipboard.Close()
            self.SetStatusText(S('STATUS_TEXT', 'outline_copied'), 0)

    def outline_action(self, action, head):
        v = self.view
        if action in ("expand_all", "collapse_all"):
            self._outline_fold_all(action == "collapse_all")
            return
        if action in ("collapse_acts", "collapse_scenes"):
            self._outline_fold_to(action)
            return
        if action == "copy":
            self.copy_outline()
            return
        if head is None or not (0 <= head < len(v.elements)):
            return
        if action == "goto":
            self._goto_element(head)
            return
        if action == "synopsis":
            self.edit_synopsis(head)
            return
        if action == "cards":
            self.show_cards(head)
            return
        if action.startswith("color:"):
            v.set_scene_color(head, sc.CARD_COLORS[int(action.split(":")[1])])
            safe_focus(v)
            return
        if action in ("up", "down"):
            if v.move_scene(-1 if action == "up" else 1, at=head):
                self.SetStatusText(S('STATUS_TEXT', 'scene_moved'), 0)
        elif action == "add_sub":
            if v.add_subscene(at=head):
                self.SetStatusText(S('STATUS_TEXT', 'subscene_added'), 0)
        elif action == "toggle_sub":
            if v.toggle_subscene(at=head):
                self.SetStatusText(S('STATUS_TEXT', 'now_a_sub_scene') if v.elements[head].sub else S('STATUS_TEXT', 'now_a_main_scene'), 0)
        elif action == "omit":
            v.toggle_omit(at=head)
        safe_focus(v)

    def update_title(self):
        bar = getattr(self, "tabbar", None)
        if bar is not None:
            bar.refresh()
        name = os.path.basename(self.path) if self.path else S('UI_TEXT', 'untitled')
        star = "*" if self.view.is_modified() else ""
        rev = ""
        if self.revision_mode:
            rev = S('UI_TEXT', 'revision_v0', v0=sc.rev_name(sc.rev_active(self.meta)))
        fmt = "" if self.meta.get("script_format", sc.DEFAULT_FORMAT) == sc.DEFAULT_FORMAT \
            else f"  [{self.meta.get('script_format')}]"
        lock = "  [protected]" if self.file_password else ""
        if self.restrictions is not None:
            lock += "  [read-only]"
        title = f"{star}{name}{rev}{fmt}{lock} - {APP_NAME}"
        ws = getattr(self, "workspace", None)
        if ws is not None:
            ws.set_title(f"{star}{name}{rev}{fmt}{lock}")
        if title != self._title:
            self._title = title
            self.SetTitle(title)
        self._status_misc()

    @staticmethod
    def _collect_places(els):
        locs, times = set(), set()
        for e in els:
            if e.kind != sc.SCENE or not e.text.strip():
                continue
            _, loc, tod = sc.parse_heading(e.text)
            parts = [x.strip() for x in (loc + " - " + tod if tod else loc).split(" - ") if x.strip()]
            if tod and len(parts) > 1:
                times.add(parts[-1])
                parts = parts[:-1]
            for i in range(1, len(parts) + 1):
                locs.add(" - ".join(parts[:i]))
        return sorted(locs), sorted(times)

    def _sug_visible(self):
        return self._sug is not None and self.sug.IsShown()

    def schedule_suggest(self):
        if not self.suggest_on:
            return
        if self._sug_call is None:
            self._sug_call = wx.CallLater(60, self.update_suggest)
        else:
            self._sug_call.Start(60)

    def hide_suggest(self):
        self._sug = None
        if self._sug_call is not None:
            self._sug_call.Stop()
        if self.sug.IsShown():
            self.sug.Hide()

    def on_activate(self, evt):
        if not evt.GetActive():
            self.hide_suggest()
            if self.menubar:
                self.menubar.set_mnemonics(False)
        evt.Skip()

    def on_toggle_suggest(self, evt):
        self.suggest_on = not self.suggest_on
        self.suggest_item.Check(self.suggest_on)
        self.config.WriteBool(S('UI_TEXT', 'suggest'), self.suggest_on)
        self.config.Flush()
        if not self.suggest_on:
            self.hide_suggest()

    def on_toggle_suggest_names(self, evt):
        self.suggest_names = self.suggest_names_item.IsChecked()
        self.config.WriteBool("SuggestNames", self.suggest_names)
        self.config.Flush()
        if not self.suggest_names:
            self.hide_suggest()

    def action_candidates(self, text, off):
        if off < len(text) and text[off].isalnum():
            return []
        before = text[:off]
        words = list(_NAME_WORD_RE.finditer(before))
        if not words or before[words[-1].end():] not in ("", " "):
            return []
        group = [words[-1]]
        for m in reversed(words[:-1]):
            if len(group) < 3 and before[m.end():group[0].start()] == " ":
                group.insert(0, m)
            else:
                break
        pool, seen_names = [], set()
        for n in self.characters:
            nu = n.strip().upper()
            if nu and nu not in seen_names:
                seen_names.add(nu)
                pool.append((nu, "character"))
        for loc in self.locations:
            for seg in loc.split(" - "):
                nu = seg.strip().upper()
                if nu and nu not in seen_names:
                    seen_names.add(nu)
                    pool.append((nu, "location"))
        for n in range(len(group), 0, -1):
            start = group[len(group) - n].start()
            typed = before[start:]
            if len(typed.strip()) < 2:
                continue
            tu = typed.upper()
            starts, wordhits, exact = [], [], False
            for nu, tag in pool:
                if nu == tu or nu == tu.rstrip():
                    exact = True
                    continue
                if nu.startswith(tu):
                    starts.append((nu, tag))
                elif n == 1 and tu == tu.rstrip() and any(w.startswith(tu) for w in nu.split()[1:]):
                    wordhits.append((nu, tag))
            if exact and not starts and n > 1:
                return []
            out = []
            for nu, tag in starts + wordhits:
                label = match_typed_case(nu, typed)
                out.append((label, "", start, off, f"{label}   ({S('DIALOG_LABELS', 'suggest_tag_' + tag)})"))
            if out:
                return out
        return []

    def on_suggest_lists(self, evt):
        with SuggestListsDialog(self) as dlg:
            if dlg.ShowModal() != wx.ID_OK:
                return
            vals = dlg.values()
        apply_suggest_lists(vals)
        save_suggest_lists(self.config)
        self.hide_suggest()
        self.schedule_suggest()

    def suggest_candidates(self, text, kind):
        up = text.upper()
        end = len(text)
        if kind in (sc.SHOT, sc.TRANSITION):
            if not text.strip():
                return []
            pool = SHOT_SUGGESTIONS if kind == sc.SHOT else TRANSITION_SUGGESTIONS
            suffix = " " if kind == sc.SHOT else ""
            return [(x, suffix, 0) for x in rank_matches(pool, up)]
        if kind == sc.SCENE:
            m = _PREFIX_RE.match(text)
            if not m:
                pre = [(p, " ", 0) for p in SCENE_PREFIXES if p.startswith(up) and p != up] if " " not in text else []
                if pre or len(up) < 2:
                    return pre
                return [(h, " - ", 0) for h in rank_matches(self.headings, up)]
            rest, rest_at = m.group(2), m.start(2)
            if " - " in rest:
                head, _, tail = rest.rpartition(" - ")
                tail_u, tail_at = tail.upper(), end - len(tail)
                pre_u = (head + " - ").upper()
                subs = [loc[len(pre_u):] for loc in self.locations if loc.startswith(pre_u) and loc != pre_u]
                out = [(x, " - ", tail_at) for x in rank_matches(subs, tail_u)]
                times = list(dict.fromkeys(list(sc.TIMES_OF_DAY) + self.times))
                out += [(t, "", tail_at) for t in times if t.startswith(tail_u) and t != tail_u]
                return out
            loc_u = rest.upper()
            return [(l, " - ", rest_at) for l in rank_matches(self.locations, loc_u)]
        if kind == sc.CHARACTER:
            k = text.rfind("(")
            if k >= 0 and ")" not in text[k:]:
                part = text[k:].upper()
                return [(x, "", k) for x in CHAR_EXTENSIONS if x.startswith(part) and x != part]
            if "(" in text:
                return []
            return [(n, "", 0) for n in rank_matches(self.characters, up)]
        return []

    def update_suggest(self):
        if not self.suggest_on or self.view.has_selection() or self.view.is_omitted_pos():
            return self.hide_suggest()
        ei, off = self.view.caret
        el = self.view.elements[ei]
        if el.kind == sc.ACTION and self.suggest_names:
            items, mode = self.action_candidates(el.text, off)[:ACTION_SUGGESTIONS], "action"
        elif el.kind in (sc.SCENE, sc.CHARACTER, sc.SHOT, sc.TRANSITION) and off == len(el.text):
            items, mode = self.suggest_candidates(el.text, el.kind)[:MAX_SUGGESTIONS], "list"
        else:
            return self.hide_suggest()
        if not items:
            return self.hide_suggest()
        self._sug = {"items": items, "nav": False, "mode": mode}
        pt, h = self.view.caret_screen_point()
        self.sug.popup_at([i[4] if len(i) > 4 else i[0] for i in items], pt.x, pt.y, h, self._tc("field_fg"), self._tc("field_bg"))

    def sug_key(self, evt):
        k = evt.GetKeyCode()
        lb = self.sug.lb
        if evt.ControlDown() or evt.AltDown() or evt.MetaDown():
            self.hide_suggest()
            return False
        if k in (wx.WXK_DOWN, wx.WXK_UP):
            n = lb.GetCount()
            lb.SetSelection((lb.GetSelection() + (1 if k == wx.WXK_DOWN else -1)) % n)
            self._sug["nav"] = True
            return True
        if k == wx.WXK_ESCAPE:
            self.hide_suggest()
            return True
        if k == wx.WXK_TAB and not evt.ShiftDown():
            self.on_sug_pick()
            return True
        if k in (wx.WXK_RETURN, wx.WXK_NUMPAD_ENTER) and not evt.ShiftDown():
            if self._sug.get("mode") == "action" and not self._sug.get("nav"):
                self.hide_suggest()
                return False
            self.on_sug_pick()
            return True
        if k in (wx.WXK_TAB, wx.WXK_LEFT, wx.WXK_RIGHT, wx.WXK_HOME, wx.WXK_END,
                 wx.WXK_PAGEUP, wx.WXK_PAGEDOWN, wx.WXK_RETURN):
            self.hide_suggest()
        return False

    def on_sug_pick(self, i=None):
        st = self._sug
        if not st:
            return
        if i is None:
            i = self.sug.lb.GetSelection()
        if not 0 <= i < len(st["items"]):
            return
        item = st["items"][i]
        label, suffix, rs = item[0], item[1], item[2]
        self.hide_suggest()
        ei = self.view.caret[0]
        el = self.view.elements[ei]
        re_to = item[3] if len(item) > 3 else len(el.text)
        self.view.replace_range(ei, rs, re_to, label + suffix, S('UI_TEXT', 'suggestion'))
        safe_focus(self.view)
        self.sync_ui()
        self.schedule_suggest()

    def _park_current(self):
        self.hide_suggest()
        self.show_title_page(False)
        self.view._flush_sessions()
        self.docs[self.doc_i].take(self)

    @contextlib.contextmanager
    def _no_flicker(self):
        self.Freeze()
        try:
            yield
        finally:
            self.Thaw()
            self.cur.Refresh(False)
            self.tabbar.Refresh(False)

    def _add_doc(self):
        with self._no_flicker():
            self._park_current()
            d = DocTab()
            self.docs.append(d)
            self.doc_i = len(self.docs) - 1
            d.give(self)

    def switch_tab(self, i):
        if i == self.doc_i or not 0 <= i < len(self.docs):
            return
        with self._no_flicker():
            self._park_current()
            self.doc_i = i
            self.docs[i].give(self)

    def next_tab(self, step):
        if len(self.docs) > 1:
            self.switch_tab((self.doc_i + step) % len(self.docs))

    def move_doc(self, i, j):
        cur = self.docs[self.doc_i]
        self.docs.insert(j, self.docs.pop(i))
        self.doc_i = self.docs.index(cur)
        self.tabbar.Refresh(False)

    def _is_pristine(self):
        v = self.view
        return (not self.path and not v.is_modified() and not v._undo
                and len(v.elements) == 1 and not v.elements[0].text)

    def _find_doc(self, path):
        try:
            want = os.path.normcase(os.path.realpath(path))
        except Exception:
            return -1
        for i, d in enumerate(self.docs):
            p = self.path if i == self.doc_i else d.path
            try:
                if p and os.path.normcase(os.path.realpath(p)) == want:
                    return i
            except Exception:
                pass
        return -1

    def close_tab(self, i):
        if not 0 <= i < len(self.docs):
            return False
        keep = self.docs[self.doc_i] if i != self.doc_i else None
        self.switch_tab(i)
        if not self.confirm_discard():
            return False
        self.drop_recovery(self.docs[self.doc_i].serial)
        del self.docs[self.doc_i]
        if not self.docs:
            DocTab._count = 0
            self.docs.append(DocTab())
            self.doc_i = 0
        else:
            self.doc_i = self.docs.index(keep) if keep in self.docs else min(self.doc_i, len(self.docs) - 1)
        self.docs[self.doc_i].give(self)
        return True

    def close_other_tabs(self, i):
        keep = self.docs[i]
        for d in [d for d in self.docs if d is not keep]:
            if d in self.docs and not self.close_tab(self.docs.index(d)):
                return
        self.switch_tab(self.docs.index(keep))

    def confirm_discard(self):
        if not self.view.is_modified():
            return True
        name = os.path.basename(self.path) if self.path else S('UI_TEXT', 'untitled')
        dlg = wx.MessageDialog(self, S('DIALOG_MESSAGES', 'save_changes_to', name=name), APP_NAME,
                               wx.YES_NO | wx.CANCEL | wx.ICON_QUESTION)
        dlg.SetYesNoCancelLabels(S('UI_TEXT', 'save'), S('UI_TEXT', 'don_t_save'), S('UI_TEXT', 'cancel'))
        r = dlg.ShowModal()
        dlg.Destroy()
        if r == wx.ID_YES:
            return self.on_save(None)
        return r == wx.ID_NO

    def new_document(self, force=False, fmt_name=None, tpl_path=None):
        tfile = None
        if tpl_path:
            try:
                tfile = sc.load_template(tpl_path)
            except Exception as ex:
                wx.MessageBox(S('DIALOG_MESSAGES', 'could_not_open_the_template', v1=os.path.basename(tpl_path), ex=ex), APP_NAME, wx.ICON_ERROR)
                return
        if not force:
            self._add_doc()
        self.path = None
        self.file_password = None
        self.restrictions = None
        self.meta = dict(sc.DEFAULT_META)
        tpl = sc.get_format(fmt_name) if fmt_name and not tfile else None
        if tfile:
            self.meta.update(tfile["meta"])
        elif tpl:
            self.meta["script_format"] = tpl["name"]
            self.meta.update(tpl["meta"])
        fmt = sc.apply_meta_format(self.meta)
        if tfile:
            starter = tfile["elements"]
            if not starter and not tfile.get("content", True):
                starter = [sc.Element(k, t) for k, t in fmt["starter"]]
        else:
            starter = [sc.Element(k, t) for k, t in fmt["starter"]] if tpl else []
        self.set_elements(starter or [sc.Element(sc.SCENE, "")])
        if len(starter) > 1 and not tfile:
            self.view.caret = self.view.anchor = (len(starter) - 1, 0)
            self.view.relayout()
            self.view.ensure_caret_visible()
        wx.CallAfter(self._fill_format_menu)
        self.update_title()
        self.refresh_side()
        self.sync_ui()
        safe_focus(self.view)

    def on_new(self, evt):
        self.new_document()

    def on_save_template(self, evt=None):
        if not self.can("save_as"):
            return self.deny(S('UI_TEXT', 'saving_it_as_a_template'), box=True)
        self.view._flush_sessions()
        if not sc.TEMPLATES_DIR:
            wx.MessageBox(S('DIALOG_MESSAGES', 'there_is_no_folder_for_templates_on_this'), APP_NAME, wx.ICON_ERROR)
            return
        cur = sc.get_format(self.meta.get("script_format", sc.DEFAULT_FORMAT))
        default = (self.meta.get("title") or "").strip() or (cur["name"] if cur else S('UI_TEXT', 'my_template'))
        with TemplateInfoDialog(self, default) as dlg:
            if dlg.ShowModal() != wx.ID_OK:
                return
            name, desc = dlg.get_values()
            with_text = dlg.include_text()
        old = next((t for t in sc.list_templates() if t["name"].lower() == name.lower()), None)
        if old:
            if wx.MessageBox(S('DIALOG_MESSAGES', 'a_template_called_already_exists_replace_it', v1=old['name']), APP_NAME,
                             wx.YES_NO | wx.NO_DEFAULT | wx.ICON_QUESTION) != wx.YES:
                return
            path = old["path"]
        else:
            path = sc.unique_template_path(name)
        try:
            os.makedirs(sc.TEMPLATES_DIR, exist_ok=True)
            sc.save_template(path, self.get_elements(), self.meta, name, desc, content=with_text)
        except Exception as ex:
            wx.MessageBox(S('DIALOG_MESSAGES', 'could_not_save_the_template', ex=ex), APP_NAME, wx.ICON_ERROR)
            return
        self._fill_format_menu()
        self.SetStatusText(S('STATUS_TEXT', 'template_saved_file_new_from_template', name=name), 0)

    def on_import_template(self, evt=None):
        wild = S('UI_TEXT', 'kinowright_templates_v0_v1_all_files', v0=", ".join("*" + e for e in sc.TEMPLATE_EXTS), v1=";".join("*" + e for e in sc.TEMPLATE_EXTS))
        with wx.FileDialog(self, S('DIALOG_TITLES', 'import_template'), wildcard=wild,
                           style=wx.FD_OPEN | wx.FD_FILE_MUST_EXIST | wx.FD_MULTIPLE) as dlg:
            if dlg.ShowModal() != wx.ID_OK:
                return
            paths = dlg.GetPaths()
        added, errors = [], []
        for p in paths:
            try:
                added.append(sc.import_template(p)["name"])
            except Exception as ex:
                errors.append(f"{os.path.basename(p)}: {ex}")
        self._fill_format_menu()
        if errors:
            wx.MessageBox(S('DIALOG_MESSAGES', 'could_not_import', v1="\n".join(errors)), APP_NAME, wx.ICON_ERROR)
        if added:
            self.SetStatusText(S('STATUS_TEXT', 'imported', v1=", ".join(added)), 0)

    def on_open_templates_folder(self, evt=None):
        try:
            os.makedirs(sc.TEMPLATES_DIR, exist_ok=True)
            open_external(sc.TEMPLATES_DIR)
        except Exception as ex:
            wx.MessageBox(S('DIALOG_MESSAGES', 'could_not_open_the_templates_folder', ex=ex), APP_NAME, wx.ICON_ERROR)

    def show_start_screen(self, startup=False):
        if startup and not self.config.ReadBool("ShowStartScreen", True):
            return
        with StartScreen(self) as dlg:
            dlg.ShowModal()
            action = dlg.action
            self.config.WriteBool("ShowStartScreen", dlg.show_at_start.GetValue())
            self.config.Flush()
        if not action:
            return
        kind, arg = action
        if kind == "new":
            if not self._is_pristine():
                self.new_document()
        elif kind == "template":
            self.new_document(force=self._is_pristine(), fmt_name=arg)
        elif kind == "templatefile":
            self.new_document(force=self._is_pristine(), tpl_path=arg)
        elif kind == "open":
            self.on_open(None)
        elif kind == "recent":
            self.open_path(arg)

    def on_open(self, evt):
        wild = (S('UI_TEXT', 'scripts_kwx_osf_fdx_fountain_txt_template'))
        with wx.FileDialog(self, S('DIALOG_TITLES', 'open_script'), wildcard=wild, style=wx.FD_OPEN | wx.FD_FILE_MUST_EXIST) as dlg:
            if dlg.ShowModal() == wx.ID_OK:
                self.open_path(dlg.GetPath(), checked=True)

    def on_recent(self, evt):
        self.open_path(self.history.GetHistoryFile(evt.GetId() - wx.ID_FILE1))

    def open_path(self, path, checked=False):
        if sc.is_template_path(path):
            self.new_document(force=self._is_pristine(), tpl_path=path)
            return
        ext = os.path.splitext(path)[1].lower()
        if ext in NATIVE_EXTS:
            i = self._find_doc(path)
            if i >= 0:
                self.switch_tab(i)
                self.SetStatusText(S('STATUS_TEXT', 'already_open', path=path), 0)
                return
        try:
            native = ext in NATIVE_EXTS
            if native:
                loaded = self._load_native_asking(path)
                if loaded is None:
                    return
                _xml, els, meta, password, perms = loaded
            elif ext in sio.IMPORT_EXTS or os.path.isdir(path):
                els, meta = sio.read_any(path)
            elif ext == ".fdx":
                with open(path, "rb") as f:
                    els, meta = sc.from_fdx(f.read())
            else:
                with open(path, "rb") as f:
                    text = sio.decode_text(f.read())
                if sio.looks_like_indented_text(text):
                    els, meta = sio.from_plain_text(text)
                else:
                    els, meta = sc.from_fountain(text)
        except Exception as ex:
            wx.MessageBox(S('DIALOG_MESSAGES', 'could_not_open', v1=os.path.basename(path), ex=ex), APP_NAME, wx.ICON_ERROR)
            return
        if not self._is_pristine():
            self._add_doc()
        if native:
            self.meta = {**sc.DEFAULT_META, **meta}
            sc.apply_meta_format(self.meta)
            self.set_elements(els)
            self.path = path
            self.restrictions = perms
            self.file_password = None if perms is not None else password
            self.history.AddFileToHistory(path)
        else:
            self.load_elements(els, meta)
        self._fill_format_menu()
        self.update_title()
        self.refresh_side()
        self.sync_ui()
        wx.CallAfter(self.warn_font)

    def _load_native_asking(self, path):
        if not sc.is_protected(path):
            xml, els, meta, perms = sc.load_native_ex(path)
            return xml, els, meta, None, perms
        msg = S('UI_TEXT', 'this_script_is_password_protected_password')
        for _ in range(5):
            with wx.PasswordEntryDialog(self, msg, os.path.basename(path)) as dlg:
                theme_dialog(dlg, self)
                if dlg.ShowModal() != wx.ID_OK:
                    return None
                pw = dlg.GetValue()
            try:
                xml, els, meta, perms = sc.load_native_ex(path, pw)
                return xml, els, meta, pw, perms
            except sc.WrongPassword:
                msg = S('UI_TEXT', 'that_password_is_not_right_try_again')
        raise ValueError(S('UI_TEXT', 'too_many_wrong_passwords'))

    def load_elements(self, els, meta):
        self.path = None
        self.file_password = None
        self.restrictions = None
        self.meta = {**sc.DEFAULT_META, **meta}
        sc.apply_meta_format(self.meta)
        self.set_elements(els)
        self.view.mark_dirty()

    def on_save(self, evt):
        if self.restrictions is not None:
            self.SetStatusText(S('STATUS_TEXT', 'this_script_is_a_read_only_file_there_is'), 0)
            return True
        self.view._flush_sessions()
        if not self.path:
            return self.on_save_as(evt)
        self._auto_version()
        try:
            sc.save_native(self.path, b"", self.get_elements(), self.meta, password=self.file_password)
        except Exception as ex:
            wx.MessageBox(S('DIALOG_MESSAGES', 'could_not_save', ex=ex), APP_NAME, wx.ICON_ERROR)
            return False
        self.view.discard_edits()
        self.update_title()
        self.SetStatusText(S('STATUS_TEXT', 'saved', path=self.path), 0)
        self._restart_autosave()
        return True

    def on_save_all(self, evt=None):
        self.view._flush_sessions()
        start = self.docs[self.doc_i]
        saved = skipped = 0
        for d in list(self.docs):
            if d not in self.docs:
                continue
            cur = d is self.docs[self.doc_i]
            mod = self.view.is_modified() if cur else d.modified
            if not mod:
                continue
            if (self.restrictions if cur else d.restrictions) is not None:
                skipped += 1
                continue
            if cur or not d.path:
                if not cur:
                    self.switch_tab(self.docs.index(d))
                if not self.on_save(None):
                    break
                saved += 1
            else:
                try:
                    sc.save_native(d.path, b"", [e.clone() for e in sc.ensure_uids(d.elements)], d.meta, password=d.password)
                    d.saved = d.version
                    saved += 1
                except Exception as ex:
                    wx.MessageBox(S('DIALOG_MESSAGES', 'could_not_save_2', v1=os.path.basename(d.path), ex=ex), APP_NAME, wx.ICON_ERROR)
                    break
        if start in self.docs and self.docs[self.doc_i] is not start:
            self.switch_tab(self.docs.index(start))
        self.tabbar.refresh()
        self.update_title()
        self.sync_ui()
        if saved:
            self._restart_autosave()
        msg = S('UI_TEXT', 'saved_d_script_s') % (saved, "" if saved == 1 else "s") if saved else S('UI_TEXT', 'nothing_to_save')
        if skipped:
            msg += S('UI_TEXT', 'd_read_only_skipped') % skipped
        self.SetStatusText(msg, 0)

    def on_save_as(self, evt):
        ro = self.restrictions
        if ro is not None and not ro.get("save_as"):
            self.deny(S('UI_TEXT', 'saving_a_copy_of_it'), box=True)
            return False
        name = os.path.splitext(os.path.basename(self.path))[0] if self.path else (self.meta.get("title") or S('UI_TEXT', 'untitled'))
        with wx.FileDialog(self, S('DIALOG_TITLES', 'save_script'), defaultFile=name + NATIVE_EXT,
                           wildcard=S('UI_TEXT', 'kinowright_xml_kwx_kwx_open_screenplay_format'),
                           style=wx.FD_SAVE | wx.FD_OVERWRITE_PROMPT) as dlg:
            if dlg.ShowModal() != wx.ID_OK:
                return False
            path = dlg.GetPath()
        if not path.lower().endswith(NATIVE_EXTS):
            path += NATIVE_EXT
        old_path = self.path
        self.path = path
        self.history.AddFileToHistory(path)
        if ro is not None:
            self.restrictions = None
            self.file_password = None
        ok = self.on_save(None)
        if not ok and ro is not None:
            self.restrictions, self.path = ro, old_path
        return ok

    def on_close(self, evt):
        self.stop_table_read()
        if evt.CanVeto():
            for i in range(len(self.docs)):
                mod = self.view.is_modified() if i == self.doc_i else self.docs[i].modified
                if mod:
                    self.switch_tab(i)
                    if not self.confirm_discard():
                        evt.Veto()
                        return
        self._autosave_timer.Stop()
        self._as_tick.Stop()
        self._recovery_timer.Stop()
        if evt.CanVeto():
            self.drop_recovery()
        else:
            self.on_recovery_tick()
        if self._refresh_call:
            self._refresh_call.Stop()
        self.view._blink_timer.Stop()
        self.history.Save(self.config)
        self.config.Flush()
        self.Destroy()

    RECOVERY_MS = 5000

    def _rec_dir(self):
        try:
            d = os.path.join(wx.StandardPaths.Get().GetUserDataDir(), "recovery")
            os.makedirs(d, exist_ok=True)
            return d
        except Exception:
            return None

    @staticmethod
    def _rec_remove(base):
        for ext in (".kwx", ".json"):
            try:
                os.remove(base + ext)
            except OSError:
                pass

    @staticmethod
    def _pid_alive(pid):
        if pid == os.getpid():
            return True
        try:
            if sys.platform.startswith("win"):
                import ctypes
                k32 = ctypes.windll.kernel32
                h = k32.OpenProcess(0x1000, False, pid)
                if not h:
                    return k32.GetLastError() == 5
                code = ctypes.c_ulong()
                ok = k32.GetExitCodeProcess(h, ctypes.byref(code))
                k32.CloseHandle(h)
                return bool(ok) and code.value == 259
            os.kill(pid, 0)
            return True
        except PermissionError:
            return True
        except Exception:
            return False

    def on_recovery_tick(self, evt=None):
        try:
            self.cache_unsaved()
        except Exception:
            pass

    def cache_unsaved(self):
        d = self._rec_dir()
        if not d:
            return
        for i, doc in enumerate(self.docs):
            cur = i == self.doc_i
            mod = self.view.is_modified() if cur else doc.modified
            restr = self.restrictions if cur else doc.restrictions
            base = os.path.join(d, "%d-%d" % (os.getpid(), doc.serial))
            if not mod or restr is not None:
                if self._rec_ver.pop(doc.serial, None) is not None:
                    self._rec_remove(base)
                continue
            ver = self.view._version if cur else doc.version
            if self._rec_ver.get(doc.serial) == ver:
                continue
            if cur:
                els, meta, pw, path = self.get_elements(), self.meta, self.file_password, self.path
            else:
                els, meta, pw, path = [e.clone() for e in doc.elements], doc.meta, doc.password, doc.path
            sc.save_native(base + ".kwx", b"", els, meta, password=pw)
            with open(base + ".json", "w", encoding="utf-8") as fh:
                json.dump({"path": path or "", "name": os.path.basename(path) if path else doc.name(None)}, fh)
            self._rec_ver[doc.serial] = ver

    def drop_recovery(self, serial=None):
        d = self._rec_dir()
        if not d:
            return
        for doc in self.docs:
            if serial is None or doc.serial == serial:
                self._rec_remove(os.path.join(d, "%d-%d" % (os.getpid(), doc.serial)))
                self._rec_ver.pop(doc.serial, None)

    def offer_recovery(self):
        d = self._rec_dir()
        if not d:
            return False
        found = []
        for fn in sorted(os.listdir(d)):
            m = re.fullmatch(r"(\d+)-(\d+)\.kwx", fn)
            if not m or self._pid_alive(int(m.group(1))):
                continue
            base = os.path.join(d, fn[:-4])
            try:
                with open(base + ".json", encoding="utf-8") as fh:
                    info = json.load(fh)
            except Exception:
                info = {}
            found.append((base, info.get("name") or S('UI_TEXT', 'untitled'), info.get("path") or ""))
        if not found:
            return False
        lines = "\n".join("  \u2022 " + n + ((" (" + p + ")") if p else "") for _b, n, p in found)
        dlg = wx.MessageDialog(self, S('DIALOG_MESSAGES', 'did_not_close_properly_last_time_these') % (APP_NAME, lines), S('DIALOG_TITLES', 'recover_unsaved_work'), wx.YES_NO | wx.ICON_QUESTION)
        dlg.SetYesNoLabels(S('UI_TEXT', 'recover'), S('UI_TEXT', 'discard'))
        r = dlg.ShowModal()
        dlg.Destroy()
        for base, name, _p in found:
            if r == wx.ID_YES:
                try:
                    loaded = self._load_native_asking(base + ".kwx")
                    if loaded is None:
                        continue
                    _x, els, meta, password, _perms = loaded
                    if not self._is_pristine():
                        self._add_doc()
                    self.path = None
                    self.restrictions = None
                    self.file_password = password
                    self.meta = {**sc.DEFAULT_META, **meta}
                    sc.apply_meta_format(self.meta)
                    self.set_elements(els)
                    self.view.mark_dirty()
                except Exception as ex:
                    wx.MessageBox(S('DIALOG_MESSAGES', 'could_not_recover') % (name, ex), APP_NAME, wx.ICON_ERROR)
                    try:
                        os.replace(base + ".kwx", base + ".bad")
                    except OSError:
                        pass
                    continue
            self._rec_remove(base)
        if r == wx.ID_YES:
            self._fill_format_menu()
            self.update_title()
            self.refresh_side()
            self.sync_ui()
        return r == wx.ID_YES

    def _save_autosave_prefs(self):
        c = self.config
        c.WriteBool("AutosaveOn", self.autosave_on)
        c.WriteInt("AutosaveSecs", self.autosave_secs)
        c.Flush()

    def _autosave_shown(self):
        return "autosave" in self._status_keys

    def _sync_autosave_tick(self):
        if self._autosave_shown():
            self._as_tick.Start(1000)
        else:
            self._as_tick.Stop()
        self._update_autosave_label()

    def _apply_autosave(self):
        self._autosave_timer.Stop()
        if self.autosave_on:
            self._autosave_timer.Start(self.autosave_secs * 1000)
            self._autosave_next = time.time() + self.autosave_secs
        self._sync_autosave_tick()

    def _restart_autosave(self):
        if self.autosave_on:
            self._apply_autosave()

    def _update_autosave_label(self):
        if not self._autosave_shown():
            return
        if self.autosave_on:
            left = max(0, int(round(self._autosave_next - time.time())))
            h, rem = divmod(left, 3600)
            m, sec = divmod(rem, 60)
            t = f"{h}:{m:02d}:{sec:02d}" if h else f"{m}:{sec:02d}"
            txt = S('DIALOG_LABELS', 'autosave_in', t=t)
        else:
            txt = S('DIALOG_LABELS', 'autosave_off')
        self._status_set("autosave", txt)

    def on_toggle_autosave(self, evt):
        self.autosave_on = self.autosave_item.IsChecked()
        self._save_autosave_prefs()
        self._apply_autosave()

    def on_toggle_autosave_timer(self, evt):
        self._set_autosave_show(self.autosave_timer_item.IsChecked())

    def _set_autosave_show(self, show):
        keys = [k for k in self._status_keys if k != "autosave"]
        if show:
            keys.append("autosave")
        self._status_keys = keys
        self._save_layout_prefs()
        self._apply_status_items(refresh=False)
        self.statusbar.Refresh()

    def on_autosave_options(self, evt):
        with AutosaveDialog(self, self.autosave_on, self.autosave_secs, self._autosave_shown()) as dlg:
            if dlg.ShowModal() != wx.ID_OK:
                return
            on, secs, show = dlg.result()
        self.autosave_on, self.autosave_secs = on, secs
        self.autosave_item.Check(on)
        self._save_autosave_prefs()
        self._apply_autosave()
        if show != self._autosave_shown():
            self._set_autosave_show(show)

    def on_autosave(self, evt):
        self._autosave_next = time.time() + self.autosave_secs
        if self.path and self.view.is_modified():
            self.on_save(None)
        for i, d in enumerate(self.docs):
            if i != self.doc_i and d.path and d.modified:
                try:
                    sc.save_native(d.path, b"", [e.clone() for e in sc.ensure_uids(d.elements)], d.meta, password=d.password)
                    d.saved = d.version
                except Exception:
                    pass
        self.tabbar.refresh()

    IMPORT_WILD = {
        "fdx": S('UI_TEXT', 'final_draft_fdx_fdx'),
        "fountain": S('UI_TEXT', 'fountain_text_fountain_txt_fountain_txt_all'),
        "celtx": S('UI_TEXT', 'celtx_celtx_celtx'), "highland": S('UI_TEXT', 'highland_highland_highland'),
        "html": S('UI_TEXT', 'html_html_htm_html_htm'), "docx": S('UI_TEXT', 'word_docx_docx'), "odt": "OpenDocument (*.odt)|*.odt", "rtf": S('UI_TEXT', 'rich_text_rtf_rtf'),
        "pdf": S('UI_TEXT', 'screenplay_pdf_pdf_pdf'),
        "scriv": S('UI_TEXT', 'scrivener_project_scriv_scrivx_scriv_scrivx'),
        "sbx": "StudioBinder (*.sbx)|*.sbx", "fadein": S('UI_TEXT', 'fade_in_fadein_fadein'),
    }

    def import_file(self, which):
        if which == "scriv" and sys.platform != "darwin":
            with wx.DirDialog(self, S('DIALOG_TITLES', 'choose_the_scrivener_project_folder_the'),
                              style=wx.DD_DIR_MUST_EXIST) as dlg:
                if dlg.ShowModal() == wx.ID_OK:
                    self.open_path(dlg.GetPath(), checked=True)
            return
        wild = self.IMPORT_WILD.get(which, "All files|*.*")
        with wx.FileDialog(self, S('DIALOG_TITLES', 'import'), wildcard=wild, style=wx.FD_OPEN | wx.FD_FILE_MUST_EXIST) as dlg:
            if dlg.ShowModal() == wx.ID_OK:
                self.open_path(dlg.GetPath(), checked=True)

    def export_as(self, label, ext, builder, suffix="", note=""):
        if not self.can("export"):
            return self.deny("exporting it", box=True)
        base = os.path.splitext(os.path.basename(self.path))[0] if self.path else (self.meta.get("title") or S('UI_TEXT', 'untitled'))
        with wx.FileDialog(self, S('DIALOG_TITLES', 'export', label=label), defaultFile=base + suffix + ext,
                           wildcard=f"{label} (*{ext})|*{ext}", style=wx.FD_SAVE | wx.FD_OVERWRITE_PROMPT) as dlg:
            if dlg.ShowModal() != wx.ID_OK:
                return
            path = dlg.GetPath()
        try:
            data = builder()
            with open(path, "wb") as f:
                f.write(data if isinstance(data, bytes) else data.encode("utf-8"))
            self.SetStatusText(S('STATUS_TEXT', 'exported', path=path), 0)
        except Exception as ex:
            wx.MessageBox(S('DIALOG_MESSAGES', 'export_failed', ex=ex), APP_NAME, wx.ICON_ERROR)
            return
        if note:
            wx.MessageBox(note, label, wx.ICON_INFORMATION)

    def ask_rev_export(self):
        mode = self.meta.get("rev_export") or "tint"
        if not any(e.rev for e in self.view.elements):
            return mode
        labels = [lab for _k, lab in sc.REV_EXPORT_MODES]
        dlg = wx.SingleChoiceDialog(self, S('DIALOG_MESSAGES', 'how_should_revisions_look_in_the_pdf'), S('DIALOG_TITLES', 'export_pdf'), labels)
        theme_dialog(dlg, self)
        dlg.SetSelection(max(0, [k for k, _l in sc.REV_EXPORT_MODES].index(mode)
                             if mode in [k for k, _l in sc.REV_EXPORT_MODES] else 0))
        try:
            if dlg.ShowModal() != wx.ID_OK:
                return None
            mode = sc.REV_EXPORT_MODES[dlg.GetSelection()][0]
        finally:
            dlg.Destroy()
        self.meta["rev_export"] = mode
        return mode

    def on_export_pdf(self, evt):
        if not self.can("export"):
            return self.deny("exporting it", box=True)
        has_rev = any(e.rev for e in self.view.elements)
        with PdfExportDialog(self, self.meta, has_rev, self._pdf_prefs) as dlg:
            if dlg.ShowModal() != wx.ID_OK:
                return
            opts = dlg.values()
        if opts["rev_mode"]:
            self.meta["rev_export"] = opts["rev_mode"]
        self._pdf_prefs = opts["prefs"]
        self.export_as("PDF", ".pdf", lambda: self.pdf_bytes(opts["rev_mode"], **opts["build"]))

    def on_export_reports(self, evt=None):
        if not self.can("export"):
            return self.deny("exporting it", box=True)
        with ReportsExportDialog(self, self.meta, self._pdf_prefs) as dlg:
            if dlg.ShowModal() != wx.ID_OK:
                return
            opts = dlg.values()
        self._pdf_prefs = dict(self._pdf_prefs, reports=opts["reports"])
        self.export_as(S('UI_TEXT', 'reports_pdf'), ".pdf", lambda: self.pdf_bytes(None, **opts["build"]), suffix=S('UI_TEXT', 'reports_2'))

    def on_page_setup(self, evt=None):
        with PageSetupDialog(self, self.meta) as dlg:
            if dlg.ShowModal() != wx.ID_OK:
                return
            vals = dlg.values()
        with self.view.undoable(S('UI_TEXT', 'page_setup_2')):
            self.meta.update(vals)
            sc.apply_meta_format(self.meta, remember=False)
            if self.meta.get("pages_locked"):
                self.meta["lock_first"] = str(vals["page_start"])
        self.meta_changed()
        self.SetStatusText(S('STATUS_TEXT', 'page_2', v1=sc.page_label(self.meta)), 0)

    def on_watermark(self, evt=None):
        with WatermarkDialog(self, self.meta.get("watermark")) as dlg:
            if dlg.ShowModal() != wx.ID_OK:
                return
            wm = dlg.values()
        with self.view.undoable(S('UI_TEXT', 'watermark')):
            self.meta["watermark"] = wm
        self.meta_changed()
        self.SetStatusText(S('STATUS_TEXT', 'watermark', v1=wm["text"]) if wm else S('STATUS_TEXT', 'watermark_removed'), 0)

    def on_export_readonly(self, evt=None):
        if self.restrictions is not None:
            wx.MessageBox(S('DIALOG_MESSAGES', 'this_script_is_already_a_read_only_file'), APP_NAME, wx.ICON_INFORMATION)
            return
        self.view._flush_sessions()
        with ReadOnlyExportDialog(self) as dlg:
            if dlg.ShowModal() != wx.ID_OK:
                return
            perms, pw = dlg.values()
        base = os.path.splitext(os.path.basename(self.path))[0] if self.path else (self.meta.get("title") or S('UI_TEXT', 'untitled'))
        with wx.FileDialog(self, S('DIALOG_TITLES', 'save_read_only_script'), defaultFile=base + " (read-only)" + NATIVE_EXT,
                           wildcard=S('UI_TEXT', 'kinowright_read_only_script_kwx_kwx'),
                           style=wx.FD_SAVE | wx.FD_OVERWRITE_PROMPT) as fd:
            if fd.ShowModal() != wx.ID_OK:
                return
            path = fd.GetPath()
        if not path.lower().endswith(NATIVE_EXT):
            path += NATIVE_EXT
        if self.path and os.path.normcase(os.path.abspath(path)) == os.path.normcase(os.path.abspath(self.path)):
            wx.MessageBox(S('DIALOG_MESSAGES', 'choose_another_file_name_a_read_only_script'), APP_NAME, wx.ICON_WARNING)
            return
        try:
            sc.save_restricted(path, self.get_elements(), self.meta, perms, password=pw or None)
        except Exception as ex:
            wx.MessageBox(S('DIALOG_MESSAGES', 'could_not_save_the_read_only_script', ex=ex), APP_NAME, wx.ICON_ERROR)
            return
        self.SetStatusText(S('STATUS_TEXT', 'saved_read_only_script', path=path), 0)

    def on_protect_file(self, evt=None):
        with FilePasswordDialog(self, bool(self.file_password)) as dlg:
            if dlg.ShowModal() != wx.ID_OK:
                return
            pw = dlg.value()
        self.file_password = pw or None
        self.view.mark_dirty()
        self.update_title()
        self.SetStatusText(S('STATUS_TEXT', 'it_takes_effect_when_you_save', v1=S('STATUS_TEXT', 'password_set') if pw else S('STATUS_TEXT', 'password_removed')), 0)

    SHARE_KINDS = {
        "pdf": ("PDF", ".pdf"), "docx": (S('UI_TEXT', 'word'), ".docx"), "fdx": (S('UI_TEXT', 'final_draft'), ".fdx"),
        "fountain": (S('UI_TEXT', 'fountain'), ".fountain"), "kwx": (S('UI_TEXT', 'kinowright_script'), None),
    }

    def _share_base(self):
        base = os.path.splitext(os.path.basename(self.path))[0] if self.path else (self.meta.get("title") or S('UI_TEXT', 'untitled'))
        base = re.sub(r'[\\/:*?"<>|]+', "_", base).strip() or S('UI_TEXT', 'untitled')
        return base

    def _reveal_in_folder(self, path):
        try:
            if sys.platform.startswith("win"):
                subprocess.Popen(["explorer", "/select,", os.path.normpath(path)])
            elif sys.platform == "darwin":
                subprocess.Popen(["open", "-R", path])
            else:
                subprocess.Popen(["xdg-open", os.path.dirname(path)])
        except Exception:
            pass

    def _put_file_on_clipboard(self, path):
        ok = False
        try:
            if wx.TheClipboard.Open():
                try:
                    data = wx.FileDataObject()
                    data.AddFile(path)
                    ok = wx.TheClipboard.SetData(data)
                finally:
                    wx.TheClipboard.Close()
        except Exception:
            ok = False
        return bool(ok)

    def share_script(self, kind):
        if not self.can("export"):
            return self.deny("sharing it", box=True)
        label, ext = self.SHARE_KINDS[kind]
        if ext is None:
            ext = NATIVE_EXT
        self.view._flush_sessions()
        title = self.meta.get("title") or self._share_base()
        try:
            folder = tempfile.mkdtemp(prefix="Kinowright_share_")
            path = os.path.join(folder, self._share_base() + ext)
            if kind == "pdf":
                data = self.pdf_bytes(self.meta.get("rev_export") if any(e.rev for e in self.view.elements) else None)
            elif kind == "docx":
                data = sx.to_docx(self.get_elements(), self.meta)
            elif kind == "fdx":
                data = sc.to_fdx(self.get_elements(), self.meta)
            elif kind == "fountain":
                data = sc.to_fountain(self.get_elements(), self.meta)
            else:
                sc.save_native(path, b"", [e.clone() for e in self.get_elements()], self.meta, password=self.file_password)
                data = None
            if data is not None:
                with open(path, "wb") as f:
                    f.write(data if isinstance(data, bytes) else data.encode("utf-8"))
        except Exception as ex:
            wx.MessageBox(S('DIALOG_MESSAGES', 'export_failed', ex=ex), APP_NAME, wx.ICON_ERROR)
            return
        on_clip = self._put_file_on_clipboard(path)
        subject = urllib.parse.quote(S('DIALOG_MESSAGES', 'share_email_subject', title=title))
        body = urllib.parse.quote(S('DIALOG_MESSAGES', 'share_email_body', title=title, name=os.path.basename(path)))
        self.SetStatusText(S('STATUS_TEXT', 'share_ready', path=path), 0)
        if not getattr(self, "_share_hint_off", False):
            msg = (S('DIALOG_MESSAGES', 'share_ready', label=label, name=os.path.basename(path))
                   + S('DIALOG_MESSAGES', 'share_ready_clip' if on_clip else 'share_ready_drag'))
            dlg = wx.RichMessageDialog(self, msg, S('DIALOG_TITLES', 'share_script'), wx.OK | wx.ICON_INFORMATION)
            dlg.ShowCheckBox(S('DIALOG_MESSAGES', 'share_hint_off'))
            try:
                dlg.ShowModal()
                if dlg.IsCheckBoxChecked():
                    self._share_hint_off = True
            finally:
                dlg.Destroy()
        safe_focus(self.view)
        wx.CallAfter(self._launch_mail, f"mailto:?subject={subject}&body={body}", path)

    def _launch_mail(self, url, path):
        try:
            open_external(url)
        except Exception:
            pass
        self._reveal_in_folder(path)

    def on_copy_script_text(self, evt=None):
        if not self.can("export"):
            return self.deny("copying it", box=True)
        try:
            text = sc.to_text(self.get_elements(), self.meta)
            if isinstance(text, bytes):
                text = text.decode("utf-8", "replace")
            if wx.TheClipboard.Open():
                try:
                    wx.TheClipboard.SetData(wx.TextDataObject(text))
                finally:
                    wx.TheClipboard.Close()
                self.SetStatusText(S('STATUS_TEXT', 'script_copied_as_text'), 0)
        except Exception as ex:
            wx.MessageBox(S('DIALOG_MESSAGES', 'export_failed', ex=ex), APP_NAME, wx.ICON_ERROR)

    def on_show_in_folder(self, evt=None):
        if not self.path or not os.path.exists(self.path):
            wx.MessageBox(S('DIALOG_MESSAGES', 'save_the_script_first_to_show_its_folder'), APP_NAME, wx.ICON_INFORMATION)
            return
        self._reveal_in_folder(self.path)

    def on_compare_merge(self, evt=None):
        if self.restrictions is not None:
            return self.deny("changing it", box=True)
        with wx.FileDialog(self, S('DIALOG_TITLES', 'choose_the_other_copy'), wildcard=S('UI_TEXT', 'kinowright_script_kwx_osf_kwx_osf'),
                           style=wx.FD_OPEN | wx.FD_FILE_MUST_EXIST) as dlg:
            if dlg.ShowModal() != wx.ID_OK:
                return
            path = dlg.GetPath()
        try:
            res = self._load_native_asking(path)
        except Exception as ex:
            wx.MessageBox(S('DIALOG_MESSAGES', 'could_not_open_the_file', ex=ex), APP_NAME, wx.ICON_ERROR)
            return
        if res is None:
            return
        theirs = res[1]
        v = self.view
        v._flush_sessions()
        mine = v.get_elements()
        changes, mode = sm.compare(mine, theirs)
        name = os.path.basename(path)
        if not changes:
            wx.MessageBox(S('DIALOG_MESSAGES', 'scripts_have_the_same_content', name=name), S('DIALOG_TITLES', 'compare_merge'), wx.ICON_INFORMATION)
            return
        with CompareMergeDialog(self, changes, mine, theirs, mode, name) as dlg:
            if dlg.ShowModal() != wx.ID_OK:
                return
            accepted = dlg.accepted()
        if not accepted:
            return
        merged = sm.merge(mine, theirs, changes, accepted)
        if not merged:
            merged = [sc.Element(sc.SCENE, "")]
        for e in merged:
            if len(e.fmt) != len(e.text):
                e.fmt = []
        with v.undoable(S('UI_TEXT', 'merge_changes')) as rec:
            v.elements[:] = merged
            sc.ensure_uids(v.elements)
            sc.settle_revisions(v.elements)
            v.caret = (min(v.caret[0], len(v.elements) - 1), 0)
            v.anchor = v.caret
            rec.elements = True
        v._after_edit()
        self.SetStatusText(S('STATUS_TEXT', 'merged_changes', n=len(accepted), name=name), 0)

    def on_print(self, evt):
        if not self.can("print"):
            return self.deny(S('UI_TEXT', 'printing_it_or_previewing_the_print'), box=True)
        try:
            fd, tmp = tempfile.mkstemp(suffix=".pdf", prefix="Kinowright_")
            with os.fdopen(fd, "wb") as f:
                f.write(self.pdf_bytes())
            open_external(tmp)
            self.SetStatusText(S('STATUS_TEXT', 'opened_a_pdf_in_your_viewer_print_from_there'), 0)
        except Exception as ex:
            wx.MessageBox(S('DIALOG_MESSAGES', 'could_not_prepare_the_print_file', ex=ex), APP_NAME, wx.ICON_ERROR)

    def on_title_page(self, evt):
        self.show_title_page(not self.title_mode)

    def on_title_setup(self, evt=None):
        with TitleSetupDialog(self, self.meta) as dlg:
            if dlg.ShowModal() != wx.ID_OK:
                return
            vals = dlg.values()
        with self.view.undoable(S('UI_TEXT', 'title_page_setup_2')):
            self.meta["title_style"] = vals["style"]
            self.meta["season_episode"] = vals["season_episode"]
            self.meta["images"] = vals["pool"]
            self.meta["title_images"] = vals["items"]
            self.meta["title_font_family"] = vals["font"]
        self.meta_changed()
        self.show_title_page(True)
        self.SetStatusText(S('STATUS_TEXT', 'title_page', v1=dict(sc.TITLE_STYLES)[vals["style"]]), 0)

    def on_insert_image(self, evt=None):
        if self.title_mode:
            self.on_title_setup()
            return
        with wx.FileDialog(self, S('DIALOG_TITLES', 'insert_image'), wildcard=IMAGE_WILDCARD,
                           style=wx.FD_OPEN | wx.FD_FILE_MUST_EXIST) as dlg:
            if dlg.ShowModal() != wx.ID_OK:
                return
            path = dlg.GetPath()
        try:
            rec = load_image_record(path)
        except Exception as ex:
            wx.MessageBox(str(ex), APP_NAME, wx.ICON_ERROR)
            return
        if self.view.insert_image(rec):
            self.SetStatusText(S('STATUS_TEXT', 'picture_inserted_document_image_size_changes'), 0)

    def on_image_size(self, evt=None):
        ei = None if self.title_mode else self.view.image_index()
        if ei is None:
            self.SetStatusText(S('STATUS_TEXT', 'put_the_caret_on_a_picture_first_or_use'), 0)
            return
        with ImageSizeDialog(self, self.view.elements[ei].img.get("w_in", 3.0)) as dlg:
            if dlg.ShowModal() != wx.ID_OK:
                return
            w = dlg.value()
        self.view.set_image_width(ei, w)

    def show_title_page(self, on):
        on = bool(on)
        if on == self.title_mode:
            return
        self.hide_suggest()
        self.view.margin.end()
        if not on:
            self.title_view.end_session()
        self.title_mode = on
        if on:
            self.view.Hide()
            self.title_view.Show()
            self.title_view.set_zoom(self.view.zoom)
            self.title_view.relayout()
            self.title_view.begin_session()
        else:
            self.title_view.Hide()
            self.view.Show()
        self.ruler.Show(self.ruler_on and not on)
        self.timeline.Show(self.timeline_on and not on)
        self.stage.Layout()
        self.kind_choice.Enable(not on)
        self.title_item.Check(on)
        self.tb.ToggleTool(self.ids["title_page"], on)
        safe_focus(self.cur)
        self.cur.Refresh(False)
        self.sync_ui()
        self.SetStatusText(S('STATUS_TEXT', 'title_page_click_a_line_and_type_tab_for_the') if on else S('STATUS_TEXT', 'script'), 0)

    def on_pdf_props(self, evt):
        if not self.can("export"):
            return self.deny("exporting it", box=True)
        with PdfPropertiesDialog(self, self.meta) as dlg:
            if dlg.ShowModal() == wx.ID_OK:
                with self.view.undoable(S('UI_TEXT', 'pdf_properties_2')):
                    self.meta.update(dlg.values())
                self.update_title()

    def ensure_font_index(self):
        if not sc.HAVE_FONTTOOLS or sc.font_index_loaded():
            return
        dlg = wx.ProgressDialog("Fonts", S('UI_TEXT', 'looking_for_the_fonts_installed_on_this'),
                                maximum=100, parent=self,
                                style=wx.PD_APP_MODAL | wx.PD_AUTO_HIDE | wx.PD_CAN_ABORT)
        try:
            def progress(done, total):
                return dlg.Update(min(99, int(100 * done / max(1, total))))[0]
            sc.scan_fonts(progress)
        finally:
            dlg.Destroy()

    def on_script_font(self, evt):
        if not sc.HAVE_FONTTOOLS:
            wx.MessageBox(S('DIALOG_MESSAGES', 'choosing_other_fonts_needs_the_fonttools_2'),
                          APP_NAME, wx.ICON_INFORMATION)
            return
        with FontDialog(self, self.meta.get("font_family", "")) as dlg:
            if dlg.ShowModal() != wx.ID_OK:
                return
            fam = dlg.value()
        if fam is None or fam == self.meta.get("font_family", ""):
            return
        with self.view.undoable(S('UI_TEXT', 'script_font_3')):
            self.meta["font_family"] = fam
        self.meta_changed()
        self.SetStatusText(S('STATUS_TEXT', 'script_font', v1=fam or S('UI_TEXT', 'courier_default')), 0)

    def warn_font(self):
        fam = (self.meta.get("font_family") or "").strip()
        if not fam:
            return
        self.ensure_font_index()
        ok, msg = sc.font_status(fam)
        if not ok:
            wx.MessageBox(S('DIALOG_MESSAGES', 'this_script_uses_the_font_courier_is_used', fam=fam, msg=msg),
                          APP_NAME, wx.ICON_WARNING)

    def pdf_bytes(self, rev_mode=None, **options):
        self.ensure_font_index()
        warnings = []
        data = sc.build_pdf(self.get_elements(), self.meta, warnings=warnings, rev_mode=rev_mode, **options)
        if warnings:
            wx.MessageBox("\n\n".join(dict.fromkeys(warnings)), APP_NAME, wx.ICON_WARNING)
        return data

    def on_edit_margin(self, which):
        self.view.margin.end()
        with wx.TextEntryDialog(self, S('DIALOG_MESSAGES', 'page_text_tokens') % which,
                                S('DIALOG_TITLES', 'page', v1=which.capitalize()), self.meta.get(which, "")) as dlg:
            theme_dialog(dlg, self)
            if dlg.ShowModal() == wx.ID_OK:
                with self.view.undoable(S('UI_TEXT', 'page') + which):
                    self.meta[which] = dlg.GetValue()[:MARGIN_MAX_CHARS]
                self.meta_changed()

    def on_more_contd(self, evt=None):
        with MoreContdDialog(self, self.meta) as dlg:
            if dlg.ShowModal() != wx.ID_OK:
                return
            vals = dlg.values()
        with self.view.undoable(S('UI_TEXT', 'more_cont_d_options')):
            self.meta.update(vals)
        self.meta_changed()
        self.sync_meta_menu()

    def on_edit_meta_text(self, key, default, label):
        with wx.TextEntryDialog(self, S('DIALOG_MESSAGES', 'text_to_print_instead_of') % label, S('DIALOG_TITLES', 'edit', label=label),
                                self.meta.get(key) or default) as dlg:
            theme_dialog(dlg, self)
            if dlg.ShowModal() == wx.ID_OK:
                with self.view.undoable(label + " text"):
                    self.meta[key] = dlg.GetValue().strip() or default
                self.meta_changed()

    def on_toggle_meta(self, key, default):
        with self.view.undoable(S('UI_TEXT', 'more_cont_d_option')):
            self.meta[key] = not bool(self.meta.get(key, default))
        self.meta_changed()

    def sync_meta_menu(self):
        for key, (item, default) in getattr(self, "meta_items", {}).items():
            try:
                item.Check(bool(self.meta.get(key, default)))
            except Exception:
                pass

    def _scene_head_at(self, ei):
        head = None
        for i, e in enumerate(self.view.elements[:ei + 1]):
            if e.kind == sc.SCENE:
                head = i
        return head

    def edit_note(self, ei=None):
        if self.title_mode:
            self.SetStatusText(S('STATUS_TEXT', 'script_notes_belong_to_the_script_leave_the'), 0)
            return
        v = self.view
        if ei is None:
            ei = v.caret[0]
        if not (0 <= ei < len(v.elements)):
            return
        el = v.elements[ei]
        had = bool(el.note.strip())
        head = f"{el.kind}: {sc.note_oneline(el.text, 70)}" if el.text.strip() else el.kind
        with NoteDialog(self, S('UI_TEXT', 'script_note_2'), el.note, heading=head,
                        hint=S('UI_TEXT', 'a_private_note_never_printed_ctrl_enter')) as dlg:
            if dlg.ShowModal() != wx.ID_OK:
                safe_focus(v)
                return
            text = dlg.value()
        if v.set_note(ei, text):
            self.SetStatusText(S('STATUS_TEXT', 'script_note_removed') if not sc.clean_note(text) else S('STATUS_TEXT', 'script_note_saved') if had else S('STATUS_TEXT', 'script_note_added'), 0)
        safe_focus(v)

    def delete_note(self):
        v = self.view
        if self.title_mode or not v.elements[v.caret[0]].note.strip():
            self.SetStatusText(S('STATUS_TEXT', 'there_is_no_script_note_at_the_caret'), 0)
            return
        v.set_note(v.caret[0], "")
        self.SetStatusText(S('STATUS_TEXT', 'script_note_removed'), 0)

    def goto_note(self, delta):
        found = [r[0] for r in sc.collect_notes(self.view.elements)]
        if not found:
            self.SetStatusText(S('STATUS_TEXT', 'there_are_no_script_notes'), 0)
            return
        cur = self.view.caret[0] if not self.title_mode else -1
        if delta > 0:
            nxt = next((i for i in found if i > cur), found[0])
        else:
            nxt = next((i for i in reversed(found) if i < cur), found[-1])
        self._goto_element(nxt)
        self.SetStatusText(S('STATUS_TEXT', 'note_of', v1=found.index(nxt) + 1, v2=len(found)), 0)

    def show_notes_list(self):
        self.show_title_page(False)
        with NotesDialog(self, self) as dlg:
            r = dlg.ShowModal()
            target = dlg.goto
        if r == wx.ID_OK and target is not None:
            self._goto_element(target)
        else:
            safe_focus(self.view)

    def on_toggle_note_marks(self, evt):
        self.note_marks = not self.note_marks
        self.note_marks_item.Check(self.note_marks)
        self.config.WriteBool("NoteMarkers", self.note_marks)
        self.config.Flush()
        self.view._note_hover = None
        self.view.Refresh(False)

    def edit_synopsis(self, head=None):
        if self.title_mode:
            self.SetStatusText(S('STATUS_TEXT', 'leave_the_title_page_first'), 0)
            return
        v = self.view
        if head is None:
            head = self._scene_head_at(v.caret[0])
        if head is None:
            self.SetStatusText(S('STATUS_TEXT', 'put_the_caret_inside_a_scene_first'), 0)
            return
        el = v.elements[head]
        auto = sc.auto_synopsis(v.elements, head)
        with NoteDialog(self, S('UI_TEXT', 'scene_synopsis_4'), el.synopsis, heading=el.text.strip().upper() or "Scene",
                        hint=auto or S('UI_TEXT', 'what_happens_in_this_scene'), delete_label=S('UI_TEXT', 'clear_synopsis')) as dlg:
            if dlg.ShowModal() != wx.ID_OK:
                safe_focus(v)
                return
            text = dlg.value()
        v.set_synopsis(head, text)
        safe_focus(v)

    def show_cards(self, select_head=None):
        self.show_title_page(False)
        v = self.view
        if select_head is None:
            select_head = self._scene_head_at(v.caret[0])
        with CardsDialog(self, self, select_head) as dlg:
            r = dlg.ShowModal()
            cards, focus = dlg.cards, dlg.focus_card()
        if r != wx.ID_OK:
            safe_focus(v)
            return
        if v.apply_cards(cards, focus):
            self.SetStatusText(S('STATUS_TEXT', 'index_cards_applied_ctrl_z_to_undo'), 0)
        if v.elements:
            heads = [i for i, e in enumerate(v.elements) if e.kind == sc.SCENE]
            if heads and 0 <= focus < len(heads):
                self._goto_element(heads[focus])
        safe_focus(v)

    def export_cards_pdf(self):
        if not self.can("export"):
            return self.deny("exporting it", box=True)
        self.ensure_font_index()
        warnings = []
        els = self.get_elements()
        self.export_as(S('UI_TEXT', 'index_cards_pdf'), ".pdf", lambda: sc.cards_pdf(els, self.meta, warnings))
        if warnings:
            wx.MessageBox("\n\n".join(dict.fromkeys(warnings)), APP_NAME, wx.ICON_WARNING)

    def on_restore_all_omitted(self, evt):
        n = self.view.restore_all_omitted()
        self.SetStatusText(S('STATUS_TEXT', 'restored_scene_s') % n, 0)

    def on_export_post(self, label, ext, builder):
        if not self.can("export"):
            return self.deny("exporting it", box=True)
        st = spost.settings(self.meta)
        with PostSettingsDialog(self, label, st) as dlg:
            if dlg.ShowModal() != wx.ID_OK:
                return
            st = dlg.values()
        self.meta["post"] = dict(st)
        els = self.get_elements()
        if ext == ".pdf":
            self.ensure_font_index()
            warnings = []
            builder = functools.partial(builder, warnings=warnings)
        self.export_as(label.split(" (")[0], ext, lambda: builder(els, self.meta, **st), suffix=S('POST_TEXT', 'file_suffix'))
        if ext == ".pdf" and warnings:
            wx.MessageBox("\n\n".join(dict.fromkeys(warnings)), APP_NAME, wx.ICON_WARNING)

    def show_report(self, kind, label):
        if not self.can("export"):
            return self.deny("showing reports", box=True)
        if kind == "stats":
            st = sc.script_stats(self.get_elements(), self.meta)
            with StatsDialog(self, label, st, sc.stats_text(st)) as dlg:
                dlg.ShowModal()
            return
        with ReportDialog(self, label, kind, self.get_elements(), self.meta) as dlg:
            dlg.ShowModal()

    def on_open_homepage(self, evt):
        wx.LaunchDefaultBrowser("https://kinowright.pages.dev/")

    def on_open_dictionaries(self, evt):
        wx.LaunchDefaultBrowser("https://github.com/wooorm/dictionaries/tree/main/dictionaries")

    def on_open_updates(self, evt):
        wx.LaunchDefaultBrowser("https://kinowright.pages.dev/updates")

    def on_shortcuts(self, evt):
        lines = [S('UI_TEXT', 'enter_new_paragraph_next_logical_element'),
                 S('UI_TEXT', 'shift_enter_line_break_inside_a_paragraph'),
                 S('UI_TEXT', 'ctrl_shift_enter_new_paragraph_of_the'),
                 "Ctrl+Shift+Up/Down  Select to start/end of the element (again: next one)",
                 S('UI_TEXT', 'tab_empty_line_cycle_element_type_action'),
                 S('UI_TEXT', 'character_autocomplete_name_tab_again_cycles'),
                 "             Scene Heading: type I/E + Tab for INT./EXT., or autocomplete",
                 "             Dialogue -> Parenthetical, Parenthetical -> Dialogue",
                 S('UI_TEXT', 'shift_tab_cycle_element_type_backwards_empty'), "",
                 S('UI_TEXT', 'suggestion_lists_scene_heading_and_character_lin'),
                 "             Scene: INT./EXT. -> locations you used before -> DAY/NIGHT/...",
                 S('UI_TEXT', 'character_names_already_used_then_v_o'),
                 "             Up/Down choose, Tab/Enter insert, Esc close",
                 S('UI_TEXT', 'shot_angle_on_close_on_wide_on'),
                 S('UI_TEXT', 'action_names_of_characters_and_locations_tab'),
                 "             starts a new line; Up/Down then Enter to pick). Matches your CAPS or Title Case",
                 S('UI_TEXT', 'edit_the_lists_edit_customize_auto_suggest'),
                 "             Turn off: Edit > Auto-suggest Lists", ""]
        lines += [f"Ctrl+{i + 1}".ljust(13) + k for i, k in enumerate(sc.format_elements()[:9])]
        lines += [S('UI_TEXT', 'more_types_montage_lyrics_intercut_super_sound'),
                  S('UI_TEXT', 'act_show_title_format_more_element_types'),
                  S('UI_TEXT', 'ctrl_shift_x_strikethrough')]
        lines += [S('UI_TEXT', 'ctrl_shift_d_dual_dialogue_this_block'),
                  S('UI_TEXT', 'ctrl_shift_y_reply_the_other_speaker'),
                  S('UI_TEXT', 'again_to_answer_back_needs_two_speakers')]
        lines += ["", "Alt+Up/Down  Move scene", S('UI_TEXT', 'ctrl_shift_o_omit_restore_scene'),
                  S('UI_TEXT', 'ctrl_shift_l_e_r_j_align'),
                  S('UI_TEXT', 'ctrl_shift_t_title_page_click_a'),
                  S('UI_TEXT', 'field_esc_back_to_the_script'),
                  S('UI_TEXT', 'header_footer_click_the_top_or_bottom'),
                  S('UI_TEXT', 'number_pages_title_season_episode_eptitle_author'),
                  S('UI_TEXT', 'draft_revision_the_align_left_center_right'),
                  S('UI_TEXT', 'text_or_the_part_the_caret_is'),
                  "             Also: Document > Page Header / Footer.",
                  S('UI_TEXT', 'ctrl_r_start_stop_revisions'), S('UI_TEXT', 'ctrl_shift_k_lock_revision_start_next'), S('UI_TEXT', 'f4_navigator_f11_full_screen'), "",
                  S('UI_TEXT', 'ctrl_shift_m_script_note_on_this'),
                  S('UI_TEXT', 'open_it_it_never_prints_f7_shift'),
                  S('UI_TEXT', 'f6_index_cards_a_card_per_scene'),
                  S('UI_TEXT', 'ctrl_alt_t_tag_the_selected_words'),
                  S('UI_TEXT', 'ctrl_shift_g_tag_mode_pick_a')]
        with TextDialog(self, S('UI_TEXT', 'keyboard_shortcuts_2'), "\n".join(lines)) as dlg:
            dlg.ShowModal()

    def on_about(self, evt):
        info = wx.adv.AboutDialogInfo()
        info.SetName(APP_NAME)
        info.SetVersion(APP_VERSION)
        info.SetDescription(S('DIALOG_LABELS', 'a_free_open_screenwriting_application') + S('UI_TEXT', 'additional_component_information_wxpython_librar'))
        info.SetCopyright(f"(C) {datetime.date.today().year} {APP_NAME}")
        info.SetWebSite("https://kinowright.pages.dev/license", f"{APP_NAME} License")
        try:
            bmp = wx.Bitmap()
            bmp.CopyFromIcon(self._app_icon())
            img = bmp.ConvertToImage().Rescale(48, 48, wx.IMAGE_QUALITY_HIGH)
            ic = wx.Icon()
            ic.CopyFromBitmap(wx.Bitmap(img))
            info.SetIcon(ic)
        except Exception:
            pass
        wx.adv.AboutBox(info, self)

    def open_find(self, replace):
        if self._find_dlg:
            self._find_dlg.Raise()
            return
        sel = self.view.get_selected_text()
        if sel and "\n" not in sel:
            self._find_data.SetFindString(sel)
        style = wx.FR_REPLACEDIALOG if replace else 0
        self._find_dlg = wx.FindReplaceDialog(self, self._find_data, S('UI_TEXT', 'replace') if replace else S('UI_TEXT', 'find_2'), style)
        self._find_dlg.Show()

    def on_find_close(self, evt):
        if self._find_dlg:
            self._find_dlg.Destroy()
            self._find_dlg = None

    def _pattern(self):
        d = self._find_data
        needle = d.GetFindString()
        if not needle:
            return None
        pat = re.escape(needle)
        if d.GetFlags() & wx.FR_WHOLEWORD:
            pat = r"\b" + pat + r"\b"
        return re.compile(pat, 0 if d.GetFlags() & wx.FR_MATCHCASE else re.I)

    def do_find(self, forward=True):
        pat = self._pattern()
        if not pat:
            return False
        els = self.view.elements
        om = self.view.omitted
        _s, e_pos = self.view.sel_bounds() if self.view.has_selection() else (self.view.caret, self.view.caret)
        s_pos = _s

        match = None
        if forward:
            for ei in range(e_pos[0], len(els)):
                if om[ei] or self._find_skip(els[ei]):
                    continue
                start_at = e_pos[1] if ei == e_pos[0] else 0
                m = pat.search(els[ei].text, start_at)
                if m:
                    match = (ei, m.start(), m.end())
                    break
            if match is None:
                for ei in range(0, e_pos[0] + 1):
                    if om[ei] or self._find_skip(els[ei]):
                        continue
                    m = pat.search(els[ei].text)
                    if m and (ei < e_pos[0] or m.start() < e_pos[1]):
                        match = (ei, m.start(), m.end())
                        break
        else:
            for ei in range(s_pos[0], -1, -1):
                if om[ei] or self._find_skip(els[ei]):
                    continue
                limit = s_pos[1] if ei == s_pos[0] else len(els[ei].text)
                ms = [m for m in pat.finditer(els[ei].text[:limit])]
                if ms:
                    m = ms[-1]
                    match = (ei, m.start(), m.end())
                    break
            if match is None:
                for ei in range(len(els) - 1, s_pos[0] - 1, -1):
                    if om[ei] or self._find_skip(els[ei]):
                        continue
                    ms = list(pat.finditer(els[ei].text))
                    if ms:
                        m = ms[-1]
                        match = (ei, m.start(), m.end())
                        break

        if not match:
            self.SetStatusText(S('STATUS_TEXT', 'not_found'), 0)
            return False
        ei, a, b = match
        self.view.margin.end()
        self.view.anchor = (ei, a)
        self.view.caret = (ei, b)
        self.view.goal_x = None
        self.view.ensure_caret_visible()
        self.view.Refresh(False)
        self.sync_ui()
        return True

    def do_replace(self, everything):
        pat = self._pattern()
        if not pat:
            return
        repl = self._find_data.GetReplaceString()
        if everything:
            els = self.view.elements
            om = self.view.omitted
            count = 0
            self.view._push_undo(S('UI_TEXT', 'replace_all'))
            for ei, el in enumerate(els):
                if om[ei] or self._find_skip(els[ei]):
                    continue
                ms = list(pat.finditer(el.text))
                if not ms:
                    continue
                count += len(ms)
                for m in reversed(ms):
                    a, b = m.start(), m.end()
                    new_s = repl.upper() if el.kind in sc.CAPS else repl
                    el.text = el.text[:a] + new_s + el.text[b:]
                    if el.fmt:
                        st = el.fmt[a] if a < len(el.fmt) else sc.PLAIN
                        el.fmt = el.fmt[:a] + [st] * len(new_s) + el.fmt[b:]
                if self.current_rev():
                    el.rev = self.current_rev()
            self.view._after_edit()
            self.SetStatusText(S('STATUS_TEXT', 'replaced_occurrence_s', count=count), 0)
            return

        if self.view.has_selection():
            s_pos, e_pos = self.view.sel_bounds()
            if s_pos[0] == e_pos[0]:
                sel = self.view.elements[s_pos[0]].text[s_pos[1]:e_pos[1]]
                if pat.fullmatch(sel):
                    self.view.replace_range(s_pos[0], s_pos[1], e_pos[1], repl, S('UI_TEXT', 'replace'))
        self.do_find(True)

    def move_scene(self, delta):
        if self.view.move_scene(delta):
            self.SetStatusText(S('STATUS_TEXT', 'scene_moved'), 0)

    def on_toggle_omit(self, evt):
        self.view.toggle_omit()

    def on_toggle_thru(self, evt=None):
        with self.view.undoable(S('UI_TEXT', 'omitted_scenes_thru')):
            self.meta["omit_thru"] = not sc.omit_thru(self.meta)
        self.meta_changed()
        self.SetStatusText(S('STATUS_TEXT', 'consecutive_omitted_scenes_are_combined_thru') if self.meta["omit_thru"] else S('STATUS_TEXT', 'omitted_scenes_are_shown_separately'), 0)

    def sync_thru_menu(self):
        tb = getattr(self, "tb", None)
        wid = self.ids.get("omit_thru")
        if tb is not None and wid is not None:
            try:
                on = bool(sc.omit_thru(self.meta))
                if bool(tb.GetToolState(wid)) != on:
                    tb.ToggleTool(wid, on)
            except Exception:
                pass
        it = getattr(self, "thru_item", None)
        if it is not None:
            try:
                it.Check(sc.omit_thru(self.meta))
            except Exception:
                pass

    def set_number_mode(self, mode):
        with self.view.undoable(S('UI_TEXT', 'scene_numbers_2')):
            if mode == "off":
                self.meta["scene_numbers"] = False
            else:
                self.meta["scene_numbers"] = True
                self.meta["scene_number_side"] = mode
        self.meta_changed()

    def on_toggle_lock_scenes(self, evt=None):
        v = self.view
        locking = not self.meta.get("scenes_locked")
        with v.undoable(S('UI_TEXT', 'lock_scenes_2') if locking else S('UI_TEXT', 'unlock_scenes')) as rec:
            if locking:
                sc.lock_scenes(v.elements)
                self.meta["scenes_locked"] = True
                if not (sc.number_sides(self.meta)[0] or sc.number_sides(self.meta)[1]):
                    self.meta["scene_numbers"] = True
                    self.meta["scene_number_side"] = "both"
            else:
                sc.unlock_scenes(v.elements)
                self.meta["scenes_locked"] = False
            rec.elements = True
        self.meta_changed()
        self.sync_numbers_menu()
        self.sync_lock_menu()
        self.SetStatusText(S('STATUS_TEXT', 'scene_numbers_locked_new_scenes_become_5a_5b') if locking else S('STATUS_TEXT', 'scene_numbers_unlocked_and_renumbered'), 0)

    def on_toggle_lock_pages(self, evt=None):
        v = self.view
        locking = not self.meta.get("pages_locked")
        with v.undoable(S('UI_TEXT', 'lock_pages_3') if locking else S('UI_TEXT', 'unlock_pages')) as rec:
            if locking:
                sc.lock_pages(v.elements, self.meta)
            else:
                sc.unlock_pages(v.elements, self.meta)
            rec.elements = True
        self.meta_changed()
        self.sync_lock_menu()
        self.SetStatusText(S('STATUS_TEXT', 'pages_locked_extra_pages_are_numbered_12a') if locking else S('STATUS_TEXT', 'pages_unlocked_and_renumbered'), 0)

    def on_relock_pages(self, evt=None):
        if not self.meta.get("pages_locked"):
            return self.on_toggle_lock_pages()
        with self.view.undoable(S('UI_TEXT', 're_lock_pages_2')) as rec:
            sc.lock_pages(self.view.elements, self.meta)
            rec.elements = True
        self.meta_changed()
        self.sync_lock_menu()
        self.SetStatusText(S('STATUS_TEXT', 'pages_re_locked'), 0)

    def sync_lock_menu(self):
        tb = getattr(self, "tb", None)
        for key, mkey in (("lock_scenes", "scenes_locked"), ("lock_pages", "pages_locked")):
            wid = self.ids.get(key)
            if tb is not None and wid is not None:
                try:
                    on = bool(self.meta.get(mkey))
                    if bool(tb.GetToolState(wid)) != on:
                        tb.ToggleTool(wid, on)
                except Exception:
                    pass
        for name, key in (("lock_scenes_item", "scenes_locked"), ("lock_pages_item", "pages_locked")):
            it = getattr(self, name, None)
            if it is not None:
                try:
                    it.Check(bool(self.meta.get(key)))
                except Exception:
                    pass

    def sync_numbers_menu(self):
        if not self.num_items:
            return
        left, right = sc.number_sides(self.meta)
        mode = "off" if not (left or right) else ("both" if left and right else ("left" if left else "right"))
        try:
            self.num_items[mode].Check(True)
        except Exception:
            pass

    def _fill_format_menu(self):
        cur = self.meta.get("script_format", sc.DEFAULT_FORMAT)
        names = sc.format_names()
        tpls = sc.list_templates()
        sig = (tuple((n, (sc.get_format(n) or {}).get("description", "")) for n in names),
               tuple((t["name"], t["description"], t["path"]) for t in tpls))
        radio = getattr(self, "_format_radio", None)
        if radio and sig == getattr(self, "_format_menu_sig", None) and set(radio) == set(names):
            for n, it in radio.items():
                if it.IsChecked() != (n == cur):
                    it.Check(n == cur)
            self._fill_element_menus()
            return
        self._format_menu_sig = sig
        self._format_radio = {}
        for wid in self._format_item_ids:
            try:
                self.Unbind(wx.EVT_MENU, id=wid)
            except Exception:
                pass
        self._format_item_ids = []
        for menu in (self.format_menu, self.template_menu):
            for item in list(menu.GetMenuItems()):
                menu.Delete(item)
        cur = self.meta.get("script_format", sc.DEFAULT_FORMAT)

        def bind(item, handler):
            self._format_item_ids.append(item.GetId())
            self.Bind(wx.EVT_MENU, handler, id=item.GetId())
        for name in sc.format_names():
            fmt = sc.get_format(name)
            label = name.replace("&", "&&")
            item = self.format_menu.AppendRadioItem(wx.ID_ANY, label, fmt["description"])
            item.Check(name == cur)
            self._format_radio[name] = item
            bind(item, lambda e, n=name: self.set_script_format(n))
            item2 = self.template_menu.Append(wx.ID_ANY, label, fmt["description"])
            bind(item2, lambda e, n=name: self.new_document(fmt_name=n))
        tpls = sc.list_templates()
        if tpls:
            self.template_menu.AppendSeparator()
            for t in tpls:
                it = self.template_menu.Append(wx.ID_ANY, t["name"].replace("&", "&&"),
                                               t["description"] or S('UI_TEXT', 'template_file' if t.get("content", True) else 'template_file_format_only'))
                bind(it, lambda e, p=t["path"]: self.new_document(tpl_path=p))
        self.template_menu.AppendSeparator()
        for lbl, hlp, fn in ((S('UI_TEXT', 'save_script_as_template'), S('UI_TEXT', 'keep_this_script_as_a_template'), self.on_save_template),
                             (S('UI_TEXT', 'import_template'), S('UI_TEXT', 'add_a_kinowright_template_file_to_your'), self.on_import_template),
                             (S('UI_TEXT', 'open_templates_folder'), S('UI_TEXT', 'show_your_template_files_copy_one_to'), self.on_open_templates_folder)):
            bind(self.template_menu.Append(wx.ID_ANY, lbl, hlp), fn)
        self.format_menu.AppendSeparator()
        item = self.format_menu.Append(wx.ID_ANY, S('UI_TEXT', 'create_edit_script_formats'),
                                       S('UI_TEXT', 'make_your_own_script_formats_and_templates'))
        bind(item, self.on_manage_formats)
        self._fill_element_menus()

    def _kind_list(self, extra=None):
        kinds = list(sc.format_elements())
        if extra is not None and extra not in kinds:
            kinds.append(extra)
        return kinds

    def _show_kind(self, kind=None):
        bar = getattr(self, "elembar", None)
        if bar is not None and hasattr(self, "body"):
            if tuple((k, sc.label(k)) for k in sc.format_elements()) != getattr(self, "_elembar_sig", None):
                self._place_elembar()
            if kind is not None:
                bar.mark(kind)
        kc = getattr(self, "kind_choice", None)
        if kc is None:
            return
        kinds = self._kind_list(kind)
        if kinds != self._kinds_shown:
            self._kinds_shown = kinds
            kc.Set([sc.label(k) for k in kinds])
        if kind in kinds and kc.GetSelection() != kinds.index(kind):
            kc.SetSelection(kinds.index(kind))

    def _load_elembar_prefs(self):
        if getattr(self, "_elembar_loaded", False):
            return
        self._elembar_loaded = True
        self.show_elembar = self.config.ReadBool("ShowElementBar", True)
        pos = self.config.Read("ElementBarPos", "right")
        self.elembar_pos = pos if pos in ("top", "left", "right", "bottom") else "right"

    def _elembar_kinds(self):
        return [k for k in sc.format_elements() if k != sc.IMAGE]

    def _elembar_items(self):
        kinds = self._elembar_kinds()
        try:
            saved = json.loads(self.config.Read("ElementBar", ""))
            saved = saved if isinstance(saved, list) else []
        except Exception:
            saved = []
        items = []
        for k in saved:
            if k == TOOLBAR_SEP:
                if items and items[-1] != TOOLBAR_SEP:
                    items.append(k)
            elif k in kinds and k not in items:
                items.append(k)
        while items and items[-1] == TOOLBAR_SEP:
            items.pop()
        return items if any(k != TOOLBAR_SEP for k in items) else kinds

    def _place_elembar(self):
        self._load_elembar_prefs()
        pos = self.elembar_pos
        body = self.body
        for i in reversed(range(body.GetItemCount())):
            body.Detach(i)
        body.SetOrientation(wx.HORIZONTAL if pos in ("left", "right") else wx.VERTICAL)
        if pos in ("left", "top"):
            body.Add(self.elembar, 0, wx.EXPAND)
        body.Add(self.splitter, 1, wx.EXPAND)
        if pos in ("right", "bottom"):
            body.Add(self.elembar, 0, wx.EXPAND)
        self._elembar_sig = tuple((k, sc.label(k)) for k in sc.format_elements())
        self.elembar.set_items(self._elembar_items(), pos in ("left", "right"))
        self.apply_theme_to(self.elembar)
        self.elembar.Show(bool(self.show_elembar) and not self.IsFullScreen())
        self.Layout()

    def set_elembar(self, show=None, pos=None):
        if show is not None:
            self.show_elembar = bool(show)
            self.config.WriteBool("ShowElementBar", self.show_elembar)
        if pos is not None:
            self.elembar_pos = pos
            self.config.Write("ElementBarPos", pos)
        self.config.Flush()
        self.elembar_item.Check(self.show_elembar)
        self.elembar_pos_items[self.elembar_pos].Check(True)
        self._place_elembar()
        self.sync_ui()

    def _on_elembar_pick(self, kind):
        if not self.title_mode:
            self.set_kind(kind)
        self.sync_ui()
        wx.CallAfter(safe_focus, self.view)

    def _elembar_menu(self):
        menu = wx.Menu()
        for pos, label in (("top", S('UI_TEXT', 'move_to_top_2')), ("left", S('UI_TEXT', 'move_to_left_2')), ("right", S('UI_TEXT', 'move_to_right_2')),
                           ("bottom", S('UI_TEXT', 'move_to_bottom_2'))):
            it = menu.AppendRadioItem(wx.ID_ANY, label)
            it.Check(self.elembar_pos == pos)
            self.Bind(wx.EVT_MENU, lambda e, p=pos: wx.CallAfter(self.set_elembar, None, p), it)
        menu.AppendSeparator()
        c = menu.Append(wx.ID_ANY, S('UI_TEXT', 'customize_element_bar_2'))
        self.Bind(wx.EVT_MENU, lambda e: wx.CallAfter(self.on_customize_elembar), c)
        h = menu.Append(wx.ID_ANY, S('UI_TEXT', 'hide_element_bar'))
        self.Bind(wx.EVT_MENU, lambda e: wx.CallAfter(self.set_elembar, False), h)
        self.PopupMenu(menu)
        menu.Destroy()

    def on_customize_elembar(self, evt=None):
        kinds = self._elembar_kinds()
        cat = {k: (sc.label(k),) for k in kinds}
        with ToolbarCustomizeDialog(self, cat, self._elembar_items(), default=kinds, title=S('DIALOG_TITLES', 'customize_element_bar'),
                                    avail_label=S('UI_TEXT', 'available_element_types'),
                                    cur_label=S('UI_TEXT', 'on_the_element_bar_in_order')) as dlg:
            if dlg.ShowModal() != wx.ID_OK:
                return
            layout = [k for k in dlg.layout]
        if layout == kinds or not any(k != TOOLBAR_SEP for k in layout):
            self.config.DeleteEntry("ElementBar")
        else:
            self.config.Write("ElementBar", json.dumps(layout))
        self.config.Flush()
        self._place_elembar()
        self.sync_ui()

    def _on_kind_choice(self, evt):
        i = self.kind_choice.GetSelection()
        if 0 <= i < len(self._kinds_shown):
            self.set_kind(self._kinds_shown[i])

    def _fill_element_menus(self):
        esig = tuple((k, sc.label(k)) for k in sc.format_elements())
        if esig == getattr(self, "_element_menu_sig", None) and self._element_item_ids:
            self._show_kind()
            return
        self._element_menu_sig = esig
        for wid in self._element_item_ids:
            for evt_type in (wx.EVT_MENU, wx.EVT_UPDATE_UI):
                try:
                    self.Unbind(evt_type, id=wid)
                except Exception:
                    pass
        self._element_item_ids = []
        self._element_items = {}
        menu = self.element_menu
        for item in list(menu.GetMenuItems()):
            menu.Delete(item)
        for i, k in enumerate(sc.format_elements()):
            lbl = sc.label(k).replace("&", "&&") + (f"\tCtrl+{i + 1}" if i < 9 else "")
            item = menu.AppendRadioItem(wx.ID_ANY, lbl)
            wid = item.GetId()
            self._element_item_ids.append(wid)
            self._element_items[k] = item
            self.Bind(wx.EVT_MENU, lambda e, k=k: self.set_kind(k), id=wid)
            self.Bind(wx.EVT_UPDATE_UI, lambda e: e.Enable(not self.title_mode and self.restrictions is None), id=wid)
        self._show_kind()

    def set_script_format(self, name):
        fmt = sc.get_format(name)
        if fmt is None:
            return
        with self.view.undoable(S('UI_TEXT', 'script_type')) as rec:
            self.meta["script_format"] = fmt["name"]
            self.meta["runin"] = None
            self.meta["format_def"] = None
            sc.apply_meta_format(self.meta, remember=False)
            rec.elements = self.view.recase_for_format()
        wx.CallAfter(self._fill_format_menu)
        self.meta_changed()
        self.SetStatusText(S('STATUS_TEXT', 'script_type', v1=fmt["name"]), 0)

    def on_manage_formats(self, evt=None):
        with FormatDialog(self, self.meta.get("script_format")) as dlg:
            dlg.ShowModal()
            use, changed = dlg.chosen, dlg.changed
        sc.apply_meta_format(self.meta, remember=False)
        name = use or self.meta.get("script_format")
        if (use or changed) and sc.get_format(name):
            self.set_script_format(name)
        else:
            wx.CallAfter(self._fill_format_menu)
            self.view.relayout()

    def meta_changed(self):
        self.view.mark_dirty()
        self.view._rebuild_fonts()
        self.view._line_x_cache.clear()
        self.view.relayout()
        self.title_view.rebuild_fonts()
        self.title_view.relayout()
        self.update_title()
        self.refresh_side()

    def ruler_sync(self, scroll_x, page_x, col_px, caret_res):
        r = getattr(self, "ruler", None)
        if r is None or self.title_mode or not r.IsShown():
            return
        els = self.view.elements
        if not els:
            return
        kind = els[max(0, min(self.view.caret[0], len(els) - 1))].kind
        lay, label = sc.LAYOUT.get(kind), kind
        side = caret_res[2].side if caret_res is not None else None
        if side is not None and kind in sc.DUAL_LAYOUT[side]:
            lay = sc.DUAL_LAYOUT[side][kind]
            label += " (dual, " + ("left" if side == 0 else "right") + ")"
        if lay is None:
            return
        col, width = lay[0], lay[1]
        tip = (S('UI_TEXT', 'label_left_indent_v1_1f_right_edge', label=label, v1=col / 10, v2=(col + width) / 10, v3=width / 10))
        r.set_state((int(scroll_x), int(page_x), float(col_px), col, width, label), tip)

    def on_toggle_autocap(self, evt=None):
        self.autocap_on = not self.autocap_on
        self.autocap_item.Check(self.autocap_on)
        self.config.WriteBool("AutoCapitalize", self.autocap_on)
        self.config.Flush()

    def on_toggle_smartq(self, evt=None):
        self.smartq_on = not self.smartq_on
        self.smartq_item.Check(self.smartq_on)
        self.config.WriteBool("SmartQuotes", self.smartq_on)
        self.config.Flush()

    def on_toggle_spell(self, evt=None):
        if not self.speller.available:
            self.spell_item.Check(False)
            self._spell_unavailable()
            return
        self.spell_on = not self.spell_on
        self.spell_item.Check(self.spell_on)
        self.config.WriteBool("SpellCheck", self.spell_on)
        self.config.Flush()
        self.view.spell_on = self.spell_on
        self.view.spell_changed()

    def _spell_unavailable(self):
        msg = self.speller.error or S('UI_TEXT', 'spell_check_is_not_available')
        if _SpyllsDictionary is not None:
            msg += (S('UI_TEXT', 'choose_a_hunspell_dictionary_a_dic_file'))
            if wx.MessageBox(msg, S('DIALOG_TITLES', 'spell_check'), wx.YES_NO | wx.ICON_INFORMATION, self) == wx.YES:
                self.on_spell_pick()
        else:
            wx.MessageBox(msg, S('DIALOG_TITLES', 'spell_check'), wx.OK | wx.ICON_INFORMATION, self)

    def on_spell_lang(self, name):
        if self.speller.load(name):
            self.config.Write("SpellLang", name)
            self.config.Flush()
        for n, it in self.spell_lang_items.items():
            it.Check(n == self.speller.current)
        self.view.spell_changed()

    def _add_spell_menu_item(self, name):
        if name in self.spell_lang_items:
            return
        sm = self.spell_menu
        had_items = bool(self.spell_lang_items)
        it = self.mi(sm, "splang:" + name, name, (lambda e, n=name: self.on_spell_lang(n)), kind=wx.ITEM_CHECK)
        sm.Remove(it)
        pos = sum(1 for n in self.spell_lang_items if n < name)
        sm.Insert(pos, it)
        if not had_items:
            sm.InsertSeparator(1)
        self.spell_lang_items[name] = it

    def on_spell_pick(self):
        dlg = wx.FileDialog(self, S('DIALOG_TITLES', 'choose_a_hunspell_dictionary'), wildcard=S('UI_TEXT', 'hunspell_dictionary_dic_dic'),
                            style=wx.FD_OPEN | wx.FD_FILE_MUST_EXIST)
        path = dlg.GetPath() if dlg.ShowModal() == wx.ID_OK else ""
        dlg.Destroy()
        if not path:
            return
        if self.speller.load(path):
            self.config.Write("SpellLang", self.speller.current)
            self.config.Flush()
            self._add_spell_menu_item(self.speller.current)
            for n, it in self.spell_lang_items.items():
                it.Check(n == self.speller.current)
            self.spell_on = True
            self.spell_item.Check(True)
            self.view.spell_on = True
            self.view.spell_changed()
            self.SetStatusText(S('STATUS_TEXT', 'dictionary_loaded_restart_to_list_it_in_the', current=self.speller.current), 0)
        else:
            wx.MessageBox(self.speller.error, S('DIALOG_TITLES', 'spell_check'), wx.OK | wx.ICON_WARNING, self)

    def on_empty_finder(self, evt=None):
        if self.title_mode:
            self.SetStatusText(S('STATUS_TEXT', 'switch_back_to_the_script_to_look_for_empty'), 0)
            return
        if self._empty_dlg:
            self._empty_dlg.Raise()
            self._empty_dlg.update_state()
            return
        self._empty_dlg = EmptyElementDialog(self)
        self._empty_dlg.Show()
        self._empty_dlg.step(True, include_current=True)

    def on_format_assistant(self, evt=None):
        if self.title_mode:
            self.SetStatusText(S('UI_TEXT', 'switch_back_to_the_script_to_run'), 0)
            return
        if self._fa_dlg:
            self._fa_dlg.Raise()
            self._fa_dlg.refresh()
            return
        self._fa_dlg = FormatAssistantDialog(self)
        self._fa_dlg.Show()

    def insert_plain(self, text):
        if not text:
            return
        try:
            self.cur.insert_text(text, coalesce=False, tag="Insert")
        except sc.ReadOnlyError:
            self.deny(S('UI_TEXT', 'changes_to_this_script'))

    def on_insert_date(self, evt=None):
        self.insert_plain(xtra.date_text())

    def on_insert_time(self, evt=None):
        self.insert_plain(xtra.time_text())

    def on_insert_datetime(self, evt=None):
        self.insert_plain(xtra.date_text() + ", " + xtra.time_text())

    def on_insert_symbols(self, evt=None):
        if self._sym_dlg:
            self._sym_dlg.Raise()
            return
        self._sym_dlg = SymbolDialog(self)
        self._sym_dlg.Show()

    def on_name_generator(self, evt=None):
        if self._names_dlg:
            self._names_dlg.Raise()
            return
        self._names_dlg = NameGeneratorDialog(self)
        self._names_dlg.Show()

    def board_changed(self):
        self.view.mark_dirty()
        self.update_title()

    def on_beat_board(self, evt=None, mode=0):
        if self._board_dlg:
            self._board_dlg.set_mode(mode)
            self._board_dlg.Raise()
            return
        self._board_dlg = BeatBoardDialog(self, mode)
        self._board_dlg.Show()

    def on_story_map(self, evt=None):
        self.on_beat_board(evt, 1)

    def save_version(self, name="", auto=False):
        v = self.view
        v._flush_sessions()
        ver = xtra.add_version(self.meta, v.get_elements(), name, auto)
        if ver:
            self.board_changed()
        return ver

    def _auto_version(self):
        if self.restrictions is not None:
            return
        try:
            els = self.get_elements()
            if xtra.should_auto_version(self.meta, els):
                xtra.add_version(self.meta, els, "", True)
        except Exception:
            pass

    def on_version_history(self, evt=None):
        if self.restrictions is not None:
            return self.deny("changing it", box=True)
        self.view._flush_sessions()
        with VersionHistoryDialog(self) as dlg:
            dlg.ShowModal()

    def on_save_version(self, evt=None):
        if self.restrictions is not None:
            return self.deny("changing it", box=True)
        with wx.TextEntryDialog(self, S('UI_TEXT', 'name_for_this_version_optional'), S('UI_TEXT', 'save_version_2'), "") as dlg:
            if dlg.ShowModal() != wx.ID_OK:
                return
            self.save_version(dlg.GetValue().strip())
        self.SetStatusText(S('UI_TEXT', 'version_saved'), 0)

    def _replace_elements(self, merged, tag):
        v = self.view
        if not merged:
            merged = [sc.Element(sc.SCENE, "")]
        for e in merged:
            if len(e.fmt) != len(e.text):
                e.fmt = []
        with v.undoable(tag) as rec:
            v.elements[:] = merged
            sc.ensure_uids(v.elements)
            sc.settle_revisions(v.elements)
            v.caret = (min(v.caret[0], len(v.elements) - 1), 0)
            v.anchor = v.caret
            rec.elements = True
        v._after_edit()

    def restore_version(self, k):
        ver = xtra.version_list(self.meta)[k]
        els = xtra.unpack_version(ver)
        self.save_version(S('UI_TEXT', 'before_restoring') + xtra.version_label(ver), auto=True)
        self._replace_elements(els, S('UI_TEXT', 'restore_version'))
        self.SetStatusText(S('UI_TEXT', 'restored_the_version_from') + xtra.version_label(ver), 0)

    def merge_version(self, k):
        ver = xtra.version_list(self.meta)[k]
        theirs = xtra.unpack_version(ver)
        v = self.view
        v._flush_sessions()
        mine = v.get_elements()
        changes, mode = sm.compare(mine, theirs)
        name = "version " + xtra.version_label(ver)
        if not changes:
            wx.MessageBox(S('UI_TEXT', 'the_script_is_the_same_as_that'), S('UI_TEXT', 'version_history_2'), wx.ICON_INFORMATION)
            return False
        with CompareMergeDialog(self, changes, mine, theirs, mode, name) as dlg:
            if dlg.ShowModal() != wx.ID_OK:
                return False
            accepted = dlg.accepted()
        if not accepted:
            return False
        self._replace_elements(sm.merge(mine, theirs, changes, accepted), S('UI_TEXT', 'merge_changes'))
        self.SetStatusText(S('UI_TEXT', 'brought_d_changes_back_from_the_old') % len(accepted), 0)
        return True

    def _alt_target(self):
        if self.title_mode or self.restrictions is not None:
            if self.restrictions is not None:
                self.deny("changing it")
            return None
        v = self.view
        el = v.elements[v.caret[0]]
        if not xtra.alt_ok(el):
            self.SetStatusText(S('UI_TEXT', 'alternate_dialogue_works_on_dialogue_action_and'), 0)
            return None
        return v, el

    def _alt_done(self, v, msg):
        v.caret = (v.caret[0], len(v.elements[v.caret[0]].text))
        v.anchor = v.caret
        v.goal_x = None
        v._after_edit()
        self.SetStatusText(msg, 0)

    def on_alt_manage(self, evt=None):
        if self.title_mode:
            self.SetStatusText(S('UI_TEXT', 'switch_back_to_the_script_to_manage'), 0)
            return
        if self._alt_dlg:
            self._alt_dlg.Raise()
            self._alt_dlg.refresh()
            return
        self._alt_dlg = AlternateTakesDialog(self)
        self._alt_dlg.Show()

    def on_alt_add(self, evt=None):
        t = self._alt_target()
        if t:
            v, el = t
            v._push_undo(S('UI_TEXT', 'add_alternate'))
            n = xtra.alt_add(el)
            self._alt_done(v, S('UI_TEXT', 'alternate_saved_n_takes_edit_the_text', n=n))

    def on_alt_cycle(self, evt=None, step=1):
        t = self._alt_target()
        if t:
            v, el = t
            if not el.alts:
                self.SetStatusText(S('UI_TEXT', 'this_paragraph_has_only_one_take_use'), 0)
                return
            v._push_undo(S('UI_TEXT', 'alternate_dialogue_3'))
            xtra.alt_cycle(el, step)
            self._alt_done(v, S('UI_TEXT', 'alternate_dialogue_v0_takes', v0=len(el.alts) + 1))

    def on_alt_prev(self, evt=None):
        self.on_alt_cycle(evt, -1)

    def on_alt_drop(self, evt=None):
        t = self._alt_target()
        if t:
            v, el = t
            if not el.alts:
                self.SetStatusText(S('UI_TEXT', 'this_paragraph_has_only_one_take'), 0)
                return
            v._push_undo(S('UI_TEXT', 'delete_alternate'))
            xtra.alt_drop(el)
            self._alt_done(v, S('UI_TEXT', 'take_deleted_v0_left', v0=len(el.alts) + 1))

    def on_alt_clear(self, evt=None):
        t = self._alt_target()
        if t:
            v, el = t
            if not el.alts:
                return
            v._push_undo(S('UI_TEXT', 'discard_alternates'))
            n = xtra.alt_clear(el)
            self._alt_done(v, S('UI_TEXT', 'discarded_n_other_takes', n=n))

    def _find_skip(self, el):
        return bool(self._find_kind) and el.kind != self._find_kind

    def on_find_kind(self, evt=None):
        kinds = [k for k in sc.format_elements() if k != sc.IMAGE]
        names = [S('UI_TEXT', 'all_element_types')] + [sc.label(k) for k in kinds]
        cur = kinds.index(self._find_kind) + 1 if self._find_kind in kinds else 0
        with wx.SingleChoiceDialog(self, S('UI_TEXT', 'find_and_replace_only_look_in_paragraphs'),
                                   S('UI_TEXT', 'find_in_element_type_2'), names) as dlg:
            dlg.SetSelection(cur)
            if dlg.ShowModal() != wx.ID_OK:
                return
            pick = dlg.GetSelection()
        self._find_kind = kinds[pick - 1] if pick else None
        self.SetStatusText(S('UI_TEXT', 'find_is_limited_to_v0_paragraphs', v0=sc.label(self._find_kind)) if self._find_kind
                           else S('UI_TEXT', 'find_looks_in_every_element_type'), 0)
        self.open_find(False)

    def on_check_spelling(self, evt=None):
        if not self.speller.available:
            self._spell_unavailable()
            return
        if self._spell_dlg:
            self._spell_dlg.Raise()
            return
        if self.title_mode:
            self.SetStatusText(S('STATUS_TEXT', 'switch_back_to_the_script_to_check_its'), 0)
            return
        self._spell_dlg = SpellDialog(self)
        self._spell_dlg.Show()
        self._spell_dlg.next()

    def table_reading(self):
        return bool(self.table_reader and self.table_reader.running)

    def _tr_opts(self):
        opts = dict(TABLE_READ_DEFAULTS)
        try:
            opts.update(json.loads(self.config.Read("TableReadOpts", "{}")))
        except Exception:
            pass
        return opts

    def on_table_read_options(self, evt=None):
        dlg = TableReadDialog(self, self._tr_opts())
        if dlg.ShowModal() == wx.ID_OK:
            self.config.Write("TableReadOpts", json.dumps(dlg.values()))
            self.config.Flush()
        dlg.Destroy()

    def on_table_read(self, evt=None, from_start=False):
        if self.table_reading():
            self.stop_table_read()
            return
        if not self.can("table_read"):
            return self.deny("a table read", box=True)
        opts = self._tr_opts()
        v = self.view
        start = 0 if (from_start or opts["from"] == "beginning") else v.caret[0]
        segs = build_table_read(v.elements, start, opts)
        if not segs:
            self.SetStatusText(S('STATUS_TEXT', 'nothing_to_read'), 0)
            return
        self.table_reader = TableReader(self, segs, int(opts["rate"]))
        self.table_reader.start()
        self.SetStatusText(S('STATUS_TEXT', 'table_read_press_f8_or_esc_to_stop'), 0)

    def stop_table_read(self):
        if self.table_reader:
            self.table_reader.stop()

    def table_read_highlight(self, ei):
        if not self.table_reading() and not self.table_reader:
            return
        v = self.view
        if 0 <= ei < len(v.elements):
            v.anchor = (ei, 0)
            v.caret = (ei, len(v.elements[ei].text))
            v.goal_x = None
            v.ensure_caret_visible()
            v.Refresh(False)

    def table_read_finished(self, err=None):
        v = self.view
        v.anchor = v.caret
        v.Refresh(False)
        self.table_reader = None
        self.SetStatusText(S('STATUS_TEXT', 'table_read_stopped') if not err else S('STATUS_TEXT', 'table_read', v1=err.split("\n")[0]), 0)
        if err:
            wx.MessageBox(err, S('DIALOG_TITLES', 'table_read'), wx.OK | wx.ICON_INFORMATION, self)

    def on_goto(self, evt=None):
        v = self.view
        dlg = wx.Dialog(self, title=S('DIALOG_TITLES', 'go_to'), style=wx.DEFAULT_DIALOG_STYLE)
        kinds = ["Page", "Scene", S('UI_TEXT', 'scene_heading_2')]
        choice = wx.Choice(dlg, choices=kinds)
        choice.SetSelection(0)
        spin = wx.SpinCtrl(dlg, min=1, max=9999, initial=1)
        heads = [(i, e.text.strip()) for i, e in enumerate(v.elements)
                 if e.kind == sc.SCENE and e.text.strip() and not e.omit]
        lst = wx.Choice(dlg, choices=["%d. %s" % (k + 1, t[:48]) for k, (_i, t) in enumerate(heads)] or [S('UI_TEXT', 'no_scenes_2')])
        lst.SetSelection(0)
        lst.Hide()

        def sync(_e=None):
            heading = choice.GetSelection() == 2
            lst.Show(heading)
            spin.Show(not heading)
            if choice.GetSelection() == 0:
                spin.SetMax(max(1, len(v.layout.pages)))
            elif choice.GetSelection() == 1:
                spin.SetMax(max(1, len(heads)))
            dlg.Layout()
            dlg.Fit()

        choice.Bind(wx.EVT_CHOICE, sync)
        row = wx.BoxSizer(wx.HORIZONTAL)
        row.Add(choice, 0, wx.RIGHT | wx.ALIGN_CENTER_VERTICAL, 8)
        row.Add(spin, 0, wx.ALIGN_CENTER_VERTICAL)
        row.Add(lst, 0, wx.ALIGN_CENTER_VERTICAL)
        box = wx.BoxSizer(wx.VERTICAL)
        box.Add(row, 0, wx.ALL, 12)
        box.Add(dlg.CreateStdDialogButtonSizer(wx.OK | wx.CANCEL), 0, wx.ALL | wx.ALIGN_RIGHT, 8)
        dlg.SetSizerAndFit(box)
        sync()
        theme_dialog(dlg, self)
        ok = dlg.ShowModal() == wx.ID_OK
        sel, num, hsel = choice.GetSelection(), spin.GetValue(), lst.GetSelection()
        dlg.Destroy()
        if not ok:
            return
        if sel == 0:
            done = v.goto_page(num)
        elif sel == 1:
            done = v.goto_scene(num)
        else:
            done = bool(heads) and (v.goto_element(heads[hsel][0]) or True)
        if not done:
            self.SetStatusText(S('STATUS_TEXT', 'nothing_to_go_to'), 0)
        safe_focus(v)

    def on_change_case(self, mode):
        if not self.view.change_case(mode):
            self.SetStatusText(S('STATUS_TEXT', 'select_some_text_first'), 0)

    def on_add_subscene(self, evt=None):
        if self.view.add_subscene():
            self.SetStatusText(S('STATUS_TEXT', 'subscene_added'), 0)

    def on_toggle_subscene(self, evt=None):
        v = self.view
        if v.toggle_subscene():
            self.SetStatusText(S('STATUS_TEXT', 'now_a_sub_scene_of_the_scene_above') if v.elements[v.scene_head_at()].sub
                               else S('STATUS_TEXT', 'now_a_main_scene'), 0)

    def on_scene_op(self, op):
        v = self.view
        head = v.scene_head_at()
        if head is None:
            self.SetStatusText(S('STATUS_TEXT', 'put_the_caret_inside_a_scene_first'), 0)
            return
        if op == "select":
            v.select_scene()
        elif op == "duplicate":
            v.duplicate_scene(head)
            self.SetStatusText(S('STATUS_TEXT', 'scene_duplicated'), 0)
        elif op == "delete":
            title = v.elements[head].text.strip() or "this scene"
            if wx.MessageBox(S('DIALOG_MESSAGES', 'delete_the_scene_and_everything_in_it') % title, S('DIALOG_TITLES', 'delete_scene'),
                             wx.YES_NO | wx.NO_DEFAULT | wx.ICON_QUESTION, self) == wx.YES:
                v.delete_scene(head)
                self.SetStatusText(S('STATUS_TEXT', 'scene_deleted'), 0)

    def on_toggle_typewriter(self, evt=None):
        self.view.typewriter = not self.view.typewriter
        self.typewriter_item.Check(self.view.typewriter)
        self.config.WriteBool(S('UI_TEXT', 'typewriter'), self.view.typewriter)
        self.config.Flush()
        self.view.ensure_caret_visible()

    def on_toggle_docwin(self, evt=None):
        ws = self.workspace
        ws.set_mode(DocWorkspace.FLOAT if ws.mode == DocWorkspace.MAX else DocWorkspace.MAX)
        self.sync_docwin_ui()

    def sync_docwin_ui(self):
        item = getattr(self, "docwin_item", None)
        if item is not None:
            item.Check(self.workspace.mode != DocWorkspace.MAX)

    def on_toggle_timeline(self, evt=None):
        self.timeline_on = not self.timeline_on
        self.timeline_item.Check(self.timeline_on)
        self.config.WriteBool(S('UI_TEXT', 'timeline'), self.timeline_on)
        self.config.Flush()
        self.timeline.Show(self.timeline_on and not self.title_mode)
        self.stage.Layout()
        if self.timeline_on:
            self.timeline.update_state()

    def on_toggle_ruler(self, evt):
        self.ruler_on = not self.ruler_on
        self.ruler_item.Check(self.ruler_on)
        self.config.WriteBool(S('UI_TEXT', 'ruler'), self.ruler_on)
        self.config.Flush()
        self.ruler.Show(self.ruler_on and not self.title_mode)
        self.stage.Layout()
        self.view.Refresh(False)

    def on_view_mode(self, mode):
        self.view.set_view_mode(mode)
        self.config.Write("ViewMode", self.view.view_mode)
        self.sync_view_mode_ui()
        safe_focus(self.view)

    def sync_view_mode_ui(self):
        cur = self.view.view_mode
        for key, it in self.view_mode_items.items():
            it.Check(key == cur)
        tb = getattr(self, "tb", None)
        if tb is not None:
            tb.ToggleTool(self.ids["view:" + cur], True)

    def on_toggle_nav(self, evt):
        show = not self.splitter.IsSplit()
        if show:
            self._split_nav()
        else:
            self._remember_nav_width()
            self.splitter.Unsplit(self.nav_panel)
        self.nav_item.Check(show)
        self.tb.ToggleTool(self.ids["navigator"], show)
        self._save_layout_prefs()

    def _paint_sash(self, evt):
        sp = self.splitter
        dc = wx.PaintDC(sp)
        wbg, wfg = self._tc("window_bg"), self._tc("window_fg")
        dc.SetBackground(wx.Brush(wbg))
        dc.Clear()
        if sp.IsSplit():
            w, h = sp.GetClientSize()
            dc.SetPen(wx.TRANSPARENT_PEN)
            dc.SetBrush(wx.Brush(blend(wbg, wfg, 0.2)))
            dc.DrawRectangle(sp.GetSashPosition(), 0, max(1, sp.GetSashSize()), h)

    def _tc(self, key):
        return parse_colour(self.theme.get(key, LIGHT_THEME[key]))

    def apply_ribbon_theme(self):
        bar = getattr(self, "tb", None)
        if RB is None or not isinstance(bar, RB.RibbonBar):
            return
        try:
            import wx.lib.agw.ribbon.art as rart
            wbg, wfg = self._tc("window_bg"), self._tc("window_fg")
            paper = blend(wbg, wx.WHITE, 0.45)
            border = blend(wbg, wfg, 0.28)
            hover = blend(wbg, wfg, 0.10)
            pressed = blend(wbg, wfg, 0.20)
            base_art = RB.RibbonMSWArtProvider if RIBBON_ART == "msw" else RB.RibbonAUIArtProvider

            class _NotHovered:
                def __init__(self, w):
                    self._w = w

                def __getattr__(self, name):
                    return getattr(self._w, name)

                def IsHovered(self):
                    return False

            class FlatArt(base_art):
                def DrawPanelBackground(self, dc, wnd, rect):
                    return super().DrawPanelBackground(dc, _NotHovered(wnd), rect)

            k = metric_scale()

            class ScaledFlatArt(FlatArt):
                def GetScrollButtonMinimumSize(self, dc, wnd, style):
                    n = max(12, int(round(12 * k)))
                    return wx.Size(n, n)

                def DrawScrollButton(self, dc, wnd, rect_, style):
                    r = wx.Rect(*rect_)
                    state = style & RB.RIBBON_SCROLL_BTN_STATE_MASK
                    fill = pressed if state & RB.RIBBON_SCROLL_BTN_ACTIVE else \
                        hover if state & RB.RIBBON_SCROLL_BTN_HOVERED else paper
                    dc.SetPen(wx.TRANSPARENT_PEN)
                    dc.SetBrush(wx.Brush(wbg))
                    dc.DrawRectangle(r)
                    dc.SetPen(wx.Pen(border, 1))
                    dc.SetBrush(wx.Brush(fill))
                    dc.DrawRectangle(r.x + 1, r.y + 1, max(1, r.width - 2), max(1, r.height - 2))
                    cx, cy = r.x + r.width // 2, r.y + r.height // 2
                    a = max(3, int(round(4 * k)))
                    h = a // 2
                    d = style & RB.RIBBON_SCROLL_BTN_DIRECTION_MASK
                    if d == RB.RIBBON_SCROLL_BTN_LEFT:
                        pts = [(cx + h, cy - a), (cx + h, cy + a), (cx - h, cy)]
                    elif d == RB.RIBBON_SCROLL_BTN_RIGHT:
                        pts = [(cx - h, cy - a), (cx - h, cy + a), (cx + h, cy)]
                    elif d == RB.RIBBON_SCROLL_BTN_UP:
                        pts = [(cx - a, cy + h), (cx + a, cy + h), (cx, cy - h)]
                    else:
                        pts = [(cx - a, cy - h), (cx + a, cy - h), (cx, cy + h)]
                    dc.SetPen(wx.Pen(wfg, 1))
                    dc.SetBrush(wx.Brush(wfg))
                    dc.DrawPolygon([wx.Point(x, y) for x, y in pts])

            art = ScaledFlatArt()

            def pick(n):
                if ("PANEL" in n or "PAGE" in n) and "HOVER" in n:
                    return pick(n.replace("HOVER_", ""))
                if "BORDER" in n or "SEPARATOR" in n:
                    return border
                if "LABEL_COLOUR" in n and "BACKGROUND" not in n:
                    return wfg
                if "TOOL_ACTIVE" in n or "BUTTON_ACTIVE" in n:
                    return pressed
                if "HOVER" in n:
                    return hover
                if n.startswith(("RIBBON_ART_TAB_ACTIVE", "RIBBON_ART_PAGE_", "RIBBON_ART_PANEL_ACTIVE",
                                 "RIBBON_ART_TOOL_BACKGROUND")):
                    return paper
                return wbg
            for n in set(dir(RB)) | set(dir(rart)):
                if not (n.startswith("RIBBON_ART_") and n.endswith("_COLOUR")):
                    continue
                cid = getattr(RB, n, None)
                if cid is None:
                    cid = getattr(rart, n, None)
                try:
                    art.SetColour(cid, pick(n))
                except Exception:
                    pass
            for attr, val in list(vars(art).items()):
                if isinstance(val, wx.Colour) and "colour" in attr:
                    try:
                        setattr(art, attr, pick("RIBBON_ART_" + attr.upper().lstrip("_")))
                    except Exception:
                        pass
            for attr in list(vars(art)):
                low = attr.lower()
                if ("panel" in low or "page" in low) and "hover" in low:
                    twin = low.replace("hover_", "").replace("_hover", "")
                    if twin != low and hasattr(art, twin):
                        try:
                            val = getattr(art, twin)
                            setattr(art, attr, wx.Brush(val) if isinstance(val, wx.Brush)
                                    else wx.Pen(val) if isinstance(val, wx.Pen)
                                    else wx.Colour(val) if isinstance(val, wx.Colour) else val)
                        except Exception:
                            pass
            if k > 1.0:
                for n in ("TAB_SEPARATION_SIZE", "PAGE_BORDER_LEFT_SIZE", "PAGE_BORDER_TOP_SIZE",
                          "PAGE_BORDER_RIGHT_SIZE", "PAGE_BORDER_BOTTOM_SIZE", "PANEL_X_SEPARATION_SIZE",
                          "PANEL_Y_SEPARATION_SIZE", "TOOL_GROUP_SEPARATION_SIZE"):
                    mid = getattr(RB, "RIBBON_ART_" + n, None)
                    if mid is None:
                        continue
                    try:
                        v = art.GetMetric(mid)
                        art.SetMetric(mid, int(round(v * k)) if v else 0)
                    except Exception:
                        pass
            try:
                font = wx.Font(bar.GetFont())
                if not font.IsOk():
                    raise ValueError
            except Exception:
                font = wx.SystemSettings.GetFont(wx.SYS_DEFAULT_GUI_FONT)
            for n in ("RIBBON_ART_TAB_LABEL_FONT", "RIBBON_ART_BUTTON_BAR_LABEL_FONT", "RIBBON_ART_PANEL_LABEL_FONT"):
                fid = getattr(RB, n, None)
                if fid is None:
                    fid = getattr(rart, n, None)
                try:
                    if fid is not None:
                        art.SetFont(fid, font)
                except Exception:
                    pass
            bar.SetArtProvider(art)
            bar.Realize()
            bar.Refresh()
        except Exception as ex:
            print("ribbon theme failed:", ex)

    def apply_theme_to(self, win):
        wbg, wfg = self._tc("window_bg"), self._tc("window_fg")
        fbg, ffg = self._tc("field_bg"), self._tc("field_fg")
        desk = self._tc("desk_bg")

        def walk(w):
            if RB is not None and isinstance(w, RB.RibbonBar):
                ch = getattr(self, "kind_choice", None)
                if ch is not None:
                    ch.SetBackgroundColour(fbg)
                    ch.SetForegroundColour(ffg)
                return
            if w is self.workspace:
                w.SetBackgroundColour(desk)
                w.Refresh(False)
                for c in w.GetChildren():
                    walk(c)
                return
            if w is self.view or w is self.title_view:
                w.SetBackgroundColour(desk)
                w.Refresh(False)
                return
            if isinstance(w, (wx.TextCtrl, wx.ListBox, wx.Choice, wx.ComboBox)):
                bg, fg = fbg, ffg
            elif isinstance(w, wx.Button):
                bg = fg = None
            else:
                bg, fg = wbg, wfg
            if bg is not None:
                w.SetBackgroundColour(bg)
                w.SetForegroundColour(fg)
            w.Refresh()
            for c in w.GetChildren():
                walk(c)
        walk(win)

    def apply_theme(self):
        try:
            wx.GetApp().SetAppearance(wx.Appearance.Light)
        except Exception:
            pass
        self.apply_theme_to(self)
        self.apply_ribbon_theme()
        wbg, wfg = self._tc("window_bg"), self._tc("window_fg")
        border = blend(wbg, wfg, 0.28)
        self.statusbar.set_colours(wbg, wfg, border)
        if self.menubar:
            self.menubar.set_colours(wbg, wfg, border)
        self.splitter.Refresh()
        self.tb.Refresh()
        self.tabbar.Refresh()
        self.view.Refresh(False)
        self.title_view.Refresh(False)
        self.ruler.Refresh(False)
        wx.CallAfter(self.refresh_side)

    def set_zoom(self, z):
        if self.view.zoom_fit:
            self._set_zoom_fit(False)
        self.view.set_zoom(z)
        self.title_view.set_zoom(self.view.zoom)
        self.SetStatusText(S('STATUS_TEXT', 'zoom', v1=int(round(self.view.zoom * 100))), 0)
        self._status_misc()

    def _set_zoom_fit(self, on):
        self.config.WriteBool("ZoomFit", bool(on))
        self.zoom_fit_pref = bool(on)
        self.zoomfit_item.Check(bool(on))
        self.view.set_zoom_fit(on)

    def on_toggle_zoom_fit(self, evt=None):
        self._set_zoom_fit(not self.view.zoom_fit)
        if self.view.zoom_fit:
            self.on_fit_zoom_changed()
        safe_focus(self.view)

    def on_fit_zoom_changed(self):
        tv = getattr(self, "title_view", None)
        if tv is not None:
            tv.set_zoom(self.view.zoom)
        try:
            self.SetStatusText(S('STATUS_TEXT', 'zoom', v1=int(round(self.view.zoom * 100))), 0)
            self._status_misc()
            self.ruler.Refresh(False)
        except Exception:
            pass

    def on_toggle_revision(self, evt):
        self.revision_mode = not self.revision_mode
        if self.revision_mode:
            self.meta["revision_color"] = sc.rev_active(self.meta)
        self.rev_item.Check(self.revision_mode)
        self.tb.ToggleTool(self.ids["revision"], self.revision_mode)
        self.SetStatusText(S('STATUS_TEXT', 'revision_mode_on_only_the_lines_you_change') if self.revision_mode else S('STATUS_TEXT', 'revision_mode_off'), 0)
        self.view.Refresh(False)
        self.update_title()
        self.sync_ui()

    def on_rev_lock(self, evt=None):
        if self.title_mode:
            return
        with self.view.undoable(S('UI_TEXT', 'lock_revision')):
            self.revision_mode = True
            done, nxt = sc.rev_lock_and_advance(self.meta)
        self.rev_item.Check(True)
        self.tb.ToggleTool(self.ids["revision"], True)
        if nxt:
            self.SetStatusText(S('STATUS_TEXT', 'revision_locked_next', v1=sc.rev_name(done), v2=sc.rev_name(nxt)), 0)
        else:
            self.SetStatusText(S('STATUS_TEXT', 'revision_locked_last', v1=sc.rev_name(done)), 0)
        self.view.Refresh(False)
        self.update_title()
        self.sync_ui()
        safe_focus(self.view)

    def on_rev_color(self, evt):
        locked = int(self.meta.get("revision_locked") or 0)
        names = [n + ("  (locked)" if i + 1 <= locked else "") for i, n in enumerate(sc.REVISION_COLORS[1:])]
        dlg = wx.SingleChoiceDialog(self, S('DIALOG_MESSAGES', 'colour_for_new_revisions'), S('DIALOG_TITLES', 'revision_colour'), names)
        dlg.SetSelection(max(0, sc.rev_active(self.meta) - 1))
        if dlg.ShowModal() == wx.ID_OK:
            pick = dlg.GetSelection() + 1
            if pick <= locked:
                wx.MessageBox(S('STATUS_TEXT', 'revision_colour_locked'), APP_NAME, wx.OK | wx.ICON_INFORMATION)
                dlg.Destroy()
                return
            with self.view.undoable(S('UI_TEXT', 'revision_colour_3')):
                self.meta["revision_color"] = pick
            self.SetStatusText(S('STATUS_TEXT', 'new_revisions', v1=sc.rev_name(self.meta["revision_color"])), 0)
            self.view.Refresh(False)
            self.update_title()
            self.sync_ui()
        dlg.Destroy()

    def on_rev_mark(self, evt=None):
        self._rev_manual(True)

    def on_rev_unmark(self, evt=None):
        self._rev_manual(False)

    def _rev_manual(self, mark):
        if not self.revision_mode:
            self.SetStatusText(S('STATUS_TEXT', 'turn_on_revision_mode_to_mark_or_unmark'), 0)
            return
        if self.title_mode or not self.view.set_revision_marks(mark):
            return
        self.SetStatusText(S('STATUS_TEXT', 'marked_as_revised' if mark else 'revision_mark_removed'), 0)
        safe_focus(self.view)

    def on_rev_clear(self, evt):
        if wx.MessageBox(S('DIALOG_MESSAGES', 'remove_all_revision_marks'), APP_NAME, wx.YES_NO | wx.ICON_QUESTION) != wx.YES:
            return
        self.view.clear_revisions()

    def set_tags_shown(self, on):
        tb = sc.tag_book(self.meta)
        if bool(tb.get("show", True)) == bool(on):
            return
        tb["show"] = bool(on)
        self.tag_show_item.Check(bool(on))
        self.view.Refresh(False)
        self.on_document_changed()

    def on_toggle_tags_shown(self, evt):
        self.set_tags_shown(self.tag_show_item.IsChecked())

    tag_panel = None

    def on_toggle_tag_mode(self, evt=None):
        if self.tag_panel is not None:
            self.tag_panel.Close()
            return
        if self.title_mode:
            self.SetStatusText(S('UI_TEXT', 'leave_the_title_page_first'), 0)
            self.tag_mode_item.Check(False)
            return
        self.tag_panel = TagModePanel(self)
        self.tag_mode_item.Check(True)
        self.tag_panel.Show()
        self.SetStatusText(S('UI_TEXT', 'tag_mode_select_words_to_tag_them'), 0)
        safe_focus(self.view)

    def end_tag_mode(self):
        self.tag_panel = None
        self.tag_mode_item.Check(False)
        self.SetStatusText(S('UI_TEXT', 'tag_mode_off'), 0)

    def tag_mode_apply(self):
        panel, v = self.tag_panel, self.view
        text = v.selection_tag_text()
        if panel is None or not text:
            return
        pick = panel.choice(text)
        if not pick["name"] or (not pick["cat"] and not pick["new_cat"]):
            self.SetStatusText(S('UI_TEXT', 'tag_mode_choose_a_category_first'), 0)
            return

        def resolve():
            tb = sc.tag_book(self.meta)
            cat = sc.tag_cat(tb, pick["cat"]) if pick["cat"] else sc.tag_new_cat(tb, pick["new_cat"])
            return sc.tag_new_item(tb, pick["name"], cat["id"])["id"]
        try:
            n = v.tag_selection(resolve, text if pick["all"] else None)
        except sc.ReadOnlyError:
            self.deny("tagging", box=True)
            return
        end = v.sel_bounds()[1]
        v.caret = v.anchor = end
        v.Refresh(False)
        panel.fill()
        self.SetStatusText(S('UI_TEXT', 'tagged_d_place_s_as_s') % (n, "" if n == 1 else "s", pick["name"]), 0)

    def on_tag_selection(self, evt=None):
        if self.title_mode:
            self.SetStatusText(S('UI_TEXT', 'leave_the_title_page_first'), 0)
            return
        v = self.view
        text = v.selection_tag_text()
        if not text:
            self.SetStatusText(S('UI_TEXT', 'select_the_words_to_tag_first'), 0)
            return
        book = sc.tag_book(dict(self.meta))
        with TagSelectionDialog(self, text, book) as dlg:
            if dlg.ShowModal() != wx.ID_OK:
                safe_focus(v)
                return
            pick = dlg.result()

        def resolve():
            tb = sc.tag_book(self.meta)
            cat = sc.tag_cat(tb, pick["cat"]) if pick["cat"] else sc.tag_new_cat(tb, pick["new_cat"])
            return sc.tag_new_item(tb, pick["name"], cat["id"])["id"]
        n = v.tag_selection(resolve, text if pick["all"] else None)
        self.SetStatusText(S('UI_TEXT', 'tagged_d_place_s_as_s') % (n, "" if n == 1 else "s", pick["name"]), 0)
        safe_focus(v)

    def on_untag(self, evt=None):
        if self.title_mode:
            return
        n = self.view.untag()
        self.SetStatusText(S('UI_TEXT', 'tag_removed') if n else S('UI_TEXT', 'there_is_no_tag_here'), 0)
        safe_focus(self.view)

    def on_goto_tag(self, delta):
        if self.title_mode:
            return
        sp = self.view.goto_tag(delta)
        tb = self.meta.get("tags") or {}
        item = sc.tag_item(tb, sp[2]) if sp and tb.get("items") is not None else None
        if item:
            cat = sc.tag_cat(tb, item["cat"])
            self.SetStatusText("%s: %s" % (cat["name"] if cat else S('UI_TEXT', 'tag'), item["name"]), 0)
        else:
            self.SetStatusText(S('UI_TEXT', 'there_are_no_tags_in_this_script'), 0)

    def on_timestamps(self, evt=None):
        self.show_title_page(False)
        try:
            self.guard_edit()
        except sc.ReadOnlyError:
            return self.deny("changing it", box=True)
        with TimestampsDialog(self, self.get_elements(), self.meta) as dlg:
            if dlg.ShowModal() != wx.ID_OK:
                safe_focus(self.view)
                return
            notes, st = dlg.result()
        self.meta["post"] = dict(st)
        n = self.view.apply_timing_notes(notes)
        if n:
            self.SetStatusText(S('STATUS_TEXT', 'timestamps_applied', n=n), 0)
        safe_focus(self.view)

    def on_tag_manager(self, evt=None):
        self.show_title_page(False)
        with TagManagerDialog(self, self) as dlg:
            dlg.ShowModal()
            target = dlg.goto
        if target:
            self.view.goto_tag(1, target)
        safe_focus(self.view)


SPLASH_MIN_MS = 1600


def make_splash_bitmap():
    custom = resource_path(os.path.join("icons", "splash.png"))
    if os.path.exists(custom):
        bmp = wx.Bitmap(custom, wx.BITMAP_TYPE_PNG)
        if bmp.IsOk():
            return bmp
    W, H = 580, 300
    bmp = wx.Bitmap(W, H)
    dc = wx.MemoryDC(bmp)
    dc.SetBackground(wx.Brush(wx.Colour(28, 31, 38)))
    dc.Clear()
    dc.SetPen(wx.TRANSPARENT_PEN)
    dc.SetBrush(wx.Brush(wx.Colour(224, 168, 48)))
    dc.DrawRectangle(0, 0, W, 6)
    x = 44
    p = resource_path(os.path.join("icons", "app.png"))
    if os.path.exists(p):
        img = wx.Image(p, wx.BITMAP_TYPE_PNG)
        if img.IsOk():
            img.Rescale(128, 128, wx.IMAGE_QUALITY_HIGH)
            dc.DrawBitmap(wx.Bitmap(img), 44, 74, True)
            x = 206

    def font(pt, bold=False):
        return wx.Font(pt, wx.FONTFAMILY_SWISS, wx.FONTSTYLE_NORMAL,
                       wx.FONTWEIGHT_BOLD if bold else wx.FONTWEIGHT_NORMAL)
    dc.SetTextForeground(wx.WHITE)
    dc.SetFont(font(30, True))
    dc.DrawText("Kinowright", x, 86)
    dc.SetTextForeground(wx.Colour(224, 168, 48))
    dc.SetFont(font(20))
    dc.DrawText("Kinowright", x + 2, 134)
    dc.SetTextForeground(wx.Colour(170, 175, 186))
    dc.SetFont(font(10))
    dc.DrawText(S('UI_TEXT', 'version') + APP_VERSION, x + 2, 176)
    dc.DrawText(S('UI_TEXT', 'free_and_open_source_screenwriting_software'), x + 2, 196)
    dc.SetFont(font(9))
    dc.DrawText(S('UI_TEXT', 'loading'), 44, H - 34)
    dc.SetPen(wx.Pen(wx.Colour(70, 74, 84)))
    dc.SetBrush(wx.TRANSPARENT_BRUSH)
    dc.DrawRectangle(0, 0, W, H)
    dc.SelectObject(wx.NullBitmap)
    return bmp


def show_splash():
    splash = wx.adv.SplashScreen(make_splash_bitmap(), wx.adv.SPLASH_CENTRE_ON_SCREEN | wx.adv.SPLASH_NO_TIMEOUT,
                                 0, None, -1)
    wx.SafeYield(None, True)
    splash.Update()
    return splash


class TemplateInfoDialog(wx.Dialog):

    def __init__(self, frame, default_name=""):
        super().__init__(frame, title=S('DIALOG_TITLES', 'save_as_template'))
        s = wx.BoxSizer(wx.VERTICAL)
        grid = wx.FlexGridSizer(2, 2, 8, 8)
        grid.AddGrowableCol(1, 1)
        self.name = wx.TextCtrl(self, value=default_name, size=(300, -1))
        self.desc = wx.TextCtrl(self, size=(300, -1))
        self.desc.SetHint(S('UI_TEXT', 'optional'))
        for lbl, ctrl in ((S('UI_TEXT', 'name_2'), self.name), (S('UI_TEXT', 'description'), self.desc)):
            grid.Add(wx.StaticText(self, label=lbl), 0, wx.ALIGN_CENTER_VERTICAL)
            grid.Add(ctrl, 1, wx.EXPAND)
        s.Add(grid, 0, wx.EXPAND | wx.ALL, 12)
        self.include = wx.CheckBox(self, label=S('DIALOG_LABELS', 'template_include_script_text'))
        self.include.SetValue(True)
        s.Add(self.include, 0, wx.LEFT | wx.RIGHT | wx.BOTTOM, 12)
        s.Add(wx.StaticText(self, label=S('DIALOG_LABELS', 'the_template_keeps_this_script_s_format_page')),
              0, wx.LEFT | wx.RIGHT, 12)
        btns = self.CreateStdDialogButtonSizer(wx.OK | wx.CANCEL)
        s.Add(btns, 0, wx.EXPAND | wx.ALL, 12)
        self.SetSizerAndFit(s)
        self.CentreOnParent()
        self.name.SetFocus()
        theme_dialog(self, frame)

    def get_values(self):
        return self.name.GetValue().strip() or S('UI_TEXT', 'my_template'), self.desc.GetValue().strip()

    def include_text(self):
        return self.include.GetValue()


def menu_dot_bitmaps(size=None):
    size = size or MENU_ICON
    col = wx.SystemSettings.GetColour(wx.SYS_COLOUR_MENUTEXT)
    on, off = wx.Image(size, size), wx.Image(size, size)
    on.InitAlpha()
    off.InitAlpha()
    c, r = (size - 1) / 2.0, size * 0.19
    for y in range(size):
        for x in range(size):
            a = max(0.0, min(1.0, r + 0.5 - math.hypot(x - c, y - c)))
            on.SetRGB(x, y, col.Red(), col.Green(), col.Blue())
            on.SetAlpha(x, y, int(a * 255))
            off.SetRGB(x, y, 0, 0, 0)
            off.SetAlpha(x, y, 0)
    return wx.Bitmap(on), wx.Bitmap(off)


def _guard_edit_commands(cls, names):
    for name in names:
        fn = getattr(cls, name, None)
        if fn is None:
            continue

        def make(fn):
            @functools.wraps(fn)
            def wrapper(self, *a, **k):
                self.guard_edit()
                return fn(self, *a, **k)
            return wrapper
        setattr(cls, name, make(fn))


class StartScreen(wx.Dialog):

    def __init__(self, frame):
        super().__init__(frame, title=S('DIALOG_TITLES', 'start', APP_NAME=APP_NAME), style=wx.DEFAULT_DIALOG_STYLE)
        self.action = None
        self.recent = []
        for i in range(frame.history.GetCount()):
            p = frame.history.GetHistoryFile(i)
            if p and os.path.exists(p) and p not in self.recent:
                self.recent.append(p)

        big = self.GetFont()
        big.SetPointSize(big.GetPointSize() + 9)
        big.MakeBold()
        mid = self.GetFont()
        mid.SetPointSize(mid.GetPointSize() + 2)
        mid.MakeBold()

        left = wx.BoxSizer(wx.VERTICAL)
        head = wx.BoxSizer(wx.HORIZONTAL)
        p = resource_path(os.path.join("icons", "app.png"))
        if os.path.exists(p):
            img = wx.Image(p, wx.BITMAP_TYPE_PNG)
            if img.IsOk():
                img.Rescale(56, 56, wx.IMAGE_QUALITY_HIGH)
                head.Add(wx.StaticBitmap(self, bitmap=wx.Bitmap(img)), 0, wx.RIGHT, 12)
        titles = wx.BoxSizer(wx.VERTICAL)
        t = wx.StaticText(self, label=S('DIALOG_LABELS', 'kinowright'))
        t.SetFont(big)
        titles.Add(t, 0)
        titles.Add(wx.StaticText(self, label=S('DIALOG_LABELS', 'version', APP_VERSION=APP_VERSION)), 0, wx.TOP, 2)
        head.Add(titles, 0, wx.ALIGN_CENTER_VERTICAL)
        left.Add(head, 0, wx.BOTTOM, 18)

        def big_button(label, handler):
            b = wx.Button(self, label=label, size=(-1, 40))
            b.SetFont(mid)
            b.Bind(wx.EVT_BUTTON, handler)
            left.Add(b, 0, wx.EXPAND | wx.BOTTOM, 8)
            return b
        self.new_btn = big_button(S('UI_TEXT', 'new_script'), lambda e: self._done(("new", None)))
        big_button(S('UI_TEXT', 'open_script'), lambda e: self._done(("open", None)))
        left.AddSpacer(10)
        left.Add(wx.StaticText(self, label=S('DIALOG_LABELS', 'new_from_a_template')), 0, wx.BOTTOM, 4)
        names = sc.format_names()
        files = sc.list_templates()
        self.tpl = wx.Choice(self, choices=list(names) + [t["name"] + "  [template]" for t in files])
        self.tpl.SetSelection(names.index(sc.DEFAULT_FORMAT) if sc.DEFAULT_FORMAT in names else 0)
        left.Add(self.tpl, 0, wx.EXPAND | wx.BOTTOM, 4)
        mk = wx.Button(self, label=S('DIALOG_LABELS', 'create_from_template'))
        mk.Bind(wx.EVT_BUTTON, self._on_template)
        left.Add(mk, 0, wx.EXPAND)
        self._names = [("template", n) for n in names] + [("templatefile", t["path"]) for t in files]

        right = wx.BoxSizer(wx.VERTICAL)
        rl = wx.StaticText(self, label=S('DIALOG_LABELS', 'recent_scripts'))
        rl.SetFont(mid)
        right.Add(rl, 0, wx.BOTTOM, 6)
        self.lc = wx.ListCtrl(self, style=wx.LC_REPORT | wx.LC_SINGLE_SEL | wx.BORDER_SIMPLE, size=(560, 240))
        self.lc.InsertColumn(0, S('UI_TEXT', 'script'), width=190)
        self.lc.InsertColumn(1, "Folder", width=250)
        self.lc.InsertColumn(2, S('UI_TEXT', 'modified'), width=110)
        for i, path in enumerate(self.recent):
            self.lc.InsertItem(i, os.path.basename(path))
            self.lc.SetItem(i, 1, os.path.dirname(path))
            try:
                self.lc.SetItem(i, 2, datetime.datetime.fromtimestamp(os.path.getmtime(path)).strftime("%Y-%m-%d %H:%M"))
            except OSError:
                pass
        if self.recent:
            self.lc.Select(0)
        right.Add(self.lc, 1, wx.EXPAND)
        if not self.recent:
            right.Add(wx.StaticText(self, label=S('DIALOG_LABELS', 'no_recent_scripts_yet_scripts_you_open_or')),
                      0, wx.TOP, 6)
        self.open_recent = wx.Button(self, label=S('DIALOG_LABELS', 'open_selected_script'))
        self.open_recent.Enable(bool(self.recent))
        right.Add(self.open_recent, 0, wx.TOP, 8)
        self.open_recent.Bind(wx.EVT_BUTTON, self._on_recent)
        self.lc.Bind(wx.EVT_LIST_ITEM_ACTIVATED, self._on_recent)

        body = wx.BoxSizer(wx.HORIZONTAL)
        body.Add(left, 0, wx.EXPAND | wx.RIGHT, 28)
        body.Add(right, 1, wx.EXPAND)

        bottom = wx.BoxSizer(wx.HORIZONTAL)
        self.show_at_start = wx.CheckBox(self, label=S('DIALOG_LABELS', 'show_this_window_when_kinowright_starts'))
        self.show_at_start.SetValue(frame.config.ReadBool("ShowStartScreen", True))
        bottom.Add(self.show_at_start, 1, wx.ALIGN_CENTER_VERTICAL)
        close = wx.Button(self, wx.ID_CANCEL, S('DIALOG_LABELS', 'close_2'))
        bottom.Add(close, 0)

        top = wx.BoxSizer(wx.VERTICAL)
        top.Add(body, 1, wx.EXPAND | wx.ALL, 22)
        top.Add(wx.StaticLine(self), 0, wx.EXPAND | wx.LEFT | wx.RIGHT, 22)
        top.Add(bottom, 0, wx.EXPAND | wx.ALL, 14)
        self.SetSizerAndFit(top)
        self.CentreOnParent()
        self.SetEscapeId(wx.ID_CANCEL)
        self.new_btn.SetDefault()
        theme_dialog(self, frame)

    def _done(self, action):
        self.action = action
        self.EndModal(wx.ID_OK)

    def _on_template(self, evt):
        i = self.tpl.GetSelection()
        if i >= 0:
            self._done(self._names[i])

    def _on_recent(self, evt):
        i = self.lc.GetFirstSelected()
        if 0 <= i < len(self.recent):
            self._done(("recent", self.recent[i]))


_guard_edit_commands(MainFrame, (
    "on_page_setup", "on_watermark", "on_title_setup", "on_script_font", "on_edit_margin", "on_insert_image",
    "on_image_size", "edit_note", "delete_note", "edit_synopsis", "on_protect_file", "move_scene", "on_scene_op",
    "on_add_subscene", "on_toggle_subscene", "on_toggle_revision", "on_restore_all_omitted",
    "on_rev_mark", "on_rev_unmark"))


def _install_readonly_hook(app):
    previous = sys.excepthook

    def hook(etype, value, tb):
        if issubclass(etype, sc.ReadOnlyError):
            try:
                app.frame.SetStatusText(str(value), 0)
                wx.Bell()
            except Exception:
                pass
            return
        previous(etype, value, tb)
    sys.excepthook = hook


class KinowrightApp(wx.App):
    def OnInit(self):
        self.SetAppName(APP_NAME)
        t0 = time.time()
        try:
            splash = show_splash()
        except Exception:
            splash = None
        path = sys.argv[1] if len(sys.argv) > 1 and os.path.exists(sys.argv[1]) else None
        self.frame = MainFrame(path)

        def ready():
            if splash:
                try:
                    splash.Hide()
                    splash.Close(True)
                    splash.Destroy()
                except Exception:
                    pass
                try:
                    wx.GetApp().ProcessPendingEvents()
                    wx.YieldIfNeeded()
                except Exception:
                    pass
            self.frame.Layout()
            self.frame.refresh_side()
            self.frame.Show()
            self.frame.Raise()
            self.frame.Update()
            self.frame._refresh_dpi()
            wx.CallAfter(after_ready)

        def after_ready():
            recovered = False
            try:
                recovered = self.frame.offer_recovery()
            except Exception:
                pass
            if not path and not recovered:
                wx.CallAfter(self.frame.show_start_screen, True)
        wait = SPLASH_MIN_MS - int((time.time() - t0) * 1000)
        if splash and wait > 0:
            wx.CallLater(wait, ready)
        else:
            ready()
        return True

    def MacOpenFile(self, filename):
        wx.CallAfter(self.frame.open_path, filename)


def main():
    app = KinowrightApp(False)
    _install_readonly_hook(app)
    app.MainLoop()


if __name__ == "__main__":
    main()
