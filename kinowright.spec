# -*- mode: python ; coding: utf-8 -*-
# kinowright.spec -- builds ONE self-contained executable per platform.
#
#   pyinstaller --noconfirm --clean kinowright.spec
#
# Windows / Linux : dist/Kinowright(.exe)        (a single file)
# macOS           : dist/Kinowright.app          (single bundle; Apple no longer supports
#                                                 one-file GUI apps, a .app IS the single item)
#
# fonts/, icons/ and dictionaries/ are embedded in the exe and unpacked at launch into
# sys._MEIPASS, which is exactly where main.py's resource_path() looks.

import os
import re
import sys
from importlib.util import find_spec
from PyInstaller.utils.hooks import collect_data_files, collect_submodules

# Version comes from the workflow (APP_VERSION env var, derived from the git tag); falls back to 1.1.0
_m = re.match(r"\d+(\.\d+){0,2}", os.environ.get("APP_VERSION", ""))
VERSION = _m.group(0) if _m else "1.1.0"

ROOT = os.path.abspath(SPECPATH)          # folder that holds this spec file
IS_WIN, IS_MAC = sys.platform == "win32", sys.platform == "darwin"


def have(mod):
    try:
        return find_spec(mod) is not None
    except Exception:
        return False


# ---------------------------------------------------------------- data files
datas = []
for folder in ("fonts", "icons", "dictionaries", "hunspell"):   # main.py also looks for hunspell/
    p = os.path.join(ROOT, folder)
    if os.path.isdir(p):
        datas.append((p, folder))          # whole tree, kept under the same name
if have("spylls"):
    datas += collect_data_files("spylls")  # the built-in en_US dictionary lives inside spylls

# ---------------------------------------------------------- hidden imports
hidden = ["wx.adv", "wx.html", "wx.lib.newevent"]
hidden += collect_submodules("fontTools")  # scriptcore imports fontTools.subset / ttLib lazily

# Imported inside try/except or inside functions, so PyInstaller can't see them.
# Each is bundled only if it is installed in the build environment.
OPTIONAL = ["spylls", "cryptography", "pypdf", "pdfplumber", "fitz", "pyttsx3"]
for mod in OPTIONAL:
    if have(mod):
        hidden += collect_submodules(mod)
        if mod != "spylls":
            datas += collect_data_files(mod)

# Text-to-speech drivers (pyttsx3 loads them by name at runtime)
if have("pyttsx3"):
    hidden += ["pyttsx3.drivers"]
    if IS_WIN:
        hidden += ["pyttsx3.drivers.sapi5", "comtypes", "comtypes.client",
                   "win32com", "win32com.client", "pythoncom", "pywintypes"]
    elif IS_MAC:
        hidden += ["pyttsx3.drivers.nsss", "objc", "AppKit", "Foundation"]
    else:
        hidden += ["pyttsx3.drivers.espeak"]

# ---------------------------------------------------------------- icon
icon = None
if IS_WIN:
    for c in ("icons/app.ico", "packaging/app.ico"):
        if os.path.isfile(os.path.join(ROOT, c)):
            icon = os.path.join(ROOT, c); break
elif IS_MAC:
    for c in ("icons/app.icns", "packaging/app.icns"):
        if os.path.isfile(os.path.join(ROOT, c)):
            icon = os.path.join(ROOT, c); break

# ---------------------------------------------------------------- build
a = Analysis(
    [os.path.join(ROOT, "main.py")],
    pathex=[ROOT],                         # finds scriptcore / scriptimport / scriptexport
    datas=datas,
    hiddenimports=hidden,
    excludes=["tkinter", "matplotlib", "numpy.tests", "pytest", "IPython"],
    noarchive=False,
)
pyz = PYZ(a.pure)

if IS_MAC:
    # macOS: onedir inside a .app bundle (the supported way to ship one GUI item)
    exe = EXE(pyz, a.scripts, [], exclude_binaries=True, name="Kinowright",
              console=False, upx=False, icon=icon, argv_emulation=True)
    coll = COLLECT(exe, a.binaries, a.datas, upx=False, name="Kinowright")
    app = BUNDLE(coll, name="Kinowright.app", icon=icon,
                 bundle_identifier="com.yourname.kinowright",
                 info_plist={
                     "CFBundleShortVersionString": VERSION,
                     "CFBundleVersion": VERSION,
                     "NSHighResolutionCapable": True,
                     "CFBundleDocumentTypes": [{
                         "CFBundleTypeName": "Kinowright Script",
                         "CFBundleTypeExtensions": ["kwx", "osf"],
                         "CFBundleTypeIconFile": "kwx.icns",   # copied into Resources by the workflow
                         "LSItemContentTypes": ["com.kinowright.script"],
                         "CFBundleTypeRole": "Editor",
                         "LSHandlerRank": "Owner"},
                         {"CFBundleTypeName": "Kinowright Template",
                          "CFBundleTypeExtensions": ["kwxt"],
                          "CFBundleTypeIconFile": "kwxt.icns",  # copied into Resources by the workflow
                          "LSItemContentTypes": ["com.kinowright.template"],
                          "CFBundleTypeRole": "Editor",
                          "LSHandlerRank": "Owner"}],
                     "UTExportedTypeDeclarations": [{
                         "UTTypeIdentifier": "com.kinowright.script",
                         "UTTypeDescription": "Kinowright Script",
                         "UTTypeConformsTo": ["public.data"],
                         "UTTypeIconFile": "kwx.icns",
                         "UTTypeTagSpecification": {
                             "public.filename-extension": ["kwx"]}},
                         {"UTTypeIdentifier": "com.kinowright.template",
                          "UTTypeDescription": "Kinowright Template",
                          "UTTypeConformsTo": ["public.xml", "public.data"],
                          "UTTypeIconFile": "kwxt.icns",
                          "UTTypeTagSpecification": {
                              "public.filename-extension": ["kwxt"]}}],
                 })
else:
    # Windows / Linux: TRUE single file -- binaries and data go straight into the EXE
    exe = EXE(
        pyz,
        a.scripts,
        a.binaries,
        a.datas,
        [],
        name="Kinowright",
        console=False,                     # no terminal window
        upx=False,                         # UPX triggers antivirus false positives and breaks Qt/wx DLLs
        runtime_tmpdir=None,
        icon=icon,
        disable_windowed_traceback=False,
    )
