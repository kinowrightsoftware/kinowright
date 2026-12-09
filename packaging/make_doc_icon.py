"""Create the .kwx document icons (Windows .ico, macOS .icns, Linux .png).

Uses icons/kwx.png if you provide one (square, 1024x1024 recommended).
Otherwise draws a document-page icon with the app icon (icons/app.png) on it.
Outputs: icons/kwx.ico, icons/kwx.icns, packaging/kwx_256.png

Also creates the separate .kwxt (template) document icons, so templates look different from scripts.
Uses icons/kwxt.png if you provide one; otherwise draws the same page with a coloured
"template" banner. Outputs: icons/kwxt.ico, icons/kwxt.icns, packaging/kwxt_256.png
"""
import os
from PIL import Image, ImageDraw

HERE = os.path.dirname(os.path.abspath(__file__))
# project root = this folder if it contains icons/, otherwise the parent folder
ROOT = HERE if os.path.isdir(os.path.join(HERE, "icons")) else os.path.dirname(HERE)
os.makedirs(os.path.join(ROOT, "packaging"), exist_ok=True)
S = 1024


def fallback(template=False):
    img = Image.new("RGBA", (S, S), (0, 0, 0, 0))
    d = ImageDraw.Draw(img)
    l, t, r, b, fold = 170, 60, 854, 964, 200
    d.polygon([(l, t), (r - fold, t), (r, t + fold), (r, b), (l, b)],
              fill=(250, 250, 250, 255), outline=(120, 120, 120, 255), width=10)
    d.polygon([(r - fold, t), (r - fold, t + fold), (r, t + fold)],
              fill=(215, 215, 215, 255), outline=(120, 120, 120, 255))
    app = os.path.join(ROOT, "icons", "app.png")
    if os.path.isfile(app):
        logo = Image.open(app).convert("RGBA").resize((420, 420), Image.LANCZOS)
        img.alpha_composite(logo, ((S - 420) // 2, 400 if not template else 385))
    if template:
        # coloured banner across the page + dashed "fill-in" lines mark it as a template
        d.rectangle([l + 5, 600 - 330, r - 5, 600 - 230], fill=(214, 96, 40, 255))
        d.polygon([(r - fold, t), (r - fold, t + fold), (r, t + fold)],
                  fill=(160, 64, 24, 255), outline=(120, 120, 120, 255))
        for y in (850, 895, 940):
            for x in range(l + 70, r - 70, 70):
                d.rectangle([x, y, x + 40, y + 14], fill=(170, 170, 170, 255))
    return img


def make(name, template):
    src = os.path.join(ROOT, "icons", name + ".png")
    custom = os.path.isfile(src)
    base = Image.open(src).convert("RGBA").resize((S, S), Image.LANCZOS) if custom else fallback(template)
    base.save(os.path.join(ROOT, "icons", name + ".ico"),
              sizes=[(256, 256), (128, 128), (64, 64), (48, 48), (32, 32), (16, 16)])
    base.save(os.path.join(ROOT, "icons", name + ".icns"))
    base.resize((256, 256), Image.LANCZOS).save(os.path.join(ROOT, "packaging", name + "_256.png"))
    print("document icons created (custom %s.png)" % name if custom else "document icons created (generated fallback for %s)" % name)


make("kwx", False)
make("kwxt", True)
