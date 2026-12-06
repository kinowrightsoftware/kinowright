"""Create the .kwx document icons (Windows .ico, macOS .icns, Linux .png).

Uses icons/kwx.png if you provide one (square, 1024x1024 recommended).
Otherwise draws a document-page icon with the app icon (icons/app.png) on it.
Outputs: icons/kwx.ico, icons/kwx.icns, packaging/kwx_256.png
"""
import os
from PIL import Image, ImageDraw

HERE = os.path.dirname(os.path.abspath(__file__))
# project root = this folder if it contains icons/, otherwise the parent folder
ROOT = HERE if os.path.isdir(os.path.join(HERE, "icons")) else os.path.dirname(HERE)
os.makedirs(os.path.join(ROOT, "packaging"), exist_ok=True)
S = 1024


def fallback():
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
        img.alpha_composite(logo, ((S - 420) // 2, 400))
    return img


src = os.path.join(ROOT, "icons", "kwx.png")
base = Image.open(src).convert("RGBA").resize((S, S), Image.LANCZOS) if os.path.isfile(src) else fallback()
base.save(os.path.join(ROOT, "icons", "kwx.ico"),
          sizes=[(256, 256), (128, 128), (64, 64), (48, 48), (32, 32), (16, 16)])
base.save(os.path.join(ROOT, "icons", "kwx.icns"))
base.resize((256, 256), Image.LANCZOS).save(os.path.join(ROOT, "packaging", "kwx_256.png"))
print("document icons created (custom kwx.png)" if os.path.isfile(src) else "document icons created (generated fallback)")
