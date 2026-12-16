#!/usr/bin/env python3
"""Make 2x2 contact sheets from rendered slide PNGs: python sheet.py outdir first last -> outdir/sheet_<first>.png"""
import sys, os
from PIL import Image
out, a, b = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
ims = [Image.open(os.path.join(out, f"s{i:03d}.png")) for i in range(a, b + 1)]
w, h = ims[0].size
cols = 2
rows = (len(ims) + 1) // 2
sheet = Image.new("RGB", (w * cols + 6, h * rows + 6 * (rows - 1)), "white")
for k, im in enumerate(ims):
    sheet.paste(im, ((k % cols) * (w + 6), (k // cols) * (h + 6)))
p = os.path.join(out, f"sheet_{a:03d}.png")
sheet.save(p)
print(p, sheet.size)
