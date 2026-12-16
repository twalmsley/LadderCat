#!/usr/bin/env python3
"""Render a .pptx to PNGs for visual QA (needs LibreOffice + PyMuPDF).

  python render.py deck.pptx outdir [first-last]

Looks for soffice on PATH, then ~/Applications and /Applications.
"""
import os
import subprocess
import sys
import shutil

import fitz  # PyMuPDF


def find_soffice():
    p = shutil.which("soffice")
    if p:
        return p
    for c in (
        os.path.expanduser("~/Applications/LibreOffice.app/Contents/MacOS/soffice"),
        "/Applications/LibreOffice.app/Contents/MacOS/soffice",
    ):
        if os.path.exists(c):
            return c
    sys.exit("soffice not found")


def main():
    pptx, out = sys.argv[1], sys.argv[2]
    rng = sys.argv[3] if len(sys.argv) > 3 else None
    os.makedirs(out, exist_ok=True)
    subprocess.run([find_soffice(), "--headless", "--convert-to", "pdf", "--outdir", out, pptx],
                   check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    pdf = os.path.join(out, os.path.splitext(os.path.basename(pptx))[0] + ".pdf")
    doc = fitz.open(pdf)
    lo, hi = 1, len(doc)
    if rng:
        a, _, b = rng.partition("-")
        lo, hi = int(a), int(b or a)
    for i in range(lo, hi + 1):
        pix = doc[i - 1].get_pixmap(dpi=80)
        pix.save(os.path.join(out, f"s{i:03d}.png"))
    print(f"{len(doc)} pages; wrote s{lo:03d}..s{hi:03d}.png to {out}")


if __name__ == "__main__":
    main()
