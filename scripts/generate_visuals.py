#!/usr/bin/env python3
"""
Pure-Python Visuals Generator for Dipolar Past–Future Algebra:
  1. figures/past_future_hankel_landscape.svg (publication-grade vector plot)
  2. figures/animations/01_past_future_hankel_sweep.mp4 & .gif (self-explanatory sweep)
"""
import math
import os
import subprocess

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FIG_DIR = os.path.join(ROOT, "figures")
ANIM_DIR = os.path.join(FIG_DIR, "animations")
os.makedirs(ANIM_DIR, exist_ok=True)


def generate_svg():
    w, h = 900, 420
    # Left panel: Clifford-Cayley Energy E(delta) = cosh^2(delta) + sinh^2(delta) = (1+u^2)/(1-u^2)
    # Right panel: Unmaskable Hankel Violation H2(delta) = -16 * delta^2 (normalized t0 = 1)
    pts_left = []
    pts_right = []
    for i in range(101):
        d = -0.8 + 1.6 * i / 100.0
        E = math.cosh(d) ** 2 + math.sinh(d) ** 2
        x1 = 60 + (d + 0.8) / 1.6 * 340
        y1 = 330 - (E - 1.0) / 2.8 * 230
        pts_left.append(f"{x1:.1f},{y1:.1f}")

        H2 = -16.0 * (d ** 2)
        x2 = 500 + (d + 0.8) / 1.6 * 340
        y2 = 110 - (H2 / 11.0) * 210
        pts_right.append(f"{x2:.1f},{y2:.1f}")

    svg = f"""<svg xmlns="http://www.w3.org/2000/svg" width="{w}" height="{h}" viewBox="0 0 {w} {h}">
  <rect width="{w}" height="{h}" fill="#0d1117"/>
  <text x="450" y="34" fill="#f0f6fc" font-family="Segoe UI, Arial, sans-serif" font-size="18" font-weight="bold" text-anchor="middle">Dipolar Past–Future Algebra: Clifford–Cayley Energy vs. Unmaskable Hankel Violation</text>
  <text x="450" y="56" fill="#8b949e" font-family="Segoe UI, Arial, sans-serif" font-size="12" text-anchor="middle">Equatorial Lock at δ = 0: E = 1 (minimum) and H₂ = 0 (critical boundary); any δ ≠ 0 forces E &gt; 1 and H₂ = -16 t₀² δ² &lt; 0</text>

  <!-- Left Panel -->
  <rect x="50" y="80" width="360" height="270" fill="#161b22" stroke="#30363d" rx="6"/>
  <line x1="230" y1="90" x2="230" y2="340" stroke="#3fb950" stroke-dasharray="4,4" stroke-width="1.5"/>
  <polyline fill="none" stroke="#58a6ff" stroke-width="3" points="{' '.join(pts_left)}"/>
  <circle cx="230" cy="330" r="5" fill="#3fb950"/>
  <text x="230" y="102" fill="#58a6ff" font-family="Segoe UI, Arial, sans-serif" font-size="13" font-weight="bold" text-anchor="middle">Clifford–Cayley Energy E = (1+u²)/(1-u²)</text>
  <text x="230" y="372" fill="#c9d1d9" font-family="Segoe UI, Arial, sans-serif" font-size="12" text-anchor="middle">Off-line shift δ (Equatorial minimum E = 1 at δ = 0)</text>

  <!-- Right Panel -->
  <rect x="490" y="80" width="360" height="270" fill="#161b22" stroke="#30363d" rx="6"/>
  <line x1="500" y1="110" x2="840" y2="110" stroke="#3fb950" stroke-dasharray="4,4" stroke-width="1.5"/>
  <line x1="670" y1="90" x2="670" y2="340" stroke="#3fb950" stroke-dasharray="4,4" stroke-width="1.5"/>
  <polyline fill="none" stroke="#f85149" stroke-width="3" points="{' '.join(pts_right)}"/>
  <circle cx="670" cy="110" r="5" fill="#3fb950"/>
  <text x="670" y="102" fill="#f85149" font-family="Segoe UI, Arial, sans-serif" font-size="13" font-weight="bold" text-anchor="middle">Hankel Determinant H₂(δ) = -16 t₀² δ² ≤ 0</text>
  <text x="670" y="372" fill="#c9d1d9" font-family="Segoe UI, Arial, sans-serif" font-size="12" text-anchor="middle">Off-line shift δ (Strict violation H₂ &lt; 0 for all δ ≠ 0)</text>

  <text x="450" y="402" fill="#8b949e" font-family="Segoe UI, Arial, sans-serif" font-size="11" text-anchor="middle">Machine-Verified in Lean 4 (0 sorry) — Companion to riemann-dipolar-geometry (DOI: 10.5281/zenodo.24556170)</text>
</svg>
"""
    out = os.path.join(FIG_DIR, "past_future_hankel_landscape.svg")
    with open(out, "w", encoding="utf-8") as f:
        f.write(svg)
    print(f"Generated SVG: {out}")


def generate_animation():
    ffmpeg = r"C:\ProgramData\chocolatey\bin\ffmpeg.exe"
    if not os.path.exists(ffmpeg):
        print("ffmpeg not found, skipping mp4/gif.")
        return
    W, H, FPS, N_FRAMES = 640, 360, 24, 96
    mp4_path = os.path.join(ANIM_DIR, "01_past_future_hankel_sweep.mp4")
    gif_path = os.path.join(ANIM_DIR, "01_past_future_hankel_sweep.gif")

    proc = subprocess.Popen(
        [
            ffmpeg, "-y", "-f", "rawvideo", "-vcodec", "rawvideo",
            "-s", f"{W}x{H}", "-pix_fmt", "rgb24", "-r", str(FPS),
            "-i", "-", "-c:v", "libx264", "-pix_fmt", "yuv420p", "-crf", "20", mp4_path,
        ],
        stdin=subprocess.PIPE,
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
    )

    # Pre-render static background
    bg = bytearray(W * H * 3)
    for y in range(H):
        for x in range(W):
            idx = (y * W + x) * 3
            bg[idx], bg[idx + 1], bg[idx + 2] = 13, 17, 23

    def set_px(buf, x, y, r, g, b):
        if 0 <= x < W and 0 <= y < H:
            idx = (y * W + x) * 3
            buf[idx], buf[idx + 1], buf[idx + 2] = r, g, b

    def draw_disc(buf, cx, cy, rad, r, g, b):
        for dy in range(-rad, rad + 1):
            for dx in range(-rad, rad + 1):
                if dx * dx + dy * dy <= rad * rad:
                    set_px(buf, cx + dx, cy + dy, r, g, b)

    # Draw static axes + curves onto bg
    # Left curve: E(d) for d in [-0.8, 0.8] -> x in [40, 290], y in [290, 70]
    # Right curve: H2(d) for d in [-0.8, 0.8] -> x in [350, 600], y in [90, 290]
    for x in range(40, 291):
        set_px(bg, x, 290, 60, 70, 80)
    for y in range(70, 291):
        set_px(bg, 165, y, 63, 185, 80)
    for x in range(350, 601):
        set_px(bg, x, 90, 63, 185, 80)
    for y in range(70, 291):
        set_px(bg, 475, y, 63, 185, 80)

    for i in range(251):
        d = -0.8 + 1.6 * i / 250.0
        E = math.cosh(d) ** 2 + math.sinh(d) ** 2
        x1 = 40 + i
        y1 = int(290 - (E - 1.0) / 2.8 * 200)
        draw_disc(bg, x1, y1, 1, 88, 166, 255)

        H2 = -16.0 * (d ** 2)
        x2 = 350 + i
        y2 = int(90 - (H2 / 11.0) * 190)
        draw_disc(bg, x2, y2, 1, 248, 81, 73)

    for f in range(N_FRAMES):
        buf = bytearray(bg)
        # Sweep delta smoothly: 0 -> +0.75 -> 0 -> -0.75 -> 0
        d = 0.75 * math.sin(2.0 * math.pi * f / N_FRAMES)
        E = math.cosh(d) ** 2 + math.sinh(d) ** 2
        H2 = -16.0 * (d ** 2)
        x1 = int(40 + (d + 0.8) / 1.6 * 250)
        y1 = int(290 - (E - 1.0) / 2.8 * 200)
        x2 = int(350 + (d + 0.8) / 1.6 * 250)
        y2 = int(90 - (H2 / 11.0) * 190)

        col = (63, 185, 80) if abs(d) < 0.04 else (255, 200, 60)
        draw_disc(buf, x1, y1, 6, *col)
        draw_disc(buf, x2, y2, 6, *col)
        proc.stdin.write(buf)

    proc.stdin.close()
    proc.wait()

    subprocess.run(
        [
            ffmpeg, "-y", "-i", mp4_path,
            "-vf", "fps=16,scale=480:-1:flags=lanczos",
            gif_path,
        ],
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
        check=True,
    )
    print(f"Generated animations: {mp4_path} & {gif_path}")


if __name__ == "__main__":
    generate_svg()
    generate_animation()
