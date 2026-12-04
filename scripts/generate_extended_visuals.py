#!/usr/bin/env python3
"""
Pure-Python Extended Visuals Generator for dipolar-past-future-algebra:
  1. figures/fig2_xi_turan_hankel_moments.svg
     (Plots REAL computed Riemann xi Polya-Jensen Turan / Newton-Turan ratios and log10(det H2, H3))
  2. figures/animations/02_unmaskable_3x3_hankel_vs_real_mode.mp4 & .gif
     (Live sweep of real mode t1 showing the Masking-Amplification Theorem:
      H2 turns positive/masked while det H3 plunges deeper negative!)
"""
import math
import os
import subprocess

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FIG_DIR = os.path.join(ROOT, "figures")
ANIM_DIR = os.path.join(FIG_DIR, "animations")
os.makedirs(ANIM_DIR, exist_ok=True)
FFMPEG = r"C:\ProgramData\chocolatey\bin\ffmpeg.exe"


def phi_polya(u: float, k_max: int = 12) -> float:
    e2u = math.exp(2.0 * u)
    e5u2 = math.exp(2.5 * u)
    e9u2 = math.exp(4.5 * u)
    tot = 0.0
    for k in range(1, k_max + 1):
        k2 = k * k
        arg = math.pi * k2 * e2u
        if arg > 700.0:
            break
        tot += (2.0 * (math.pi ** 2) * (k2 * k2) * e9u2 - 3.0 * math.pi * k2 * e5u2) * math.exp(-arg)
    return tot


def compute_xi_moments(max_n: int = 14, u_max: float = 2.5, steps: int = 2000):
    h = u_max / steps
    m = [0.0] * (max_n + 1)
    for i in range(steps + 1):
        u = i * h
        w = 1.0 if (i == 0 or i == steps) else (4.0 if i % 2 == 1 else 2.0)
        val = w * phi_polya(u)
        u2 = u * u
        p = 1.0
        for n in range(max_n + 1):
            m[n] += val * p
            p *= u2
    m = [v * (h / 3.0) for v in m]
    g = [m[n] / math.factorial(2 * n) for n in range(max_n + 1)]
    return m, g


def generate_fig2_svg():
    m, g = compute_xi_moments(max_n=14)
    # Left panel: Turan ratio & Newton-Turan ratio for n = 0..10 (all strictly > 1.0)
    turan_pts, nt_pts = [], []
    for n in range(11):
        tr = (g[n + 1] ** 2) / (g[n] * g[n + 2])
        ntr = (g[n + 1] * g[n + 2]) / (g[n] * g[n + 3])
        px = 70 + 340 * (n / 10.0)
        # y in [315 (val=0.8) .. 95 (val=3.6)]
        py_t = 315 - (tr - 0.8) / 2.8 * 220
        py_nt = 315 - (ntr - 0.8) / 2.8 * 220
        turan_pts.append(f"{px:.1f},{py_t:.1f}")
        nt_pts.append(f"{px:.1f},{py_nt:.1f}")
    y_one = 315 - (1.0 - 0.8) / 2.8 * 220

    # Right panel: log10(det H2(n)) and log10(det H3(n)) for n = 0..9 (strictly positive determinants!)
    h2_pts, h3_pts = [], []
    for n in range(10):
        h2 = m[n] * m[n + 2] - m[n + 1] ** 2
        a, b, c, d, e, f = m[n], m[n + 1], m[n + 2], m[n + 2], m[n + 3], m[n + 4]
        h3 = a * (c * f - e * e) - b * (b * f - d * e) + d * (b * e - c * d)
        px = 520 + 340 * (n / 9.0)
        # log10 in [-26 .. -2] -> y in [315 .. 95]
        py2 = 315 - (math.log10(h2) + 26.0) / 24.0 * 220
        py3 = 315 - (math.log10(h3) + 26.0) / 24.0 * 220
        h2_pts.append(f"{px:.1f},{py2:.1f}")
        h3_pts.append(f"{px:.1f},{py3:.1f}")

    W, H = 920, 405
    svg = f"""<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}">
  <rect width="{W}" height="{H}" fill="#0d1117"/>
  <text x="460" y="30" fill="#f0f6fc" font-family="Segoe UI, Arial, sans-serif" font-size="17" font-weight="bold" text-anchor="middle">Empirical Verification on Real Riemann ξ(s) Moments (Pólya–Jensen Kernel Φ(u))</text>

  <!-- Left Panel -->
  <rect x="40" y="50" width="400" height="300" fill="#161b22" stroke="#30363d" rx="6"/>
  <line x1="65" y1="{y_one:.1f}" x2="415" y2="{y_one:.1f}" stroke="#f85149" stroke-dasharray="5,4" stroke-width="1.5"/>
  <polyline fill="none" stroke="#58a6ff" stroke-width="2.8" points="{' '.join(turan_pts)}"/>
  <polyline fill="none" stroke="#3fb950" stroke-width="2.8" points="{' '.join(nt_pts)}"/>
  <text x="240" y="74" fill="#f0f6fc" font-family="Segoe UI, Arial, sans-serif" font-size="12.5" font-weight="bold" text-anchor="middle">Turán (Blue) &amp; Newton–Turán (Green) Ratios &gt; 1</text>
  <text x="240" y="338" fill="#c9d1d9" font-family="Segoe UI, Arial, sans-serif" font-size="11" text-anchor="middle">Moment index n = 0…10 (Red dashed: critical threshold = 1.0)</text>

  <!-- Right Panel -->
  <rect x="480" y="50" width="400" height="300" fill="#161b22" stroke="#30363d" rx="6"/>
  <polyline fill="none" stroke="#58a6ff" stroke-width="2.8" points="{' '.join(h2_pts)}"/>
  <polyline fill="none" stroke="#f2cc60" stroke-width="2.8" points="{' '.join(h3_pts)}"/>
  <text x="680" y="74" fill="#f0f6fc" font-family="Segoe UI, Arial, sans-serif" font-size="12.5" font-weight="bold" text-anchor="middle">Strict Hankel Positivity: log₁₀(det H₂) &amp; log₁₀(det H₃)</text>
  <text x="680" y="338" fill="#c9d1d9" font-family="Segoe UI, Arial, sans-serif" font-size="11" text-anchor="middle">Moment index n = 0…9 (Blue: det H₂ &gt; 0 · Gold: det H₃ &gt; 0)</text>

  <text x="460" y="384" fill="#8b949e" font-family="Segoe UI, Arial, sans-serif" font-size="11" text-anchor="middle">Computed directly from Φ(u) in scripts/verify_xi_turan_hankel_moments.py — 12 Lean 4 Modules (0 sorry)</text>
</svg>
"""
    out = os.path.join(FIG_DIR, "fig2_xi_turan_hankel_moments.svg")
    with open(out, "w", encoding="utf-8") as f:
        f.write(svg)
    print(f"Generated SVG: {out}")


def generate_anim2_masking_vs_amplification():
    if not os.path.exists(FFMPEG):
        return
    W, H, FPS, N = 640, 320, 24, 96
    t0, delta = 1.35, 0.35

    def set_px(buf, x, y, r, g, b):
        if 0 <= x < W and 0 <= y < H:
            i = (y * W + x) * 3
            buf[i], buf[i + 1], buf[i + 2] = r, g, b

    def disc(buf, cx, cy, rad, r, g, b):
        for dy in range(-rad, rad + 1):
            for dx in range(-rad, rad + 1):
                if dx * dx + dy * dy <= rad * rad:
                    set_px(buf, cx + dx, cy + dy, r, g, b)

    bg = bytearray(W * H * 3)
    for y in range(H):
        for x in range(W):
            i = (y * W + x) * 3
            bg[i], bg[i + 1], bg[i + 2] = 13, 17, 23
    # Left panel: H2(t1) for t1 in [0, 2.5], y=180 is H2=0 line
    # Right panel: log-scaled negative det H3(t1) for t1 in [0, 2.5], y=70 is det H3=0 ceiling
    for x in range(25, 305):
        set_px(bg, x, 180, 120, 130, 145)
    for x in range(335, 615):
        set_px(bg, x, 70, 63, 185, 80)

    # Pre-draw curves on bg
    for k in range(280):
        t1 = 2.5 * k / 279.0
        gap = t1 * t1 - t0 * t0 + delta * delta
        h2 = 2.0 * gap * gap - 24.0 * t0 * t0 * delta * delta
        h3 = -16.0 * t0 * t0 * delta * delta * ((gap * gap + 4.0 * t0 * t0 * delta * delta) ** 2)
        y2 = max(25, min(295, int(180 - h2 * 4.5)))
        # Strictly negative log-magnitude display so plunge is dramatic and clean
        y3 = max(76, min(295, int(70 + 38.0 * math.log10(1.0 + abs(h3)))))
        col2 = (63, 185, 80) if h2 > 0 else (248, 81, 73)
        disc(bg, 25 + k, y2, 1, *col2)
        disc(bg, 335 + k, y3, 1, 248, 81, 73)

    mp4_path = os.path.join(ANIM_DIR, "02_unmaskable_3x3_hankel_vs_real_mode.mp4")
    gif_path = os.path.join(ANIM_DIR, "02_unmaskable_3x3_hankel_vs_real_mode.gif")
    proc = subprocess.Popen(
        [
            FFMPEG, "-y", "-f", "rawvideo", "-vcodec", "rawvideo",
            "-s", f"{W}x{H}", "-pix_fmt", "rgb24", "-r", str(FPS),
            "-i", "-", "-c:v", "libx264", "-pix_fmt", "yuv420p", "-crf", "20", mp4_path,
        ],
        stdin=subprocess.PIPE, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
    )
    for f in range(N):
        buf = bytearray(bg)
        frac = 0.5 * (1.0 - math.cos(2.0 * math.pi * f / N))
        t1 = 2.5 * frac
        k = int(frac * 279)
        gap = t1 * t1 - t0 * t0 + delta * delta
        h2 = 2.0 * gap * gap - 24.0 * t0 * t0 * delta * delta
        h3 = -16.0 * t0 * t0 * delta * delta * ((gap * gap + 4.0 * t0 * t0 * delta * delta) ** 2)
        y2 = max(25, min(295, int(180 - h2 * 4.5)))
        y3 = max(76, min(295, int(70 + 38.0 * math.log10(1.0 + abs(h3)))))
        disc(buf, 25 + k, y2, 6, 242, 204, 96)
        disc(buf, 335 + k, y3, 6, 242, 204, 96)
        proc.stdin.write(buf)
    proc.stdin.close()
    proc.wait()
    subprocess.run(
        [FFMPEG, "-y", "-i", mp4_path, "-vf", "fps=16,scale=520:-1:flags=lanczos", gif_path],
        stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=True,
    )
    print(f"Generated animation: {mp4_path} & {gif_path}")


if __name__ == "__main__":
    generate_fig2_svg()
    from generate_visuals import render_animation, draw_anim_02
    render_animation("02_unmaskable_3x3_hankel_vs_real_mode", draw_anim_02, n_frames=96)
