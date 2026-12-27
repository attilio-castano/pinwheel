"""Draw the last 10 µs of two HX711 transactions from observed pin intervals."""
from streaming_ready_hx711 import check_pair


def waveform(pair):
    check_pair(pair)
    ink, gray = "#122c3a", "#435e6b"
    out = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="900" height="308" viewBox="0 0 900 308" '
        'role="img" aria-labelledby="title desc">',
        '<title id="title">Same 24-bit result, different next conversion</title>',
        '<desc id="desc">Simulated PD_SCK beginning at the fall of pulse 22. The extra rising edge '
        'of the pulse program selects channel B at gain 32. The wait program ends at 25 and selects '
        'channel A at gain 128. Both read minus 123456.</desc>',
        '<rect width="900" height="308" fill="#f7fafb" rx="10"/>',
        '<g font-family="DejaVu Sans, Arial, sans-serif">',
    ]

    def label(x, y, text, size=16, color=ink, weight=400, anchor="start"):
        out.append(f'<text x="{x}" y="{y}" font-size="{size}" fill="{color}" '
                   f'font-weight="{weight}" text-anchor="{anchor}">{text}</text>')

    def x(ticks):
        return 226 + 16 * ticks

    label(27, 37, "Both programs read −123456", 23, weight=700)
    label(868, 36, "HX711   /   PD_SCK at 4 MHz core clock", 15, gray, anchor="end")
    for tick in range(0, 41, 4):
        out.append(f'<path d="M{x(tick)} 66V246" stroke="#d5e2e7"/>')
        if tick % 8 == 0:
            label(x(tick), 270, f"{tick // 4} µs", 14, gray, anchor="middle")
    label(27, 270, "From fall of pulse 22", 14, gray)
    for name, word, setting, color, base in (
        ("control", "pulse", "Next B ×32", "#ad421e", 134),
        ("corrected", "drive_wait", "Next A ×128", "#006a60", 234),
    ):
        row = pair[name]
        label(27, base - 33, f"Word 3   /   {word}", 16, gray)
        label(27, base - 4, setting, 21, color, 700)
        path = f"M{x(0)} {base}"
        tick = 0
        for i in range(22, row["pulses"]):
            tick += row["low_cycles"][i - 1]
            rise = x(tick)
            tick += row["high_cycles"][i]
            fall = x(tick)
            if i == 25:
                out.append(f'<rect x="{rise-7}" y="{base-76}" width="{fall-rise+14}" '
                           'height="82" fill="#ffe4cf" rx="5"/>')
            label((rise + fall) // 2, base - 53, str(i + 1), 16, color, 700, "middle")
            path += f"H{rise}V{base-40}H{fall}V{base}"
        out.append(f'<path d="{path}H{x(40)}" stroke="{color}" fill="none" stroke-width="3.5"/>')
    out += ["</g>", "</svg>", ""]
    return "\n".join(out)
