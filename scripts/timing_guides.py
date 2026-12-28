"""Confine very long two-pin global detours to local routing guides.

Only a search hint for the detailed router. Recheck connectivity, physical
rules, actual extracted loads and all timing after detailed routing.
"""
from streaming_8x4_e982_native import require, write

PITCH = 7200
DIE = (1724160, 710640)


def groups(path, selected):
    """Keep only selected guides. Reject unsupported layers or records."""
    result = {}
    with path.open() as stream:
        for header in stream:
            name = header.strip()
            require(name and next(stream).strip() == "(", "Guide header")
            if name in selected:
                require(name not in result, "Duplicate guide")
                result[name] = []
            for line in stream:
                if line.strip() == ")":
                    break
                if name in selected:
                    x, y, a, b, layer = line.split()
                    require(layer in ("Metal1", "Metal2", "Metal3", "Metal4"), "Unexpected guide layer")
                    result[name].append((int(x), int(y), int(a), int(b), layer))
            else:
                raise ValueError("Unterminated guide")
    return result


def corridor(rects, limit, pad=1):
    """Only replace a detour well beyond both the pins and the requested distance."""
    pins = sorted({r for r in rects if r[-1] == "Metal1"})
    if len(pins) != 2:
        return None
    if not all(x % PITCH == y % PITCH == 0 and a - x == b - y == PITCH for x, y, a, b, _ in pins):
        return None
    (x, y, _, _, _), (a, b, _, _, _) = pins
    length = sum(max(r - l, u - d) - PITCH for l, d, r, u, _ in rects)
    direct = abs(x - a) + abs(y - b)
    if length < limit or length - direct < 10 * PITCH:
        return None
    left, bottom = x - pad * PITCH, min(y, b) - pad * PITCH
    right, top = a + (1 + pad) * PITCH, max(y, b) + (1 + pad) * PITCH
    if min(left, bottom) < 0 or right > DIE[0] - 2 * PITCH or top > DIE[1] - 2 * PITCH:
        return None
    guides = [*pins, *((left, bottom, right, top, f"Metal{layer}") for layer in (2, 3, 4))]
    return dict(global_nm=length, direct_nm=direct, boxes=guides)


def narrow(block, db, out, targets, limit):
    """Preserve terminal access and the complete M2–M4 signal stack."""
    import odb
    require(100000 <= limit <= 1000000 and
            (block.getDieArea().xMax(), block.getDieArea().yMax()) == DIE, "Unexpected 8x4 die or distance")
    plans = {}
    for name, rects in groups(out / "eco.guide", targets).items():
        plan = corridor(rects, limit)
        if not plan:
            continue
        net = block.findNet(name)
        if len(list(net.getITerms())) != 2 or list(net.getBTerms()):
            continue
        require(str(net.getSigType()) == "SIGNAL" and not net.isSpecial(), "Protected route")
        net.clearGuides()
        for x, y, a, b, layer in plan["boxes"]:
            metal = db.getTech().findLayer(layer)
            guide = odb.dbGuide_create(net, metal, metal, odb.Rect(x, y, a, b), False)
            guide.setIsConnectedToTerm(layer == "Metal1")
        require(len(list(net.getGuides())) == len(plan["boxes"]), "Incomplete local guide")
        plans[name] = plan
    write(out / "detours.json", plans)
    print(len(plans), "two-pin detours reassigned", flush=True)
    return plans
