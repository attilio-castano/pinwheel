"""One duplex cell votes on D and samples D. No direct inter-party link but D.

Each party holds its need and supply bitmaps. A's one dummy TX bit
sets a lower bound on its voting time. A high phase starts driving
two clocks before the earliest raw test can make its capture.
"""
from dataclasses import dataclass

from streaming_ready_compile import Cell, Guard, Instruction, lower
from streaming_wire_cases import require

from .compatibility import BODY
from .final_veto import Wave, offers, pulse, wait
from .programs import HALT, binary

BOOT = 1+4*245
CLOSE = 2*248+245


def end(k):
    return BODY+4*k


@dataclass(frozen=True)
class Vote:
    low: int = 119
    launch: int = 3
    post_extra: int = 0
    strobe_extra: int = 0

    def __post_init__(self):
        require(1 <= self.low <= 254 and 0 <= self.launch <= 5, "Unrepresentable vote")

    def credit(self, k):
        """Earliest allowed reservation on A. START must have returned."""
        return max(self.launch+245+92, end(k)+2-self.low+self.post_extra)

    def sample(self, k):
        return end(k)+self.low+3+self.strobe_extra

    def elapsed(self, k):
        return self.credit(k)-92+248+CLOSE

    def programs(self, r):
        offer = Cell(high_cycles=2, low_enabled=4, transmit=True, tx_enable_mode=True, tx_invert=True)
        need = Cell(low_cycles=2, low_enabled=1, high_enabled=4, transmit=True, tx_enable_mode=True)
        # Cover D at E+2 through S-2 inclusive. A's pin 0 stays disconnected.
        cover = Instruction("pulse", Cell(high_cycles=self.low, high_enabled=1))
        read = Cell(low_cycles=self.low, high_enabled=2, transmit=True,
                    tx_enable_mode=True, receive=True)
        o = lower([Instruction("stream", offer), cover, HALT])
        n = lower([Instruction("stream", need), pulse(2+self.low+self.strobe_extra, 1), HALT])
        a = lower([wait(Guard(3, 3)), Instruction("stream", read, Guard(2, 0)), HALT])
        return (o, n, a)*r

    def sources(self, rows, phases, size):
        groups, stopped = [], []
        for row, d in zip(rows, phases, strict=True):
            e = end(len(row))+d
            o, n, a = (bytearray(size) for _ in range(3))
            o[92+d:e] = bytes([4])*(e-d-92)
            n[92+d:e] = bytes([1])*(e-d-92)
            for j, trit in enumerate(row):
                t = BODY+d+4*j
                x, y = int(trit == "2"), int(trit != "0")
                o[t:t+3] = bytes([x+4, x, x])
                n[t:t+3] = bytes([y, y, y+4])
            o[e+2:e+2+self.low] = bytes([1])*self.low
            strobe = self.sample(len(row))+d
            n[strobe] = 1
            groups.append((o, n, a))
            stopped += [e+2+self.low, strobe+1, -1]
        return groups, stopped

    def ticks(self, w, roles):
        """Pre-edge resolution. Each wait schedules only strictly future drives."""
        k = roles.width
        require(w.c == 1 and w.r == len(roles.items), "Expected one-clock paths")
        size = self.sample(k)+max(w.phases)+max(map(max, w.delays))+8
        groups, stopped = self.sources(roles.items, w.phases, size)
        raw = [bytearray([3])*size for _ in range(3*w.r)]
        lines = [bytearray(size) for _ in w.phases]
        hits = [-1]*w.r
        pending = [size]*w.r
        reads = [None]*w.r
        incoming = [[(o, a, d) for (o, _, a), d in zip(groups, row, strict=True)]
                    for row in w.delays]
        for t in range(size):
            for i, (o, n, a) in enumerate(groups):
                d = w.phases[i]
                high = not any(t >= h and ((src[t-h] & 1) or (driver[t-h] & 2))
                               for src, driver, h in incoming[i])
                y = not (n[t] or o[t] & 4)
                lines[i][t] = high
                raw[3*i+2][t] = int(high)+2*int(y)
                if hits[i] < 0 and t >= d+90+self.launch and high and y:
                    hits[i] = t
                    boundary = max(t+4, self.credit(k)+d)
                    start = boundary+self.low+1
                    pending[i] = start-2
                    a[start:] = bytes([2])*(size-start)
                if reads[i] is None and t >= pending[i] and not y:
                    reads[i] = high
                    stopped[3*i+2] = t+4
                    a[t+4:] = bytes(size-t-4)
        require(min(stopped) >= 0, "Detector or receiver never woke")
        wave = Wave([v for g in groups for v in g], raw, stopped, hits, bytearray().join(lines))
        return wave, binary(reads)

    def predict(self, w, roles):
        k = roles.width
        e = end(k)
        require(w.skew() <= 1 and self.launch >= 2 and self.strobe_extra == 0
                and e+1 <= self.credit(k)+self.low and self.credit(k) <= e+1,
                "Outside the vote window")
        wave, rx = self.ticks(w, roles)
        union = offers(roles)
        for i, (row, d) in enumerate(zip(roles.items, w.phases, strict=True)):
            h = next((BODY+4*j+1 for j, v in enumerate(row)
                      if v == "0" and union[j] == "0"), e)
            require(wave.hits[i] == h+d and wave.stopped[3*i+2] == self.sample(k)+d+4,
                    "Unexpected hit or strobe")
        require(rx == str(int(roles.answer()))*w.r, "Wrong collective decision")
        if w.skew() == 0:
            s = self.sample(k)
            common = (bytearray([1])*BODY
                      + bytearray().join(bytes([v == "0"]*3+[1]) for v in union)
                      + bytes([1, 1])+bytes(self.low)+bytes([int(roles.answer())])*3+bytes(2))
            length = len(wave.line)//w.r
            for i, d in enumerate(w.phases):
                line = wave.line[i*length:(i+1)*length]
                require(line[d:s+d+4] == common, "Unexpected shared information")
        return wave, rx
