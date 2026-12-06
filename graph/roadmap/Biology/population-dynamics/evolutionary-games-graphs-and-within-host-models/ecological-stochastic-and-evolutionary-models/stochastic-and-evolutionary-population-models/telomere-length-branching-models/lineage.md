# Lineage

The auxiliary type–age process at time `t`, starting at `x`: age grows at unit speed
between accepted proposals. If `0 < B`, `b ≤ B`, `b` is measurable and `draw` is a measurable
uniform sampler for the child kernel, it jumps at rate `b` to a child of age zero, with type drawn
from that kernel.
The first proposal strictly after `t` selects the current segment. If no such proposal exists,
use the deterministic age flow; for `B > 0` this exceptional set has product probability zero.
