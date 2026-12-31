# Nonempty strongly aperiodic shifts of finite type in every dimension at least two

There is an algorithm that takes an integer $r\ge 2$ and returns a finite alphabet
$A_r$ and a finite list of forbidden patterns on $\mathbb Z^r$. The
[shift of finite type](subshifts-and-the-aperiodic-domino-problem.md) $X_r$ of
configurations $x:\mathbb Z^r\to A_r$ avoiding every translate of each listed
pattern is nonempty, and every configuration in it is strongly aperiodic:

$$
\forall x\in X_r,\quad \forall p\in\mathbb Z^r\setminus\{0\},\quad
\exists i\in\mathbb Z^r,\quad x(i+p)\ne x(i).
$$

One can use a fixed finite [Wang tile set](../wang-tiles-and-valid-tilings.md) that
tiles the plane but admits no tiling with two linearly independent periods. Each
letter contains one tile for each pair of axes $1 \le j < k \le r$. In that component,
tiles must match east to west along axis $j$ and north to south along axis $k$,
without rotations or reflections. Along every other axis the component must stay
constant. These nearest-neighbor constraints suffice, including when $r=2$ and
there is just one component.

## Depends on

- [Subshifts of finite type, sofic and effective subshifts](subshifts-and-the-aperiodic-domino-problem.md)
- [Functions with a period](../../../../Algebra/algebraic-identities/functions-with-a-period/statement.md)
- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md)

## Proof depends on

- [Aperiodic tile sets exist](../aperiodic-tile-sets-exist.md)
- [Pointwise periods](../is-doubly-periodic-iff.md)
- [A map to a smaller finite set has a collision](../../../../Combinatorics/elementary-enumeration/pigeonhole-principle/a-map-to-a-smaller-finite-set-has-a-collision.md)

## Sources

- The result is derived here.
