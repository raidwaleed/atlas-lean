# Centered maximal function on Euclidean space

Let $n\ge1$ and let $f$ be a real locally Lebesgue-integrable function on $\mathbb R^n$ (its absolute value is integrable on compact sets). Its centered Hardy–Littlewood maximal function $Mf:\mathbb R^n\to[0,\infty]$ is

$$
Mf(x)=\sup_{r>0}\frac{1}{|B(x,r)|}\int_{B(x,r)}|f(y)|\,dy,
$$

where $B(x,r)=\{y:|y-x|<r\}$ and $|B(x,r)|$ is its Lebesgue measure.

## Remarks

- [Dyadic maximal function](../dyadic-maximal-function/dyadic-maximal-function.md): dyadic intervals are a different family of averaging sets.
- [Maximal functions of bounded a.e.-null sequences tend to zero a.e](../../../../MeasureTheory/real-functions/hardy-littlewood-maximal-function/maximal-functions-of-null-sequences/ae-tendsto-maximal-zero-of-ae-tendsto-ze.md): that one-dimensional result takes intervals containing the point, not necessarily centered there.
- [The maximal function of a singular measure is infinite almost everywhere for that measure](../../../../MeasureTheory/real-functions/hardy-littlewood-maximal-function/maximal-function-of-a-singular-measure/measure-set-of-maximal-function-lt-top-e.md): its centered ball ratio has the same averaging geometry. Taking a measure with density $|f|$ reproduces the formula here, but the divergence theorem on that page assumes a measure singular to Lebesgue measure.

The statement uses:

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md): ball radii and distances use the Euclidean norm.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §5.1, “Maximal operator on Sobolev spaces”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=124), Department of Mathematics, Aalto University, 2026, Definition 5.1, printed p. 121.
