# Sojourn density from shrinking frequency bands

Let $X$ be a regular diffusion on $(a,b)$ without interior killing, started
at $p\in(a,b)$, with continuous drift and continuous positive infinitesimal
variance in the interior. Assume finite scale limits and accessible endpoints.
Let $T^*$ be the first exit time and $A_{[y,d]}$ the time spent in $[y,d]$
before $T^*$. For every $a<y<b$, including $y=p$,

$$\lim_{d\downarrow y}\frac{\mathbb E_p A_{[y,d]}}{d-y}=G_{a,b}(p,y).$$

In frequency units with $M$ gene copies, a class has width $1/M$. If one
unit of diffusion time represents $M$ generations, the mean time in that
class, in generations, satisfies

$$\lim_{M\to\infty} M\,\mathbb E_p A_{[y,y+1/M]}=G_{a,b}(p,y),$$

where $M$ ranges over positive integers with $y+1/M<b$. At a grid point
$y=i/M$ this is the diffusion interpretation of the count for class $i$,
not the time spent at the singleton $\{y\}$.

## Depends on

- [Green density on a stopping interval](interval-green-density.md)
- [Scale and first exit from an interval](../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/scale-function-and-exit-probabilities-for-one-di.md)

## Proof depends on

- [Mean occupation time of a frequency band](mean-band-occupation.md): for $a<y<d<b$, $\mathbb E_pA_{[y,d]}=\int_y^dG_{a,b}(p,\xi)\,d\xi$.
- [Green density on a stopping interval](interval-green-density.md): $G_{a,b}(p,\xi)=K_{a,b}(p,\xi)m(\xi)$ with $K_{a,b}(p,\xi)=(S(\min\{p,\xi\})-S(a))(S(b)-S(\max\{p,\xi\}))/(S(b)-S(a))$ and $m=2/(\sigma^2S')$.
- [Scale function and exit probabilities for one-dimensional diffusions (process level)](../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/scale-function-and-exit-probabilities-for-one-di.md): the increasing scale function $S(x)=\int_c^x\exp\bigl(-\int_c^y2\mu/\sigma^2\bigr)\,dy$, with both integrals based at an interior point $c\in(a,b)$; its derivative $S'(x)=\exp(-\int_c^x2\mu/\sigma^2)$ is continuous and positive on $(a,b)$, as $\mu$ and $\sigma^2>0$ are continuous there.
- $S$ is continuous and strictly increasing on $(a,b)$, as $S'>0$; its finite limits satisfy $S(a)<S(\xi)<S(b)$ for interior $\xi$, so $S(b)-S(a)>0$ and the denominator of $K_{a,b}$ is positive (Mathlib, `strictMonoOn_of_deriv_pos`).
- [Speed density of a one-dimensional diffusion](../../../Biology/population-genetics/diffusion-theory/scale-and-speed-of-one-dimensional-diffusions/speed-density.md): $m=2/(\sigma^2S')$ is continuous on $(a,b)$, as $\sigma^2S'>0$ is continuous there.
- $\xi\mapsto\min\{p,\xi\}$ and $\xi\mapsto\max\{p,\xi\}$ are continuous (Mathlib, `Continuous.min`, `Continuous.max`), so $K_{a,b}(p,\cdot)$ and $G_{a,b}(p,\cdot)=K_{a,b}(p,\cdot)m$ are continuous at every interior point, including $\xi=p$: there both cases of the formula give the diagonal value $K_{a,b}(p,p)=(S(p)-S(a))(S(b)-S(p))/(S(b)-S(a))$ of $K$, and the Green density takes the value $G_{a,b}(p,p)=K_{a,b}(p,p)\,m(p)$ (plain text).
- [Derivative of an interval integral at the upper endpoint](../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): $G_{a,b}(p,\cdot)$ is continuous on an open interval $U\ni y$ inside $(a,b)$, so it is interval-integrable on each $[y,d]\subseteq U$ (Mathlib, `ContinuousOn.intervalIntegrable`), almost everywhere strongly measurable on $U$ (Mathlib, `ContinuousOn.aestronglyMeasurable`), and continuous at $y$; hence $F(d)=\int_y^dG_{a,b}(p,\xi)\,d\xi$ has derivative $G_{a,b}(p,y)$ at $d=y$, and $F(y)=0$ (Mathlib, `intervalIntegral.integral_same`).
- [The punctured slope criterion](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivatives-as-limits-of-divided-differences/the-punctured-slope-criterion.md): the slope $(F(d)-F(y))/(d-y)$ tends to $G_{a,b}(p,y)$ as $d\to y$, $d\ne y$; restricting to $d$ in $(y,b)$, a set whose closure contains $y$ (Mathlib, `Filter.Tendsto.mono_left`, `nhdsWithin_mono`), and only there using $F(d)=\mathbb E_pA_{[y,d]}$, gives $\mathbb E_pA_{[y,d]}/(d-y)\to G_{a,b}(p,y)$ as $d\downarrow y$.
- For the classes of width $1/M$: $1/M\to0^+$ (Mathlib, `tendsto_one_div_atTop_nhds_zero_nat`), so $y+1/M\to y$ and $y+1/M>y$, that is, $y+1/M$ tends to $y$ within $(y,\infty)$ (Mathlib, `tendsto_nhdsWithin_iff`), and it lies in $(y,b)$ for all large $M$; composing gives $M\,\mathbb E_pA_{[y,y+1/M]}\to G_{a,b}(p,y)$ (Mathlib, `Filter.Tendsto.comp`).

## Expansion

- Formalize the statement, derived here.

## Sources

The shrinking-band limit is derived here using the frequency-class convention.

- W. J. Ewens, *Mathematical Population Genetics I. Theoretical Introduction*, 2nd ed., Springer, New York, 2004, Chapter 4 (sojourn-time densities and mean times spent at a frequency).
