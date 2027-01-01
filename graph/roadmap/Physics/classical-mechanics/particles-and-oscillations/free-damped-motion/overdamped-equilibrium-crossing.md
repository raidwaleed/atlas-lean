# Equilibrium crossings of an overdamped free displacement

Consider the free equation $m x''+c x'+kx=0$ of a [mass–spring–damper](../forced-damped-oscillator-and-resonance/mass-spring-damper.md) with real $m,k,c>0$ and $c^2>4mk$, where $x$ is measured from the spring’s equilibrium. Let $p=c/(2m)$ be its [damping rate](../forced-damped-oscillator-and-resonance/atlas-damping.md) and $r_{1,2}=-p\pm\sqrt{p^2-k/m}$. In the characteristic-root form of the displacement,

$$x(t)=C_1e^{r_1t}+C_2e^{r_2t},$$

suppose that the real numbers $C_1,C_2$ are not both zero. Then there is at most one time $t\ge0$ with $x(t)=0$, and $x(t)$ tends to zero as $t\to\infty$.

## Proof sketch

The overdamped condition makes the characteristic roots real and distinct. Both roots are negative because $0\lt\sqrt{p^2-k/m}\lt p$, so each of the two exponentials tends to zero.

If one coefficient vanishes, the other exponential never vanishes. Otherwise a zero requires $e^{r_2t}/e^{r_1t}=e^{(r_2-r_1)t}=-C_1/C_2$, where the first equality is the scalar case of [The exponential product law](../../../../LinearAlgebra/determinants-and-matrix-identities/commuting-matrix-exponentials/exponential-product-law.md). A positive ratio determines at most one real exponent $(r_2-r_1)t$, its [real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md), and hence at most one $t$, since $r_1\ne r_2$; a nonpositive ratio is never an exponential. Equivalently, since $r_2 \lt r_1$, the function $t\mapsto e^{(r_2-r_1)t}$ is strictly decreasing and takes each value at most once.

The proof uses [Damping regimes of the mass–spring–damper](../forced-damped-oscillator-and-resonance/regime-iff.md) and [Decaying exponential tends to zero](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/tendsto-exp-neg-mul.md).

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §2.4.3, overdamping discussion and Figure 2.3, pp. 100–101, especially the zero equation across the page break; §2.2.1, Theorem 2.2.1(i), p. 85, for the distinct-root form.
