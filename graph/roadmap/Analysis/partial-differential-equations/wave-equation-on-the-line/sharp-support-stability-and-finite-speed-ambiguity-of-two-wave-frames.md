# Sharp support stability and finite-speed ambiguity of two wave frames

Fix $T>0$. For a real finite-energy wave on the line with constant speed
$c>0$, write $a=cT$ and $\tau_b v(x)=v(x-b)$. Use the calibrated energy
densities at times $0,T$ and the nonnegative right and left directional
energies from the [recovery lemma](recovering-transport-distance-and-directional-wave-profiles-without-moments.md):

$$
e_0=f+g,\qquad e_1=\tau_a f+\tau_{-a}g,\qquad f,g\in L^1(\mathbb R).
$$

All equalities and support conditions hold up to null sets. Write
$\|v\|_1=\int_{\mathbb R}|v(x)|\,dx$.

**Known speed.** Compare two feasible pairs at the same speed and sampling interval, with
$e_0=\tilde e_0$ supported in an interval of length $D_0>0$. Then

$$
\|f-\tilde f\|_1=\|g-\tilde g\|_1
\le \frac12\left\lceil\frac{D_0}{2a}\right\rceil
\|e_1-\tilde e_1\|_1.
$$

For each $a,D_0>0$ this is the best possible constant, even for smooth
nonnegative compactly supported frames. The estimate concerns the directional
energies, not the signs of the wave amplitudes or the recovery of speed.

Without a uniform support bound there is no uniform modulus of continuity for
this inverse, even if the first frame is known exactly. At any fixed $a>0$
there are pairs of records with smooth strictly positive directional profiles
and unit mass, with the same first frame within each pair, such that

$$
\|e_1-\tilde e_1\|_1\longrightarrow 0
\quad\text{while}\quad \|f-\tilde f\|_1=\tfrac12.
$$

The common first frame may vary from pair to pair.

**Unknown speed.** For any nonempty finite set of positive speeds there is a single nonzero,
smooth, nonnegative, compactly supported density $H$ such that $e_0=e_1=H$
is feasible at every speed in the set, with the same $T$. The directional
profiles may depend on the speed.

## Depends on

- [Recovering transport distance and directional wave profiles without moments](recovering-transport-distance-and-directional-wave-profiles-without-moments.md), for the wave class, the frame equations and the realization of nonnegative splits by waves.
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md), at $p=1$.

## Proof depends on

- [Translation invariance of Lebesgue measure](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/translation-invariance-of-lebesgue-measure/lebesgue-translation-invariance.md)
- [Power additivity for functions supported on disjoint sets](../../../MeasureTheory/lp-spaces/lp-power-sums/e-lp-norm-add-rpow-eq-of-ae-disjoint.md), at exponent one.
- [Triangle inequality for the $L^p$ seminorm](../../../MeasureTheory/lp-spaces/triangle-inequality-for-lp-seminorms/e-lp-norm-add-le.md)
- [A smooth compactly supported cutoff](../../calculus-in-normed-spaces/smooth-maps/bumps-supported-in-a-prescribed-neighbourhood/a-smooth-compactly-supported-cutoff.md), for the sharp examples and common frames.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=56), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §2.3.2, (2.3.2)–(2.3.7), printed p. 46 (not read; unverified), for the characteristic variables and the two traveling profiles; §2.7.1, (2.7.2)–(2.7.4), printed p. 88 (not read; unverified), for the energy density and flux conventions. The main result is derived here.
