# Energy of circular orbits as a function of angular momentum

Let $J\subseteq(0,\infty)$ be a nonempty open interval, and let $\Phi\colon J\to\mathbb R$ be of class $C^2$ with $\Phi'(r)>0$ for every $r\in J$. For $r\in J$ define

$$
\Omega(r)=\sqrt{\frac{\Phi'(r)}r},\qquad h(r)=r^2\Omega(r),\qquad E(r)=\Phi(r)+\tfrac12r^2\Omega(r)^2.
$$

Read $\Phi(r)$ as the potential per unit mass, at radius $r$ in the midplane, of a gravitational field that is symmetric about its axis and about that plane. Then prograde circular motion at radius $r$ in the midplane has angular velocity $\Omega(r)$, specific angular momentum $h(r)$ and specific energy $E(r)$.

For every $r\in J$, with primes for derivatives,

$$
E'(r)=\Omega(r)\,h'(r).
$$

Suppose also that $h'(r)>0$ for every $r\in J$. Then $h$ maps $J$ bijectively onto an open interval $I\subseteq(0,\infty)$. So $E$ is a function $\varepsilon\colon I\to\mathbb R$ of $h$, with $\varepsilon(h(r))=E(r)$ for every $r\in J$. This function is differentiable, and its derivative is $\Omega$:

$$
\varepsilon'(h(r))=\Omega(r)\qquad(r\in J).
$$

The function $\varepsilon$ is strictly increasing. If $\Omega$ is strictly decreasing on $J$, then $\varepsilon$ is strictly concave.

## Depends on

- [A derivative vector at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Fréchet derivative of a square root](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/geometry-and-regularity-of-first-derivatives/frechet-derivative-of-a-square-root.md)
- [Derivative of a product of functions with values in a normed algebra](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)
- [The local inverse has the inverse strict derivative](../../../Analysis/calculus-in-normed-spaces/the-strict-derivative-of-the-local-inverse/the-local-inverse-has-the-inverse-strict-derivat.md)
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Sources

- [G. I. Ogilvie, *Accretion Discs*, Part 1: *Classical Theory of Accretion Discs*, lecture notes, Mathematical Tripos, Part III, University of Cambridge, Lent Term 2005, §1.1, pp. 7–8][ogilvie2005accretion], for the energy and the angular momentum of a circular orbit and for $\varepsilon'(h(r))=\Omega(r)$.
- [D. Lynden-Bell and J. E. Pringle, *The evolution of viscous discs and the origin of the nebular variables*, Monthly Notices of the Royal Astronomical Society 168 (1974), no. 3, pp. 603–637][lyndenBellPringle1974viscous] (not read; unverified), the reference that these notes give for §1.1.
- Mathlib, for the consequences of a positive or decreasing derivative: [`strictMonoOn_of_deriv_pos`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/MeanValue.lean#L372-L383) for the strict increase of $h$ and $\varepsilon$, [`HasStrictDerivAt.map_nhds_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/InverseFunctionTheorem/Deriv.lean#L47-L48) for the openness of $I$, and [`StrictAntiOn.strictConcaveOn_of_deriv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Deriv.lean#L177-L185) for the strict concavity.

[ogilvie2005accretion]: http://www.damtp.cam.ac.uk/user/gio10/lecture2.pdf
[lyndenBellPringle1974viscous]: https://doi.org/10.1093/mnras/168.3.603
