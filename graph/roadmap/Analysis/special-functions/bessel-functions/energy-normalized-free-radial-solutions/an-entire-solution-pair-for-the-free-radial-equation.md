# An entire solution pair for the free radial equation

Fix an integer $\ell \ge 0$. For
$w \ne 0$ write $D_w = w^{-1} \frac{d}{dw}$ and let

$$j_\ell(w) = (-w)^\ell D_w^\ell \frac{\sin w}{w}, \qquad
y_\ell(w) = -(-w)^\ell D_w^\ell \frac{\cos w}{w}$$

be the spherical Bessel and Neumann functions. For $r > 0$ and $k^2 = z \ne 0$ put

$$F_\ell(z, r) = k^{-\ell} r j_\ell(k r), \qquad G_\ell(z, r) = k^{\ell + 1} r y_\ell(k r).$$

For each fixed $r > 0$ these expressions are single-valued entire functions of $z$ after
extension at zero: there are functions $F_\ell(\cdot, r)$ and $G_\ell(\cdot, r)$, complex
differentiable on all of $\mathbb{C}$, that agree with the displayed expressions at every
$z \ne 0$ for every choice of $k$ with $k^2 = z$; by continuity their values at $z = 0$ are the
limits of these expressions. For every complex energy $z$, the solutions on $r > 0$ of

$$-u''(r) + \frac{\ell(\ell + 1)}{r^2} u(r) = z u(r),$$

that is, the functions $u$ twice differentiable at every $r > 0$ that satisfy the equation there,
are precisely the linear combinations of $F_\ell(z, \cdot)$ and $G_\ell(z, \cdot)$ on $r > 0$. No
boundary condition at infinity or square integrability is imposed.

## Proof sketch

One proof uses:

- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): for $k\ne0$, inserting $u=rh(kr)$ reduces the spatial equation to the spherical Bessel equation in $w=kr$. The displayed differential formulas specify the two classical solutions used in (10.55).
- [Termwise differentiation of locally normally convergent holomorphic series](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/has-deriv-at-tsum.md): in the sine series for $\sin w/w$, applying $D_w^\ell$ kills the terms of degree below $2\ell$. In the Laurent series for $\cos w/w$ the first power is $w^{-1}$. The factors in $F_\ell,G_\ell$ cancel all remaining powers of $k$ except nonnegative even ones.
- [Locally uniform limits of holomorphic functions are holomorphic](../../../complex-analysis/cauchy-theory/locally-uniform-limit-of-holomorphic.md): these power series in the energy converge locally uniformly, because at each fixed derivative order only polynomial factors multiply the original factorially decaying coefficients. Thus the formulas extend holomorphically through zero.
- [Global existence and uniqueness for homogeneous linear ODEs](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md): the Wronskian stated immediately after (10.56) is one, so the two solutions match arbitrary complex value and derivative at any fixed positive radius. Uniqueness gives the asserted linear combination on $(0,\infty)$. Apply the first-order system to $(u,u')\in\mathbb C^2$ as a real Banach space on compact intervals away from zero, extending its coefficient continuously outside each such interval.

## Remarks

The statement uses:

- [Bessel function of the first kind](../bessel-j.md): on positive arguments the first-kind factor is $j_\ell(w)=\sqrt{\pi/(2w)}\,J_{\ell+1/2}(w)$. The linked cylindrical first-kind series is not a statement about the second-kind solution or its value at zero.

## Sources

- [G. Teschl, *Mathematical Methods in Quantum Mechanics* (2nd ed., AMS Graduate Studies in Mathematics 157, 2014, §10.4, (10.54)–(10.56) and the note after (10.56), p. 267) (not read; unverified)](<https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf>) gives the solution pair and its entire dependence on $z$. Both arguments of the Wronskian include the factor $r$ from (10.55). For the Wronskian convention and initial-value uniqueness see (9.5)–(9.6) and Theorem 9.1, p. 218 (not read; unverified); for the powers at zero energy see the proof of Theorem 10.9, p. 266 (not read; unverified).
- Mathlib supplies the [complex cosine and sine series](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Series.lean#L70-L79) used in the proof, not the radial solution-pair theorem.
