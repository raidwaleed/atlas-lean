# A linear remainder that is not a Weierstrass polynomial

In holomorphic germs at $(0,0)\in\mathbb C^2$, with coordinates ordered $(w,z)$, divide the function

$$f(z,w)=e^z+z^4e^w+zw^2e^w+zw$$

by $P(z,w)=w^2+z^3$, using $w$ as the polynomial variable. The divisor $P$ is a Weierstrass polynomial of degree two. The quotient $q(z,w)=ze^w$ and the remainder $r(z,w)=zw+e^z$ satisfy $f=qP+r$, and they are unique among holomorphic quotients and polynomial remainders of degree less than two in $w$. The remainder has degree one in $w$ over the ring of holomorphic germs in $z$; its leading coefficient is $z$, which is not $1$, and its constant coefficient is $e^z$, whose value at $z=0$ is $1$. The remainder is not a Weierstrass polynomial of any degree.

## Proof sketch

The proof uses:

- [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): the displayed quotient and the coefficients of the remainder are holomorphic.
- [Weierstrass division theorem, uniqueness](weierstrass-division-unique.md): multiplying $ze^w$ by $w^2+z^3$ recovers exactly the two terms containing $e^w$. The remaining two terms form a polynomial in $w$ of degree less than two, so uniqueness identifies this quotient and remainder.

## Remarks

The source's claims beyond the statement above. The source obtains the quotient as the Cauchy integral $\frac{1}{2\pi i}\int_{\partial\mathbb D}\frac{e^z+z^4e^\zeta+z\zeta^2e^\zeta+z\zeta}{(\zeta^2+z^3)(\zeta-w)}\,d\zeta=ze^w$ from its proof of the division theorem (Lebl, 2026, v4.5, §6.2, p. 176). It states the uniqueness of the quotient and remainder for holomorphic functions on a connected neighborhood of the origin, and leaves the proof of uniqueness and the version for germs as exercises (Lebl, 2026, v4.5, §6.2, Theorem 6.2.5 and Exercises 6.2.10 and 6.2.11, pp. 175–176).

The statement uses:

- [Is Weierstrass Polynomial](../weierstrass-preparation-theorem/is-weierstrass-polynomial.md): the divisor is monic in $w$, and its lower coefficients vanish at the parameter origin.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=176), v4.5 (December 9, 2026), §6.2, worked example immediately following the proof of Theorem 6.2.5, printed p. 176. The division statement and its degree bound are on [p. 175](https://www.jirka.org/scv/scv.pdf#page=175); the Weierstrass polynomial convention is Definition 6.2.2, p. 169.
