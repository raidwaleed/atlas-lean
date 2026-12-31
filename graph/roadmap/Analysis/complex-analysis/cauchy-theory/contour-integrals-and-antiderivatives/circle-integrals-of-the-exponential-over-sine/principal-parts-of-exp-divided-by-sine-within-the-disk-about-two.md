# Principal parts of exp divided by sine within the disk about two

The only zeros of the complex sine in the closed disk $|z-2|\le 3$ are
$0$ and $\pi$. Both lie in the open disk $|z-2|<3$.

Put $c_0=1$ and $c_\pi=-\exp(\pi)$. For each $a\in\{0,\pi\}$ there
are a radius $\delta_a>0$ and a function $g_a$ holomorphic on
$|z-a|<\delta_a$ such that

$$
\frac{\exp(z)}{\sin(z)}=\frac{c_a}{z-a}+g_a(z)
\qquad (0<|z-a|<\delta_a).
$$

## Depends on

- [Complex exponential](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential.md)
- [Complex sine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-sine.md)
- [Holomorphic function](../../cauchy-riemann-equations/holomorphic-function.md)

## Proof depends on

- [Zeros of the complex sine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/zeros-of-the-complex-sine.md)
- [Analyticity of complex sine](analyticity-of-complex-sine.md)
- [Complex derivative of sine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-derivative-of-sine.md)
- [Complex cosine at zero](complex-cosine-at-zero.md)
- [Complex cosine at $\pi$](complex-cosine-at-pi.md)
- [The complex exponential is holomorphic and equal to its own derivative](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Value of the complex exponential at zero](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/value-of-the-complex-exponential-at-zero.md)
- [The divided differences of a holomorphic function are holomorphic](../../isolated-singularities-laurent-series-and-residues/isolated-singularities/differentiable-on-iterate-dslope.md)

## Sources

The location of the zeros in this disk and the two local decompositions
are derived here. The references give the function conventions and the
zero set of sine.

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf), version 1.10, §1.2.1, p. 15 (sine in terms of exponentials); Proposition 2.4.6, pp. 48–49 (exponential series) (not read; unverified).
- Pinned Mathlib references: [Complex exponential](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L62 "Complex.exp"), [Complex sine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L28 "Complex.sin"), [Zeros of complex sine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Complex.lean#L46 "Complex.sin_eq_zero_iff") (not read; unverified).

## Related topics

- [Simple zeros of complex sine at zero and $\pi$](simple-zeros-of-sine-at-zero-and-pi.md)
- [Residues of the exponential over sine at zero and $\pi$](exponential-over-sine-residues-at-zero-and-pi.md)
