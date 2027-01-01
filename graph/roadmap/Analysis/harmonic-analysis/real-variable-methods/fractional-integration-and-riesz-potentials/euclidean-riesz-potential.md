# Euclidean Riesz potential

For $0<\alpha<n$, the Riesz potential of a real function $f$ on $\mathbb R^n$ is the integral against the scalar kernel of order $\alpha$:

$$
I_\alpha f(x)=\int_{\mathbb R^n}\frac{f(y)}{|x-y|^{n-\alpha}}\,dy.
$$

The measure is Lebesgue measure and no normalizing coefficient multiplies the integral. If $f\ge0$ almost everywhere, the value is a lower Lebesgue integral in $[0,\infty]$, which is the usual integral for measurable $f$. Otherwise the value is finite, and it is $0$ by convention where the integral does not converge absolutely. The integrand is set to zero at $y=x$.

## Remarks

The statement uses:

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md): the kernel uses Euclidean distance.
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): for signed data, take the usual real integral when the weighted integrand is absolutely integrable.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §5.2, “Representation formulas and Riesz potentials”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=130), Department of Mathematics, Aalto University, 2026, Remark 5.12, printed p. 127, formula defining the Riesz potential.

## Related topics

- [Riesz Kernel](../../higher-dimensional-riesz-transforms-and-uniform/riesz-kernel.md): the vector-valued Riesz-transform kernel is not this scalar fractional integral.
- [The Newton potential is harmonic away from the origin](../../../potential-theory/fundamental-solutions-of-the-laplacian/newton-potential-harmonic.md): in dimension three the Newton kernel there is a signed constant multiple of the order-two scalar kernel here.
