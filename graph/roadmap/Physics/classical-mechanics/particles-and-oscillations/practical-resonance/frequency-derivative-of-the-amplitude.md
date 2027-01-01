# Frequency derivative of the steady displacement amplitude

Fix $m,k,c,F_0>0$ in the driven oscillator $m x''+c x'+kx=F_0\cos(\omega t)$. Write $p=c/(2m)$, $\omega_0=\sqrt{k/m}$ and let $C(\omega)$ be the displacement amplitude of its steady response. On the amplitude curve for $\omega\ge0$, with the derivative at zero taken from the right,

$$
C'(\omega)=\frac{-2F_0\omega\,(2p^2+\omega^2-\omega_0^2)}{m\bigl((2p\omega)^2+(\omega_0^2-\omega^2)^2\bigr)^{3/2}}.
$$

## Proof sketch

In the convention of the [amplitude formula](../forced-damped-oscillator-and-resonance/damped-oscillator-amplitude.md), the numerator is the driving force per unit mass, $F_0/m$. With positive damping the sum-of-squares denominator [does not vanish](../forced-damped-oscillator-and-resonance/steady-state-denominator-ne-zero-iff.md). Differentiate the amplitude formula as a function of frequency by the [chain rule](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md), and use the [power law](../../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-and-integral-power-law.md) with exponent $-1/2$ on the positive denominator inside the square root.

## Remarks

The statement uses:

- [Particular steady-state response of the forced mass–spring–damper](../forced-damped-oscillator-and-resonance/particular-response.md): $C(\omega)$ is the amplitude of this response.
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): here the derivative is in $\omega$, not in time.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.12 (December 11, 2026), §2.6.2, equation (2.8) and parameters on p. 113, amplitude on p. 114 and the frequency derivative and its zero at the boundary frequency on p. 116, following Figure 2.8 on p. 115.
