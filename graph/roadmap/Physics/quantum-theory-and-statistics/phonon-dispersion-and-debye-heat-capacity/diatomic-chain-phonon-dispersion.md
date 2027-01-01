# Acoustic and optical phonon dispersion of a one-dimensional harmonic diatomic chain

A one-dimensional harmonic chain of alternating masses $M_1 \ge M_2 > 0$ coupled by spring constant $K > 0$ with cell spacing $a > 0$ has an acoustic and an optical phonon branch, sound speed $v_s = a\sqrt{K/(2(M_1+M_2))}$, and a frequency gap $(\sqrt{2K/M_1}, \sqrt{2K/M_2})$ whenever $M_1 > M_2$.

**Theorem.** Let $M_1 \ge M_2 > 0$, $K > 0$ and $a > 0$. For a wavevector $k \in \mathbb{R}$ and a frequency $\omega \in \mathbb{R}$, a *normal mode* is a pair of complex amplitudes $(U, V)$, not both zero, with

$$
(2K - \omega^2 M_1)\,U = K\left(1 + e^{-ika}\right) V, \qquad K\left(1 + e^{ika}\right) U = (2K - \omega^2 M_2)\,V.
$$

Define $\omega_-(k)$ and $\omega_+(k)$, taking nonnegative square roots, by

$$
\omega_\pm(k) = \sqrt{K\left(\frac{1}{M_1} + \frac{1}{M_2}\right) \pm K\sqrt{\left(\frac{1}{M_1} + \frac{1}{M_2}\right)^2 - \frac{4\sin^2(ka/2)}{M_1 M_2}}}.
$$

For $k \in [-\pi/a, \pi/a]$ and $\omega \ge 0$, a normal mode at $(k, \omega)$ exists exactly when $\omega = \omega_-(k)$ or $\omega = \omega_+(k)$, and $\omega_-(k) \le \omega_+(k)$ for $k \in [-\pi/a, \pi/a]$.

**1. Acoustic branch ($\omega_-$).** $\omega_-(0) = 0$, and every normal mode at $k = 0$, $\omega = 0$ has $U = V$. As $k \to 0$ with $k \ne 0$,

$$
\frac{\omega_-(k)}{|k|} \to v_s := a\sqrt{\frac{K}{2(M_1 + M_2)}}.
$$

At the zone boundaries, $\omega_-(\pm\pi/a) = \sqrt{2K/M_1}$.

**2. Optical branch ($\omega_+$) and phonon band gap.** $\omega_+(0) = \sqrt{2K(1/M_1 + 1/M_2)}$, and every normal mode at $k = 0$, $\omega = \omega_+(0)$ has $M_1 U + M_2 V = 0$; $\omega_+(\pm\pi/a) = \sqrt{2K/M_2}$. If $M_1 > M_2$, there is no normal mode at any real wavevector $k$ with $\omega$ in the open interval

$$
\left(\sqrt{\frac{2K}{M_1}},\ \sqrt{\frac{2K}{M_2}}\right).
$$

If $M_1 = M_2$, this interval is empty, $\omega_-(k) = 2\sqrt{K/M_1}\,|\sin(ka/4)|$ for $k \in [-\pi/a, \pi/a]$, $\omega_+(k) = 2\sqrt{K/M_1}\,|\sin((k - 2\pi/a)a/4)|$ for $k \in [0, \pi/a]$, and $\omega_+(k) = 2\sqrt{K/M_1}\,|\sin((k + 2\pi/a)a/4)|$ for $k \in [-\pi/a, 0]$.

## Proof sketch

Substituting the Bloch ansatz yields the secular determinant $(2K - M_1\omega^2)(2K - M_2\omega^2) - K^2|1 + e^{-ika}|^2 = 0$. Using $|1 + e^{-ika}|^2 = 4 - 4\sin^2(ka/2)$ gives $M_1 M_2 \omega^4 - 2K(M_1+M_2)\omega^2 + 4K^2\sin^2(ka/2) = 0$, whose quadratic roots are $\omega_\pm^2(k)$. With $S = 1/M_1 + 1/M_2$, rationalizing

$$
\omega_-^2(k) = \frac{4K\sin^2(ka/2)}{M_1 M_2\Big(S + \sqrt{S^2 - 4\sin^2(ka/2)/(M_1 M_2)}\Big)}
$$

directly gives $\omega_-(k)/|k| \to a\sqrt{K/(2(M_1+M_2))}$, and $\sin^2(\pi/2) = 1$ gives $\omega_-(\pm\pi/a)^2 = 2K/M_1$ and $\omega_+(\pm\pi/a)^2 = 2K/M_2$.

See also [Normal-mode frequencies of a monatomic chain](../../elasticity-and-structures/vibrations-of-a-monatomic-chain/chain-normal-mode-angular-frequency.md).

## Remarks

Undergraduate solid-state lattice-dynamics counterpart to electronic band splitting: introducing a two-atom basis with unequal masses splits the single monatomic vibrational branch into an acoustic branch and a gapped optical branch.

The statement uses [First Brillouin zone](../../../Geometry/discrete-geometry/part-02/reciprocal-lattices-and-brillouin-zones/first-brillouin-zone.md).

## Sources

- M. Born and K. Huang, *Dynamical Theory of Crystal Lattices* (Oxford University Press, 1954), Chapter II, Section 5.
- N. W. Ashcroft and N. D. Mermin, *Solid State Physics* (Holt, Rinehart and Winston, 1976), Chapter 22, Eqs. (22.34)–(22.42), pp. 433–437.
- C. Kittel, *Introduction to Solid State Physics*, 8th ed. (Wiley, 2005), Chapter 4, Eqs. (19)–(24), pp. 96–99.
