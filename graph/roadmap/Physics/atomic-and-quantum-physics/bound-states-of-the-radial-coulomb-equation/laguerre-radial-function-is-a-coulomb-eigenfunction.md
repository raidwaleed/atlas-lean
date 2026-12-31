# The Laguerre radial function at a Coulomb energy is an eigenfunction

Fix $\gamma>0$ and integers $0\le\ell\le n$. Put $E_n=-(\gamma/(2(n+1)))^2$ and $z=\gamma r/(n+1)$ for $r>0$, and let $L_{n-\ell}^{(2\ell+1)}$ be the [Laguerre polynomial factor](laguerre-factor-for-coulomb-states.md) with indices $n,\ell$. The function

$$
u(r)=z^{\ell+1}e^{-z/2}L_{n-\ell}^{(2\ell+1)}(z)\qquad(r>0)
$$

lies in the domain of the [reduced radial Coulomb operator](reduced-radial-coulomb-operator.md) $A_\ell$, is not the zero function, and satisfies $A_\ell u=E_nu$. Every nonzero constant multiple of $u$ has the same properties.

## Depends on

- [Reduced radial Coulomb operator](reduced-radial-coulomb-operator.md)
- [Laguerre polynomial factor for a Coulomb radial state](laguerre-factor-for-coulomb-states.md)

## Proof depends on

- [Kummer reduction at negative radial energy](negative-energy-kummer-reduction.md), at $\lambda=E_n$, where $2\sqrt{-E_n}=\gamma/(n+1)$, so $x=z$ and $j=n-\ell$
- [Series coefficients of the origin-regular Coulomb solution](series-for-the-origin-regular-coulomb-solution.md), for square integrability near zero and the origin condition when $\ell=0$
- [Termination and square integrability at infinity](termination-and-square-integrability-at-infinity.md), for the terminating series as a multiple of $L_{n-\ell}^{(2\ell+1)}$ and square integrability near infinity
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Expansion

The statement is derived here. A good expansion compares it with the proof of Theorem 10.10 in the source below, with an exact locator.

## Sources

The statement and its proof are derived here; the proof is in the commit message.

- Gerald Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, 2nd ed., AMS Graduate Studies in Mathematics 157, §10.4, proof of Theorem 10.10, pp. 268–269 (not read; unverified).
