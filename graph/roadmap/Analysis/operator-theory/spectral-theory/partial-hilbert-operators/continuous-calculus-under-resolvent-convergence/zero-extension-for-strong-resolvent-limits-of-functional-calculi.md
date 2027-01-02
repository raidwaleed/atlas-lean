# Zero extension for strong resolvent limits of functional calculi

**Lemma (Teschl, §6.6, (6.49), Theorem 6.31, and the zero extension in the proof of Lemma 6.36).** Let $A$ be self-adjoint on a complex Hilbert space $H$. For each positive integer $n$, let $A_n$ be self-adjoint on a closed subspace $H_n$ of $H$, and write $P_n$ for the orthogonal projection onto $H_n$. For a self-adjoint operator $B$, write $R_B(i)=(B-iI)^{-1}$, with the identity taken on the space of $B$. Assume that $P_n\to I$ and $R_{A_n}(i)P_n\to R_A(i)$ strongly on $H$. Let $J=\mathbb R$, or, if the spectra of $A$ and all the $A_n$ lie in $[c,\infty)$ for some real $c$, let $J=[\min\{c,0\},\infty)$. For every bounded continuous $f:J\to\mathbb C$, one has $f(A_n)P_n\to f(A)$ strongly on $H$, with the output of $f(A_n)$ included in $H$.

**Proof.** On $H=H_n\oplus H_n^\perp$, take the self-adjoint zero extension $\widetilde A_n=A_n\oplus 0$ with domain $D(A_n)\oplus H_n^\perp$. Its resolvent is

$$
R_{\widetilde A_n}(i)=R_{A_n}(i)P_n+i(I-P_n).
$$

The second term tends strongly to zero, so $\widetilde A_n$ converges to $A$ in the common-space strong resolvent sense. The set $J$ contains the spectra of the extended operators as well as that of $A$, since it contains $0$. If $J$ is a half-line, extend $f$ to $\mathbb R$ by its value at the endpoint, which changes neither $f(\widetilde A_n)$ nor $f(A)$. Thus the common-space case of Theorem 6.31 gives $f(\widetilde A_n)\to f(A)$ strongly. The spectral calculus acts separately on the two summands, evaluating $f$ at $0$ on the zero summand:

$$
f(\widetilde A_n)=f(A_n)P_n+f(0)(I-P_n).
$$

Subtract the second term, which tends strongly to zero.

The common-space step does not need $H$ to be separable. For $x\in H$, let $K$ be the closed linear span of $x$ and of all vectors obtained from $x$ by applying finitely many of the resolvents $R_{\widetilde A_n}(i)$, $R_A(i)$ and their adjoints. This $K$ is separable and reduces $A$ and every $\widetilde A_n$, so the separable case on $K$ gives $f(\widetilde A_n)x\to f(A)x$.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Strong resolvent convergence on subspaces](../../spectrum-of-self-adjoint-operators/spectral-projections-at-continuity-points/strong-resolvent-convergence-on-subspaces.md)

## Proof depends on

- [Strong limits of bounded continuous functions of the operators](../../spectrum-of-self-adjoint-operators/spectral-projections-at-continuity-points/strong-limits-of-bounded-continuous-functions.md)
- [Bounded continuous functional calculus under strong resolvent convergence](../../../positivity-and-schr-dinger-ground-states/continuous-calculus-resolvent-limits.md): the common-space case on an arbitrary complex Hilbert space.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=191), 2nd ed., AMS Graduate Studies in Mathematics 157, §6.6, (6.49), p. 179 (subspace convention); Theorem 6.31, pp. 179–180 (bounded continuous calculus); proof of Lemma 6.36, p. 181 (zero extension and its resolvent at $i$).
