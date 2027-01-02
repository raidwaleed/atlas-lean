# Goddard–Thorn no-ghost theorem in the critical dimension

For the free open bosonic string let $D=26$, $a=1$, $\alpha'>0$ and $0\ne p\in\mathbb R^{26}$. The Hermitian form on the [physical states](open-string-physical-states.md) $\mathcal P_1(p)$ is positive semidefinite. Its null vectors are exactly the physical states that are spurious:

$$
\{\psi\in\mathcal P_1(p):\langle\psi,\psi\rangle=0\}
=\mathcal P_1(p)\cap\sum_{n>0}L_{-n}\mathcal F(p).
$$

Here $L_n$ are the Virasoro operators on the covariant Fock space $\mathcal F(p)$, and the sum consists of finite sums. The [DDF isometry](ddf-isometry.md) identifies the quotient by these null vectors with the transverse space.

This is a consistency condition within the bosonic string model. The [subcritical theorem](restriction-of-critical-positivity-to-all-subcritical-physical-levels.md) and the ghosts at [level two](level-two-open-string-ghost.md) and [level one](level-one-open-string-ghost.md) concern other dimensions or intercepts.

## Depends on

- [Covariant Fock space of the open bosonic string](covariant-open-string-fock-space.md)
- [Virasoro representation on the open-string Fock space](open-string-virasoro-representation.md)
- [Physical, spurious and null open-string states](open-string-physical-states.md)

## Proof depends on

- [Virasoro Lie algebra](virasoro-lie-algebra.md)
- [Spurious vectors and a null direction split the open-string Fock space](light-cone-splitting-of-the-open-string-fock-space.md)
- [Transverse vectors of a null direction in the open-string Fock space](transverse-vectors-of-a-null-direction.md)
- [Spurious vectors of weight one at central charge 26](spurious-vectors-of-weight-one-at-central-charge-26.md)

## Related results

- [Del Giudice–Di Vecchia–Fubini operators on the covariant Fock spaces](ddf-operators-on-the-covariant-fock-spaces.md): another construction of transverse states

## Expansion

The steps have pages, listed above: the light-cone decomposition of $\mathcal F(p)$ for a null direction, the positive norm of the transverse vectors, and the separation of the spurious part of a physical state for $D=26$ and $a=1$. Positivity comes from the second step and the null space from the third one. The proof does not use the DDF operators: it identifies the quotient by the null vectors isometrically with the transverse vectors of weight one by the projection onto these vectors along the spurious ones. It does not identify this projection with the [DDF isometry](ddf-isometry.md) named in the statement. What is left: construct the DDF isometry and compare it with this projection, expand the pages on the Virasoro representation and on the state spaces, and compare the proof with the ones in the cited books.

## Sources

- D. Tong, *Lectures on String Theory*, University of Cambridge Part III lecture notes ([arXiv:0908.0333v3](https://arxiv.org/abs/0908.0333v3)), §2.4, p. 47 (critical dimension $D=26$ and intercept $a=1$).
- M. B. Green, J. H. Schwarz and E. Witten, *Superstring Theory, Vol. 1: Introduction*, Cambridge University Press, 1987, Chapter 2 (not read; unverified).
- J. Polchinski, *String Theory, Vol. I: An Introduction to the Bosonic String*, Cambridge University Press, 1998, Chapter 4 (not read; unverified).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, Chapter 31, §§31.5–31.7 (not read; unverified).
