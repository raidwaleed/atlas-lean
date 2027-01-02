# Spurious vectors and a null direction split the open-string Fock space

Let $D\ge2$, $\alpha'>0$ and $0\ne p\in\mathbb R^D$, and let $\mathcal F(p)$ be the [covariant Fock space](covariant-open-string-fock-space.md) with its oscillators $\alpha_n^\mu$ and its [Virasoro operators](open-string-virasoro-representation.md) $L_n$. Let $k\in\mathbb R^D$ be a null vector, $k\cdot k=0$, with $k\cdot p\ne0$; such vectors exist. Put $K_n=k\cdot\alpha_n$. Let

$$
Z=\{\psi\in\mathcal F(p):K_n\psi=0\text{ for all }n>0\},\qquad S=\sum_{n>0}L_{-n}\mathcal F(p).
$$

1. Every $\psi\in\mathcal F(p)$ is a finite sum $\psi=\sum_\lambda L_{-1}^{\lambda_1}L_{-2}^{\lambda_2}\cdots z_\lambda$ over the sequences $\lambda$ of nonnegative integers with finitely many nonzero entries, with exactly one choice of the vectors $z_\lambda\in Z$.
2. $\mathcal F(p)=S\oplus Z$, and $S$ consists of the $\psi$ for which the vector $z_\lambda$ of the sequence $\lambda=(0,0,\dots)$ is $0$.
3. $L_nZ\subseteq Z$ for all $n>0$.

The splitting depends on $k$, but $S$ does not. It is a splitting of vector spaces for every dimension $D\ge2$; it is not orthogonal for the Fock form.

## Depends on

- [Covariant Fock space of the open bosonic string](covariant-open-string-fock-space.md)
- [Virasoro representation on the open-string Fock space](open-string-virasoro-representation.md)

## Proof depends on

- [Polynomial model and uniqueness of the open-string Fock space](polynomial-model-of-the-open-string-fock-space.md), for coordinates adapted to $k$
- [Virasoro Lie algebra](virasoro-lie-algebra.md)

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- M. B. Green, J. H. Schwarz and E. Witten, *Superstring Theory, Vol. 1: Introduction*, Cambridge University Press, 1987, Chapter 2 (not read; unverified): background, for null vectors in the proof of the no-ghost theorem.
- The statement in this form and its proof are derived here.
