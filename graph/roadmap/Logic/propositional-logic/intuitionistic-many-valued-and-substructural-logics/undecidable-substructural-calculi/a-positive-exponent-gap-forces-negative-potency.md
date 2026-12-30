# A positive exponent gap forces negative potency

Let $\Gamma$ be a set of simple equations over commutative residuated lattices. Suppose one equation in $\Gamma$ is expansive, with a substitution of monoid terms giving the instance

$$
x^n\le\bigvee_{j=1}^m x^{n+c_j},
$$

where $n,m\ge1$ are integers and every gap $c_j$ is a positive integer. Then the variety $\mathsf{CRL}+\Gamma$ of commutative residuated lattices satisfying $\Gamma$ is *negatively $n$-potent*: in every member and for every element $x$,

$$
(x\wedge1)^n=(x\wedge1)^{n+1}.
$$

The *negative cone* of a residuated lattice $\mathbf{A}$ is $A^- = \{a \in A : a \leq 1\}$; the equation says that $a^n = a^{n+1}$ for every $a$ in the negative cone of every algebra in the variety. A variety is called *expansive* if it satisfies an expansive equation.

The exponent $n$ is the one in the given instance. The meet is with the monoid unit, which need not be the greatest element.

## Depends on

- [Simple and spineless equations over commutative residuated lattices](simple-and-spineless-equations-over.md): expansiveness requires the gap to be positive for every term in the join.

## Proof depends on

- [Residuation makes multiplication monotone and powers below the unit antitone](powers-below-the-monoid-unit-are-antitone.md): at $y=x\wedge1$ each $y^{n+c_j}$ is at most $y^{n+1}$, which is at most $y^n$.
- [Join semilattices](../../../../Order/lattices-boolean-algebras/lattices-sublattices-and-lattice-homomorphisms/join-semilattices/join-semilattices.md): the nonempty finite join in the instance evaluated at $y$ is bounded by any common upper bound of its terms.

## Sources

The definitions are those of [simple and spineless equations](simple-and-spineless-equations-over.md). The implication is derived here.

- Nikolaos Galatos and Gavin St. John, "Most simple extensions of $\mathsf{FL_e}$ are undecidable", *The Journal of Symbolic Logic* 87(3):1156–1200, 2022, doi:10.1017/jsl.2021.46, Section 5.3, p. 18, numbering of arXiv:2005.00645v1 (not read; unverified), for the term negatively $n$-potent.
