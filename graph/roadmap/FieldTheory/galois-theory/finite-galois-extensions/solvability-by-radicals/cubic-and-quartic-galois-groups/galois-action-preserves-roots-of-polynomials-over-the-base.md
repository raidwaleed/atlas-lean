# The Galois action on the roots of a polynomial keeps the roots at which a base-field polynomial vanishes

Let $F$ be a field, $f\in F[X]$ a nonzero polynomial with [splitting field](../../../../extensions-and-closure/normal-extensions-and-splitting-fields/splitting-field-existence.md) $S$, and $E/F$ an extension in which $f$ splits, with an $F$-embedding $\iota\colon S\to E$. Every root of $f$ in $E$ lies in $\iota(S)$, so every $\sigma$ in the [Galois group](galois-group-of-a-polynomial.md) $\operatorname{Aut}_F(S)$ of $f$ acts on the roots of $f$ in $E$ by $\alpha\mapsto\iota(\sigma(\iota^{-1}(\alpha)))$. Then for every $p\in F[X]$ the action preserves the set of the roots $\alpha$ of $f$ in $E$ with $p(\alpha)=0$: if $p(\alpha)=0$, then $p$ vanishes at the image of $\alpha$ under $\sigma$. The action is defined on the roots of $f$ only, not on arbitrary roots of $p$ in $E$; the hypothesis $f\ne0$ is needed, as every element of $E$ is a zero of the zero polynomial.

## Depends on

- [Every polynomial over a field has a splitting field](../../../../extensions-and-closure/normal-extensions-and-splitting-fields/splitting-field-existence.md)
- [Galois group of a polynomial](galois-group-of-a-polynomial.md)

## Proof depends on

None.

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
