# Leading exponent of a power for a monomial order

Let $A$ be a reduced commutative semiring, so no nonzero element is nilpotent. Fix a monomial order $m$ on the finitely supported exponent vectors of a set of variables $\sigma$. For a nonzero polynomial $f\in A[x_i:i\in\sigma]$, let $e_m(f)$ be the largest exponent in its support for this order. Set $e_m(0)=0$.

For every such polynomial $f$, including zero, and every integer $n\ge 0$,

$$
e_m(f^n)=n\,e_m(f),
$$

where multiplication by $n$ is repeated addition of exponent vectors.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MonomialOrder.degree_pow](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/MonomialOrder.lean#L614-L622 "MonomialOrder.degree_pow").
