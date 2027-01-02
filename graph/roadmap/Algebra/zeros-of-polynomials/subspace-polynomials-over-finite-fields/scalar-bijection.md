# Multiplication by a nonzero field element on a subspace

Let $q$ be a prime power and let $k,n$ be integers with $2<k<n$. Let $V$ be a $k$-dimensional $\mathbb F_q$-subspace of $F=\mathbb F_{q^n}$ and let $c\in F^\times$.

The set $cV=\{cv:v\in V\}$ is a $k$-dimensional $\mathbb F_q$-subspace of $F$. The map

$$
V\longrightarrow cV,\qquad v\longmapsto cv
$$

is an $\mathbb F_q$-linear bijection, with inverse $u\mapsto c^{-1}u$.

## Sources

- [E. Ben-Sasson, T. Etzion, A. Gabizon and N. Raviv, *Subspace Polynomials and Cyclic Subspace Codes*, IEEE Trans. Inform. Theory 62 (2016), 1157–1165][benSasson2016subspacev3]. In arXiv:1404.7739v3, §I, p. 1, cyclic shifts and their dimension; §II, p. 2, standing range, and proof of Lemma 5, p. 5, the indexing bijection.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, for the linear equivalence and its inverse: [Units.mulLeftLinearEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/Equiv/Basic.lean#L922-L943) and [LinearEquiv.submoduleMap](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/Submodule/Map.lean#L761-L794).

[benSasson2016subspacev3]: https://arxiv.org/pdf/1404.7739v3
