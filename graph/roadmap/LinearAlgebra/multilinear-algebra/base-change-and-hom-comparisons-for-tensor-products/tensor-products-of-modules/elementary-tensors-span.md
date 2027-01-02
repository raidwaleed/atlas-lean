# Elementary tensors span the tensor product

Let $R$ be a commutative semiring and let $M,N$ be $R$-semimodules. The $R$-submodule spanned by all $m\otimes n$ with $m\in M$ and $n\in N$ is the whole tensor product $M\otimes_R N$. In other words, every tensor is a finite $R$-linear combination of elementary tensors.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, (8.2) and the proof of Theorem (8.3), p. 48 (states it for modules over a commutative ring).
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`TensorProduct.span_tmul_eq_top`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Defs.lean#L418 "TensorProduct.span_tmul_eq_top").
