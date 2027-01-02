# Isometries of bilinear forms

Let $B_1$ and $B_2$ be bilinear forms with values in $R$ on modules $M_1$ and $M_2$ over a commutative semiring $R$. An isometry from $B_1$ to $B_2$ is an $R$-linear map $T:M_1\to M_2$ such that $B_2(Tx,Ty)=B_1(x,y)$ for all $x,y\in M_1$.

## Idea

An isometry need not be bijective, even between nondegenerate forms: the inclusion $x\mapsto(x,0)$ of $\mathbb{R}$ into $\mathbb{R}^2$ preserves the dot product. Over a ring, when $B_1(x,y)=0$ for every $y$ forces $x=0$, every isometry is injective. The equivalence version separately requires an invertible underlying linear map.

## Statements

- [A linear map preserving all pairings](a-linear-map-preserving-all-pairings.md)

## In Mathlib

- [`LinearMap.BilinForm.IsometryEquiv`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/BilinearForm/IsometryEquiv.lean#L42 "LinearMap.BilinForm.IsometryEquiv"): the invertible version, a linear equivalence preserving all pairings.
