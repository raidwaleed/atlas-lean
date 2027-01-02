# Quotients of polynomial functors

Fix a natural number $n$. For an operation $F$ taking an $n$-tuple of types to a type, a quotient-polynomial structure supplies an action of $F$ on componentwise maps, an $n$-variable polynomial $P$, and maps from $P(X)$ to $F(X)$ and back for every input tuple $X$. Call these maps abstraction and representation. Abstracting the representation of any element returns that element. For every componentwise map from $X$ to $Y$ and every element of $P(X)$, mapping in $P$ and then abstracting gives the same result as abstracting and then mapping in $F$.

## Idea

Different fillings of a polynomial shape may represent the same value. The section chooses one filling for every value; the compatibility law is imposed on abstraction, not on the chosen section.

## Statements

- [Polynomial representations of a multivariate functor](polynomial-representations-of-a-multivariate-fun.md) (`MvQPF`).

## In Mathlib

- [The representation and abstraction laws for one input type](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/QPF/Univariate/Basic.lean#L51 "QPF").
- [Substituting a family of functors for the input variables](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/QPF/Multivariate/Constructions/Comp.lean#L32 "MvQPF.Comp").
- [Returning a fixed type independently of the input](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/QPF/Multivariate/Constructions/Const.lean#L35 "MvQPF.Const").
- [Projecting onto one input type](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/QPF/Multivariate/Constructions/Prj.lean#L31 "MvQPF.Prj").
- [Transporting a polynomial representation through an abstraction map with a section and a map compatibility law](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/QPF/Multivariate/Constructions/Quot.lean#L43 "MvQPF.quotientQPF").
- [Forming the dependent sum of a family of functors at each input](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/QPF/Multivariate/Constructions/Sigma.lean#L30 "MvQPF.Sigma").
