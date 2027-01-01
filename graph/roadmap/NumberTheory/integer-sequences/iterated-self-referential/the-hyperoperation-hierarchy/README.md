# The hyperoperation hierarchy

For $n,m,k\in\mathbb N$, define $H_0(m,k)=k+1$. At right argument zero, put $H_1(m,0)=m$, $H_2(m,0)=0$ and $H_j(m,0)=1$ for $j\ge3$. At positive right arguments use

$$H_{n+1}(m,k+1)=H_n\bigl(m,H_{n+1}(m,k)\bigr).$$

## Idea

Each rank reuses the preceding rank as one step of an iteration. With the specified starting values, the first three positive ranks give addition, multiplication and exponentiation.

## Statements

- [Natural-number operations defined by iterating the preceding rank](natural-number-operations-defined-by-iterating-t.md) — `hyperoperation`.

## In Mathlib

- [`hyperoperation_one`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/Nat/Hyperoperation.lean#L63 "hyperoperation_one") — rank one gives addition.
- [`hyperoperation_two`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/Nat/Hyperoperation.lean#L67 "hyperoperation_two") — rank two gives multiplication.
- [`hyperoperation_three`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/Nat/Hyperoperation.lean#L71 "hyperoperation_three") — rank three gives exponentiation.
