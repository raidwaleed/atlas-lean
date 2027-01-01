# Formal languages

For an alphabet $A$, a language over $A$ is a set of finite lists of elements of $A$. No finiteness condition is imposed on the alphabet or on the set of words.

## Idea

The empty language contains no words. It differs from the language containing just the empty word, which has one member of length zero.

## Statements

- [A set of finite words](a-set-of-finite-words.md) (`Language`)

## In Mathlib

- [`Language.mul_def`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Computability/Language.lean#L113 "Language.mul_def") — Multiplication concatenates words from the two languages (`Mathlib/Computability/Language`).
