# Translation numbers of circle lifts

Write the circle as $\mathbb R/\mathbb Z$. Let $f:\mathbb R\to\mathbb R$ be a nondecreasing lift that commutes with integer translation: $f(x+1)=f(x)+1$. For a natural number $k$, write $f^k$ for $k$-fold composition. Mathlib defines the translation number by applying its limit operator `limUnder` at infinity to the real sequence $n\mapsto f^{2^n}(0)/2^n$. The numerator is the displacement from the starting point $0$; the denominator is the number of iterations.

## Idea

For a translation $f(x)=x+c$, the displacement after $m$ steps is $mc$. Every quotient used by the definition is then exactly $c$, independently of the sample length.

## Statements

- [Asymptotic displacement on the real line](asymptotic-displacement-on-the-real-line.md) — `CircleDeg1Lift.translationNumber`.

## In Mathlib

- [`CircleDeg1Lift.tendsto_translationNumber_aux`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Dynamics/Circle/RotationNumber/TranslationNumber.lean#L584 "CircleDeg1Lift.tendsto_translationNumber_aux") — the dyadic displacement sequence converges to the translation number.
