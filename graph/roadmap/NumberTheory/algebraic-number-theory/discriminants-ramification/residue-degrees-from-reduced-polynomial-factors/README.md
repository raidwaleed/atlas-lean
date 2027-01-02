# Residue degrees from reduced polynomial factors

Let $K$ be a number field with ring of integers $\mathcal O_K$, let $\theta\in\mathcal O_K$, and let $p$ be a rational prime. Let $e$ be the least positive integer with $e\mathcal O_K\subseteq\mathbb Z[\theta]$, or zero if none exists. Assume $p\nmid e$. In the Kummer–Dedekind correspondence, a prime ideal $P$ over $p$ determines a monic irreducible factor $g$ of the minimal polynomial of $\theta$ reduced modulo $p$. The dimension of the residue field $\mathcal O_K/P$ over the field $\mathbb F_p$ of $p$ elements equals $\deg g$.

## Idea

The factor does more than label the prime: adjoining a root of that irreducible polynomial gives a finite field whose dimension can be read off without counting its elements.

## Statements

- [The degree of the factor attached to a prime ideal](the-degree-of-the-factor-attached-to-a-prime-ide.md) — `NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_apply`.

## In Mathlib

- [`KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/NumberTheory/KummerDedekind.lean#L106 "KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk") — general correspondence for prime ideal factors and polynomial factors.
