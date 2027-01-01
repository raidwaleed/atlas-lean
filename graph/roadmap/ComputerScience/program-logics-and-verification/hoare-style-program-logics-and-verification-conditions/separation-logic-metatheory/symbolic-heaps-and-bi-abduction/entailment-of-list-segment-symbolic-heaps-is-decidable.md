# Entailment of list-segment symbolic heaps is decidable

Validity of an entailment $\Pi \mid \Sigma \vdash \Pi' \mid \Sigma'$ between [symbolic heaps with list segments](symbolic-heaps-with-list-segments.md), over an infinite set of l-values, is decidable, and in coNP. Satisfaction of a symbolic heap by a given state, whose heap is given as a list of its cells, can be decided in a number of steps that is linear in the number of cells and the size of the formula, where reading the value of a variable, comparing two values, looking up a cell and marking a cell count as one step each. When the antecedent has no list segments, every model has a heap with as many cells as the antecedent has points-to formulas, and the fragment is closed under renaming of l-values, so it suffices to check finitely many canonical states; the unroll-collapse rule eliminates list segments from the antecedent. Invalidity is witnessed by a counter-model of bounded size, which can be guessed and checked in polynomial time.

## Depends on

- [Symbolic heaps with list segments](symbolic-heaps-with-list-segments.md)
- [Satisfaction of symbolic heaps with list segments](satisfaction-of-symbolic-heaps-with-list-segments.md)
- [Valid entailments between symbolic heaps with list segments](valid-entailments-between-symbolic-heaps-with-list-segments.md)
- [The class coNP](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/co-np.md)

## Proof depends on

- [The unroll-collapse rule for list segments](unroll-collapse-rule-is-sound.md)

## Remarks

Over a fixed finite set of l-values validity is decidable and in coNP too: a heap then has at most as many cells as there are l-values, and only the values of the variables that occur in the entailment matter, and only up to a renaming of the values that are neither l-values nor $\mathit{nil}$, so there are finitely many cases, and a counter-model can be guessed and checked in polynomial time. This is derived here and is not part of the formal statement.

## Sources

- J. Berdine, C. Calcagno and P. W. O'Hearn, "A decidable fragment of separation logic", *FSTTCS 2004*, LNCS 3328, Springer, 2004, pp. 97–109; extended version <https://jberdine.github.io/pub/2004_fsttcs.pdf>, Section 3, Lemma 1, Lemma 3, Corollary 4 and the discussion of coNP membership after it.
