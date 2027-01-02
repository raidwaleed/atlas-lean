# Novelty score for a finite sequence of draws

Fix a nonnegative integer $N$, a finite reference set $T$ of canonical molecules, possibly empty, and a parser that either rejects a draw or returns a canonical molecule. Assume equality of canonical molecules is decidable.

Parse a finite sequence of draws, possibly empty, in order. Discard failed parses and keep only the first occurrence of each canonical molecule, in order of appearance. If $N=0$ or fewer than $N$ molecules remain, the score is undefined. Otherwise let $S$ be the set of the first $N$ remaining molecules. The novelty score is the rational number $|S \setminus T|/N$.

## Sources

- `noveltyScore` and `noveltyFraction` in `Domains.Chemistry.Cheminformatics.DistributionLearningScores`.
