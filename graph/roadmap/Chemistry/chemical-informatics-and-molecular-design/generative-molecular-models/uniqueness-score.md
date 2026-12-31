# Uniqueness score for a finite sequence of draws

Fix a nonnegative integer $N$ and a parser that either rejects a draw or returns a canonical molecule. Assume equality of canonical molecules is decidable.

Parse a finite sequence of draws, possibly empty, in order. Discard failed parses but keep repetitions. If $N=0$ or fewer than $N$ successful parses remain, the score is undefined. Otherwise let $U$ count distinct canonical molecules among the first $N$ successful parses. The uniqueness score is the rational number $U/N$.

## Sources

- `uniquenessScore` and `uniquenessFraction` in `Domains.Chemistry.Cheminformatics.DistributionLearningScores`.
