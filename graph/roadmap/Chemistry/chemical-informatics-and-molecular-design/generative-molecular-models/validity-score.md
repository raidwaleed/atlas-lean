# Validity score for a finite sequence of draws

Fix a nonnegative integer $N$ and a parser that either rejects a draw or returns a canonical molecule. Take a finite sequence of draws, possibly empty.

If $N=0$ or the sequence contains fewer than $N$ draws, the score is undefined. Otherwise let $V$ count successful parses among the first $N$ draws, counting repetitions. The validity score is the rational number $V/N$. Rejected draws count towards the quota but not towards $V$.

## Sources

- `validityScore` and `validityFraction` in `Domains.Chemistry.Cheminformatics.DistributionLearningScores`.
