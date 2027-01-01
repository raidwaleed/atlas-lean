# The PPSZ round

For a CNF formula $\varphi$ and a bound $s$, one **PPSZ round** draws a uniformly random ordering of the variables and processes them in order, setting each variable to its $s$-implied value under the current partial assignment when it has one, and to a uniformly random bit otherwise. It succeeds if the resulting assignment satisfies $\varphi$.

## Remarks

The source's claims beyond the statement above.

Let $s = 1$, and let this round and the [PPZ round](ppz-forced-values-and-round.md) use the same ordering and the same random bit for each variable. The two rounds set the same values as long as the current partial assignment falsifies no clause and forces no unset variable to both values. Once it falsifies a clause or forces an unset variable to both values, both rounds fail, although the values that they set can then differ. So the two rounds succeed with the same probability. The reason is that a clause that is not falsified implies a value only if all its other literals are falsified, and that a falsified clause stays falsified. This is derived here and is not part of the definition.

## Depends on

- [Bounded-width implication (s-implication)](bounded-width-implication.md)
- [Forced values and the PPZ round](ppz-forced-values-and-round.md)

## Sources

- R. Paturi, P. Pudlák, M. E. Saks and F. Zane, "An Improved Exponential-Time Algorithm for k-SAT", Journal of the ACM 52(3), 2005.
