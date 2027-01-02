# The sharp first moment for cubic Gauss sums

As real $X\to+\infty$ the all-primary-prime sum satisfies

$$
\sum_{\substack{p\ \mathrm{primary\ prime}\\ N(p)\le X}}G(p)
 =\frac65 c_*\frac{X^{5/6}}{\log X} + o\!\left(\frac{X^{5/6}}{\log X}\right).
$$

The main term is real and positive for large $X$; the error is complex. No conjectural premise is
assumed, and both primary conjugates are included when they are distinct.

## Depends on

- [Normalized cubic Gauss sum](normalized-cubic-gauss-sum.md)

## Proof depends on

- [Cubic Gauss sums compared with the angular model](angular-model-comparison.md), at mode zero
- [Partial summation of the norms of primary Eisenstein primes](first-moment-partial-summation.md)

## Expansion

The sum of $N(p)^{-1/6}$, with the factor $6/5$, has its own page. What remains is the comparison at mode zero, whose page still has to be broken down. A good expansion first checks that its normalization of $G(p)$ and its constant $c_*$ are the ones used here.

## Sources

- [PattersonFirstMoment.lean — `patterson_firstMoment`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PattersonFirstMoment.lean#L83-L86)
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
- The step from the two pages listed under Proof depends on to this statement is derived here.
