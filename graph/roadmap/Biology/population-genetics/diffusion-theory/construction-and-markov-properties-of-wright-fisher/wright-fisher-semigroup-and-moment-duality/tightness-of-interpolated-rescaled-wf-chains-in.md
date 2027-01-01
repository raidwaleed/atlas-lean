# Tightness of interpolated rescaled Wright–Fisher chains in C([0,T])

Let $X^{(M)}$ be the neutral Wright–Fisher frequency chain on $M$ gene copies, fix $T > 0$, and let $Y^M$ be the piecewise-linear interpolation of $t \mapsto X^{(M)}_{\lfloor tM \rfloor}$. There is a constant $C$, independent of $M$ and of the starting point, such that

$$\mathbb{E}\bigl\lvert Y^M(t) - Y^M(s) \bigr\rvert^4 \le C\Bigl(\lvert t - s \rvert^2 + \frac{\lvert t - s \rvert}{M}\Bigr)$$

for grid times $s, t \in M^{-1}\mathbb{Z} \cap [0, T]$, and $\mathbb{E}\lvert Y^M(t) - Y^M(s)\rvert^4 \le C \lvert t - s \rvert^2$ for all $s, t \in [0, T]$. Hence the laws of $Y^M$ are tight in $C([0, T])$ by the Kolmogorov–Chentsov modulus criterion.

## Proof sketch

The diagonal fourth-power terms in the grid bound come from the fourth central moments of the binomial sampling in [one generation](wf-step.md). For one step from frequency $p$ with $k\sim\operatorname{Binomial}(M,p)$, the $|t-s|/M$ contribution comes from the fourth central binomial moment $\mathbb{E}\bigl[(k/M - p)^4\bigr] = p(1 - p)\bigl(1 + 3(M - 2)p(1 - p)\bigr)/M^3 \le C/M^2$, summed over the generations.

## Depends on

- [Finite-state Markov chain with a given transition matrix](../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/is-finite-markov-chain.md)
- [Neutral Wright–Fisher transition matrix](../../../wright-fisher-markov-chain/wright-fisher.md)
- [Allele frequency of a Wright–Fisher state](../../../wright-fisher-markov-chain/coe-z.md)
- [Tight family of probability measures](../../../../../Probability/convergence-of-measures/tightness-of-probability-measures/is-tight-family.md)

## Proof depends on

- [One generation of the neutral Wright–Fisher chain](wf-step.md)
- [Wright–Fisher step is the Bernstein operator](wf-step-apply.md)
- [First central moment of the Bernstein weights](../../../../../Analysis/approximation-theory/bernstein-approximation/bernstein-polynomials/mean.md), for the zero mean of a one-generation increment at each starting frequency.
- [Fourth central moment of the Bernstein weights](../../../../../Analysis/approximation-theory/bernstein-approximation/bernstein-polynomials/fourth-moment.md)
- [Fourth central moment bound for Bernstein weights](../../../../../Analysis/approximation-theory/bernstein-approximation/bernstein-polynomials/fourth-moment-le.md), for the uniform one-generation bound $M^{-2}$.
- [Kolmogorov–Chentsov tightness for continuous real paths](../../../../../Probability/convergence-of-measures/kolmogorov-chentsov-tightness/tightness-from-increment-moments.md)

## Expansion

1. A uniform $O(n^2/M^2)$ bound on the fourth moment of a sum of $n$ real martingale differences with conditional fourth moments at most $M^{-2}$.
2. Preservation of the $C\lvert t-s\rvert^2$ fourth-moment bound under linear interpolation on a uniform grid, up to a universal factor, including increments across a grid point.

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://doi.org/10.1002/9780470316658>, Chapter 3 (tightness) and Chapter 10, Section 1.
