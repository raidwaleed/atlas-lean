# Optimal metric distortion of randomized voting rules (open problem)

Voters and candidates lie in a common metric space, but a voting rule sees only how each voter orders the candidates by distance. For positive integers $n$ and $m$, take the voters $V = \{1, \dots, n\}$ and the candidates $C = \{1, \dots, m\}$. A randomized voting rule for $n$ voters and $m$ candidates maps every profile of strict total rankings of $C$ by the voters to a probability mass function on $C$. Its [metric distortion](proportional-representation-and-distortion/metric-distortion-of-voting-rules/randomized-distortion.md) is the supremum, over all profiles and all pseudometrics $d$ on $V \sqcup C$ consistent with the rankings, of the ratio of the drawn candidate's expected social cost to the least social cost of a candidate. Consistency means that whenever $d(v, a) \lt d(v, b)$, voter $v$ ranks $a$ above $b$, so candidates at equal distance from a voter may be ranked either way. Here a candidate's social cost is the sum of its distances to the voters, $0/0 = 1$, and $x/0 = +\infty$ for $x > 0$. Let $\Delta$ be the infimum, over all families $(f_{n,m})$ consisting of one randomized voting rule $f_{n,m}$ for each pair of positive integers $n$ and $m$, of the supremum over $n$ and $m$ of the metric distortion of $f_{n,m}$. What is the value of $\Delta$?

The numbers of voters and candidates are unbounded in this question; the known lower bounds for a fixed number of candidates are smaller (see the status below).

## What would settle it

A constant $c$ with proofs of both inequalities: for every $\varepsilon > 0$, a family of randomized voting rules, one for each number of voters and of candidates, whose metric distortion is at most $c + \varepsilon$ at every size; and a proof that for every such family the supremum of the metric distortions is at least $c$. The proofs must come from a settling source, a refereed work or a complete Lean proof; preprints alone settle nothing. A settled upper bound below $2.753$, or a settled lower bound above about $2.1126$, would be progress without settling the question. A zero optimum and ties in distance are handled by the conventions of the linked definition.

## Depends on

- [Metric distortion of a randomized voting rule](proportional-representation-and-distortion/metric-distortion-of-voting-rules/randomized-distortion.md)
- [Preference profile (Arrow's theorem)](arrow-s-impossibility-theorem/profile.md)
- [Ranking profile consistent with a pseudometric](proportional-representation-and-distortion/metric-distortion-of-voting-rules/is-consistent.md)
- [Social cost of a candidate](proportional-representation-and-distortion/metric-distortion-of-voting-rules/social-cost.md)
- [Extended cost ratio with a zero-denominator convention](proportional-representation-and-distortion/metric-distortion-of-voting-rules/cost-ratio.md)

## Proof depends on

None.

## Status

As of 2026-12-28, from the sources below (read on 28 December 2026), the best refereed bounds are $2.112 < \Delta < 2.753$. Charikar and Ramakrishnan construct elections on which no randomized rule guarantees distortion below about $2.0261$ with three candidates, $2.0496$ with four, and about $2.1126$ in the limit of many candidates (SODA 2022 (not read; unverified); read in arXiv:2111.03694v1: abstract); see [Randomized voting rules cannot beat metric distortion 2.112](proportional-representation-and-distortion/metric-distortion-of-voting-rules/randomized-distortion-lower-bound-2112.md). Charikar, Ramakrishnan, Wang and Wu give a randomized rule whose distortion is less than $2.753$ (J. ACM 2024, conference version SODA 2024 (not read; unverified); read in arXiv:2306.17838v2: abstract); see [A randomized voting rule with metric distortion below 2.753](proportional-representation-and-distortion/metric-distortion-of-voting-rules/randomized-distortion-upper-bound-2753.md). Shah records both bounds as the prior state of the problem (arXiv:2608.29308v2, §1, p. 4, and Table 1, p. 5) and poses the optimum as an open question (§1, p. 4).

Unrefereed preprints report randomized rules whose distortion is $5/2$ (Frank, arXiv:2608.17863v1, abstract; Ye, arXiv:2608.21202v1, abstract) and at most $2.1441$ (Shah, arXiv:2608.29308v2, Theorem 1, §1.1, p. 4, proved in §5, pp. 19–20). When read, none of the three arXiv listings showed an acceptance note or a journal reference. This page certifies no later status.

## Sources

- Moses Charikar and Prasanna Ramakrishnan, *Metric Distortion Bounds for Randomized Social Choice*, Proceedings of the 2022 Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2022), pp. 2986–3004, <https://doi.org/10.1137/1.9781611977073.116> (not read; unverified); read in arXiv:2111.03694v1: abstract. <https://arxiv.org/abs/2111.03694v1>
- Moses Charikar, Prasanna Ramakrishnan, Kangning Wang and Hongxun Wu, *Breaking the Metric Voting Distortion Barrier*, Journal of the ACM 71(6) (2024), article 42, pp. 1–33, <https://doi.org/10.1145/3689625> (not read; unverified); conference version in Proceedings of the 2024 Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2024), pp. 1621–1640, <https://doi.org/10.1137/1.9781611977912.65> (not read; unverified); read in arXiv:2306.17838v2: abstract. <https://arxiv.org/abs/2306.17838v2>
- Nisarg Shah, *Improving Randomized Metric Distortion to 2.1441*, arXiv:2608.29308v2 (2026): §1, p. 4; Table 1, p. 5; Theorem 1, §1.1, p. 4, proved in §5, pp. 19–20. The paper is an unrefereed preprint. <https://arxiv.org/abs/2608.29308v2>
- Fabian Frank, *An improved bound for the randomized metric distortion problem*, arXiv:2608.17863v1 (2026), abstract. The paper is an unrefereed preprint. <https://arxiv.org/abs/2608.17863v1>
- Qilin Ye, *Half Veto, Half Maximal Lottery, Five-halves Distortion*, arXiv:2608.21202v1 (2026), abstract. The paper is an unrefereed preprint. <https://arxiv.org/abs/2608.21202v1>
