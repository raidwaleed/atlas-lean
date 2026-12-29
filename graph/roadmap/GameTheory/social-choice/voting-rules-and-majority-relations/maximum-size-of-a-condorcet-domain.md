# Fishburn's size function for Condorcet domains

For an integer $n \ge 1$, let $f(n)$ be the largest number of orders in a [Condorcet domain](single-peakedness-and-borda/is-condorcet-domain.md) over an $n$-element set $X$ of alternatives: a set $D$ of strict linear orders on $X$ such that, whenever an odd number of voters each choose an order from $D$, repetitions allowed, the strict majority relation on $X$ is transitive.

## Remarks

The source's claims beyond the statement above. A set $D$ of strict linear orders is a Condorcet domain exactly when no three orders of $D$, restricted to some three alternatives, rank them as the three cyclic shifts of a single order, as in Condorcet's paradox (arXiv:2306.15993v5, §1, pp. 1–2, and §2, Definition 2.1, pp. 3–4).

## Status

As of 2026-12-28, the exact value of $f(n)$ is known for $3 \le n \le 8$: the values $4, 9, 20, 45, 100$ for three to seven alternatives are on [The largest Condorcet domains on three to seven alternatives have 4, 9, 20, 45 and 100 orders](largest-condorcet-domains-on-three-to-seven-alternatives.md), and the value $224$ for eight alternatives is on [The largest Condorcet domain on eight alternatives has 224 orders](largest-condorcet-domain-on-eight-alternatives.md). Akello-Egwel, Leedham-Green, Litterick, Markström and Riis note that these six values are $\lceil 4 \cdot 5^{(n-3)/2} \rceil$ (arXiv:2306.15993v5, §4.1, p. 12).

For larger $n$ only bounds are known; Karpov, Markström, Riis and Zhou record that the exact maximum is known only for $n \le 8$ (arXiv:2601.07336v1, abstract). [Single-peaked orders](condorcet-domains/exists-is-condorcet-domain-ncard-two-pow.md) give $f(n) \ge 2^{n-1}$. The same authors report that coherent domains from the odd set-alternating scheme raise the asymptotic lower bound to $2.1973^n$ (arXiv:2601.07336v1, §1, p. 2), crediting their earlier paper in Discrete Applied Mathematics (not read; unverified). Raz proved an upper bound $f(n) \le c^n$ for a universal constant $c$, as Akello-Egwel et al. state (arXiv:2306.15993v5, §2.3, p. 8); Ran Raz, *VC-dimension of sets of permutations*, Combinatorica 20 (2000) 1–15 (not read; unverified). Unrefereed preprints report larger domains for $9 \le n \le 25$ and a lower bound of $2.198139$ on the exponential growth rate (Karpov, Markström, Riis and Zhou, arXiv:2601.07336v1, 2026, abstract, Table 1, §7, Theorem 1, p. 10, and Table 4, p. 11), and an improved exponential lower bound: for every number $n \ge 1$ of alternatives, Condorcet domains with at least $0.2029\,\Lambda^n$ orders, where $\Lambda = 2.234880\ldots$ (Karpov, Markström, Moros, Riis and Zhou, arXiv:2612.32241v1, 2026, abstract).

## Depends on

- [Is Condorcet Domain](single-peakedness-and-borda/is-condorcet-domain.md)

## Proof depends on

None.

## Sources

- Dolica Akello-Egwel, Charles Leedham-Green, Alastair Litterick, Klas Markström and Søren Riis, *Condorcet domains on at most seven alternatives*, Mathematical Social Sciences 133 (2025) 23–33, doi:10.1016/j.mathsocsci.2024.12.002 (not read; unverified); read in arXiv:2306.15993v5, titled there *Condorcet Domains of Degree at most Seven*, whose numbering is used: §1, pp. 1–2, which credits the characterization by cyclic triples to Ward; §2, Definition 2.1, pp. 3–4; §2.3, pp. 7–8; §4.1, p. 12, which uses Leedham-Green, Markström and Riis for $n = 8$. <https://arxiv.org/abs/2306.15993v5>
- Alexander Karpov, Klas Markström, Søren Riis and Bei Zhou, *Coherent domains and improved lower bounds for the maximum size of Condorcet domains*, Discrete Applied Mathematics 370 (2025) 57–70 (not read; unverified).
- Alexander Karpov, Klas Markström, Søren Riis and Bei Zhou, *Improved lower bounds for the maximum size of Condorcet domains*, arXiv:2601.07336v1 (2026), abstract; §1, p. 2; Table 1; §7, Theorem 1, p. 10; Table 4, p. 11. The paper is an unrefereed preprint. <https://arxiv.org/abs/2601.07336v1>
- Alexander Karpov, Klas Markström, Pavlos Moros, Søren Riis and Bei Zhou, *Spin recurrences and the asymptotic growth of Condorcet domains*, arXiv:2612.32241v1 (2026), abstract. The paper is an unrefereed preprint. <https://arxiv.org/abs/2612.32241v1>
