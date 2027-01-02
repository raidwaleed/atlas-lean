# Single-program fractions bound but do not fix the fraction of three-signal dendritic cells

**Setting.** Let $U$ be a nonempty finite set of measured dendritic cells. Each cell $u\in U$ carries a vector $(x_1(u),x_2(u),x_3(u))$ of three real readouts, one each for the antigenic, co-stimulatory and migratory programs, and each readout $k$ has a threshold $\theta_k$. Let

$$
S_k=\{u\in U: x_k(u)\ge\theta_k\}\quad(k=1,2,3)
$$

be the cells positive for program $k$, and let $T=S_1\cap S_2\cap S_3$ be the three-signal cells, those positive for all three programs at once. Write $s_k=|S_k|/|U|$ and $t=|T|/|U|$ for the [densities](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/density-in-a-finite-ambient-type/density-in-a-finite-ambient-type.md) of these sets in $U$, taken as rational numbers, where $|\cdot|$ is the [cardinality of a finite set](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md).

**Statement.**

1. $t\le\min(s_1,s_2,s_3)$.
2. $t\ge s_1+s_2+s_3-2$, so $t\ge\max(0,\,s_1+s_2+s_3-2)$.
3. The three single-program fractions do not determine $t$. Take $U=\{u_1,u_2\}$, all three thresholds equal to $1$, and readouts in $\{0,1\}$. If every readout is $1$ at $u_1$ and $0$ at $u_2$, then $s_1=s_2=s_3=t=1/2$. If $x_1$ and $x_2$ are $1$ at $u_1$ and $0$ at $u_2$, while $x_3$ is $0$ at $u_1$ and $1$ at $u_2$, then $s_1=s_2=s_3=1/2$ and $t=0$. The first case attains the upper bound of item 1, and the second the lower bound $\max(0,\,s_1+s_2+s_3-2)=0$ of item 2.

Items 1 and 2 hold for any three subsets $S_1,S_2,S_3$ of $U$; the readouts and thresholds only say how the subsets arise from measurement, and which readout and threshold define each program is a choice the setting leaves open.

## Expansion

A good expansion states separately:

- the lower bound $|A\cap B|\ge|A|+|B|-|U|$ for two subsets $A$ and $B$ of $U$, and its use twice for item 2;
- the two examples, which attain the bounds of items 1 and 2;
- the statement for three subsets of a finite set in Lean;
- how the study defines the readouts and thresholds of the three programs, from its full text, which has not been read.

## Depends on

- [Density in a finite ambient type](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/density-in-a-finite-ambient-type/density-in-a-finite-ambient-type.md) for $s_k$ and $t$.
- [Cardinality of a finite set](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md) for $|S_k|$, $|T|$ and $|U|$.

## Proof depends on

- [Cardinality of finite sets is monotone under inclusion](../../../bioinformatics/networks-gene-sets-and-microbial-communities/functional-scores-enrichment-and-networks/class-pair-count-le-saturated.md) for item 1, and for $|S_1\cup S_2|\le|U|$ and $|(S_1\cap S_2)\cup S_3|\le|U|$ in item 2.
- [Inclusion-exclusion for two finite sets](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card-union-add-card-inter.md) for item 2.

## Sources

- The three programs and the term three-signal dendritic cells come from the abstract of T. He et al., "Nanoconjugate Strategy Integrating Immunogenic Cell Death Induction and Innate Immune Activation for Potent Anti-Cancer Immunity", *Advanced Materials* (2026), article e74918, DOI 10.1002/adma.74918, read through PubMed record 42809051, https://pubmed.ncbi.nlm.nih.gov/42809051/. The representation of a cell by thresholded readouts and the statement are derived here; no external result about dendritic cells is assumed.
