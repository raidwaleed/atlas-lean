# Work bound for the reconciliation table

Let $S$ be a finite rooted binary species tree and $G$ a finite rooted binary gene tree, every vertex having no child or exactly two, with a labelling of the leaves of $G$ by leaves of $S$. Let $|S|$ and $|G|$ be their numbers of vertices and $|L(G)|$ the number of leaves of $G$. The table of [Poisson maximum likelihood reconciliation](poisson-maximum-likelihood-reconciliation.md) has the entries $M(s,\kappa)$ for the vertices $s$ of $S$ and $0\le\kappa\le|L(G)|-1$. Count one unit of work for an entry at a leaf $s$. For an entry at an internal vertex $s$, count one unit for each triplet $\langle\sigma,\kappa_1,\kappa_2\rangle$ of integers between $0$ and $\kappa$, that is, $(\kappa+1)^3$ units. Then the whole table takes at most

$$
|S|\,|G|^4
$$

units of work.

## Remarks

This is a bound for the running time, up to a constant factor, when the entries are computed from the leaves of $S$ to the root and each arithmetic operation, each comparison and each lookup of an earlier entry, of a branch weight $p(s,d)$ and of the acceptability of a triplet takes constant time. The time to decide which triplets are acceptable is not counted. This is not part of the formal statement.

## Proof sketch

(derived here from the prerequisites; not the source's proof)

Each entry takes at most $|L(G)|^3$ units, because $\kappa+1\le|L(G)|$. There are $|S|\,|L(G)|$ entries, and $|L(G)|\le|G|$.

## Sources

- P. Górecki, G. J. Burleigh, O. Eulenstein, "Maximum likelihood models and algorithms for gene tree evolution with duplications and losses", BMC Bioinformatics 12 (Suppl 1): S15 (2011), Algorithm DP1 (Eq 2) and Lemmas 1–2, <https://doi.org/10.1186/1471-2105-12-s1-s15>, PMCID PMC3044269 (not read; unverified).
