# Moran process on two dispersal graphs

Let $G_A$ and $G_B$ be two connected undirected simple graphs on the same finite set $V$ of $N$ sites, each site holding one individual of type $A$ (mutant) or $B$ (resident), and let $r_A$ and $r_B$ be real numbers, the reproductive rates of the two types. For $X \in \{A, B\}$ the dispersal matrix of type $X$ is $m^X_{ij} = 1/\deg_{G_X}(i)$ if $i$ and $j$ are adjacent in $G_X$, and $m^X_{ij} = 0$ otherwise. The case $N = 1$ is an exception: the only site $i$ has no neighbour, and $m^X_{ii} = 1$.

A state is the set $S \subseteq V$ of the sites that hold a mutant. For positive rates, in each step one individual is chosen to reproduce with probability proportional to its rate; if it has type $X$ and sits at $i$, its offspring replaces the individual at $j$ with probability $m^X_{ij}$. Mutant offspring therefore move along $G_A$ and resident offspring along $G_B$. For all real rates, let $r_S(i) = r_A$ and $m^S_{ij} = m^A_{ij}$ for $i \in S$, and $r_S(i) = r_B$ and $m^S_{ij} = m^B_{ij}$ for $i \notin S$. The **Moran process on two dispersal graphs** is given by the matrix

$$P(S, T) = \sum_{(i, j)} \frac{r_S(i)}{\sum_{l \in V} r_S(l)}\, m^S_{ij},$$

where the sum runs over the pairs $(i, j) \in V \times V$ for which $T = S \cup \{j\}$ if $i \in S$, and $T = S \setminus \{j\}$ if $i \notin S$. A quotient with denominator $0$ is read as $0$, so that the formula is defined for all real rates.

See [Neutral fixation probability on two dispersal graphs](neutral-fixation-probability-on-two-dispersal-graphs.md) for the probability that a single mutant takes over when the two types have a common positive rate.

## Remarks

If $r_A$ and $r_B$ are positive, $P$ is the transition matrix of a Markov chain, and the states $\varnothing$ (all residents) and $V$ (all mutants) are absorbing.

## Sources

- J. Tkadlec, K. Kaveh, K. Chatterjee, M. A. Nowak, "Evolutionary dynamics of mutants that modify population structure", Journal of the Royal Society Interface (2023), <https://doi.org/10.1098/rsif.2023.0355> (PMC10684346).
