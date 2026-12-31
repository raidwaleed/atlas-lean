# Approximants of observational equivalence

Let $P$ be a set of processes and $(R_i)_{i \in I}$ a family of binary relations on $P$, the observation relations; $(p, p') \in R_i$ is an $i$-experiment on $p$. For a relation $S \subseteq P \times P$, let $E(S)$ be the relation on $P$ that holds of $(p, q)$ when for every $i \in I$:

1. for every $p'$ with $(p, p') \in R_i$ there is a $q'$ with $(q, q') \in R_i$ and $(p', q') \in S$;
2. for every $q'$ with $(q, q') \in R_i$ there is a $p'$ with $(p, p') \in R_i$ and $(p', q') \in S$.

The *approximants of observational equivalence* are the relations $\sim_n = E^n(P \times P)$ for $n \in \mathbb{N}$. That is, $\sim_0 = P \times P$ and $\sim_{n+1} = E(\sim_n)$.

See [Observational equivalence by stratification](observational-equivalence-by-stratification.md) for the intersection of the relations $\sim_n$.

## Sources

- Matthew Hennessy and Robin Milner, "Algebraic Laws for Nondeterminism and Concurrency", *Journal of the ACM* 32(1):137–161, 1985, <https://www.scss.tcd.ie/matthew.hennessy/pubs/old/HMjacm85.pdf>, §2.1, p. 139: the relations $\sim_n$ and the map $E$.
- The CSLib contributors, *cslib* at revision `22b39634`: [`bisimulationStep`](https://github.com/leanprover/cslib/blob/22b39634cb3dc80d829683ad1f65c5680b722309/Cslib/Foundations/Semantics/LTS/Bisimulation.lean#L298-L306) and [`BisimilarityApprox.natCast_eq_iterate`](https://github.com/leanprover/cslib/blob/22b39634cb3dc80d829683ad1f65c5680b722309/Cslib/Foundations/Semantics/LTS/Bisimulation.lean#L436-L447). At this revision, for the labelled transition system $L$ with `L.Tr p i p'` exactly when $(p,p') \in R_i$, `bisimulationStep L L` is $E$ and `HomBisimilarityApprox L n` at each natural number $n$ is $E^n(P \times P)$.
