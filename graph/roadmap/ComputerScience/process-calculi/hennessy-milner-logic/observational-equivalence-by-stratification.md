# Observational equivalence by stratification

Let $P$ be a set of processes and $(R_i)_{i \in I}$ a family of binary relations on $P$, the observation relations; $(p, p') \in R_i$ is an $i$-experiment on $p$. Let $(\sim_n)_{n \in \mathbb{N}}$ be the [approximants of observational equivalence](approximants-of-observational-equivalence.md) for this family. Processes $p$ and $q$ are *observationally equivalent*, $p \sim q$, if $p \sim_n q$ for every $n \in \mathbb{N}$; that is, $\sim = \bigcap_{n \in \mathbb{N}} \sim_n$. No finiteness condition is put on the relations $R_i$.

See [Image-finite observation relation](image-finite-observation-relation.md) for the definition of an image-finite relation.

## Sources

- Matthew Hennessy and Robin Milner, "Algebraic Laws for Nondeterminism and Concurrency", *Journal of the ACM* 32(1):137–161, 1985, <https://www.scss.tcd.ie/matthew.hennessy/pubs/old/HMjacm85.pdf>, §2.1, p. 139: the relations $\sim_n$.
- The CSLib contributors, *cslib* at revision `22b39634`: [`BisimilarityApprox.natCast_eq_iterate` and `BisimilarityApprox.omega_iff`](https://github.com/leanprover/cslib/blob/22b39634cb3dc80d829683ad1f65c5680b722309/Cslib/Foundations/Semantics/LTS/Bisimulation.lean#L436-L447). At this revision, for the labelled transition system $L$ with `L.Tr p i p'` exactly when $(p,p') \in R_i$, `HomBisimilarityApprox L n` at each natural number $n$ is $\sim_n$, and `BisimilarityApprox.omega_iff`, applied with $L$ on both sides, says that `HomBisimilarityApprox L` at $\omega$ is membership at every natural-number depth, which identifies the $\omega$ stratum with $\sim$ without assuming image-finiteness.
