# Image-finite observation relation

Let $P$ be a set of processes and $(R_i)_{i \in I}$ a family of binary relations on $P$, the observation relations; $(p, p') \in R_i$ is an $i$-experiment on $p$. Let $i \in I$. The relation $R_i$ is *image-finite* if the set $\{ p' \mid (p, p') \in R_i \}$ is finite for every $p \in P$.

See [Observational equivalence by stratification](observational-equivalence-by-stratification.md) for the equivalence that the observation relations define.

## Sources

- Matthew Hennessy and Robin Milner, "Algebraic Laws for Nondeterminism and Concurrency", *Journal of the ACM* 32(1):137–161, 1985, <https://www.scss.tcd.ie/matthew.hennessy/pubs/old/HMjacm85.pdf>, §2.1, p. 139: the definition of image-finiteness.
- The CSLib contributors, *cslib* at revision `22b39634`: [`LTS.ImageFinite`](https://github.com/leanprover/cslib/blob/22b39634cb3dc80d829683ad1f65c5680b722309/Cslib/Foundations/Semantics/LTS/Basic.lean#L326-L327). At this revision, for the labelled transition system $L$ with `L.Tr p i p'` exactly when $(p,p') \in R_i$, `L.ImageFinite` means that every $R_i$ is image-finite.
