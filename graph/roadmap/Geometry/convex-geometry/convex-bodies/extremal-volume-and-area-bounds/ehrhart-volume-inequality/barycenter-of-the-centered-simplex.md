# Barycenter of the centered simplex, as a statement

This is the statement that for every natural dimension $n$, the barycenter of $K_n$, the Lebesgue set average $V(K_n)^{-1}\int_{K_n} x\,dx$ of the identity, where $V$ is the real Lebesgue volume with the unit cube of volume one, is zero. This includes the zero-dimensional singleton; the claim does not require $n>0$.

## Depends on

- [The centered dilation of the standard simplex](centered-simplex.md)

## Proof depends on

- [Membership in the centered simplex](mem-centered-simplex-iff.md)
- [Compactness of the centered simplex](is-compact-centered-simplex.md)
- [Coordinate formula for the barycenter](set-average-id-apply.md)

## Sources

- For $n>0$: I. Aliev and M. Henk, [*Minkowski’s successive minima in convex and discrete geometry*](https://arxiv.org/pdf/2304.00120v3), *Communications in Mathematics* 31 (2023), no. 2, 35–59. See §1, p. 35 for Lebesgue volume, §2, p. 37 for the centroid, and §3, (7), p. 40 for the simplex $T_n$ denoted here by $K_n$. Immediately below (14) in §4, p. 43, the authors give $T_n$ as an example of a simplex with centroid zero.
- For $n=0$: Mathlib, [`Fin.isEmpty`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/IsEmpty/Defs.lean#L42-L43) and [`IsEmpty.congr_fun`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/IsEmpty/Defs.lean#L125-L139), with the set average and the zero vector as the two functions on the empty index set.
- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 8 (not read; unverified) (an unrefereed preprint).
- One of the sources given here is OpenAI's published material, which we have not read, so we have not checked the statement against it.
