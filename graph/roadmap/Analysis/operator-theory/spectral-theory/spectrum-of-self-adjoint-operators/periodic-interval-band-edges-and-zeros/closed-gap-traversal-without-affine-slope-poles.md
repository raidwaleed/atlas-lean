# Closed-gap traversal without affine slope poles

For the [regular real periodic equation](endpoint-conditions-over-one-coefficient-period.md)
$-(pu')'+qu=Eru$ on $[0,\ell]$, impose $u\cos\alpha-pu'\sin\alpha=0$ separately at both ends.
Use the [increasing eigenvalue list](one-period-projective-angle-selects-the-separated-index.md)
$\lambda_j(\alpha)$ starting at $j=0$ for $0 < \alpha < \pi$ and at $j=1$ for the Dirichlet
angle $\alpha=0$. Write $E_0 < E_1\le E_2 < E_3\le E_4 < \cdots$ for the
[ordered periodic and antiperiodic edges](ordering-of-the-two-spectra-and-the-closed-bands.md),
counting a double eigenvalue twice.

The range of each branch is one whole closed gap:

$$
\{\lambda_0(\alpha):0 < \alpha < \pi\}=(-\infty,E_0],
$$

$$
\{\lambda_j(\alpha):0\le\alpha < \pi\}=[E_{2j-1},E_{2j}]\qquad(j\ge 1).
$$

If the two edges coincide, the branch is constant at their common value for every angle.
The vertical line of states with $u=0$ is represented by $\alpha=0$ in the branches $j\ge 1$.
The range statements do not assign a unique angle to an energy in an open gap.

## Depends on

- [Coupled and equal-angle separated conditions over one period](endpoint-conditions-over-one-coefficient-period.md)
- [One-period projective angle selects the separated index](one-period-projective-angle-selects-the-separated-index.md), for the continuous branches and their indexing
- [Alternating pairs of periodic and antiperiodic edges order the closed bands](ordering-of-the-two-spectra-and-the-closed-bands.md)

## Proof depends on

- [The one-period spectra are discrete and selected by the two half-trace levels](periodic-and-antiperiodic-spectra-by-the-half-trace.md), for the full set of energies at either level and the multiplicity test
- [Eigenspace of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md), for real invariant lines of the period matrix; in a gap the two multiplier lines describe the slopes of the common boundary lines, including the vertical slope in projective coordinates
- [Liouville's formula for the principal matrix solution](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/fundamental-matrix-liouville-det.md)
- [Characteristic roots of a real two-by-two matrix](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/mem-spectrum-iff-is-char-root.md)
- [Generalized tube lemma](../../../../../Topology/compactness/generalized-tube-lemma.md), for local constancy of the index over a compact period of angles
- [Intermediate value theorem](../../../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md), for connected branch ranges

## Expansion

Compare the projective description with the two Weyl slopes, their possible poles, opposite
monotonicities and endpoint limits on each gap.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*][teschlODEpreliminary], author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §5.6, Theorem 5.36 and proof, pp. 181–182 (not read; unverified), for the gap ranges, and Lemmas 5.34–5.35 (not read; unverified), with (5.131)–(5.134), pp. 180–181 (not read; unverified), for the slope comparison.
- The traversal by projective return indices is derived here.

[teschlODEpreliminary]: https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf
