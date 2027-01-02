# Hückel orbital energies of linear and cyclic polyenes

Let $\alpha$ and $\beta$ be real numbers. In the Hückel model with these parameters, the orbital energies of a conjugated carbon skeleton $G$, a finite simple graph with adjacency matrix $A(G)$, are the eigenvalues of its [Hückel matrix](../../quantum-chemistry-and-spectroscopy/variational-method-perturbation-theory-and-h-cke/huckel-matrix.md) $\alpha I + \beta A(G)$.

- **Linear polyene.** Let $n \ge 1$, and let $G$ be the path with $n$ vertices. The orbital energies, counted with multiplicity, are

    $$\alpha + 2\beta \cos\frac{k\pi}{n+1}, \qquad k = 1, 2, \dots, n.$$

- **Cyclic polyene.** Let $N \ge 3$, and let $G$ be the cycle with $N$ vertices. The orbital energies, counted with multiplicity, are

    $$\alpha + 2\beta \cos\frac{2\pi k}{N}, \qquad k = 0, 1, \dots, N-1.$$

Hence, if $\beta \ne 0$, all orbital energies of the linear polyene are simple. For the cyclic polyene with $\beta \ne 0$, the energy $\alpha + 2\beta$ is simple, the energy $\alpha - 2\beta$ occurs exactly when $N$ is even and is then simple, and every other orbital energy has multiplicity two.

## Remarks

For rings with $\beta < 0$, [Heilbronner's Möbius–Hückel $4m$ aromaticity theorem](../../quantum-chemistry-and-spectroscopy/variational-method-perturbation-theory-and-h-cke/heilbronner-mobius-huckel-aromaticity-theorem.md) uses the same list of energies to decide which numbers of electrons give a closed shell.

## Expansion

For the path with vertices $1, \dots, n$, the vector with entries $\sin\frac{k\pi j}{n+1}$ is an eigenvector of the adjacency matrix for the eigenvalue $2\cos\frac{k\pi}{n+1}$, and these $n$ numbers are distinct, so they are all the eigenvalues. For the cycle with vertices $0, \dots, N-1$, put $\omega = e^{2\pi i/N}$. The vectors with entries $\omega^{kj}$, for $k = 0, \dots, N-1$, are pairwise orthogonal and nonzero, so they form a basis of $\mathbb{C}^N$, and they are eigenvectors of the adjacency matrix for the eigenvalues $\omega^k + \omega^{-k} = 2\cos\frac{2\pi k}{N}$. The multiplicities follow because, for $0 \le k, l \le N-1$, the cosines for $k$ and $l$ agree exactly when $l = k$ or $k + l = N$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Gutman and Polansky's book for the Hückel energy levels of linear and cyclic polyenes, compare the statement with it and give the place.

## Depends on

- [Hückel matrix of a graph](../../quantum-chemistry-and-spectroscopy/variational-method-perturbation-theory-and-h-cke/huckel-matrix.md)

## Proof depends on

- [Hückel eigenvectors of a path graph](../../quantum-chemistry-and-spectroscopy/variational-method-perturbation-theory-and-h-cke/huckel-path-eigenvector.md)
- [Path sine modes are nonzero](../../quantum-chemistry-and-spectroscopy/variational-method-perturbation-theory-and-h-cke/huckel-path-sine-mode-ne-zero.md)
- [Hückel path eigenvalues are distinct](../../quantum-chemistry-and-spectroscopy/variational-method-perturbation-theory-and-h-cke/huckel-path-eigenvalues-distinct.md)

## Sources

- Ivan Gutman and Oskar E. Polansky, *Mathematical Concepts in Organic Chemistry*, Springer, 1986, <https://doi.org/10.1007/978-3-642-70982-1> (not read; unverified).
- A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012, for the spectra of paths and cycles (not read; unverified).
