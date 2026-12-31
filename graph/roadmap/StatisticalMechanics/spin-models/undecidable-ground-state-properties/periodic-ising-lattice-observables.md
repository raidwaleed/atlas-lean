# Periodic Ising lattices with a prescribed edge

Spins in $\{0,1\}$ sit at the sites of the half-plane $\mathbb Z\times\mathbb N$, where $\mathbb N=\{0,1,2,\ldots\}$; the row $\mathbb Z\times\{0\}$ is called the edge. A periodic Ising lattice with a prescribed edge is given by

- an integer $K\ge2$ and the block $B=\{0,\ldots,K-1\}^2$;
- integers $c_{\mathbf x,\mathbf y}$ for $\mathbf x,\mathbf y\in B$, the couplings, with $c_{\mathbf x,\mathbf y}=0$ unless $|\mathbf x-\mathbf y|_1=1$, and integers $M_{\mathbf x}$ for $\mathbf x\in B$, the fields;
- an edge configuration $e:\mathbb Z\to\{0,1\}$ that is eventually periodic on both sides: there are an integer $p\ge1$ and an integer $n_0$ with $e(n+p)=e(n)$ and $e(-n-p)=e(-n)$ for every $n\ge n_0$.

The block Hamiltonian of a configuration $\sigma:B\to\{0,1\}$ of the block is

$$
H_K(\sigma)=\sum_{\mathbf x,\mathbf y\in B}c_{\mathbf x,\mathbf y}\,\sigma_{\mathbf x}\sigma_{\mathbf y}+\sum_{\mathbf x\in B}M_{\mathbf x}\,\sigma_{\mathbf x},
$$

where the first sum runs over ordered pairs. For $i\in\mathbb Z$ and $j\in\mathbb N$ the copy $C_{i,j}$ of the block puts the block site $(a_1,a_2)$ at the site $((K-1)i+a_1,(K-1)j+a_2)$, so that adjacent copies share a row or a column. For $s:\mathbb Z\times\mathbb N\to\{0,1\}$ and a copy $C$ let $s|_C$ be the configuration of the block that $s$ gives on $C$.

A configuration $s:\mathbb Z\times\mathbb N\to\{0,1\}$ is called a ground state when $s(n,0)=e(n)$ for every $n\in\mathbb Z$ and, for every configuration $s'$ with $s'(n,0)=e(n)$ for every $n\in\mathbb Z$ that differs from $s$ at finitely many sites,

$$
\sum_{C}\big(H_K(s'|_C)-H_K(s|_C)\big)\ge0,
$$

where the sum runs over the finitely many copies $C$ that contain a changed site. For a real number $m$, a ground state $s$ is said to have magnetization $m$ when its density of $1$-spins is $m$, that is,

$$
\lim_{n\to\infty}\frac{\#\{\mathbf x\in[-n,n]\times[0,n]:s_{\mathbf x}=1\}}{(2n+1)(n+1)}=m.
$$

See [Simultaneous block minimizers of a periodic Ising lattice](simultaneous-block-minimizers.md) for the configurations that agree with the edge and minimize the energy of every copy, and [Decision problems for macroscopic observables of periodic Ising ground states](undecidability-of-ground-state-observables.md) for decision problems about the magnetization and the choices that they need.

## Remarks

The energy of the infinite lattice is a sum of infinitely many block energies and need not converge, so ground states are defined through changes at finitely many sites. This is not part of the definition.

Ground states and their magnetizations need not be unique. For $H_K=0$ and the all-zero edge, the all-zero configuration and the configuration equal to $1$ everywhere above the edge are both ground states, with magnetizations $0$ and $1$. This is not part of the definition.

## Sources

- Mile Gu, Christian Weedbrook, Álvaro Perales and Michael A. Nielsen, "More really is different", *Physica D: Nonlinear Phenomena* 238(9–10), 2009, pp. 835–839, doi:[10.1016/j.physd.2008.12.016](https://doi.org/10.1016/j.physd.2008.12.016), with an erratum in *Physica D* 239(6), 2010, p. 340, doi:[10.1016/j.physd.2009.12.001](https://doi.org/10.1016/j.physd.2009.12.001) (not read); read in the author version arXiv:0809.0151v1, <https://arxiv.org/abs/0809.0151v1>: the sections "Reductionism and the Periodic Ising Lattice", "The Approach", "The Cellular Automata Encoding" and "Undecidable Macroscopic Observables", Appendix A ("Universality of Ising blocks"), and the "Discussion and Conclusion".
