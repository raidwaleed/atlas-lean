# Coulson–Longuet-Higgins alternant polarizability sign theorem

Let $G$ be a finite simple bipartite graph with parts $V_+$, $V_-$, $n\ge2$ vertices and nonsingular adjacency matrix $A$ (no nonbonding orbitals). Put $\varepsilon_r=1$ on $V_+$ and $\varepsilon_r=-1$ on $V_-$. Fix real numbers $\alpha_0$ and $\beta<0$, and for real Coulomb integrals $\alpha=(\alpha_s)$, one for each vertex $s$, consider $H(\alpha)=\operatorname{diag}(\alpha)+\beta A$, a [Hückel matrix](huckel-matrix.md) in which each atom has its own Coulomb integral.

Theorem. The number $n$ is even, and there is $\delta>0$ such that on the set of all $\alpha$ with $|\alpha_s-\alpha_0|<\delta$ for every $s$:

- the $n/2$ lowest eigenvalues of $H(\alpha)$, counted with multiplicity, are strictly smaller than the other $n/2$;
- the charge on atom $r$ when $n$ electrons fill the $n/2$ lowest orbitals, $q_r(\alpha)=2\sum_{j\le n/2}c_{jr}^2$ with real orthonormal eigenvectors $c_j$ of the $n/2$ lowest eigenvalues, does not depend on the choice of the $c_j$ and is an infinitely differentiable function of $\alpha$.

The atom–atom polarizabilities $\pi_{rs}=\partial q_r/\partial\alpha_s$ at the point where every $\alpha_s$ equals $\alpha_0$ satisfy, for all vertices $r$ and $s$,

$$\pi_{rs}=\frac{4\varepsilon_r\varepsilon_s}{\beta}\int_0^\infty\Big(\big(e^{-tA}P_+\big)_{rs}\Big)^2dt,$$

where $P_+$ is the spectral projection of $A$ onto its positive eigenvalues and the integral is finite. Moreover $\pi_{rs}=\pi_{sr}$, $\pi_{rs}\le0$ if $r,s$ lie in the same part, $\pi_{rs}\ge0$ if they lie in different parts, and $\pi_{rr}<0$. Finally $\pi_{rs}=0$ if and only if $(Q_\mu)_{rs}=0$ for every positive eigenvalue $\mu$ of $A$, with $Q_\mu$ the orthogonal projection onto its eigenspace.

## Remarks

The source's claims beyond the statement above. Measured in units of $\beta^{-1}$, that is for $\beta\,\pi_{rs}$, all signs reverse. The alternation of polarizability signs underlies the alternating-polarity rule for substituent effects in alternant hydrocarbons: starting from equal Coulomb integrals, a small increase at one atom moves charge, to first order, away from atoms of its own part and towards atoms of the other part, in the weak sense of the inequalities above. If $r$ and $s$ lie in different connected components, then $\pi_{rs}=0$. The nonsingularity hypothesis excludes degenerate nonbonding levels at the Fermi energy, where $q_r$ may fail to be differentiable.

## Proof sketch

(outline; not compared with the source's proof)

First-order perturbation of the occupied spectral projection gives $\pi_{rs}=4\sum_{j\,\mathrm{occ}}\sum_{k\,\mathrm{empty}}c_{jr}c_{js}c_{kr}c_{ks}/(E_j-E_k)$ with $E=\alpha_0+\lambda\beta$; the occupied orbitals are those with $\lambda>0$ and $E_j-E_k=\beta(\lambda_j-\lambda_k)$. Put $D=\operatorname{diag}(\varepsilon_r)$. By Coulson–Rushbrooke pairing the empty orbitals are $Dc_{j'}$ with eigenvalue $-\lambda_{j'}$, so $\pi_{rs}=\frac{4\varepsilon_r\varepsilon_s}{\beta}\sum_{j,j'\,\mathrm{occ}}\frac{x_jx_{j'}}{\lambda_j+\lambda_{j'}}$ with $x_j=c_{jr}c_{js}$, and $\frac1{\lambda_j+\lambda_{j'}}=\int_0^\infty e^{-t(\lambda_j+\lambda_{j'})}dt$ turns the double sum into $\int_0^\infty(\sum_jx_je^{-t\lambda_j})^2dt=\int_0^\infty((e^{-tA}P_+)_{rs})^2dt\ge0$. It vanishes if and only if the exponential sum vanishes identically, that is, if and only if $(Q_\mu)_{rs}=0$ for each positive eigenvalue $\mu$; for $r=s$ the diagonal entries $(Q_\mu)_{rr}$ sum to $\tfrac12$ by uniform charge, so some is positive.

The proof uses [Hückel matrix of a graph](huckel-matrix.md) and [Coulson–Rushbrooke pairing theorem for alternant hydrocarbons](coulson-rushbrooke-pairing-theorem.md).

## Sources

- Charles Alfred Coulson and Hugh Christopher Longuet-Higgins, *The electronic structure of conjugated systems I. General theory*, Proceedings of the Royal Society of London. Series A. Mathematical and Physical Sciences 191(1024) (1947) 39–60. <https://doi.org/10.1098/rspa.1947.0102>
