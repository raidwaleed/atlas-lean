# Arnold–Féjoz–Chierchia–Pinzari planetary KAM stability

For a planetary system with sufficiently small planetary masses, a set of initial conditions of positive measure near circular, coplanar Keplerian motions lies on invariant tori carrying quasi-periodic motions; on these tori eccentricities, inclinations and semi-major axes stay close to their initial values forever. Arnold proved this for the planar three-body problem and announced the general case, which Féjoz proved following Herman; Chierchia and Pinzari gave an independent proof using symplectic reduction.

Setting: the Newtonian $(1+n)$-body problem in $\mathbb{R}^3$ with a star of mass $m_0 = 1$ and $n \ge 2$ planets of masses $\varepsilon m_1,\dots,\varepsilon m_n$, $m_i>0$, after reduction by translations; Hamiltonian $H_\varepsilon = H_{\rm Kep} + \varepsilon H_{\rm pert}$ in heliocentric variables, with $3n$ degrees of freedom; a compact domain $\mathcal{A}$, with nonempty interior, of semi-major axes $0 < a_1 < \cdots < a_n$; the region $\mathcal{P}(\mathcal{A},\eta)$ of phase space with semi-major axes in $\mathcal{A}$ and eccentricities and mutual inclinations less than $\eta$.

**Theorem (Arnold 1963; Féjoz 2004; Chierchia–Pinzari 2011).** There exist $\eta_0>0$ and, for each $0< \eta< \eta_0$, a number $\varepsilon_0(\eta)>0$ such that for $0< \varepsilon< \varepsilon_0(\eta)$ the region $\mathcal{P}(\mathcal{A},\eta)$ contains a set of positive Lebesgue measure consisting of $(3n-1)$-dimensional invariant tori of $H_\varepsilon$ carrying quasi-periodic motions with Diophantine frequencies. For well-separated semi-major axes, if $\varepsilon$ is small enough in terms of $\eta$, the initial points of $\mathcal{P}(\mathcal{A},\eta)$ that lie on such tori have relative measure at least $1 - C\sqrt{\eta}$ in $\mathcal{P}(\mathcal{A},\eta)$, with $C$ independent of $\eta$ and $\varepsilon$; so this fraction tends to $1$ as $\eta \to 0$ with such $\varepsilon$. Here the tori may leave $\mathcal{P}(\mathcal{A},\eta)$ and range in a larger neighbourhood of size $O(\eta)$: the planets exchange eccentricity, so the bound $\eta$ on each single eccentricity is not preserved, and the tori contained in $\mathcal{P}(\mathcal{A},\eta)$ miss a fixed fraction of it. The estimate follows from Theorem 11.2 of Chierchia and Pinzari, which treats each direction of the total angular momentum separately, with the smallness condition (11.1) and the estimate (11.2). Their secular variables range over a ball; apply the theorem in a ball that contains $\mathcal{P}(\mathcal{A},\eta)$ and has comparable volume, and compare the excluded volume with that of $\mathcal{P}(\mathcal{A},\eta)$. On these tori the semi-major axes, eccentricities and mutual inclinations remain close to their initial values for all time.

## Depends on

- [KAM invariant curves](../../../../Dynamics/smooth-dynamics/kolmogorov-arnold-moser-theorem/kam-invariant-curve.md)
- [Liouville's theorem for Hamiltonian flows](../../hamiltonian-and-lagrangian-mechanics/liouville-theorem-for-hamiltonian-flows.md)
- [Solutions of the Newtonian N-body problem](../../../../Analysis/ordinary-differential-equations/hyperbolic-motions-in-the-n-body-problem/is-nbody-solution.md)

## Proof depends on

- [KAM invariant curves](../../../../Dynamics/smooth-dynamics/kolmogorov-arnold-moser-theorem/kam-invariant-curve.md)

## Expansion

1. Write the planetary Hamiltonian in heliocentric (or Jacobi) coordinates and introduce Delaunay and Poincaré action-angle variables for the Keplerian part.
2. Average over the fast mean anomalies to obtain the secular Hamiltonian, and compute its Birkhoff normal form at the circular coplanar equilibrium.
3. Identify the proper degeneracy of the Keplerian part and the secular degeneracies caused by rotational symmetry, and remove the latter by symplectic reduction (Chierchia–Pinzari variables) or by Herman's KAM theorem with frequency shift (Féjoz).
4. Prove nondegeneracy (torsion) of the reduced secular normal form.
5. Apply a properly degenerate KAM theorem to obtain the invariant tori and estimate their measure.

## Sources

- V. I. Arnold, "Small denominators and problems of stability of motion in classical and celestial mechanics", Russian Mathematical Surveys 18:6 (1963), 85–191.
- J. Féjoz, "Démonstration du 'théorème d'Arnold' sur la stabilité du système planétaire (d'après Herman)", Ergodic Theory and Dynamical Systems 24 (2004), 1521–1582, doi:10.1017/S0143385704000410.
- L. Chierchia and G. Pinzari, "The planetary N-body problem: symplectic foliation, reductions and invariant tori", Inventiones Mathematicae 186 (2011), 1–77, doi:10.1007/s00222-011-0313-z.
