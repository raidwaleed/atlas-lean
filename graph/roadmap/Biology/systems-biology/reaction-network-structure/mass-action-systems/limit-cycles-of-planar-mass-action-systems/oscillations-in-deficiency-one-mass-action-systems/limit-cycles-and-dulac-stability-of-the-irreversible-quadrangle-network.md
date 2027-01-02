# Limit cycles and Dulac stability of the irreversible quadrangle network

**Setting.** A planar mass-action system has two species $X, Y$, finitely many distinct complexes $(a_i, b_i) \in \mathbb{R}^2$ (meaning $a_i X + b_i Y$), reactions $(i,j)$ with $i \ne j$ and rate constants $\kappa_{ij} > 0$, and dynamics

$$\dot x = \sum_{(i,j)} (a_j - a_i)\,\kappa_{ij}\,x^{a_i}y^{b_i}, \qquad \dot y = \sum_{(i,j)} (b_j - b_i)\,\kappa_{ij}\,x^{a_i}y^{b_i}$$

on the open positive quadrant, with reaction vectors spanning $\mathbb{R}^2$. The **deficiency** is $\delta = m - \ell - s$ (complexes minus linkage classes minus rank). For $\delta = 0$ there are no positive periodic orbits and, under [weak reversibility](../../../../../../Dynamics/smooth-dynamics/reaction-networks-with-real-exponents/is-weakly-reversible.md), the positive equilibrium is globally asymptotically stable.

The **irreversible quadrangle** is the cycle $(a_1,b_1) \to (a_2,b_2) \to (a_3,b_3) \to (a_4,b_4) \to (a_1,b_1)$ through four distinct, non-collinear complexes; it is weakly reversible with $\delta = 4 - 1 - 2 = 1$.

A periodic orbit is nonconstant. A limit cycle is a periodic orbit isolated among periodic orbits, counted by its image. Stability of a cycle means Lyapunov stability of that image. A repelling equilibrium is locally asymptotically stable in reversed time.

**Theorem.**

1. For all rate constants the quadrangle system is permanent: positive solutions exist for all forward times and eventually stay in a common compact subset of the open quadrant. It has a unique positive equilibrium, at which the Jacobian has positive determinant. The equilibrium is asymptotically stable when the trace is negative and repelling when the trace is positive. At zero trace the Jacobian has purely imaginary eigenvalues.
2. Rate constants can produce oscillations: for complexes $(0,1), (1,0), (1,2), (0,3)$ the equilibrium is repelling and surrounded by a stable limit cycle for suitable $\kappa$ (Section 3.1); for $(0,1), (0,0), (1,2), (1,5)$ there are rate constants with at least three limit cycles.
3. (Global stability.) Let $a_i = \min_k a_k$ and $b_j = \min_k b_k$ (indices mod 4). If neither $a_i < a_{i+3} < a_{i+1} < a_{i+2}$ nor $b_j < b_{j+3} < b_{j+1} < b_{j+2}$ holds, there is no periodic orbit and the unique positive equilibrium is globally asymptotically stable for every choice of rate constants.

## Proof sketch

The deficiency-one theorem gives uniqueness and nondegeneracy of the equilibrium; permanence of weakly reversible planar systems and the index $+1$ of the equilibrium force the determinant to be positive, so a nonzero trace decides local stability. Three limit cycles arise by rescaling the equilibrium to $(1,1)$, tuning one parameter to make the trace vanish, and computing focal (Lyapunov) values: where the first focal value $L_1$ changes sign with positive second focal value $L_2$, successive perturbations create two small cycles inside the large stable cycle given by permanence and the Poincaré–Bendixson theorem around the repelling equilibrium. For item 3, write $(f,g)=(\dot x,\dot y)$ for the vector field and $\kappa_i$ for the rate of reaction $i\to i+1$ (indices modulo four). For real $\alpha,\beta$ the Dulac function $h = x^{-\alpha}y^{-\beta}$ gives

$$\frac{\operatorname{div}(hf, hg)}{h} = \sum_{i=1}^4 (\alpha - a_i)(a_i - a_{i+1})\kappa_i x^{a_i - 1}y^{b_i} + \sum_{i=1}^4 (\beta - b_i)(b_i - b_{i+1})\kappa_i x^{a_i}y^{b_i - 1}.$$

and the ordering conditions are exactly those under which $\alpha, \beta$ can be chosen to make every coefficient nonpositive and some negative. Irreversible chains of three reactions, which are still covered by the deficiency-one theorem, can have three limit cycles around an unstable equilibrium (Proposition 3, Corollary 1), reversible centers (Proposition 4) and, for suitable exponents, a bounded region of closed orbits enclosed by a homoclinic orbit (Proposition 5). Three separate irreversible reactions typically have deficiency one but are not covered by the deficiency-one theorem; they can have reversible centers (Proposition 6) and Liénard centers (Proposition 7), while four limit cycles there are only conjectured, on numerical evidence about the focal values (Section 5.1).

## Remarks

The source's claims beyond the statement above.

Irreversible chains of three reactions, which are still covered by the deficiency-one theorem, can have three limit cycles around an unstable equilibrium (Proposition 3, Corollary 1), reversible centers (Proposition 4) and, for suitable exponents, a bounded region of closed orbits enclosed by a homoclinic orbit (Proposition 5). Three separate irreversible reactions typically have deficiency one but are not covered by the deficiency-one theorem; they can have reversible centers (Proposition 6) and Liénard centers (Proposition 7), while four limit cycles there are only conjectured, on numerical evidence about the focal values (Section 5.1).

## Informally uses

- [Poincaré–Bendixson theorem](../../../../../../Dynamics/low-dimensional-dynamics/poincar-bendixson-theorem/poincare-bendixson.md)

## Sources

- B. Boros, J. Hofbauer, "Oscillations in planar deficiency-one mass-action systems", Journal of Dynamics and Differential Equations (2024), Section 2 (Definitions 1–4, Theorems 1–3), Section 3 (quadrangle: Sections 3.1–3.3, Proposition 1) and Sections 4–5 (Propositions 2–7, Corollary 1), <https://doi.org/10.1007/s10884-021-10051-z>, PMCID PMC10901957.
