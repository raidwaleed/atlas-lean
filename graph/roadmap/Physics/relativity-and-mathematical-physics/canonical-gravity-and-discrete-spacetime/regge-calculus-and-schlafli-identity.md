# Regge calculus and the Schläfli identity

On a closed piecewise-flat simplicial manifold of dimension at least three with hinge volumes $A_h$ and deficit angles $\varepsilon_h$, Schläfli's identity $\sum_h A_h\,d\varepsilon_h = 0$ makes the Regge action $S_R = \sum_h A_h\varepsilon_h$, as a function of the edge lengths $\ell_e$, stationary if and only if $\sum_h (\partial A_h/\partial \ell_e)\,\varepsilon_h = 0$ for every edge $e$. The setting and the four parts below make this precise.

**Setting.** Let $n \ge 3$ and let $\mathcal T$ be a finite simplicial complex whose underlying space is a closed (compact, boundaryless) $n$-manifold. An **admissible edge-length assignment** is a function $\ell : \{\text{edges of } \mathcal T\} \to (0, \infty)$ such that for every $n$-simplex $\sigma$ of $\mathcal T$ there is a nondegenerate Euclidean $n$-simplex with those edge lengths. These assignments form an open set $\mathcal L \subseteq (0, \infty)^{E}$, where $E$ is the set of edges. For $\ell \in \mathcal L$, the Cayley–Menger determinant of every nonempty face with $k$ vertices of an $n$-simplex of $\mathcal T$ has the sign $(-1)^k$, and $\ell$ makes $\mathcal T$ a **piecewise-flat (Regge) manifold**: each $n$-simplex carries its Euclidean metric, and the distance of two points is the infimum of the lengths of finite chains of straight segments, each contained in one $n$-simplex (infinite if no chain joins them).

A **hinge** is an $(n-2)$-simplex $h$ of $\mathcal T$; $A_h(\ell)$ is its $(n-2)$-dimensional Euclidean volume. For an $n$-simplex $\sigma \supset h$, $\theta_{h, \sigma}(\ell) \in (0, \pi)$ is the interior dihedral angle of $\sigma$ at $h$, the angle between the two facets of $\sigma$ containing $h$. The **deficit angle** at $h$ is

$$
\varepsilon_h = 2\pi - \sum_{\sigma \supset h} \theta_{h, \sigma} ,
$$

the sum running over the $n$-simplices containing $h$, and the **Regge action** is $S_R(\ell) = \sum_h A_h(\ell)\, \varepsilon_h(\ell)$. The functions $A_h$, $\theta_{h,\sigma}$, $\varepsilon_h$ and $S_R$ are real-analytic on $\mathcal L$.

1. (Schläfli identity for one simplex.) Let the vertices of a nondegenerate $n$-simplex $\sigma(s)$ in $\mathbb R^n$ depend smoothly on a parameter $s$ in an open subset of $\mathbb R$. Then its interior dihedral angles $\theta_h$ are differentiable in $s$, and

    $$
    \sum_{h} A_h\, \frac{d\theta_h}{ds} = 0 ,
    $$

    the sum running over the $\binom{n+1}{2}$ codimension-two faces $h$ of $\sigma(s)$, with $A_h$ the volume of $h$.
2. (Schläfli identity for a Regge manifold.) On $\mathcal L$,

    $$
    \sum_h A_h\, d\varepsilon_h = 0 .
    $$

3. (Regge equations.) On $\mathcal L$ one has $dS_R = \sum_h \varepsilon_h\, dA_h$, so $\ell \in \mathcal L$ is a critical point of $S_R$ if and only if for every edge $e$

    $$
    \sum_h \frac{\partial A_h}{\partial \ell_e}\, \varepsilon_h = 0 ,
    $$

    where only hinges containing $e$ contribute, since $\partial A_h/\partial \ell_e = 0$ for the others. For $n = 4$ and $e \subset h$ one has $\partial A_h/\partial \ell_e = \frac12 \ell_e \cot\theta_{e,h}$, with $\theta_{e,h}$ the angle of the triangle $h$ opposite to $e$.
4. (Flat case.) For $\ell \in \mathcal L$, the deficit angles all vanish if and only if the piecewise-flat metric is locally Euclidean at the relative interior of every hinge, that is, every point in the relative interior of a hinge has an open neighbourhood isometric to an open subset of $\mathbb R^n$. Such $\ell$ solve the Regge equations.

## Remarks

The source's claims beyond the statement above (not read; unverified). Penrose (§33.1) states that on a closed piecewise-flat simplicial manifold with hinge volumes $A_h$ and deficit angles $\varepsilon_h$, Schläfli's identity $\sum_h A_h\,d\varepsilon_h = 0$ makes $S_R = \sum_h A_h\varepsilon_h$ stationary iff $\sum_h (\partial A_h/\partial \ell_e)\,\varepsilon_h = 0$.

Regge calculus is a discretization of the Einstein–Hilbert action concentrating curvature on hinges (Penrose, §33.1 (not read; unverified)); as a candidate fundamental discreteness of spacetime it is not an established physical theory. This is not part of the formal statement.

## Proof sketch

(outline; not compared with the source's proof)

Part 2 follows by summing part 1 over the $n$-simplices of $\mathcal T$, because $d\varepsilon_h = -\sum_{\sigma \supset h} d\theta_{h,\sigma}$. The product rule and part 2 give $dS_R = \sum_h \varepsilon_h\, dA_h$, and evaluating this differential on each edge direction gives the Regge equations.

## Sources

- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, §33.1 (not read; unverified).
