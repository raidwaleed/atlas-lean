# Forward attraction to a bounded heteroclinic loop

In the Euclidean plane consider the autonomous system

$$
\dot x=y+x^2+\tfrac14 x(1-y-2x^2),\qquad \dot y=-2x(1+y).
$$

A solution on an interval $I\subseteq\mathbb R$ is a curve that satisfies the system at every $t\in I$, with the derivative taken within $I$. Let $D=\{(x,y):-1\lt y\lt 1-2x^2\}$, and let $B$ be the union of the arcs of $y=-1$ and $y=1-2x^2$ with $-1\le x\le 1$. Then:

1. The open arc of $y=1-2x^2$ with $-1<x<1$ is the range of a solution on $\mathbb R$ that tends to $(-1,-1)$ as $t\to-\infty$ and to $(1,-1)$ as $t\to+\infty$.
2. The open arc of $y=-1$ with $-1<x<1$ is the range of a solution on $\mathbb R$ that tends to $(1,-1)$ as $t\to-\infty$ and to $(-1,-1)$ as $t\to+\infty$.
3. For every $z\in D$ there is a solution $\gamma$ on $[0,\infty)$ with $\gamma(0)=z$.
4. Every solution $\gamma$ on $[0,\infty)$ with $\gamma(0)\in D\setminus\{(0,0)\}$ approaches $B$ in forward time: for every open set $U\supseteq B$ there is a time $T\ge0$ such that the [forward orbit](../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/forward-orbit.md) of $\gamma(T)$ lies in $U$.
5. There is a solution $\gamma$ on $\mathbb R$ with $\gamma(0)\in D$ that tends to $(0,0)$ as $t\to-\infty$ and has the entire loop $B$ as its forward limit set. That is, the limits of convergent sequences $\gamma(t_n)$ with $t_n\to+\infty$ are exactly the points of $B$.

The set $B$ is [the boundary of $D$](boundary-of-the-heteroclinic-loop-lens.md), and the points $(-1,-1)$ and $(1,-1)$ are [equilibria](equilibria-of-the-heteroclinic-loop-field.md), that is, zeros of the vector field. Hence, by items 1 and 2, each open arc is an orbit connecting these two equilibria.

## Proof sketch

Solutions starting in $D$ stay in the compact invariant lens $\overline D$ while they exist. For this smooth vector field, a solution confined to $\overline D$ can be extended through any finite forward endpoint, so every maximal solution starting in $D$ exists for all forward time. Apply [the lemma on functions nonincreasing along an orbit](../../smooth-dynamics/lasalle-s-invariance-principle/exists-forall-eq-of-mem-omega-limit.md) to $-H$ on the compact invariant lens, where $H=x^2(1+y)+y^2/2$ is nondecreasing in forward time. This constrains the limit set to a single level; by itself it does not show that both connecting orbits belong to that set. By [Invariance of omega-limit sets under a flow](invariance-of-omega-limit-sets-under-a-flow.md), applied to the complete flow on the invariant closed lens, the limit set is invariant.

The proof uses [Solutions of locally Lipschitz ODEs that leave every compact set](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md) and [A function nonincreasing along an orbit is constant on its ω-limit set](../../smooth-dynamics/lasalle-s-invariance-principle/exists-forall-eq-of-mem-omega-limit.md).

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, author's preliminary version of AMS Graduate Studies in Mathematics 140 (2012), [§7.3, first example after Theorem 7.16 and Figure 7.9, printed p. 224](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=235) (vector field with $\alpha=1/4$, invariant curves, equilibria, and the orbit depicted); [conclusion of the same example, p. 225](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=236) (monotonicity of $H$ and approach to the boundary for all nonstationary interior solutions).
- For the invariance of the limit set, pinned Mathlib gives [invariance of an omega-limit set under the flow](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/OmegaLimit.lean#L303-L312). Use the complete flow on the invariant closed lens; this is an input, not the worked example.

## Related topics

- [Poincaré–Bendixson theorem](poincare-bendixson.md): the limit set in item 5 contains equilibria but is not a single equilibrium or a periodic orbit.
