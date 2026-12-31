# Exponential decay from nondegenerate face linearization at a regular ESS

Let $A$ be a real $n\times n$ payoff matrix with $n\ge 1$. Put $H=\{x\in\mathbb R^n:\sum_i x_i=1\}$ and let $\Delta$ be the set of points of $H$ with nonnegative coordinates. Consider [payoff-monotonic dynamics](comparison-and-ties-in-payoff-monotonic-coordinate-dynamics.md) for $A$:

$$
\dot x_i=x_i g_i(x),\qquad 1\le i\le n.
$$

Thus $g$ is continuously differentiable on a relatively open neighborhood of $\Delta$ in $H$, with $\sum_i x_i g_i(x)=0$ throughout that neighborhood. At every $x\in\Delta$ and for all strategies $i,j$, including absent ones,

$$
g_i(x)>g_j(x)\quad\Longleftrightarrow\quad (Ax)_i>(Ax)_j.
$$

Let $p$ be a [regular evolutionarily stable strategy](../stability-of-boundary-evolutionarily-stable-stra/is-regular-ess.md) of $A$ and let $S=\{i:p_i>0\}$. Assume that $S$ is a singleton or that there are $i,j\in S$ and $z\in\mathbb R^n$ such that

$$
\sum_k z_k=0,\qquad z_k=0\quad(k\notin S),\qquad D(g_i-g_j)(p)z\ne 0.
$$

The derivative is taken along $H$. Fix a norm on $\mathbb R^n$. There are $r,C,\alpha>0$ such that every $x_0\in\Delta$ with $\|x_0-p\|<r$ is the initial state of a unique solution $x:[0,\infty)\to\Delta$, with the derivative at zero taken from the right, and

$$
\|x(t)-p\|\le C e^{-\alpha t}\|x_0-p\|\qquad(t\ge 0).
$$

In particular, $p$ is asymptotically stable on $\Delta$: it is Lyapunov stable and attracts all sufficiently close initial states in $\Delta$. For the [replicator field](../stability-of-boundary-evolutionarily-stable-stra/replicator-field.md), where $g_i(x)=(Ax)_i-x\cdot Ax$, the nondegeneracy alternative holds at every regular evolutionarily stable strategy, and the estimate follows from [linear stability](../stability-of-boundary-evolutionarily-stable-stra/re-lt-zero.md).

## Depends on

- [Comparison and ties in payoff-monotonic coordinate dynamics](comparison-and-ties-in-payoff-monotonic-coordinate-dynamics.md)
- [Is Regular ESS](../stability-of-boundary-evolutionarily-stable-stra/is-regular-ess.md)
- [Replicator Field](../stability-of-boundary-evolutionarily-stable-stra/replicator-field.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [An integral curve on a set of times](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/integral-curves-of-time-dependent-vector-fields/an-integral-curve-on-a-set-of-times.md)

## Proof depends on

- [Simplex invariance for smooth coordinate growth fields](simplex-invariance-for-smooth-coordinate-growth-fields.md)
- [Linearization of a payoff-monotonic dynamics at a regular evolutionarily stable strategy](linearization-of-payoff-monotonic-dynamics-at-a-regular-ess.md)
- [A regular ESS is linearly stable](../stability-of-boundary-evolutionarily-stable-stra/re-lt-zero.md)
- [Lyapunov's indirect method with existence of solutions](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/exists-solution-and-decay-of-cont-diff-a.md)

## Sources

The exponential estimate under the stated nondegeneracy assumption is derived here. The following references give context for asymptotic stability and the terminology.

- R. Cressman, *Local stability of smooth selection dynamics for normal form games*, Math. Social Sci. 34 (1997), 1–19 (not read; unverified), for the asymptotic stability of regular evolutionarily stable strategies under smooth payoff-monotonic dynamics.
- J. Hofbauer and K. Sigmund, *Evolutionary game dynamics*, Bull. Amer. Math. Soc. (N.S.) 40 (2003), 479–519, Sec. 3.2 (not read; unverified), <https://doi.org/10.1090/S0273-0979-03-00988-1>, for the restatement of Cressman's result.
- J. Hofbauer, *Deterministic evolutionary game dynamics*, in *Evolutionary Game Dynamics*, Proc. Sympos. Appl. Math. 69, Amer. Math. Soc., 2011, 61–79, Section 4, (4.2)–(4.3), p. 72 (not read; unverified), <https://doi.org/10.1090/psapm/069/2882634>, for the definition of payoff-monotonic dynamics.
