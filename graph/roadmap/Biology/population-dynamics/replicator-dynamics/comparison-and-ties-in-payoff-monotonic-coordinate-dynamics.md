# Comparison and ties in payoff-monotonic coordinate dynamics

Let $n\ge 1$ be an integer and $A$ a real $n\times n$ payoff matrix. Let $H=\{x\in\mathbb R^n:\sum_i x_i=1\}$ and let the strategy simplex $\Delta$ consist of the points of $H$ with nonnegative coordinates.

Let $U$ be open in $H$ and contain $\Delta$. A *growth-rate function* is a map $h:U\to\mathbb R^n$ that is continuously differentiable in affine coordinates on $H$ and satisfies

$$
\sum_i x_i h_i(x)=0\qquad(x\in U).
$$

The dynamics $\dot x_i=X_i(x)=x_i h_i(x)$ is *payoff-monotonic* for $A$ if, for every $x\in\Delta$ and every pair of strategies $i,j$,

$$
h_i(x)>h_j(x)\quad\Longleftrightarrow\quad (Ax)_i>(Ax)_j.
$$

The field $X$ is tangent to $H$ throughout $U$. For payoff-monotonic dynamics, growth rates also preserve and reflect ties:

$$
h_i(x)=h_j(x)\quad\Longleftrightarrow\quad (Ax)_i=(Ax)_j\qquad(x\in\Delta).
$$

Both comparisons concern the growth rates, not the derivatives of the shares. They include strategies absent at $x$. The face linearization and exponential decay results use $g$ for the normalized growth rates denoted here by $h$.

[Normalizing](normalizing-coordinate-growth-rates-off-the-simplex.md) the linear payoffs $g(x)=Ax$ gives $h_i(x)=(Ax)_i-x\cdot Ax$. The resulting dynamics is payoff-monotonic and its field is the [replicator field](../stability-of-boundary-evolutionarily-stable-stra/replicator-field.md) of $A$.

## Depends on

- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Normalizing coordinate growth rates off the simplex](normalizing-coordinate-growth-rates-off-the-simplex.md)
- [Replicator Field](../stability-of-boundary-evolutionarily-stable-stra/replicator-field.md)

## Proof depends on

None.

## Sources

The tangency, tie and replicator statements are derived here. The reference gives context for the payoff-monotonicity convention.

- J. Hofbauer and K. Sigmund, *Evolutionary game dynamics*, Bull. Amer. Math. Soc. (N.S.) 40 (2003), 479–519, Sec. 3.2 (not read; unverified), <https://doi.org/10.1090/S0273-0979-03-00988-1>.
