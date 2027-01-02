# Aumann–Shapley value for non-atomic games

Let $(I,\mathcal C)$ be a measurable space isomorphic to the unit interval $[0,1]$ with its Borel sets. The members of $\mathcal C$ are the coalitions, and a game is a function $v:\mathcal C\to\mathbb R$ with $v(\emptyset)=0$. The theorem uses these notions, which are those of [Non-atomic games and the space pNA](non-atomic-game-space-pna.md).

- The variation norm $\lVert v\rVert\in[0,\infty]$ is the supremum of $\sum_{j=1}^k\lvert v(S_j)-v(S_{j-1})\rvert$ over all finite chains $\emptyset=S_0\subseteq S_1\subseteq\dots\subseteq S_k=I$ in $\mathcal C$.
- $NA$ is the set of finite signed measures on $(I,\mathcal C)$ without atoms, that is, of the differences of two finite measures without atoms. $NA^1$ is the set of probability measures without atoms.
- $pNA$ is the set of games $v$ with $\lVert v\rVert<\infty$ such that for every $\varepsilon>0$ there are finitely many real numbers $a_j$, finite measures $\mu_j$ without atoms and integers $p_j\ge1$ with $\bigl\lVert v-\sum_j a_j\mu_j^{p_j}\bigr\rVert<\varepsilon$, where $\mu_j^{p_j}$ is the game $S\mapsto\mu_j(S)^{p_j}$.
- A game $v$ is monotonic if $v(S)\le v(T)$ whenever $S\subseteq T$ in $\mathcal C$. It is bounded and finitely additive if $\lvert v\rvert$ is bounded and $v(S\cup T)=v(S)+v(T)$ for disjoint $S,T\in\mathcal C$.
- A value on $pNA$ is a linear map $\varphi$ from $pNA$ to the bounded finitely additive games with three properties. It is symmetric: $\varphi(\theta_*v)=\theta_*(\varphi v)$ for every automorphism $\theta$ of $(I,\mathcal C)$, that is, every measurable bijection of $I$ with measurable inverse, where $(\theta_*v)(S)=v(\theta(S))$. It is positive: $\varphi v$ is monotonic whenever $v$ is. It is efficient: $(\varphi v)(I)=v(I)$.

**Theorem.** There is a unique value $\varphi$ on $pNA$. It maps $pNA$ into $NA$ and satisfies $\lVert\varphi v\rVert\le\lVert v\rVert$ for every $v\in pNA$.

Moreover, let $\mu=(\mu_1,\dots,\mu_k)$ be a vector of measures in $NA^1$ and let $f$ be a real function that is continuously differentiable on a neighborhood of the range $\{\mu(S):S\in\mathcal C\}$ of $\mu$ in $\mathbb{R}^k$ with $f(0)=0$. Then the game $v=f\circ\mu$, that is, $v(S)=f(\mu(S))$, belongs to $pNA$, and its value is given by the **diagonal formula**

$$
(\varphi v)(S)=\int_0^1\sum_{j=1}^k\frac{\partial f}{\partial y_j}(t,\dots,t)\,\mu_j(S)\,dt\qquad\text{for } S\in\mathcal{C}.
$$

## Remarks

The source's claims beyond the statement above. The diagonal formula credits each player with its marginal contribution to coalitions on the diagonal. Such a coalition $S$, with $\mu_1(S)=\dots=\mu_k(S)=t$, stands for a uniform sample of a fraction $t$ of the population.

The partial derivatives in the diagonal formula exist: by the [Lyapunov convexity theorem](../../../MeasureTheory/measures/lyapunov-convexity-theorem/lyapunov-convexity.md) the range of $\mu$ is convex, so for $k\ge1$ it contains the points $(t,\dots,t)$ with $0\le t\le1$, and $f$ is continuously differentiable near them.

## Proof sketch

A proof must show the following.

1. Symmetry, linearity, positivity and efficiency determine the value of every polynomial without constant term in non-atomic probability measures. Such a polynomial is written as a function of a vector measure, and automorphisms of $(I,\mathcal C)$ are used to force the diagonal formula.
2. The value so defined on polynomials is bounded in the variation norm, hence extends uniquely by continuity to $pNA$.
3. The extension takes values in $NA$.
4. Composites $f\circ\mu$, with $f$ continuously differentiable on a neighborhood of the range of $\mu$ and $f(0)=0$, lie in $pNA$ and satisfy the diagonal formula, by approximating $f$ by polynomials in the appropriate norm.

## Sources

- Robert J. Aumann and Lloyd S. Shapley, *Values of Non-Atomic Games*, Princeton University Press, 1974 (reprint 2015), [doi:10.1515/9781400867080](https://doi.org/10.1515/9781400867080).
