# Backward values of a leaking complete-graph process

Consider the [leaking complete graph process](leaking-complete-graph-processes.md) $M_{a^\ast}$ with horizon $H\ge2$, states $1,\ldots,m,f$, actions $1,\ldots,m$ and designated action $a^\ast\in\{2,\ldots,m\}$, where $m\ge3$. Let $v(1),\ldots,v(m)\in\mathbb R^e$ be its unit vectors. The absolute inner products of distinct vectors are at most $1/6$, and $v(1)$ is orthogonal to all the others. For $i\ne j$ write $p(i,j)=1/3+\langle v(i),v(j)\rangle$.

Use the signed rewards of this process. Write $V_h^\ast$ for the optimal expected total reward from stage $h$ through $H$, and $Q_h^\ast$ for the value with the first action prescribed and optimal play thereafter. The continuation value after stage $H$ is zero.

For every $1\le h\le H$ the action values are

$$
Q_h^\ast(i,j)=
\begin{cases}
1/8 & j=i,\\
p(i,j)\langle v(j),v(a^\ast)\rangle & j\ne i,
\end{cases}
\qquad 1\le i,j\le m.
$$

At the absorbing state $f$, $Q_h^\ast(f,1)=0$ and $Q_h^\ast(f,j)=-1$ for $j\ge2$. The state values satisfy

$$
V_h^\ast(f)=0,\qquad V_h^\ast(a^\ast)=1/8,\qquad
V_h^\ast(i)=p(i,a^\ast)\quad (1\le i\le m,\ i\ne a^\ast).
$$

At $i=a^\ast$ the designated action is diagonal. No value of $p(i,i)$ is used.

With the feature map $\phi$ of the process, one parameter $\theta^\ast=(1,v(a^\ast))$ works at every stage. For all states $s$ and actions $j$,

$$
Q_h^\ast(s,j)=\langle\phi(s,j),\theta^\ast\rangle,\qquad
\|\theta^\ast\|_2=\sqrt{2},\qquad \|\phi(s,j)\|_2\le1.
$$

## Depends on

- [Leaking complete graph processes](leaking-complete-graph-processes.md)
- [Optimal value of a tabular episodic MDP](../../online-regret-and-exploration/optimal-value.md), with stages numbered from one and rewards in $[-1,1]$.
- [Optimal action value of a tabular episodic MDP](../../online-regret-and-exploration/optimal-action-value.md), with the same conventions.

## Proof depends on

- [Bellman optimality recursion and greedy optimal policies](../../online-regret-and-exploration/optimal-value-bellman.md), after mapping rewards to $[0,1]$.

## Sources

The values and norm bounds for this process are derived here. The reference concerns realizability for a family of this kind.

- Y. Wang, R. Wang, and S. M. Kakade, *An Exponential Lower Bound for Linearly Realizable MDP with Constant Suboptimality Gap*, Advances in Neural Information Processing Systems 34 (NeurIPS 2021) (not read; unverified).
