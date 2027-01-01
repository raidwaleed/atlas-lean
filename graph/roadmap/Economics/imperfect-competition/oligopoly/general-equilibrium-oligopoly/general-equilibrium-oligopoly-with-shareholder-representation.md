# General equilibrium oligopoly with shareholder representation

There is a unit mass of workers $I_W$, a unit mass of owners $I_O$ and $J \ge 1$ firms. There are two goods, a consumer good
with price $p$ and leisure with price $w$. Each worker has $T > 0$ hours and no other assets, and a utility $U(C_i, L_i)$ of
consumption and labor supply that is continuous for $C_i \ge 0$ and $0 \le L_i \le T$, and for
$C_i > 0$ and $0 < L_i < T$ twice continuously differentiable with $U_C > 0$, $U_L < 0$, $U_{CC} < 0$,
$U_{LL} < 0$ and $U_{CL} \le 0$. Owners are divided uniformly into $J$ groups, the owners of group $j$ holding the share
$1 - \phi + \phi/J$ of firm $j$ and $\phi/J$ of each other firm, for a diversification parameter $\phi \in [0, 1]$; an
owner $i$ of group $j$ has financial wealth $W_i = J(1 - \phi + \phi/J)\pi_j + \sum_{k \ne j}\phi\,\pi_k$; owners value only
consumption, $U_O(C_i) = C_i$. Firm $j$ hires $L_j$ and produces $F(L_j)$, where $F$ is twice continuously differentiable
with $F' > 0$ and $F(0) \ge 0$, and earns $\pi_j = pF(L_j) - wL_j$.

A *plan vector* is a vector $(L_1, \dots, L_J)$ with $L_j \ge 0$ and $\sum_j L_j \le T$, so that the workers can supply its total labor.
A *competitive equilibrium relative to* $(L_1, \dots, L_J)$ is a price system $(w, p)$ with $w \ge 0$ and $p > 0$ and an allocation such that each
worker's $(C_i, L_i)$ maximizes $U$ subject to $C_i \ge 0$, $pC_i \le wL_i$ and $L_i \in [0, T]$, each owner consumes $C_i = W_i/p$, labor supply
$\int_{I_W} L_i\,di$ equals $\sum_j L_j$, and total consumption equals $\sum_j F(L_j)$. A *price function*
$(W(\cdot), P(\cdot))$ assigns to every plan vector $L$ prices that, with some allocation, form a competitive equilibrium
relative to $L$. A *Cournot–Walras equilibrium with shareholder representation* is a price function, an allocation and
a plan vector $L^*$ such that the prices $(W(L^*), P(L^*))$ and the allocation are a competitive equilibrium relative to
$L^*$, and no firm $j$ gains by another labor demand $L_j$ for which $(L_j, L^*_{-j})$ is a plan vector, where firm $j$
receives at the plan vector $L$

$$\frac{\pi_j}{p} + \lambda\sum_{k \ne j}\frac{\pi_k}{p}, \qquad \lambda = \frac{(2 - \phi)\phi}{(1 - \phi)^2 J + (2 - \phi)\phi},$$

with $p = P(L)$, $w = W(L)$ and $\pi_j = pF(L_j) - wL_j$.

A second definition lets the firms choose independently of each other. Its plan vectors are all vectors in $[0, T]^J$, and a
*Cournot–Walras equilibrium with independent strategies* is a price function, an allocation and
a plan vector $L^*$ such that the prices $(W(L^*), P(L^*))$ and the allocation are a competitive equilibrium relative to
$L^*$, and $L^*$ is a pure-strategy Nash equilibrium of the game among the $J$ firms in which firm $j$ chooses
$L_j \in [0, T]$ and receives the same payoff. The two definitions agree for $J = 1$. For $J \ge 2$ they differ: the
labor demands $(T, T, 0, \dots, 0)$ add up to $2T$ hours, which the workers cannot supply, so no prices clear the labor market
there, and the second definition has neither a price function nor an equilibrium.

A stronger condition on the utility can be asked in both definitions: $U(C_i, L_i)$ is twice continuously differentiable with
$U_C > 0$, $U_L < 0$, $U_{CC} < 0$, $U_{LL} < 0$ and $U_{CL} \le 0$ for all $C_i \ge 0$ and $0 \le L_i \le T$, with one-sided
derivatives at the boundary. It implies the condition above and says more at $C_i = 0$, $L_i = 0$ and $L_i = T$. For example,
$\sqrt{C_i} - L_i - L_i^2$ satisfies the condition above but not this one, since its derivative in $C_i$ is infinite at $C_i = 0$.

## Depends on

- [Pure-strategy Nash equilibrium](../../../../GameTheory/not-yet-classified/part-02/strategic-game/is-nash.md)

## Proof depends on

None.

## Sources

- J. Azar and X. Vives, "General equilibrium oligopoly and ownership structure", *Econometrica* 89(3):999–1048, 2021, <https://doi.org/10.3982/ECTA17906>, Section 3.1 (the economy, the ownership structure, footnote 18 and the derivation of the objective with
  the weight $\lambda$), pp. 1008–1009, and Section 3.2, Definitions 1 and 2, p. 1010.
