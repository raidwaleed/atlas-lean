# Fixed points and frequency change under maternal transmission

Let $F$ be the maternal-transmission map with $w_I,w_U>0$ and
$0\le\mu<1$. Write $A=(1-\mu)w_I$ and $B=w_I-w_U$. The change in
female infection frequency in one generation is

$$
F(c)-c=\frac{c(A-w_U-Bc)}{w_U+Bc}\qquad (0\le c\le 1).
$$

The set of fixed points of $F$ in $[0,1]$ is as follows.

- If $\mu>0$ and $A>w_U$, then $B>0$ and the set is $\{0,c_*\}$ with
  $c_*=(A-w_U)/B\in(0,1)$. So $c_*$ is the only positive fixed point.
- If $\mu>0$ and $A\le w_U$, including when $A=w_U$, the set is $\{0\}$.
- If $\mu=0$, the change is $Bc(1-c)/(w_U+Bc)$. The set is $\{0,1\}$ for
  $w_I\ne w_U$ and $[0,1]$ for $w_I=w_U$.

## Depends on

- [Female infection frequency under maternal transmission](maternal-transmission-map.md)
- [The points left unchanged](../../../../Dynamics/topological-symbolic-dynamics/actions-orbits-and-limit-sets/fixed-points-of-a-self-map/the-points-left-unchanged.md), for the set of fixed points of a self-map

## Proof depends on

- [Frequency bounds and endpoints under maternal transmission](maternal-transmission-bounds.md)

## Sources

- The [maternal-transmission model](maternal-transmission-map.md) defines
  the update rule. The formula for the change and the fixed points are
  derived here.
