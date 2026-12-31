# A step can be lifted along a tree in a commuting Church–Rosser frame

Let $\mathfrak F=\langle W,R_1,R_2\rangle$ be a bimodal frame with the following three properties, for all $x,y,z\in W$:

- if $xR_1yR_2z$, then $xR_2y'R_1z$ for some $y'$;
- if $xR_2yR_1z$, then $xR_1y'R_2z$ for some $y'$;
- if $xR_1y$ and $xR_2z$, then $yR_2u$ and $zR_1u$ for some $u$.

Let $\langle V,S\rangle$ be a *directed tree with a root*: the root has no predecessor, every other node has exactly one predecessor, and every node is reached from the root by finitely many steps along $S$. Let $g:V\to W$ be a map with $g(v)R_2g(v')$ whenever $vSv'$. Let $v_0\in V$ and $x\in W$ with $g(v_0)R_1x$.

Then there is a map $h:V\to W$ with

$$
h(v_0)=x,\qquad g(v)R_1h(v)\ \text{ for all }v\in V,\qquad h(v)R_2h(v')\ \text{ whenever }vSv' .
$$

The same holds with $R_1$ and $R_2$ exchanged. The sets $W$ and $V$ may be infinite, and a node may have infinitely many successors.

## Depends on

- [Products and commutators of modal logics](products-and-commutators-of-modal-logics.md), for bimodal frames

## Proof depends on

- [Unique paths in a tree](../../../../GraphTheory/paths-cycles-connectivity/reachability-and-connectedness/exists-unique-path.md), for the path from $v_0$ to a node

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
