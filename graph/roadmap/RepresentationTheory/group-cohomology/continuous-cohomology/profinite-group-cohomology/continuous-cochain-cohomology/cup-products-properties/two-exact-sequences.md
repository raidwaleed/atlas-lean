# Cup products for two exact sequences

Let $G$ be profinite. For $i=1,2$ take a short exact sequence of discrete $G$-modules

$$
0\longrightarrow K_i\xrightarrow{\,j_i\,} E_i\xrightarrow{\,r_i\,} Q_i\longrightarrow 0
$$

and denote its connecting maps by $\delta_i$. Suppose $P:E_1\times E_2\to C$ is a biadditive equivariant
pairing into a discrete $G$-module, and $P(j_1k,j_2l)=0$ for all $k\in K_1$, $l\in K_2$. Use the pairings

$$
\begin{aligned}
P_1 &: K_1\times Q_2\to C, & P_1(k,r_2b)&=P(j_1k,b),\\
P_2 &: Q_1\times K_2\to C, & P_2(r_1a,l)&=P(a,j_2l)
\end{aligned}
$$

for $a\in E_1$, $b\in E_2$. For $x\in H^p(G,Q_1)$ and $y\in H^q(G,Q_2)$ with $p,q\ge 0$, the identity is

$$
(\delta_1x)\cup_{P_1} y+(-1)^p x\cup_{P_2}(\delta_2y)=0\quad\text{in }H^{p+q+1}(G,C).
$$

## Expansion

Supply a source for the signed identity when the pairing on the middle terms vanishes on the two kernels,
or formalize it. Neither the cochain rule nor a formula with just one short exact sequence states this
relation between the two quotient pairings.

## Depends on

- [Cup product through a pairing of modules](pairings.md)
- [The long exact cohomology sequence](../../discrete-coefficients/long-exact-cohomology-sequence.md)

## Proof depends on

- [Coboundary rule for a continuous pairing](continuous-coboundary.md)
- [The long exact cohomology sequence](../../discrete-coefficients/long-exact-cohomology-sequence.md)

## Sources

- R. Sharifi, *Group and Galois Cohomology*, UCLA lecture notes (undated, 79-page PDF, SHA-256 prefix
  `ca2e05b5a054`), <https://www.math.ucla.edu/~sharifi/notes/groupcoh.pdf>:
  Proposition 2.2.10 and Theorem 2.2.13, pp. 66–67 (exactness of cochains and the connecting maps).
- M. F. Lim, *Poitou-Tate duality over extensions of global fields*, J. Number Theory 132 (2012), 2636–2672,
  <https://arxiv.org/abs/1104.1484v3>:
  Definition 3.3.1 and the differential identity, pp. 19–20, for cochain products. The identity with two
  connecting maps is derived here.
