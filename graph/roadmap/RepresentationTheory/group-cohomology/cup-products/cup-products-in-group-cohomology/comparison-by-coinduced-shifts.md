# Comparison of group cohomology pairings by coinduced shifts

Let $G$ be a group. Write $H^i(A)$ for the $i$th right derived functor of $G$-invariants evaluated at a left $G$-module $A$. Tensor products are over $\mathbb Z$ with diagonal $G$-action. Write $S_A$ for the short exact sequence

$$
0\longrightarrow A\longrightarrow J_A\longrightarrow Q_A\longrightarrow 0,
$$

where $J_A$ consists of all functions $G\to A$ with $(g f)(h)=f(hg)$, the embedding sends $a$ to $h\mapsto ha$, and $Q_A$ is its cokernel. For a short exact sequence $S$ of the form $0\to B\to D\to C\to 0$, write $\delta_S:H^i(C)\to H^{i+1}(B)$ for its connecting map. Both $S_M\otimes N$ and $M\otimes S_N$ are short exact.

Consider two families of bi-additive pairings, each written $P$ in the following conditions, for all left $G$-modules $M,N$ and integers $r,s\ge 0$:

$$
P^{r,s}_{M,N}:H^r(M)\times H^s(N)\longrightarrow H^{r+s}(M\otimes N).
$$

Suppose each family satisfies these two identities:

- For $u\in H^r(Q_M)$ and $y\in H^s(N)$,

    $$
    P^{r+1,s}_{M,N}(\delta_{S_M}u,y)=\delta_{S_M\otimes N} P^{r,s}_{Q_M,N}(u,y).
    $$

- For $x\in H^0(M)$ and $v\in H^s(Q_N)$,

    $$
    P^{0,s+1}_{M,N}(x,\delta_{S_N}v)=\delta_{M\otimes S_N} P^{0,s}_{M,Q_N}(x,v).
    $$

If the families agree in bidegree $(0,0)$ for every $M,N$, they agree in every bidegree for every $M,N$. No naturality assumption is required.

## Depends on

- [The coinduced embedding splits over the integers](coinduced-embedding-splits-over-the-integers.md), for $S_A$ and exactness after tensoring

## Proof depends on

- [Connecting maps for the coinduced embedding are surjective](coinduced-connecting-maps-surject.md), including the map out of degree zero

## Expansion

Formalize induction on $r+s$ with both coefficient modules variable. For $r>0$ lift the first class through $\delta_{S_M}$. For $r=0$ and $s>0$ lift the second through $\delta_{S_N}$.

## Sources

- For the connecting-map conventions: J. S. Milne, *Class Field Theory*, version 4.03 (2020), Chapter II, §1, Proposition 1.38, p. 73 (not read; unverified). The comparison using only these coinduced shifts is derived here.
