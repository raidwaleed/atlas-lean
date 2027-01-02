# Adjusted winner procedure guarantees

For two parties who spread 100 points over divisible goods, the adjusted winner procedure yields a division that is equitable, envy-free and Pareto efficient, and it splits at most one good.

**Setting.** Two parties $A$ and $B$ and $m\ge 1$ divisible goods $g$, with points $a_g,b_g\ge 0$ and $\sum_ga_g=\sum_gb_g=100$. A division gives $A$ a share $s_g\in[0,1]$ of each good and $B$ the rest, with $u_A(s)=\sum_ga_gs_g$ and $u_B(s)=\sum_gb_g(1-s_g)$.

**Procedure (adjusted winner).** Give each good to the party assigning it more points (ties to $A$). If $u_A=u_B$, stop. Otherwise, say $u_A>u_B$: list $A$'s goods by increasing ratio $a_g/b_g\ge 1$ (ratio $+\infty$ when $b_g=0$) and transfer them to $B$ in this order, whole while $u_A\ge u_B$ persists, splitting the first good whose full transfer would make $u_A<u_B$ so that $u_A=u_B$. The case $u_B>u_A$ is symmetric.

**Theorem (Brams and Taylor 1996).** The adjusted winner division is

1. equitable: $u_A=u_B$;
2. envy-free: each party receives at least $50$ points by its own valuation;
3. Pareto efficient among all divisions;
4. split in at most one good.

**Proof idea.** If $u_A=u_B$ after the first step, each good is with a party valuing it at least as much, so the division maximises $u_A+u_B$ and is efficient. Otherwise say $u_A>u_B$; the other case is symmetric, apart from goods worth $0$ to both parties, which stay with $A$ and change no utility. Transferring all of $A$'s goods valued positively by $B$ gives $B$ utility $100\ge u_A$, so by continuity equalization occurs. The final division gives $A$ goods of ratio at least that of the last good handled, $g^*$, and $B$ goods of ratio at most it. If $b_{g^*}>0$, it maximises $b_{g^*}u_A+a_{g^*}u_B$, whose weights are positive as $a_{g^*}\ge b_{g^*}$, so it is efficient; if $b_{g^*}=0$, every good $A$ keeps is worth nothing to $B$, so $u_B=100=u_A$ and no division gives either party more. If the common value were below $50$, swapping the two shares would give both parties more, contradicting efficiency; with total $100$, receiving $50$ means no envy.

## Sources

- S. J. Brams, A. D. Taylor, Fair Division: From Cake-Cutting to Dispute Resolution, Cambridge University Press (1996): [doi:10.1017/cbo9780511598975](https://doi.org/10.1017/cbo9780511598975).
