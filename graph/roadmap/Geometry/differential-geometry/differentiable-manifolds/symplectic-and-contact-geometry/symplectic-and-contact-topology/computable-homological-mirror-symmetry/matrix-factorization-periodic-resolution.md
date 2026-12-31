# Periodic projective coresolution of a matrix-factorization cokernel

Let $S$ be a commutative algebra over a field $k$. Let $W\in S$ be such that $S$ is flat over $k[t]$ via $t\mapsto W$, and put $R=S/(W)$. A matrix factorization of $W$ consists of finitely generated projective $S$-modules $P^0,P^1$ and $S$-linear maps $p^0:P^0\to P^1$ and $p^1:P^1\to P^0$ with $p^1p^0=W\operatorname{id}_{P^0}$ and $p^0p^1=W\operatorname{id}_{P^1}$. Set $M=P^0/p^1(P^1)$, an $R$-module since $W$ acts by zero. For $i\in\{0,1\}$ write $\bar P^i=P^i/WP^i$ and let $\bar p^i$ denote the induced map. Then $M$ has the right periodic projective coresolution

$$
0\longrightarrow M\xrightarrow{\iota}\bar P^1\xrightarrow{\bar p^1}\bar P^0\xrightarrow{\bar p^0}\bar P^1\xrightarrow{\bar p^1}\bar P^0\longrightarrow\cdots,
$$

where $\iota([x])=[p^0(x)]$ and the maps continue alternating between $\bar p^1$ and $\bar p^0$. The terms $\bar P^i$ are finitely generated projective over $R$, by base change. The sequence

$$
0\longrightarrow M\xrightarrow{\iota}\bar P^1\xrightarrow{\bar p^1}\bar P^0\xrightarrow{\pi}M\longrightarrow 0
$$

is exact, where $\pi$ is the quotient map, and $\iota\pi=\bar p^0$. Splicing copies of this sequence to the right gives the coresolution above, and splicing them to the left gives the projective resolution

$$
\cdots\xrightarrow{\bar p^1}\bar P^0\xrightarrow{\bar p^0}\bar P^1\xrightarrow{\bar p^1}\bar P^0\xrightarrow{\pi}M\longrightarrow 0
$$

augmented by $\pi$, with $\bar P^0$ in homological degree $2j$ and $\bar P^1$ in degree $2j+1$ for each integer $j\geq 0$, and differentials $\bar p^1$ out of odd degrees and $\bar p^0$ out of positive even degrees.

## Sources

- D. O. Orlov, "Triangulated categories of singularities and D-branes in Landau–Ginzburg models", Proc. Steklov Inst. Math. 246 (2004), 227–248, arXiv:math/0302304v2, Section 3.2, exact sequence and right periodic resolution in the proof of Lemma 3.6.
