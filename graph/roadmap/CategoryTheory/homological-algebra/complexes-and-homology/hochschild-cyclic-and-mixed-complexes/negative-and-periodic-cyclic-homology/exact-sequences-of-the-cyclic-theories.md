# Exact sequences between Hochschild, cyclic, negative and periodic cyclic homology

Let $(C,b,B)$ be a mixed complex over a commutative ring, with the complexes $CC(C)$, $CC^-(C)$ and $CP(C)$ and the variable $u$ of the [definition](cyclic-negative-and-periodic-complexes.md). For every $n\in\mathbb Z$ there are three short exact sequences of modules, natural in $C$:

$$
0\to C_n\xrightarrow{x\mapsto xu^0}CC_n(C)\xrightarrow{\ u\ }CC_{n-2}(C)\to0,\qquad
0\to CC^-_{n+2}(C)\xrightarrow{\ u\ }CC^-_n(C)\xrightarrow{x\mapsto x_0}C_n\to0,
$$

$$
0\to CC^-_{n+2}(C)\xrightarrow{\ u\ }CP_n(C)\longrightarrow CC_n(C)\to0 .
$$

All maps commute with the differentials. So with the even shifts $K[2]_n=K_{n+2}$ and $K[-2]_n=K_{n-2}$ of a complex $K$, with unchanged differential, these are short exact sequences of complexes, with maps of degree $0$:

$$
0\to C\to CC(C)\to CC(C)[-2]\to0,\qquad 0\to CC^-(C)[2]\to CC^-(C)\to C\to0,\qquad 0\to CC^-(C)[2]\to CP(C)\to CC(C)\to0 .
$$

They give the natural long exact sequences

$$
\cdots\to HH_n(C)\xrightarrow{I}HC_n(C)\xrightarrow{S}HC_{n-2}(C)\xrightarrow{\ \delta\ }HH_{n-1}(C)\to\cdots,
$$

$$
\cdots\to HC^-_{n+2}(C)\xrightarrow{\ u\ }HC^-_n(C)\longrightarrow HH_n(C)\xrightarrow{\ \delta^-\ }HC^-_{n+1}(C)\to\cdots,
$$

$$
\cdots\to HC^-_{n+2}(C)\xrightarrow{\ u\ }HP_n(C)\longrightarrow HC_n(C)\xrightarrow{\ \partial\ }HC^-_{n+1}(C)\to\cdots .
$$

The connecting maps are all given by $B$ on the constant term:

$$
\delta\Bigl[\sum_{p\ge0}x_pu^{-p}\Bigr]=[Bx_0],\qquad \delta^-[x]=[(Bx)u^0],\qquad \partial\Bigl[\sum_{p\ge0}x_pu^{-p}\Bigr]=[(Bx_0)u^0].
$$

So for every $m$ the map $\delta:HC_m(C)\to HH_{m+1}(C)$ is $\partial:HC_m(C)\to HC^-_{m+1}(C)$ followed by the map $HC^-_{m+1}(C)\to HH_{m+1}(C)$ of the constant terms, and $\delta^-:HH_m(C)\to HC^-_{m+1}(C)$ is $I:HH_m(C)\to HC_m(C)$ followed by $\partial$. If $C_n=0$ for $n<0$, then $HC_n(C)=0$ for $n<0$ and $I:HH_0(C)\to HC_0(C)$ is an isomorphism.

## Depends on

- [Cyclic, negative cyclic and periodic cyclic complexes of a mixed complex](cyclic-negative-and-periodic-complexes.md)

## Proof depends on

- [Exactness of the six-term segments of the long exact homology sequence](../../homology-sequences-and-functoriality/long-exact-homology-sequence.md), with the description of the connecting map on classes

## Expansion

The proof checks the exactness in each degree and computes the connecting maps with a lift of a cycle $y$: use $u^{-1}y$ for the first sequence, the constant series for the second and the nonpositive-power representative for the third. A source check compares the indexing and the signs with the cited chapters.

## Sources

- Jean-Louis Loday, *Cyclic Homology*, second edition, Springer, 1998, [Cyclic Homology of Algebras](https://doi.org/10.1007/978-3-662-11389-9_2), [Variations on Cyclic Homology](https://doi.org/10.1007/978-3-662-11389-9_5), for the periodicity sequence and the sequences of the negative and the periodic theory (not read; unverified).
- Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, [book](https://doi.org/10.1017/CBO9781139644136), “Hochschild and Cyclic Homology” (not read; unverified).

The statement in this form and its proof are derived here.
