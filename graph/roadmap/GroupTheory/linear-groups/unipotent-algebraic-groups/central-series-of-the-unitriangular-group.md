# Central series of the unitriangular group over a field

Let $k$ be a field, $n\ge1$ and $m=n(n-1)/2$, and let $U_n$ be the [unitriangular group](additive-group-and-unitriangular-groups.md) over $k$ with the coordinates $x_{ij}$. List the
pairs $(i,j)$ with $1\le i<j\le n$ as $(i_1,j_1),\dots,(i_m,j_m)$ in such a way that $j_r-i_r$ never decreases. For $0\le l\le m$ let $U^{(l)}$ be the closed subscheme of
$U_n$ on which $x_{i_rj_r}=0$ for all $r\le l$. Then:

1. every $U^{(l)}$ is a normal algebraic subgroup of $U_n$, with $U^{(0)}=U_n$ and $U^{(m)}$ trivial;
2. for $l<m$ the coordinate $c_l=x_{i_{l+1}j_{l+1}}$ is a homomorphism from $U^{(l)}$ to the additive group $\mathbb G_a$ with the kernel $U^{(l+1)}$, and
   $s\mapsto1+sE_{i_{l+1}j_{l+1}}$ is a homomorphism $\mathbb G_a\to U^{(l)}$ with $c_l(1+sE_{i_{l+1}j_{l+1}})=s$, where $E_{ij}$ are the matrix units;
3. for $l<m$, every commutative $k$-algebra $R$, $g\in U_n(R)$ and $h\in U^{(l)}(R)$ the commutator $ghg^{-1}h^{-1}$ is in $U^{(l+1)}(R)$.

So $U_n=U^{(0)}\supseteq U^{(1)}\supseteq\dots\supseteq U^{(m)}$ is a central series with the quotients $\mathbb G_a$. No condition on the characteristic of $k$ is needed.

## Depends on

- [The additive group and the unitriangular groups over a field](additive-group-and-unitriangular-groups.md)

## Proof depends on

None.

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- J. S. Milne, *Algebraic Groups* (version 2.00, 20 December 2015), <https://www.jmilne.org/math/CourseNotes/iAG200.pdf>, 8.46 (not read; unverified): background, for the central series.
- The statement in this form and its proof are derived here.
