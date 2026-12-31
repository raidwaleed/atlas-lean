# Four commuting grid moves enforced by one remembered hub

In [monomodal memory logic](monomodal-memory-logic.md), let $H,P,E,W,N,S$ be distinct
propositional letters. Put $C=P\wedge\neg H$ and call worlds satisfying $C$ cells.
Write $\mathcal D=\{E,W,N,S\}$, with $\bar D$ the direction opposite $D$ under the
exchanges $E\leftrightarrow W$ and $N\leftrightarrow S$.

Use just one accessibility relation $R$. A move $x\to_D y$ means that $y$ is a cell
and there is a world $z$ satisfying $D$ with $xRz$ and $zRy$. The corresponding
modalities abbreviate

$$
\langle D\rangle\varphi=\Diamond(D\wedge\Diamond(C\wedge\varphi)),
\qquad [D]\varphi=\neg\langle D\rangle\neg\varphi.
$$

The operator $\mathsf r$ adds the current world to memory for its argument without
moving, and $\mathsf k$ tests membership in memory. Conjuncts start with the same
memory. With $\top$ denoting truth, define

$$
\begin{aligned}
B_D &={}\langle D\rangle\top
      \wedge [D]\mathsf r\Diamond(H\wedge\mathsf k\wedge\Diamond(C\wedge\mathsf k))\\
    &\quad\wedge\mathsf r[D][\bar D]\mathsf k,\\
B &=\left(\bigwedge_{D\in\mathcal D} B_D\right)
     \wedge\mathsf r[E][N][W][S]\mathsf k,\\
G &= H\wedge\mathsf r\bigl(\Diamond C\wedge\Box(C\to B)\bigr).
\end{aligned}
$$

Suppose $G$ holds at a world $h$ of a Kripke model with initially empty memory.
Then the set $X$ of cells $x$ with $hRx$ is nonempty. For every $x\in X$ and
$D\in\mathcal D$ there is exactly one world $y$ with $x\to_D y$, and it belongs to
$X$. The resulting maps on $X$ are permutations. The east and west maps are
inverses, the north and south maps are inverses, and all four maps commute in pairs.
Distinct directions need not have distinct destinations.

## Depends on

- [Monomodal memory logic](monomodal-memory-logic.md)

## Proof depends on

None.

## Sources

The formula and the result are derived here. The references below concern the memory
operators and the grid convention, not this particular formula.

- C. Areces, R. Fervari, G. Hoffmann and M. Martel, “Undecidability of Relation-Changing Modal Logics,” *Dynamic Logic: New Trends and Applications* (DALI 2017), LNCS 10669, 2018, pp. 1–16, <https://doi.org/10.1007/978-3-319-73579-5_1> ([proceedings PDF](https://www.informatik.uni-bremen.de/tdki/research/papers/2017/dali17.pdf)): §3, Theorem 1 and its proof, p. 5 (not read; unverified).
- M. Marx, “Narcissists, Stepmothers and Spies,” *Proceedings of the 2002 International Workshop on Description Logics*, CEUR Workshop Proceedings 53, 2002 ([proceedings PDF](https://ceur-ws.org/Vol-53/narcists.pdf)): §3, Theorem 2, formulas (5)–(13) and Fig. 1, PDF pp. 5–7 (not read; unverified).
