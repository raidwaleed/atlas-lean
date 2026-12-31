# An effective planar subshift with columns arranged by 2-adic valuation

Let $\Gamma$ be a finite alphabet, $\Gamma_0\subseteq\Gamma$, and let $L$ be a decidable set of finite words over $\Gamma$ that contains every prefix
of each of its words. Let $W$ be the set of the infinite words $s=s_0s_1s_2\cdots$ over $\Gamma$ all of whose finite prefixes are in $L$. Let $v$ be the
2-adic valuation on the ring $\mathbb Z_2$ of [2-adic integers](../../../../NumberTheory/p-adic-numbers/p-adic-integers-perfections-and-tilts/p-adic-integers.md), with $v(0)=\infty$. For
$c\in\mathbb Z_2$ put $c_0=c$ and $c_1=c+\tfrac13$. At most one of these two numbers is an integer.

Fix $\varepsilon\in\{0,1\}$. Let $Y_\varepsilon$ be the set of the maps

$$
A(i,j)=(t_0(i),t_1(i),g(i),b(i,j))\in\{0,1\}\times\{0,1\}\times\Gamma\times\{0,1\}\qquad(i,j\in\mathbb Z)
$$

for which there are $c\in\mathbb Z_2$ and $s\in W$ such that:

- for $e\in\{0,1\}$ and all $i\ne c_e$, $t_e(i)$ is the parity of $v(i-c_e)$;
- for all $i\ne c_\varepsilon$ and $n=v(i-c_\varepsilon)$, $g(i)=s_n$, and the set $\{j:b(i,j)=1\}$ is empty if $s_n\notin\Gamma_0$ and
  a residue class modulo $2^n$ if $s_n\in\Gamma_0$;
- if $i=c_\varepsilon$, there is at most one $j$ with $b(i,j)=1$.

So the column $i$ carries the letter number $v(i-c_\varepsilon)$ of $s$, and it has the smallest vertical period $2^n$ if this letter $s_n$ is in $\Gamma_0$. Then:

1. $Y_\varepsilon$ is an [effective subshift](subshifts-and-the-aperiodic-domino-problem.md). From $\Gamma$, $\Gamma_0$, $\varepsilon$ and a decision
   procedure for $L$ one can compute a machine that enumerates a family of forbidden patterns that defines it.
2. The function $t_0$ determines $c$, and for every integer $p\ne0$ there is $i$ with $t_0(i+p)\ne t_0(i)$.
3. For every $c$ with $c_\varepsilon\notin\mathbb Z$ and every $s\in W$ there is such a map $A$. If $c_\varepsilon\notin\mathbb Z$, then there is
   an integer $q\ne0$ with $A(i,j+q)=A(i,j)$ for all $i,j$ if and only if only finitely many letters of $s$ are in $\Gamma_0$.

## Depends on

- [Subshifts of finite type, sofic and effective subshifts](subshifts-and-the-aperiodic-domino-problem.md)
- [The ring of p-adic integers](../../../../NumberTheory/p-adic-numbers/p-adic-integers-perfections-and-tilts/p-adic-integers.md), for $p=2$

## Proof depends on

- [Kőnig's lemma for inverse systems](../../../../ComputerScience/process-calculi/csp-semantic-models/konig-s-lemma-for-inverse-systems.md), for compatible witnesses at all levels
- [Reduction of a p-adic integer modulo a prime power](../../../../NumberTheory/p-adic-numbers/p-adic-integers-perfections-and-tilts/the-p-adic-integers-and-their-residue-rings/reduction-of-a-p-adic-integer-modulo-a-prime-pow.md), for $p=2$: compatible residues and compactness of $\mathbb Z_2$

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
