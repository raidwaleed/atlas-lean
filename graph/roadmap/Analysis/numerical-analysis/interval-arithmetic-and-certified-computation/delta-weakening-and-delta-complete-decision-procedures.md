# delta-weakening and delta-complete decision procedures

Consider bounded existential formulas $\varphi$ over the reals in which every variable ranges
over a closed box with rational endpoints, and the matrix is a positive Boolean combination of atoms $t > 0$, $t \ge 0$ and
$t = 0$, where the terms $t$ are built from functions computable and total on the box. For rational $\delta > 0$, the
δ-weakening $\varphi^\delta$ replaces $t > 0$ by $t > -\delta$, $t \ge 0$ by $t \ge -\delta$ and $t = 0$ by $\lvert t \rvert \le \delta$. A
δ-complete decision procedure returns either "unsat", only if $\varphi$ is unsatisfiable, or "δ-sat", only if $\varphi^\delta$ is
satisfiable; when $\varphi$ is unsatisfiable and $\varphi^\delta$ is satisfiable, both answers are correct. That $\varphi$
implies $\varphi^\delta$, and $\varphi^\delta$ implies $\varphi^{\delta'}$ for $\delta \le \delta'$, are separate lemmas. The source
states the definition for its standard form, in which every atom is an equation $f = 0$ and $\varphi^\delta$ replaces it by
$\lvert f \rvert \le \delta$; atoms $t \ge 0$ and $t > 0$ enter that form as $t - v = 0$ with a new variable $v$ bounded in $[0, m]$
or $(0, m]$, a half-open bound, as the source's proof of Lemma 2.1 and Example 2.1 use.

The following choice of $m$ and its proof are derived here, for $\varphi$ itself, without weakening ($\delta = 0$). Take a fresh $v$
in $[0, m]$ for each atom $t \ge 0$ and in $(0, m]$ for each atom $t > 0$, each time with a rational $m > \max(0, \max t)$, where the
maximum is taken over the box. Then the rewritten formula is equivalent to $\varphi$. At a point of the box that satisfies $\varphi$,
put $v = t$ for each of these atoms that is true there; it lies in the interval, because $t < m$. For the others take any $v$ in the
interval, which is not empty, because $m > 0$. The matrix is positive, so the rewritten formula holds. Conversely, $t - v = 0$ with
$v \ge 0$ or $v > 0$ gives $t \ge 0$ or $t > 0$, so a point that satisfies the rewritten formula satisfies $\varphi$. That $m$ lies
above $\max t$ is not sufficient by itself: if $m < 0$, both intervals are empty, so the rewritten formula is false, even if
$\varphi$ is true through another atom.

## Remarks

The following is derived here. A rational $m > \max(0, \max t)$, with the maximum taken over the box,
suffices for the weakened slack atoms to give the relaxations above:
for $\delta \ge 0$, some $v \in [0, m]$ satisfies $\lvert t - v \rvert \le \delta$ exactly when $t \ge -\delta$, and some
$v \in (0, m]$ satisfies it exactly when $t > -\delta$. Indeed, $v \ge 0$ or $v > 0$ with $\lvert t - v \rvert \le \delta$ gives
$t \ge -\delta$ or $t > -\delta$. Conversely, since $t < m$, take $v = \max(t, 0)$ when $t \ge -\delta$; when $t > -\delta$,
take $v = t$ if $t > 0$, and otherwise $v = \min(m, (t + \delta)/2)$. If $m \le 0$, a slack interval can be empty and the
equivalence can fail: for $t = -1$, $m = -1/2$ and $\delta = 2$, both $t \ge -\delta$ and $t > -\delta$ hold, but neither
interval contains a slack value.

## Sources

- delta-Complete Decision Procedures for Satisfiability over the Reals — S. Gao, J. Avigad, E. M. Clarke, IJCAR 2012, LNAI 7364, pp. 286–300, Definition 2.5 and Lemma 2.1 (p. 290), Definitions 3.1 and 3.2 and Proposition 3.1 (p. 291), and δ-completeness (p. 287). The condition $m > \max(0, \max t)$ and the slack equivalence are derived here from Lemma 2.1 and Definition 3.1. <https://doi.org/10.1007/978-3-642-31365-3_23> <http://www.cs.cmu.edu/~sicung/papers/cade2012.pdf>
