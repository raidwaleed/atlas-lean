# Bansal's constructive discrepancy minimization

A random walk guided by semidefinite programs finds in randomized polynomial time colourings of n sets on n points with discrepancy O(√n), of m ≥ n sets with O(√n · log(2m/n)), and of degree-t systems with O(√t log n).

**Theorem (Bansal, 2010).** For a finite set $X$ and a family $\mathcal{S}$ of subsets of $X$, write $\chi(S) = \sum_{x \in S} \chi(x)$ for $\chi : X \to \{-1, +1\}$; the *discrepancy* is $\mathrm{disc}(\mathcal{S}) = \min_{\chi} \max_{S \in \mathcal{S}} |\chi(S)|$, with the maximum over an empty family taken to be $0$ (this is the discrepancy of the incidence matrix whose rows are the sets). There are an absolute constant $K$ and randomized algorithms running in time polynomial in $n$ and $m$ such that: (i) given $m \ge n \ge 2$ and sets $S_1, \dots, S_m \subseteq \{1, \dots, n\}$, the first algorithm outputs a colouring $\chi$ which, with probability at least $1/(1 + \log_2 m)$, satisfies $\max_j |\chi(S_j)| \le K \sqrt{n} \, \ln(2m/n)$; for $m = n$ this is $O(\sqrt{n})$; (ii) given $n \ge 2$ and a family of subsets of $\{1, \dots, n\}$ in which every element lies in at most $t \ge 1$ sets, the second algorithm outputs a colouring which, with probability at least $1/n$, has discrepancy at most $K\sqrt{t}\, \ln n$.

The bound in (i) carries the factor $\ln(2m/n)$, not its square root: for $m \gg n$ it is weaker than Spencer's existential $O(\sqrt{n \ln(2m/n)})$. Because the discrepancy of a colouring can be computed in time linear in the input, repeating each algorithm until the bound is verified gives Las Vegas algorithms with expected polynomial running time; stopping after $c(1 + \log_2 m) \ln n$ (respectively $c\, n \ln n$) independent runs gives failure probability at most $n^{-c}$.

## Expansion

The algorithm runs a random walk on fractional colourings $x \in [-1, 1]^n$ starting at $0$. At each step it solves a semidefinite programme over the set $B$ of alive coordinates: find vectors $u_i$, $i \in B$, with $\|u_i\|^2 \le 1$, $\sum_{i \in B} \|u_i\|^2 \ge |B|/2$ and $\|\sum_{i \in S_j \cap B} u_i\|^2 \le \Delta_j^2$ for every set; feasibility follows from Spencer's partial colouring theorem (see the page on six standard deviations), because a partial colouring $\chi \in \{-1, 0, 1\}^B$ that is nonzero on at least half of $B$ is the one-dimensional solution $u_i = \chi(i)$. The bound $\Delta_j$ is lowered each time the current discrepancy of $S_j$ passes one of a sequence of thresholds. A random Gaussian vector $g$ gives the update $x_i \leftarrow x_i + \gamma \langle g, u_i \rangle$; a coordinate that comes within $1/n$ of $\pm 1$ is frozen and rounded to $\pm 1$ in the end, which changes each $x(S_j)$ by at most $1$, and the step $\gamma$ is so small that, except with negligible probability, no coordinate overshoots $\pm 1$. The increment of each $x(S_j)$ is Gaussian with variance at most $\gamma^2 \Delta_j^2$, so a martingale tail bound controls the accumulated discrepancy, while the energy $\sum_i x_i^2$ grows steadily and freezes a constant fraction of coordinates per phase; $O(\log n)$ phases colour everything.

For the degree-$t$ bound one may assume $t \le n^2$, since the discrepancy is at most $n$. Now the semidefinite programme asks for $\|\sum_{i \in S_j \cap B} u_i\|^2 \le 2t$ for every set. It is feasible: the alive elements have at most $t|B|$ incidences, so fewer than $|B|/2$ sets have more than $2t$ alive elements; let $\Pi$ be the orthogonal projection of $\mathbb{R}^B$ onto the orthogonal complement of the indicator vectors of these sets, and take $u_i = \Pi e_i$. Then $\|u_i\| \le 1$ and $\sum_{i \in B} \|u_i\|^2 = \operatorname{trace} \Pi \ge |B|/2$, while $\sum_{i \in S_j \cap B} u_i$ is $0$ for these sets and has squared length at most $|S_j \cap B| \le 2t$ for the others. So every increment of $x(S_j)$ has variance at most $2t\gamma^2$, and over all $O(\log n)$ phases of $O(\gamma^{-2})$ steps the variance is $O(t \log n)$. One martingale tail bound for the whole walk, with a union bound over the at most $nt$ nonempty sets, gives the discrepancy $O(\sqrt{t}\, \log n)$; adding up the maxima $O(\sqrt{t \log n})$ of the single phases would lose a factor $\sqrt{\log n}$.

Key unstated prerequisites needed before this node is ready for formalization:

- Spencer's partial colouring theorem, used as an SDP feasibility certificate
- Polynomial-time solvability of semidefinite programmes to inverse-polynomial accuracy
- Martingale tail bounds for sums of bounded-variance Gaussian increments

## Depends on

- [Spencer's six standard deviations theorem](spencer-six-standard-deviations.md)
- [Discrepancy of a real matrix](../../../../Combinatorics/discrepancy-theory/koml-s-conjecture/discrepancy.md)

## Proof depends on

- [Spencer's six standard deviations theorem](spencer-six-standard-deviations.md)
- [Discrepancy of a real matrix](../../../../Combinatorics/discrepancy-theory/koml-s-conjecture/discrepancy.md)
- [Azuma's inequality](../../../../Probability/concentration-inequalities/azuma-s-inequality/azuma-inequality.md)

## Sources

- N. Bansal, "Constructive algorithms for discrepancy minimization", *Proceedings of the 51st IEEE Symposium on Foundations of Computer Science* (FOCS 2010), 3–10, [https://doi.org/10.1109/focs.2010.7](https://doi.org/10.1109/focs.2010.7) (Theorems 1.1 and 1.2; Sections 1.1–1.2 restate Spencer's and Beck–Fiala's bounds).
