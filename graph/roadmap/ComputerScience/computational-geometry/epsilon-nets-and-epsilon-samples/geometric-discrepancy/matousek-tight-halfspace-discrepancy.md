# Matoušek's tight upper bound for halfspace discrepancy

Every n-point set in d-space can be 2-coloured so that every halfspace has colour imbalance O(n to the power 1/2 − 1/(2d)); by Alexander's bound this is tight in the worst case over n-point sets, though particular sets can have much smaller discrepancy.

**Theorem (Matoušek, 1995).** For a finite set $X$ and a family $\mathcal{S}$ of subsets of $X$, write $\chi(S) = \sum_{x \in S} \chi(x)$ for $\chi : X \to \{-1, +1\}$; the *discrepancy* is $\mathrm{disc}(\mathcal{S}) = \min_{\chi} \max_{S \in \mathcal{S}} |\chi(S)|$, with the maximum over an empty family taken to be $0$ (this is the discrepancy of the incidence matrix whose rows are the sets). The *primal shatter function* of $\mathcal{S}$ is $\pi_{\mathcal{S}}(m) = \max \{ |\{S \cap Y : S \in \mathcal{S}\}| : Y \subseteq X, |Y| = m \}$ for $1 \le m \le |X|$. Let $d \ge 2$ be an integer and $C \ge 1$. There is $C' = C'(d, C)$ such that for every finite $X$ with $|X| = n \ge 1$ and every (possibly empty) family $\mathcal{S}$ of subsets of $X$ with $\pi_{\mathcal{S}}(m) \le C m^d$ for $1 \le m \le n$,

$$
\mathrm{disc}(\mathcal{S}) \le C' \, n^{\frac12 - \frac{1}{2d}}.
$$

Closed halfspaces of $\mathbb{R}^d$ cut at most $C_d m^d$ distinct subsets out of any $m$ points, so every $n$-point $X \subset \mathbb{R}^d$ has a colouring with $|\chi(X \cap h)| \le C'_d n^{1/2 - 1/(2d)}$ for every closed halfspace $h$. Together with Alexander's existential lower bound this gives $\max_{|X| = n} \mathrm{disc}_{\mathcal{H}}(X) = \Theta(n^{1/2 - 1/(2d)})$ for fixed $d$; the match is for the worst case only, since collinear sets have halfspace discrepancy at most $1$.

## Expansion

Chaining. For $j = 0, 1, \dots, \lceil \log_2 n \rceil$ let $\mathcal{F}_j \subseteq \mathcal{S}$ be maximal with pairwise symmetric differences at least $\delta_j = n 2^{-j}$; Haussler's packing lemma (shatter-function form) gives $|\mathcal{F}_j| = O(2^{jd})$, and at the last level $\mathcal{F}_j = \mathcal{S}$. Give each $F \in \mathcal{F}_j$ a parent in $\mathcal{F}_{j-1}$ within distance $\delta_{j-1}$. Following parents, $\chi(S) = \chi(F_0) + \sum_j (\chi(A_j) - \chi(B_j))$ with $A_j = F_j \setminus F_{j-1}$, $B_j = F_{j-1} \setminus F_j$ of size at most $\delta_{j-1}$, and only $O(2^{jd})$ distinct pairs occur at level $j$ because the parent is a function of $F_j$. The root sets $F_0 \in \mathcal{F}_0$, $O(1)$ in number, are treated as differences from the empty set, of size at most $\delta_{-1} = n$; empty differences are skipped.

Entropy method. The partial colouring lemma gives $\chi \in \{-1, 0, 1\}^X$, nonzero on at least $n/2$ points, with $|\chi(A)| \le \Delta_A$ for all difference sets, provided $\sum_A g(\Delta_A/\sqrt{|A|}) \le n/5$, where $g(\lambda) = K e^{-\lambda^2/9}$ for $\lambda > 0.1$ and $K \ln(1/\lambda)$ otherwise. Let $J = \lfloor (\log_2 n)/d \rfloor$, so that $2^{Jd} \le n < 2^{(J+1)d}$, and take $\Delta_A = \lambda_j \sqrt{\delta_{j-1}}$ at level $j$, with $\lambda_j = a\, 2^{j - J}$ for $j < J$ and $\lambda_j = a \sqrt{1 + j - J}$ for $j \ge J$, where $a$ is a large constant depending on $d$ and $C$. The $O(2^{jd})$ differences of level $j$ contribute $O(2^{jd} g(\lambda_j))$ to the entropy sum, that is $O(n\, 2^{-(J-j)d} g(a\, 2^{-(J-j)}))$ below $J$ and $O(n\, 2^{(j-J)d} e^{-a^2(1+j-J)/9})$ from $J$ on, so the whole sum is at most $n/5$ when $a$ is large. The sum of the $\Delta$'s along a chain is dominated by the level $J$, where $\sqrt{\delta_J} \approx n^{1/2 - 1/(2d)}$: at level $j$ the bound is at most of order $2^{-|j-J|/2} \sqrt{1 + |j - J|}$ times the one at level $J$, and these factors have a bounded sum. (For $j \ge J$ the choice $\lambda_j^2 = 9 \ln(c\, (1 + j - J)^2 2^{jd}/n)$ with a large constant $c$ works as well.) Recursing on the uncoloured points (the restricted system obeys the same shatter bound) adds a geometric series $\sum_k (n 2^{-k})^{1/2 - 1/(2d)} = O(n^{1/2 - 1/(2d)})$.

Key unstated prerequisites needed before this node is ready for formalization:

- Haussler's packing lemma in the form for primal shatter function $O(m^d)$ (the bound for classes of bounded VC-dimension linked below has the VC-dimension as exponent, which can be larger than $d$)
- The entropy-method partial colouring lemma
- The $O(m^d)$ bound on halfspace-induced subsets of $m$ points in $\mathbb{R}^d$

## Depends on

- [Alexander's lower bound for halfspace discrepancy](alexander-halfspace-discrepancy-lower-bound.md)
- [Discrepancy of a real matrix](../../../../Combinatorics/discrepancy-theory/koml-s-conjecture/discrepancy.md)

## Proof depends on

- [Alexander's lower bound for halfspace discrepancy](alexander-halfspace-discrepancy-lower-bound.md)
- [Discrepancy of a real matrix](../../../../Combinatorics/discrepancy-theory/koml-s-conjecture/discrepancy.md)
- [Haussler's sphere-packing bound for classes of bounded VC dimension](../../../machine-learning/pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/packing-and-one-inclusion-graphs/haussler-sphere-packing-bound.md)

## Sources

- J. Matoušek, "Tight upper bounds for the discrepancy of half-spaces", *Discrete & Computational Geometry* 13(3–4) (1995), 593–601, [https://doi.org/10.1007/bf02574066](https://doi.org/10.1007/bf02574066) (main theorem, stated in the abstract and introduction: discrepancy O(n^{1/2-1/(2d)}) for primal shatter function O(m^d), in particular for halfspaces).
