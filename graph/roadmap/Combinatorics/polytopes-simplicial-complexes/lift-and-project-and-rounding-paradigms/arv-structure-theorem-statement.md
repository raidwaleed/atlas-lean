# The ARV structure theorem

**Theorem.** For every $c$ with $0 < c < 1$ there are $c', b > 0$ such that every [$c$-spread unit $\ell_2^2$ representation](delta-separated-sets-and-spread-representations.md) with $n \ge 2$ points contains [$\Delta$-separated](delta-separated-sets-and-spread-representations.md) subsets $S, T$ of size at least $c'n$, where $\Delta = b/\sqrt{\log n}$. Furthermore, there is a randomised polynomial-time algorithm finding these subsets $S, T$.

The source states the theorem for every $c > 0$; the spread condition is vacuous for $c \ge 1$, since its right-hand side is then not positive, so the restriction $0 < c < 1$ is a correction made here, as is $n \ge 2$.

## Depends on

- [Spread representations and Δ-separated sets](delta-separated-sets-and-spread-representations.md)

## Proof depends on

Not broken down here.

## Remarks

The source's claims beyond the statement above. By Remark 2 (p. 5:9) the value of $\Delta$ is best possible up to a constant factor. The Boolean hypercube $\{-1,1\}^d$, scaled to unit vectors, shows it: with $n = 2^d$, the isoperimetric inequality gives every two subsets of $\Omega(n)$ points a pair, one from each, at squared distance $O(1/\sqrt{\log n})$. The alternative route the source credits to Lee is described on the [set-find page](set-find-reaches-log-two-thirds-separation.md).

No source is credited here for the form that follows.

**Form for the unit ball.** Every well-spread $n$-point negative-type metric space embedded in the unit Euclidean ball contains two subsets of size $\Omega(n)$ whose pairwise $\ell_2^2$ distance is $\Omega(1 / \sqrt{\log n})$, achieving separation $\Omega(1 / \sqrt{\log n})$ rather than the $\Omega(1 / \log n)$ guarantee for general finite metrics.

Let $n \ge 2$ and let $v_1, \dots, v_n \in \mathbb{R}^d$ define an $n$-point $\ell_2^2$ (negative-type) semimetric satisfying:

1. (**Unit-ball bound**) $\|v_i\|_2 \le 1$ for all $i \in \{1, \dots, n\}$ (in particular $\|v_i - v_j\|_2^2 \le 4$ for all $i, j$).

2. (**Well-spread condition**) $\sum_{i=1}^n \sum_{j=1}^n \|v_i - v_j\|_2^2 \ge \gamma n^2$ for a constant $\gamma \in (0, 1]$.

Then there exist constants $c_1, c_2 > 0$ depending only on $\gamma$ and two subsets $S, T \subseteq \{1, \dots, n\}$ with $|S| \ge c_1 n$ and $|T| \ge c_1 n$ such that

$$
\|v_i - v_j\|_2^2 \ge \frac{c_2}{\sqrt{\log n}} \qquad \text{for all } i \in S \text{ and } j \in T.
$$

Moreover, given the vectors $v_1, \dots, v_n$, such subsets $S, T$ can be found in randomized polynomial time.

## Expansion

The source reaches this separation in two stages, and the second is where the work is. Its [set-find procedure attains $\Omega(1/\log^{2/3} n)$](set-find-reaches-log-two-thirds-separation.md); raising that to $\Theta(1/\sqrt{\log n})$ is the subject of Section 5, which runs a modified algorithm when set-find fails, built on the observation that the points near a well-covered point are themselves well covered. The proof of the theorem itself uses the projection lemmas, Lemmas 5 and 6, behind step 1 of set-find; Lemmas 3 and 4; the concentration, boosting and cover-composition results, Lemmas 9 to 11 and Claim 13; and Lemma 14 with Definition 10 and Lemma 15. Pages for those are what this statement needs to rest on.

The randomised construction is part of the statement, not a separate claim, and the same algorithms establish it.

This theorem is about unit vectors. The sparsest cut application works with an embedding in the unit ball, and the source handles that in its Section 6 rather than by restating this theorem: the proof of its Theorem 16 divides into two cases, one of them similar to the proof of this theorem with Lemma 18 in place of Lemma 6, the other handled by Lemma 17 (pp. 5:21–5:23). So the sparsest cut application, in its unit-ball form, rests on Section 6 rather than on this theorem.

The form for the unit ball breaks into modular sub-results from Arora–Rao–Vazirani (2009) and Lee (2005):

- **Gaussian projection and antipodal pruning**: translate the vectors so that their mean is $0$; this changes no distance, and the new norms are at most $2$. Project onto a standard Gaussian vector $u \sim \mathcal{N}(0, I_d)$ and isolate the antipodal sets $L_u = \{ i : \langle v_i, u \rangle \le -\sigma \}$ and $R_u = \{ j : \langle v_j, u \rangle \ge +\sigma \}$. For suitable $a, \sigma > 0$ depending only on $\gamma$, both sets have at least $2an$ elements with probability bounded below by a positive constant; the directions that fail this are discarded. Then greedily delete matched pairs $(i, j) \in L_u \times R_u$ with $\|v_i - v_j\|_2^2 < \Delta = c_2 / \sqrt{\log n}$ until none remain.
- **Matching-cover and chaining lemma**: suppose that for a constant fraction of all directions $u$ both sets are this large at first, but one of them has fewer than $an$ elements after the deletion. Then the deleted pairs form matchings of at least $an$ short pairs ($\|v_i - v_j\|_2^2 < \Delta$) with projection gap at least $2\sigma$. By the stronger form of the matching-cover lemma that the Remarks of the [set-find page](set-find-reaches-log-two-thirds-separation.md) describe, there are then, with probability bounded below, two points at most $k = \Theta(\sqrt{\log n})$ steps apart in the union of these matchings whose projections differ by $\Omega(k \sigma)$, or there is a pair within that many steps at Euclidean distance $\Omega(\sigma)$. The $\ell_2^2$ triangle inequality bounds the Euclidean distance of such endpoints by $\sqrt{k \Delta}$, which excludes the second case for small enough $c_2$.
- **Gaussian concentration / measure concentration on the sphere**: the probability that a random Gaussian projection of a vector of length at most $\sqrt{k \Delta}$ exceeds $\Omega(k \sigma)$ in absolute value is at most $2\exp(-\Omega(k \sigma^2 / \Delta))$. Summed over at most $n^2$ pairs, this rules out the first case once $\Delta = c_2 / \sqrt{\log n}$ with $c_2$ small enough. So a trial succeeds with probability bounded below.

## Sources

- S. Arora, S. Rao and U. Vazirani, "Expander flows, geometric embeddings and graph partitioning", *Journal of the ACM* 56(2) (2009), Article 5, pp. 5:1–5:37, doi:[10.1145/1502793.1502794](https://doi.org/10.1145/1502793.1502794); the published article, open on an author's page at [berkeley.edu](https://people.eecs.berkeley.edu/~vazirani/pubs/arvjacm.pdf): Section 2.1, Theorem 1 and Remark 2, p. 5:9, with Definition 1 on p. 5:8, with Section 5, pp. 5:19–5:20, for the second stage.
- J. R. Lee, "On distance scales, embeddings, and efficient relaxations of the cut cone", *Proceedings of the 16th Annual ACM-SIAM Symposium on Discrete Algorithms (SODA)*, 2005, 92–101, <https://dl.acm.org/doi/10.5555/1070432.1070446>
- D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge University Press, 2011, Ch. 15 (§15.4), <https://doi.org/10.1017/CBO9780511921735>
