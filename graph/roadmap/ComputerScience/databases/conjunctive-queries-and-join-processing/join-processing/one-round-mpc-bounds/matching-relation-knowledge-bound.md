# Knowledge bound for one matching relation from a bounded-length message

Fix integers $n \ge 2$ and $r \ge 2$, and a real number $f \ge 0$. Let $\mathcal{M}_{n,r}$ denote the finite set of [matching relations](../matching-relation.md) of arity $r$ on $[n]$, and let $S$ be drawn uniformly at random from $\mathcal{M}_{n,r}$. Let $m \colon \mathcal{M}_{n,r} \to \mathcal{A}$ be a deterministic message function into a finite message alphabet $\mathcal{A}$ satisfying $\log_2 |\mathcal{A}| \le f \cdot (r - 1)\log_2(n!)$ (for example, bit strings of one fixed length that is at most $f \cdot (r - 1)\log_2(n!)$). For each message $v$ in the image of $m$, define the set of tuples known from $v$ by

$$
K_v = \bigl\{t \in [n]^r \mid \forall S' \in \mathcal{M}_{n,r},\; m(S') = v \implies t \in S'\bigr\}.
$$

Then the expected number of tuples known from $m(S)$ satisfies

$$
\mathbb{E}\bigl[|K_{m(S)}|\bigr] \le f \cdot n.
$$

For the number of elements of $\mathcal{M}_{n,r}$ see [Counting matching relations](../card-matching-relation.md), and for the Shannon entropy of $S$ see [Entropy of a uniform matching relation](entropy-of-a-uniform-matching-relation.md).

## Proof sketch

There are $(n!)^{r-1}$ matching relations of arity $r$ on $[n]$, so the uniform relation $S$ has Shannon entropy $H(S) = (r-1)\log_2(n!) > 0$ in bits. A matching relation is given by $r-1$ permutations of $[n]$, which send the first entry of each tuple to its other entries. Let $v$ be in the image of $m$ and $a = |K_v|$. The $a$ known tuples have distinct first entries, and they fix each of the $r-1$ permutations at these $a$ points for every relation with message $v$. So at most $((n-a)!)^{r-1}$ relations have message $v$. Since $\log_2((n-a)!) \le (1 - a/n)\log_2(n!)$, the conditional entropy satisfies $H(S \mid m(S)) \le (1 - \mathbb{E}[|K_{m(S)}|]/n)\,H(S)$. The message is a function of $S$, so by the [chain rule for entropy](../../../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/shannon-entropy-eq-add-finite-conditiona.md) $H(S) = H(m(S)) + H(S \mid m(S))$, and

$$
\frac{\mathbb{E}[|K_{m(S)}|]}{n}\,H(S) \le H(m(S)) \le \log_2|\mathcal{A}| \le f\,H(S).
$$

Dividing by $H(S)/n$ gives the bound.

The proof uses [Counting matching relations](../card-matching-relation.md), [Entropy of a uniform matching relation](entropy-of-a-uniform-matching-relation.md), [Entropy is at most the logarithm of the alphabet size](../../../../../InformationTheory/entropy-and-mutual-information/finite-information-measures-agreement-with-mathl/shannon-entropy-le-logb-card.md) and [Only the uniform law attains the maximal entropy](../../../../../InformationTheory/entropy-and-mutual-information/finite-information-measures-agreement-with-mathl/shannon-entropy-eq-logb-card-iff.md).

## Sources

- P. Beame, P. Koutris and D. Suciu, *Communication Steps for Parallel Query Processing*, Proc. 32nd ACM PODS (2013), pp. 273–284, [authors' copy, §3.2.1, Lemma 3.7, p. 7](https://homes.cs.washington.edu/~beame/papers/mpcpods.pdf#page=7).
- P. Koutris, *Query Processing for Massively Parallel Systems*, Ph.D. dissertation, University of Washington (2015), [§4.2.1, Lemma 4.2.5 and Proposition 4.2.6, pp. 40–42](https://pages.cs.wisc.edu/~paris/papers/thesis.pdf#page=50) (case $m_j = n$).
