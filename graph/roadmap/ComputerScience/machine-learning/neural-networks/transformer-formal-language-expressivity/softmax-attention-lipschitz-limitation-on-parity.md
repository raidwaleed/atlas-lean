# Lipschitz sensitivity limitation of softmax transformers

In a softmax transformer satisfying the assumptions below, flipping one bit **before the final position** of a string of length $n$ changes the last activation by at most $C/n$.

Fix [Hahn's transformer](../transformer-recognizers/hahn-transformers/hahn-transformer.md) with $L$ layers, $H$ heads per layer, embedding dimension $k$ and activation dimension $m$, where $L,H,k,m$ are nonnegative integers. Each head averages the previous layer's activations using softmax weights over the full row. For a binary string $w$ of length $n \ge 1$, with no end-of-sequence symbol appended, let $y^{(L)}_n(w) \in \mathbb{R}^m$ be the activation at the final position after $L$ layers. Use the sup norm throughout. Assume that:

- The positional embeddings are bounded, and the map combining the symbol and positional embeddings into the initial activation is continuous.
- For every layer $\ell$ and head $h$, the attention score function $f^{\mathrm{att}}_{\ell,h} : \mathbb{R}^m \times \mathbb{R}^m \to \mathbb{R}$ is locally Lipschitz jointly in the two activations. No separate bound on the logits is assumed.
- The activation map shared by all layers is locally Lipschitz jointly in the previous activation and the $H$ head outputs.

**Single-symbol stability of the last activation.** There is a constant $C > 0$ depending only on the transformer with the following property. Let $w,w' \in \{0,1\}^n$ agree outside a position $1 \le j < n$ (there is no such position when $n=1$). Then

$$
\bigl\lVert y^{(L)}_n(w) - y^{(L)}_n(w')\bigr\rVert_\infty \le \frac{C}{n}.
$$

For every $K \ge 0$ and every $K$-Lipschitz readout $r : \mathbb{R}^m \to \mathbb{R}$, the same $C$ gives

$$
\bigl|r(y^{(L)}_n(w)) - r(y^{(L)}_n(w'))\bigr| \le \frac{K C}{n}.
$$

## Remarks

The source's claims beyond the statement above.

The sensitivity bounds do not address next-symbol prediction. In the setting of Hahn (2020, Section 6, Theorem 6) (not read; unverified), the separate prediction claims are that as $n \to \infty$ the transformer cannot beat the unigram baseline on $\mathrm{PARITY}$ and its cross-entropy on $\mathrm{Dyck}_2$ exceeds the optimal entropy by at least a fixed positive amount. These limits concern the best attainable performance, not equality for every parameter setting.

- Hahn, Theorem 6, as printed: "As $n \to \infty$, cross-entropy on predicting the next symbol converges to unigram chance level (Parity), or is at least separated from the optimal cross-entropy by some constant $\epsilon > 0$ (2Dyck)." It is printed as a convergence statement.

## Sources

- M. Hahn, *Theoretical limitations of self-attention in neural sequence models*, Transactions of the Association for Computational Linguistics 8 (2020), 156–171, Lemma 5 and Theorem 6. <https://doi.org/10.1162/tacl_a_00306>
