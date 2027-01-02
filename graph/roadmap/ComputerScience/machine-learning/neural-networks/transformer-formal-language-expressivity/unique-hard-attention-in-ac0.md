# Encoded languages of unique-hard-attention transformers lie in non-uniform $\mathsf{AC}^0$

Fix a number $K \ge 0$ of layers, a number $H \ge 0$ of attention heads per layer and a number $s \ge 0$ of bits. Let $\Sigma$ be an alphabet whose letters are encoded by bitstrings of length $s$, distinct letters by distinct bitstrings; so $\Sigma$ is finite. The encoding of a word over $\Sigma$ is the concatenation of the encodings of its letters. The *encoded language* of a language $\mathcal{L} \subseteq \Sigma^*$ is the decision problem on bitstrings that holds of exactly the encodings of the words of $\mathcal{L}$.

**Theorem.**

1. Let $T$ be a [generalized unique-hard-attention transformer](../transformer-recognizers/generalized-and-unique-hard-attention/is-guhat.md) (GUHAT) with $K$ layers and $H$ heads over $\Sigma$, and let $\mathcal{L}$ be the [language that $T$ recognizes](../transformer-recognizers/generalized-and-unique-hard-attention/language-2.md). Then the encoded language of $\mathcal{L}$ lies in [non-uniform $\mathsf{AC}^0$](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/ac0.md).
2. The same holds for every [unique-hard-attention transformer](../transformer-recognizers/generalized-and-unique-hard-attention/is-uhat.md) (UHAT) with $K$ layers and $H$ heads over $\Sigma$, of any dimension $d \ge 0$, with or without a future or past mask. One mask is used in all layers and heads: at position $i$ a head sees the positions $j \le i$ with a future mask, the positions $j \ge i$ with a past mask, and all positions without a mask. So every head sees its own position.

So for each input length there is a Boolean circuit that decides the encoded language on bitstrings of this length. The circuits have constant depth and polynomial size, with $\mathsf{AND}$ and $\mathsf{OR}$ gates of unbounded fan-in, unary $\mathsf{NOT}$ gates and constants.

In part 1 the set of activation values and the functions of the [generalized transformer](../transformer-recognizers/generalized-and-unique-hard-attention/generalized-transformer.md) are arbitrary: the input function $f(\sigma, i, n)$, and with it the positional encodings, may depend arbitrarily on the position $i$ and the length $n$, and the attention, activation and output functions are arbitrary. Only the pooling function is fixed, as the [unique hard attention function](../transformer-recognizers/generalized-and-unique-hard-attention/unique-hard-pool.md). In part 2 the transformer is [restricted](../transformer-recognizers/generalized-and-unique-hard-attention/is-restricted.md).

## Remarks

The following is derived here. For $s \ge 1$, distinct words have distinct encodings, so the encoded language holds of the encoding of a word exactly when the transformer [accepts](../transformer-recognizers/generalized-and-unique-hard-attention/accepts-2.md) the word. The words of length $n$ have encodings of length $sn$, so the circuits for this length decide which words of length $n$ are in $\mathcal{L}$, and their size is polynomial in $n$. Every finite alphabet has such an encoding with $s \ge 1$. The empty word may belong to $\mathcal{L}$; for $s \ge 1$, leaving it out changes only the circuit for length $0$.

The source's claims beyond the statement above. Theorem 1 of Hao, Angluin and Frank is on the languages recognized by GUHAT, in particular by restricted UHAT; their Corollary 2 lists languages outside these classes.

By contrast, for **average-hard (saturated) attention** (AHAT), which distributes weight uniformly across all positions attaining the maximum attention score, Hao, Angluin and Frank's Proposition 1 compares restricted UHAT with AHAT: AHAT recognizes $\mathrm{MAJORITY} \notin \mathsf{AC}^0$, by a construction they credit to Pérez et al. (their §4.4). Merrill, Sabharwal and Smith (2022, Theorem 5) place AHAT$(\mathbb{F})$ transformers whose internal functions are **size-preserving** within non-uniform $\mathsf{TC}^0$.

## Proof sketch

The argument is derived here. A word of $m$ letters is read as an [end-marked input](../transformer-recognizers/end-marked.md) of length $m+1$. An initial [activation value](../transformer-recognizers/generalized-and-unique-hard-attention/activations-2.md) is determined by the symbol and the position, so at most $(|\Sigma|+1)(m+1)$ values occur on the words of length $m$. A value in the next layer is determined by a value of the layer below and by the $H$ head outputs, which are again values of the layer below. So if $N$ values can occur in one layer, at most $N^{H+1}$ can occur in the next, and for fixed $K$ and $H$ the number stays polynomial in $m$.

For each layer, each position and each value, a circuit decides whether the activation at the position is this value. For an initial activation it reads the code of at most one letter. Further up, a head with a given query value outputs $b$ exactly when some position $j$ that it sees (every position if there is no mask) has the value $b$, no position that it sees has a higher score, and no earlier position that it sees has the same score. Each score depends only on the query value and on the value at the position. This is a condition of constant depth on the circuits of the layer below, so each layer adds a constant depth and a polynomial size.

At the last position the circuits for the values that the output function accepts are joined by an $\mathsf{OR}$. For $s \ge 1$ an $\mathsf{AND}$ over the positions checks that each block of $s$ bits encodes a letter; on lengths that are not divisible by $s$ the answer is no. For $s = 0$ the answer is no on positive lengths and constant on length $0$.

## Background

- [Hard-attention transformers cannot compute Parity or 2-Dyck](hard-attention-cannot-compute-parity.md): impossibility of Parity via random restrictions
- [Parity is not in AC0](../../../../TheoryOfComputation/circuit-complexity/lower-bounds-for-restricted-circuits/lower-bounds-for-ac0-circuits/parity-not-in-ac0.md): Furst–Saxe–Sipser lower bound placing Parity outside non-uniform AC0

## Sources

- Y. Hao, D. Angluin, and R. Frank, *Formal language recognition by hard attention transformers: perspectives from circuit complexity*, Transactions of the Association for Computational Linguistics 10 (2022), 800–810, Theorem 1, Corollary 2, and Proposition 1. <https://doi.org/10.1162/tacl_a_00490>
- W. Merrill, A. Sabharwal, and N. A. Smith, *Saturated transformers are constant-depth threshold circuits*, Transactions of the Association for Computational Linguistics 10 (2022), 843–856, Theorem 5. <https://doi.org/10.1162/tacl_a_00493>
