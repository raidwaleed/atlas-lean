# Equivalent rewards induce the same Bradley–Terry and Plackett–Luce preferences

Let $X$ be a set of prompts, $Y$ a set of responses and $r, r' : X \times Y \to \mathbb{R}$ [equivalent rewards](equivalent-reward-functions.md), that is, $r'(x,y) = r(x,y) + f(x)$ for all $x$ and $y$ and some function $f : X \to \mathbb{R}$.

1. Let $p_r$ and $p_{r'}$ be the [Plackett–Luce models](../plackett-luce.md) with rewards $r$ and $r'$. Then for every prompt $x$, every $K \ge 0$, all responses $y_0, \dots, y_{K-1}$ and every ranking $\tau$,

    $$p_{r'}(\tau \mid y_0, \dots, y_{K-1}, x) = p_r(\tau \mid y_0, \dots, y_{K-1}, x).$$

2. For the preferences of the [Bradley–Terry models](../bradley-terry.md) with rewards $r$ and $r'$, $p_{r'}(y_1 \succ y_2 \mid x) = p_r(y_1 \succ y_2 \mid x)$ for every prompt $x$ and all responses $y_1, y_2$.

## Remarks

Rafailov and coauthors note this under-specification of the Plackett–Luce family. When $X$ and $Y$ are nonempty, $r$ and $r + 1$ are different equivalent rewards with the same probabilities, so a maximum-likelihood estimate of the reward is never unique without a further constraint.

For given prompts and responses, rankings and comparisons drawn from the Plackett–Luce and Bradley–Terry models have the same distribution for any two rewards of one equivalence class, so such preference data cannot distinguish rewards within an equivalence class. This is not part of the formal statement.

## Proof sketch

In each factor of the Plackett–Luce product, every exponential gains the same factor $e^{f(x)}$, which cancels between numerator and denominator; the product is unchanged. The Bradley–Terry preference of $y_1$ over $y_2$ is [the Plackett–Luce weight of the ranking of these two responses that puts $y_1$ first](../plackett-luce-two.md), so the second statement is a case of the first.

## Sources

- R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward Model*, Advances in Neural Information Processing Systems 36 (NeurIPS 2023), doi:10.52202/075280-2338, Lemma 1 (Section 5.1), with proof in Appendix A.5 of the supplementary material. [publisher page](https://proceedings.neurips.cc/paper_files/paper/2023/hash/a85b405ed65c6477a4fe8302b5e06ce7-Abstract-Conference.html)
