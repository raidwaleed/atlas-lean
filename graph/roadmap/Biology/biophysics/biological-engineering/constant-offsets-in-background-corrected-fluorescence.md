# Constant offsets in background-corrected fluorescence

Let $R$ and $B$ be disjoint finite sets of pixels with $n \ge 1$ and $m \ge 1$ pixels, let $I_k \in \mathbb{R}$ be the readings of the pixels, and let $c \in \mathbb{R}$. The readings $I_k + c$ have the same [background-corrected integrated estimate](background-corrected-integrated-bead-fluorescence.md) as the readings $I_k$:

$$
\sum_{i\in R} (I_i + c) - \frac{n}{m}\sum_{j\in B} (I_j + c) = \sum_{i\in R} I_i - \frac{n}{m}\sum_{j\in B} I_j.
$$

## Sources

- J. C. Waters, [“Accuracy and precision in quantitative fluorescence microscopy”](https://doi.org/10.1083/jcb.200903097), *Journal of Cell Biology* (2009), “Background fluorescence reduces dynamic range and decreases SNR,” equation for object fluorescence.
