# Bias of the background-corrected integrated fluorescence

Let $R$ and $B$ be disjoint finite sets of pixels with $n \ge 1$ and $m \ge 1$ pixels, fixed in advance. Let the readings $I_k$ of the pixels $k$ be random variables with finite expectations $\mathbb E I_k = s_k + b_k$, where the real numbers $s_k$ (signal) and $b_k$ (background) are not random. Let

$$
F = \sum_{i \in R} s_i, \qquad \bar b_R = \frac1n \sum_{i \in R} b_i, \qquad \bar b_B = \frac1m \sum_{j \in B} b_j .
$$

Then the [background-corrected integrated estimate](background-corrected-integrated-bead-fluorescence.md) $\widehat F=\sum_{i\in R} I_i - \frac nm\sum_{j\in B} I_j$ satisfies

$$
\mathbb E\widehat F-F=n(\bar b_R-\bar b_B)-\frac{n}{m}\sum_{j\in B}s_j.
$$

## Remarks

These remarks are not part of the formal statement. The reason of the identity: with the pixel sets $R$ and $B$ fixed and the readings integrable, apply linearity of expectation to both finite sums and subtract the signal total $F$ on $R$.

Suppose the detector is linear and unsaturated, with deterministic signal $s_k\ge0$ and background $b_k$, and assume no bead light enters $B$. Then the last term vanishes, and

$$
\mathbb E\widehat F-F=n(\bar b_R-\bar b_B).
$$

Thus equal mean backgrounds suffice for an unbiased estimate; independence of the pixel noises is not necessary. The target is the signal *inside the chosen region*, not the brightness of the entire bead in three dimensions.

## Sources

- J. C. Waters, [“Accuracy and precision in quantitative fluorescence microscopy”](https://doi.org/10.1083/jcb.200903097), *Journal of Cell Biology* (2009), “Background fluorescence reduces dynamic range and decreases SNR,” equation for object fluorescence. The section recommends nearby background measurements when background is inhomogeneous. The bias identity above is the finite-sum form of that warning.
