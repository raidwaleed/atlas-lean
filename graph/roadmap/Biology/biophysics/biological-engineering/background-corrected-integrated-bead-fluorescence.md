# Background-corrected integrated fluorescence

Let $R$ (object) and $B$ (background) be disjoint finite sets of pixels of an image, with $n \ge 1$ and $m \ge 1$ pixels, fixed independently of the observed readings. For raw intensities $I_k \in \mathbb{R}$ of the pixels $k$, all in the same linear detector units, the background-corrected integrated estimate is

$$
\widehat F=\sum_{i\in R} I_i - \frac{n}{m}\sum_{j\in B} I_j.
$$

See [Constant offsets in background-corrected fluorescence](constant-offsets-in-background-corrected-fluorescence.md) for the effect of a constant added to all readings, [Bias of the background-corrected integrated fluorescence](bias-of-background-corrected-integrated-fluorescence.md) for what the estimate estimates, and [Uncertainty from a finite fluorescence background estimate](uncertainty-of-background-corrected-integrated-fluorescence.md) for its variance.

## Remarks

These remarks are not part of the definition. A bright region of a calibration-bead image can include light and detector offset that would be present without the bead. Subtracting an estimated background per pixel accounts for different sizes of the measurement and background regions. The subtraction removes $n$ copies of the background mean, that is, $n/m$ times the background total. A negative result is possible and is not clipped to zero.

## Sources

- J. C. Waters, [“Accuracy and precision in quantitative fluorescence microscopy”](https://doi.org/10.1083/jcb.200903097), *Journal of Cell Biology* (2009), “Background fluorescence reduces dynamic range and decreases SNR,” equation for object fluorescence.
