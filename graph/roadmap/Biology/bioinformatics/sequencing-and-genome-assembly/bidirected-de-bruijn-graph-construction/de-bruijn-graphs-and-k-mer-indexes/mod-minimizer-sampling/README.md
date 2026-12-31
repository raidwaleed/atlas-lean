# Mod-minimizer sampling

The mod-minimizer is a $k$-mer sampling scheme that locates an anchor $t$-mer in each window and samples the $k$-mer whose start is the anchor position reduced modulo the window size $w$. With a random-minimizer anchor its density has a closed form that tends to the optimal $1/w$ as $k - t \to \infty$ for fixed $w$; replacing the anchor by a low-density scheme for short $t$-mers (such as the open-closed minimizer) extends that scheme to large $k$.

- [Closed form for the density of the random mod-minimizer](random-mod-minimizer-density.md)

## Related results

- [Extended mod-minimizer](../../ext-mod-minimizer.md)
- [Density of the mod-minimizer via its anchor](../../has-density-mod-minimizer.md)
- [Unique anchors in a window](../../has-repeated-tmer-window-little-o.md)
- [The random mod-minimizer approaches density `1 / w`](../../random-mod-minimizer-density-tendsto.md)
- [The density is at least `1 / w`](../../../../string-indexes-sketches-and-sequence-complexity/fracminhash-sketching/one-div-le.md), for every sampling scheme
