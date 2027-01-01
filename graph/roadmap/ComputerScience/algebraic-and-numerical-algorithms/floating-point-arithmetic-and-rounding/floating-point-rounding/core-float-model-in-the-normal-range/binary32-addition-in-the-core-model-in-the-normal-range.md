# Binary32 addition in Lean's core model in the normal range

Let $a$ and $b$ be finite binary32 encodings in `Float32.Model`, the core bit model of Lean 4, subnormals and signed zeros included, representing rationals $x$ and $y$. If $2^{-126} \le |x + y| \le (2^{24} - 1)\,2^{104}$, then the sum `Float32.Model.add` of $a$ and $b$ is a finite encoding that represents $\mathrm{fl}_{24}(x + y)$, the [rounding](../fl.md) of $x + y$ to 24 significant bits, to nearest with ties to even.

The bounds are the smallest normal and the largest finite binary32 numbers, and they are on the exact sum. The statement is on the bit model; it makes no claim on hardware.

See [Binary32 addition rounds the exact sum in the normal range](binary32-addition-rounds-in-the-normal-range.md) and [Binary64 addition rounds the exact sum in the normal range](../../float-model/to-rat-add.md).

## Sources

- Lean 4 core library, `Float32.Model` and its `add` (`Init/Data/Float/Model/Float32.lean`, Lean v4.36.0), with the binary32 format parameters of `Init/Data/Float/Model/Format/Basic.lean` (not read; unverified).
