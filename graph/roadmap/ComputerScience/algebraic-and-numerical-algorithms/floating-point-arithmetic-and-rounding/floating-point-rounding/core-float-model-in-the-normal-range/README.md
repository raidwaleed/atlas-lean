# Core floating-point operations in the normal range

These pages treat binary32 addition and multiplication as IEEE 754 specifies them, binary32 addition in Lean's core bit model, and fused multiply-add in Lean's core model of binary64. With rounding to nearest, ties to even, and for finite operands whose exact result lies in the normal range of the format, from the smallest normal to the largest finite number in absolute value, the computed value is the exact result rounded once, the rounding $\mathrm{fl}_p$ of it at the format's precision.

- [Binary32 addition rounds the exact sum in the normal range](binary32-addition-rounds-in-the-normal-range.md)
- [Binary32 addition in Lean's core model in the normal range](binary32-addition-in-the-core-model-in-the-normal-range.md)
- [Binary32 multiplication rounds the exact product in the normal range](binary32-multiplication-rounds-in-the-normal-range.md)
- [Binary64 fused multiply-add rounds the exact result once in the normal range](binary64-fused-multiply-add-rounds-once-in-the-normal-range.md)

## Related topics

- [Binary64 addition rounds the exact sum in the normal range](../../float-model/to-rat-add.md)
- [Binary64 multiplication rounds the exact product in the normal range](../../float-model/to-rat-mul.md)
- [IEEE operations agree with rounding in the normal range](../ieee-operations-agree-with-rounding-in-the-normal-range.md): the statement for $+$, $-$, $\times$ and $\div$ in any binary format, rounding to nearest with ties to even, of which the IEEE 754 binary32 addition and multiplication pages are cases.
