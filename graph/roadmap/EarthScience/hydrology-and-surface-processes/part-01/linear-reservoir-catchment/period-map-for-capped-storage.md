# Period map for capped storage

Let $n$ be a positive integer. The capacity $C$, inflows $Q_i$
and demands $D_i$ for $0\le i<n$ are nonnegative real volumes in the same unit.
There is no evaporation or seepage. Add the inflow and withdraw the demand before
spilling any excess. For a real balance $s\le C$, put

$$
S_0(s)=s,\qquad S_{i+1}(s)=\min\{C,S_i(s)+Q_i-D_i\}\quad(0\le i<n).
$$

The period map $F(s)=S_n(s)$ sends $(-\infty,C]$ into itself. Negative balances are allowed
here to describe shortfalls, not reset to zero. Let $A_n=\sum_{i=0}^{n-1}(D_i-Q_i)$
be [net demand](../reservoir-storage-capacity-by-the-sequent-peak-m/suffix-deficit-sum.md).
Start the [deficit](../reservoir-storage-capacity-by-the-sequent-peak-m/required-storage-at.md)
at $K_0=0$ and set $K_{i+1}=\max\{0,K_i+D_i-Q_i\}$ for $0\le i<n$. Write $U=C-K_n$.

Then $F(s)=\min\{s-A_n,U\}$ for every $s\le C$, and the fixed points of $F$ are exactly

$$
\{s\le C:F(s)=s\}=
\begin{cases}
\varnothing & A_n>0,\\
\{U\} & A_n<0,\\
(-\infty,U] & A_n=0.
\end{cases}
$$

This tests only the endpoint. A fixed point need not give nonnegative storage
throughout the period: for some such record with $n=2$, a start $s\in[0,C]$ has
$S_2(s)=s$ and $S_1(s)<0$. And $U$ itself may be negative: this happens for some such
record with $n=1$.

## Remarks

The conditions $n\ge 1$ and $C,Q_i,D_i\ge 0$ describe the setting. The formula for $F$
and the list of its fixed points hold without them, for real numbers of any sign and
for $n=0$. This is not part of the formal statement.

## Sources

The fixed-point classification is derived here. The [full-start balance](../reservoir-storage-capacity-by-the-sequent-peak-m/storage-eq-capacity-sub-required-storage.md)
specifies the order of release and spill.

## Related topics

- [Returning starts in two consecutive storage records](returning-starts-in-two-consecutive-storage-records.md): the starting volumes that return with every intermediate balance in $[0,C]$.
- [Spill-capped storage from an arbitrary initial volume](storage-from-an-arbitrary-start.md)
