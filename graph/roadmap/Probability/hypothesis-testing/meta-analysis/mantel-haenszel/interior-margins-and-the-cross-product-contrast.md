# Interior margins and the cross-product contrast

Let $K\ge 1$ be an integer and $0<\delta\le 1/2$. For each $1\le i\le K$ let
$A_i,B_i,C_i,D_i$ be the nonnegative real entries, in row order, of a $2\times 2$ table
with total $T_i>0$. Suppose both row sums and both column sums are at least $\delta T_i$.
Write

$$
H=\sum_{i=1}^K T_i,\qquad P=\sum_{i=1}^K \frac{A_iD_i}{T_i},\qquad
Q=\sum_{i=1}^K \frac{B_iC_i}{T_i}.
$$

Let $R=P/Q$ when $Q>0$ and $R=0$ otherwise; this is the
[Mantel–Haenszel summary odds ratio](../../../../Biology/epidemiology/sensitivity-specificity-and-predictive-values/case-control-studies/mantel-haenszel/summary-odds-ratio.md). For every $\psi>0$ and $\varepsilon>0$,

$$
Q=0\quad\text{or}\quad |R-\psi|\ge\varepsilon
\qquad\Longrightarrow\qquad
|P-\psi Q|\ge \frac{\delta^2\varepsilon}{4(1+\psi+\varepsilon)}H.
$$

## Proof sketch

This argument is derived here.

In table $i$ put $m=\delta T_i/2$. If $B_i\ge m$ and $C_i\ge m$, then $B_iC_i\ge m^2$. Otherwise
$B_i < m$ or $C_i < m$. Each of $A_i$ and $D_i$ stands in one row or column with $B_i$ and in one with
$C_i$, and every row and column sum is at least $2m$, so $A_i\ge m$ and $D_i\ge m$, and
$A_iD_i\ge m^2$. In both cases $(A_iD_i+B_iC_i)/T_i\ge\delta^2T_i/4$. Summing over $i$ gives
$P+Q\ge\delta^2H/4$.

Next, $|P-\psi Q|\ge\varepsilon Q$: this is clear if $Q=0$, and if $Q>0$, then
$|R-\psi|\ge\varepsilon$ by hypothesis and $|P-\psi Q|=|R-\psi|\,Q$. Finally $P+Q\le|P-\psi Q|+(1+\psi)Q$, so

$$
\varepsilon\,\frac{\delta^2H}{4}\le\varepsilon|P-\psi Q|+(1+\psi)\varepsilon Q
\le(1+\psi+\varepsilon)|P-\psi Q|.
$$

Division by $1+\psi+\varepsilon$ gives the bound.

## Sources

The summary odds ratio page fixes the quotient convention. The deterministic bound is derived here.
