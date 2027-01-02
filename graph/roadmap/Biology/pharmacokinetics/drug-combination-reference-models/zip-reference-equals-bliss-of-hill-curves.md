# The zero interaction potency reference is Bliss independence of the fitted Hill curves

For $j=1,2$, fix a dose $x_j\ge 0$, a potency parameter $m_j>0$ and a real Hill exponent $\lambda_j$. The single-agent Hill responses have baseline $0$ and increment $1$:

$$
y_j(x_j) = \frac{(x_j/m_j)^{\lambda_j}}{1+(x_j/m_j)^{\lambda_j}}.
$$

Real powers use $0^0=1$ and $0^t=0$ for every real $t\ne 0$, including negative $t$.

**Definition (zero interaction potency reference).** In the zero interaction model, adding drug $2$ at dose $x_2$ to drug $1$ sets the baseline to $y_2(x_2)$ and the increment to $1-y_2(x_2)$ without changing $m_1$ or $\lambda_1$. The two orders give the predictions

$$
\begin{aligned}
y^{1 \leftarrow 2}_{\mathrm{ZIP}} &= y_2(x_2) + \bigl(1 - y_2(x_2)\bigr) y_1(x_1), \\
y^{2 \leftarrow 1}_{\mathrm{ZIP}} &= y_1(x_1) + \bigl(1 - y_1(x_1)\bigr) y_2(x_2).
\end{aligned}
$$

**Theorem.** The predictions agree. With $A = (x_1/m_1)^{\lambda_1}$ and $B = (x_2/m_2)^{\lambda_2}$, their common value is

$$
\begin{aligned}
y_{\mathrm{ZIP}} &= \frac{1 + A + B}{1 + A + B + AB} \cdot \frac{A + B + AB}{1 + A + B} \\
&= \frac{A + B + AB}{(1+A)(1+B)} \\
&= y_1(x_1) + y_2(x_2) - y_1(x_1) y_2(x_2).
\end{aligned}
$$

That is, the zero interaction potency reference coincides with Bliss independence applied to the two fitted Hill curves.

## Proof sketch

Argument given here; not taken from the source.

Write $y_1(x_1) = A/(1+A)$ and $y_2(x_2) = B/(1+B)$. Then

$$y^{1 \leftarrow 2}_{\mathrm{ZIP}} = \frac{B}{1+B} + \frac{1}{1+B}\cdot\frac{A}{1+A} = \frac{B(1+A) + A}{(1+A)(1+B)} = \frac{A + B + AB}{(1+A)(1+B)},$$

Which is symmetric in $A$ and $B$, hence equal to $y^{2 \leftarrow 1}_{\mathrm{ZIP}}$. Expanding the Bliss expression gives $\frac{A}{1+A} + \frac{B}{1+B} - \frac{AB}{(1+A)(1+B)} = \frac{A(1+B) + B(1+A) - AB}{(1+A)(1+B)} = \frac{A + B + AB}{(1+A)(1+B)}$, the same quantity. The model therefore sits between the two classical references: it is derived from a potency argument in the manner of dose addition, yet evaluates to probabilistic independence. Here $A,B\ge0$, so the formula is defined for every dose pair.

## Sources

- B. Yadav, K. Wennerberg, T. Aittokallio and J. Tang, "Searching for drug synergy in complex dose–response landscapes using an interaction potency model", Computational and Structural Biotechnology Journal 13 (2015), 504–513, Section 2.2, Eqs. (12)–(16) and Appendix A1, <https://doi.org/10.1016/j.csbj.2015.09.001>, PMCID: PMC4759128 (not read; unverified). The extension to arbitrary real exponents is proved here.
- C. I. Bliss, "The toxicity of poisons applied jointly", Annals of Applied Biology 26 (1939), 585–615 (not read; unverified).
