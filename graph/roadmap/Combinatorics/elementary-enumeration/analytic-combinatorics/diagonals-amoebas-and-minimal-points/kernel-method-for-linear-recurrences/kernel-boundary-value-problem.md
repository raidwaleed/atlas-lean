# Boundary-value problem for a constant-coefficient recurrence

Fix $d\ge1$, a finite set $E\subset\mathbb Z^d$ of shifts and complex constants $(c_{\boldsymbol s})_{\boldsymbol s\in E}$. Compare vectors coordinatewise.

- A **boundary set** is a set $B\subseteq\mathbb N^d$ that is closed downwards: if $\boldsymbol r\in B$, $\boldsymbol r'\in\mathbb N^d$ and $\boldsymbol r'\le\boldsymbol r$, then $\boldsymbol r'\in B$. Its complement is $Z=\mathbb N^d\setminus B$; either set may be empty. **Boundary values** are complex numbers $(b_{\boldsymbol r})_{\boldsymbol r\in B}$.
- An array $(a_{\boldsymbol r})_{\boldsymbol r\in\mathbb N^d}$ of complex numbers, read as $a_{\boldsymbol t}=0$ for every $\boldsymbol t\in\mathbb Z^d\setminus\mathbb N^d$, is a **solution** of the boundary-value problem $(E,c,B,b)$ when $a_{\boldsymbol r}=b_{\boldsymbol r}$ for all $\boldsymbol r\in B$ and

    $$a_{\boldsymbol r}=\sum_{\boldsymbol s\in E}c_{\boldsymbol s}\,a_{\boldsymbol r-\boldsymbol s}\qquad(\boldsymbol r\in Z).$$

See [Valley of a finite set of shifts](valley-of-a-finite-set-of-shifts.md) and [Kernel polynomial of a constant-coefficient recurrence](kernel-polynomial.md).

See [Boundary series of a boundary-value problem](boundary-series.md), [Interior series of a boundary-value problem](interior-series.md), [Known series of a boundary-value problem](known-series.md) and [Unknown series of a boundary-value problem](unknown-series.md).

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §2.3, (2.4), printed p. 48, for the recurrence; and (2.6), printed pp. 50–51, for the boundary setup with nonzero valley. The extension of that setup to zero valley is introduced here. [Author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf)
