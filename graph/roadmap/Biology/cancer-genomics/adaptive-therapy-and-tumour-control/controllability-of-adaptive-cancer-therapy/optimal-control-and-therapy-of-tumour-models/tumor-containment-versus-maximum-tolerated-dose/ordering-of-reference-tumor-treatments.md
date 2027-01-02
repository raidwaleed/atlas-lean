# Ordering of reference tumor treatments

This page concerns a tumor made of treatment-sensitive and fully resistant cells. It compares the model's reference treatments: no treatment, containment, intermittent containment, delayed and immediate maximal tolerated dose, and their idealized versions. The comparison covers time to treatment failure and the resistant population over time.

**Model.** A tumor consists of treatment-sensitive cells $S$ and fully resistant cells $R$, with total size $N=S+R$, under a treatment level $L(t)\in[0,L_{\max}]$ that is strongly piecewise $C^1$ (there are times $0=t_0<t_1<\dots<t_m$ such that on each $[t_k,t_{k+1})$ and on $[t_m,\infty)$, $L$ coincides with a $C^1$ function defined on a neighbourhood of that interval):

$$\frac{dN}{dt}=f_N(N,R,L),\qquad \frac{dR}{dt}=f_R(N,R),$$

where, on $R_0\le R\le N\le N_{\rm crit}$, $f_N$ is non-increasing in $L$ and positive when $L=0$ (untreated tumors grow), and $f_R$ is positive and non-increasing in $N$ (resistant cells always grow, but more slowly in larger tumors: competition); moreover $f_N$ and $f_R$ are $C^1$ on a neighbourhood of $\{R_0\le R\le N\le N_{\rm crit},\ 0\le L\le L_{\max}\}$, and $R(t)<N(t)$ for all $t$. No monotonicity of the sensitive growth rate in $R$ is assumed, so Norton–Simon chemotherapy models and mutations from sensitive to resistant cells are included. Here $L_{\max}$ is the treatment level of the maximal tolerated dose. Treatment fails when $N$ exceeds a tolerable size $N_{\rm tol}\ge N_0$; the patient dies at $N_{\rm crit}\ge N_{\rm tol}$.

Treatments, with their subscripts:

- *No treatment* (noTreat): $L\equiv0$.
- *MTD* (MTD): $L\equiv L_{\max}$.
- *Delayed MTD* (del-MTD): no treatment until $N$ first reaches $N_{\rm tol}$, then $L_{\max}$ forever.
- *Containment at $N_{\rm tol}$* (Cont): no treatment until $N=N_{\rm tol}$, then the dose that keeps $dN/dt=0$ while possible, then $L_{\max}$.
- *Intermittent containment* (Int): no treatment until $N=N_{\rm tol}$, then keep $N$ between a lower threshold $N_{\min}<N_{\rm tol}$ and $N_{\rm tol}$ as long as possible with $L\le L_{\max}$, then $L_{\max}$.

The idealized versions may remove sensitive cells arbitrarily fast:

- *Ideal MTD* (idMTD) removes all sensitive cells at once.
- *Delayed ideal MTD* (del-idMTD) lets the tumor grow to $N_{\rm tol}$ and then removes all sensitive cells at once.
- *Ideal containment* (idCont) lets it grow to $N_{\rm tol}$ and holds $N=N_{\rm tol}$ while sensitive cells remain.
- *Ideal intermittent containment* (idInt) lets it grow to $N_{\rm tol}$ and then keeps $N$ between $N_{\min}\le N_{\rm tol}$ and $N_{\rm tol}$ while sensitive cells remain.

For a treatment $X$, $t_X$ is its time to treatment failure (the first time $N$ exceeds $N_{\rm tol}$; under the idealized treatments, the time $R$ reaches $N_{\rm tol}$). $R_X(t)$ is its resistant population at time $t$. All compared treatments start from the same initial condition $(R(0),N(0))=(R_0,N_0)$.

**Proposition.** $t_{\rm idMTD}\le t_{\rm del\text{-}idMTD}\le t_{\rm idInt}\le t_{\rm idCont}$, and $R_{\rm noTreat}\le R_{\rm Cont}\le R_{\rm Int}\le R_{\rm del\text{-}MTD}\le R_{\rm MTD}\le R_{\rm idMTD}$ at every time up to which none of these tumors has exceeded the size $N_{\rm crit}$.

## Depends on

- [Sensitive–resistant tumor model in total-size coordinates](../../model-6.md)
- [Solution under a treatment](../../is-solution-3.md)
- [Containment at the tolerable size](../../is-containment.md)

## Proof depends on

- [Dose ordering of resistant populations](../../resistant-le-of-dose-le.md)
- [Containment minimizes resistant tumor burden](containment-minimizes-resistant-tumor-burden.md)
- [Ideal containment and ideal MTD bound outcomes](ideal-containment-and-ideal-mtd-bound-outcomes.md)

## Sources

- Frank Alvarez, Yannick Viossat, "Tumor containment for Norton-Simon models", arXiv:2211.17041: Section 2 (Model 4, treatments); Proposition 6 (intermittent treatments) and Proposition 7 (comparison between all reference treatments), items a1) and b). <https://doi.org/10.48550/arXiv.2211.17041> Published version: Journal of Mathematical Biology 88 (2024) 41, <https://doi.org/10.1007/s00285-024-02062-3>.
