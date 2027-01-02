# Single-locus cline with dominance in a step environment

**Model.** Let $\lambda > 0$, $\alpha_+ > 0$, $\alpha_- > 0$ and $-1 \le h \le 1$, and consider the step environment

$$
\alpha(x)=\begin{cases}\alpha_+ & x\ge0,\\ -\alpha_- & x<0.\end{cases}
$$

A cline is a continuously differentiable function $P : \mathbb{R} \to (0,1)$ that satisfies

$$
P''(x)+\lambda\,\alpha(x)\,P(x)\bigl(1-P(x)\bigr)\bigl(1+h-2hP(x)\bigr)=0\qquad(x\ne0)
$$

and

$$
P(x)\to0\ (x\to-\infty),\qquad P(x)\to1\ (x\to+\infty),\qquad P'(x)\to0\ (x\to\pm\infty).
$$

Here $P(x)$ is the frequency at $x$ of one of the two alleles at a locus under diffusive migration and selection, $h$ is the coefficient of dominance, and $\lambda$ is the intensity of selection after rescaling by the migration variance.

**Notation.** Put $a_\pm=\sqrt{\lambda\alpha_\pm}$ and $\phi(y,d)=3-2y+3d(1-y)^2$, and for $0<y<1$ and $-1\le d<1$ put

$$
F(y,d)=\frac{2+(1-3d)y+\sqrt3\,\sqrt{1-d}\,\sqrt{\phi(1-y,-d)}}{1-y}.
$$

**Theorem.** There is exactly one $a_0\in(0,1)$ with

$$
a_0^2\,\phi(a_0,h)=\frac{\alpha_+}{\alpha_++\alpha_-},
$$

there is exactly one cline $P$, and $P(0)=a_0$. The cline is given as follows.

- If $h<1$ and $x\ge0$, then, with $Z=F(a_0,h)\,e^{x a_+\sqrt{1-h}}$,

    $$
    P(x)=1-\frac{6(1-h)}{Z+2(1-3h)+(1+3h)Z^{-1}}.
    $$

- If $h>-1$ and $x<0$, then, with $Z=F(1-a_0,-h)^{-1}\,e^{x a_-\sqrt{1+h}}$,

    $$
    P(x)=\frac{6(1+h)}{(1-3h)Z+2(1+3h)+Z^{-1}}.
    $$

- If $h=1$ and $x\ge0$, then, with $B=\frac12\sqrt{12/(1-a_0)-9}$,

    $$
    P(x)=1-\frac{12}{9+4(xa_++B)^2}.
    $$

- If $h=-1$ and $x<0$, then, with $B=\frac12\sqrt{12/a_0-9}$,

    $$
    P(x)=\frac{12}{9+4(xa_--B)^2}.
    $$

The slope at the step is

$$
P'(0)=\sqrt{\frac{\lambda}{3}}\sqrt{\frac{\alpha_+\alpha_-}{\alpha_++\alpha_-}},
$$

so it does not depend on $h$. For a fixed sum $\alpha_++\alpha_-$, the slope is at most its value at $\alpha_+=\alpha_-$, and it tends to $0$ as $\alpha_+\to0$ and as $\alpha_-\to0$.

## Remarks

See [Haldane's cline in a symmetric step environment](../../../../haploid-selection-and-multiplicative-fitnesses/haldane-cline-in-a-symmetric-step-environment.md) for a cline without dominance.

## Proof sketch

(outline; not compared with the source's proof)

Following Haldane, multiply the equation by $2P'$ and integrate on each half-line using $\partial_y(y^2\phi(y,h))=6y(1-y)(1+h-2hy)$: the boundary conditions give $(P')^2=\frac{\lambda\alpha_+}{3}(1-P^2\phi(P,h))$ on $x\ge0$ and $(P')^2=\frac{\lambda\alpha_-}{3}P^2\phi(P,h)$ on $x<0$. Continuity of $P'$ at $0$ forces the equation for $a_0=P(0)$ in the theorem, which has degree four for $h\ne0$ and three for $h=0$, and evaluating the left branch at $x=0$ gives $P'(0)$ in terms of the harmonic mean of $\alpha_+$ and $\alpha_-$, with $h$ cancelling. Integrating the resulting first-order equations $P'=\frac{a_+}{\sqrt3}(1-P)\sqrt{\phi(1-P,-h)}$ and $P'=\frac{a_-}{\sqrt3}P\sqrt{\phi(P,h)}$ with the initial value $a_0$ yields the explicit formulas; $h=0$ and $h=-1$ recover Haldane's classical cases.

## Sources

- Reinhard Bürger, "Two-locus clines on the real line with a step environment", *Theor. Popul. Biol.* 117 (2017), 1-22. <https://doi.org/10.1016/j.tpb.2017.08.002>
- Preprint version (the locators in this item follow its numbering): Reinhard Bürger, *Two-locus clines on the real line with a step environment*, arXiv (2017). Theorem 3.2 (explicit single-locus cline with dominance), Corollary 3.3 (properties; slope independent of dominance), Section 3. <https://doi.org/10.48550/arXiv.1708.03499>
