# Fitted detection probability and length error for IBD blocks

Ralph and Coop search genotype data for blocks shared identical by descent, with the program fastIBD and some
postprocessing. They model which blocks this finds and how long it reports them to be. Their model is a special choice of the
detection probability $c$ and of the density $r$ of the reported length on
[Observed IBD block lengths with missed blocks and length errors](observed-ibd-block-lengths-with-missed-blocks-and-length-errors.md).
On this page all lengths are in centimorgans. For a block of length $x > 0$ put

$$
c(x) = 1 - \frac{1}{1 + 0.077\, x^2 e^{0.54 x}} , \qquad
p(x) = 0.34 \left( 1 - \frac{1}{1 + 0.51\, (x - 1)^+ e^{0.68 (x - 1)^+}} \right) ,
$$

$$
\lambda_+ = 1.4 , \qquad \lambda_-(x) = \min\left( 0.4 + \frac{1}{0.18\, x},\ 12 \right) ,
$$

where $z^+ = \max(z, 0)$. The block is detected with probability $c(x)$. If it is detected, its reported length is $x + E$
with probability $p(x)$, where $E$ has the exponential law with rate $\lambda_+$. Otherwise it is $x - E'$, where $E'$ has the
exponential law with rate $\lambda_-(x)$, conditioned on $E' < x$. So the density of the reported length $y > 0$ of a detected
block is

$$
R(x, y) =
\begin{cases}
p(x)\, \lambda_+ e^{-\lambda_+ (y - x)} & \text{if } y > x , \\
\bigl(1 - p(x)\bigr)\, \dfrac{\lambda_-(x)\, e^{-\lambda_-(x) (x - y)}}{1 - e^{-\lambda_-(x)\, x}} & \text{if } y < x ,
\end{cases}
$$

with $R(x, x) = 0$ by convention. Here $0 < c(x) < 1$ and $\int_0^\infty R(x, y)\, dy = 1$ for every $x > 0$, as the page
linked above asks. That page measures lengths in Morgans. So the functions there are
$\ell \mapsto c(100\, \ell)$ and $(\ell, y) \mapsto 100\, R(100\, \ell, 100\, y)$.

## Depends on

- [Observed IBD block lengths with missed blocks and length errors](observed-ibd-block-lengths-with-missed-blocks-and-length-errors.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Ralph and Coop chose the forms of these functions by looking at simulated data
in which the true blocks are known, and fitted the numbers by maximum likelihood, leaving out reported blocks shorter than
$1$ cM. For the blocks reported by mistake they estimate the mean density $\exp(-13 - 2x + 4.3 \sqrt{x})$ at the length $x$, per
pair and per centimorgan (Equation (2)).

## Sources

- P. Ralph and G. Coop, The geography of recent genetic ancestry across Europe, PLoS Biol. 11 (2013), e1001555, Materials
  and Methods: *Power and False Positive Simulations*, under *Length bias*, with Equation (1), for $c$, $p$ (written $\gamma$
  there), $\lambda_+$ and $\lambda_-$, and *Inferring Ages of Common Ancestors*, Equation (8), for $R$.
  <https://doi.org/10.1371/journal.pbio.1001555> (PMC3646727)
