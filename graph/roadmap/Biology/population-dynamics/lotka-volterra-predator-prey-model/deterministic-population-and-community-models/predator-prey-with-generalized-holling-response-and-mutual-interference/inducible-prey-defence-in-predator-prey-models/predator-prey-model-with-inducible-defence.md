# Predator–prey model with inducible defence

Let $0 \le \omega < 1$ and $m, \phi, \xi, \delta > 0$. For a real number $v$ with $\phi + v \ne 0$ write

$$a(v) = 1 - \frac{\omega v}{\phi + v}$$

for the *defence factor*. The model, in nondimensional form, is the system of the prey density $u$ and the predator density $v$

$$\dot u = u \Bigl[(1 - u) - \frac{a(v)\, v}{m + a(v)\, u}\Bigr], \qquad \dot v = v \Bigl[\frac{\xi\, a(v)\, u}{m + a(v)\, u} - \delta\Bigr]$$

The right-hand side is defined at the real numbers $u, v$ with $\phi + v \ne 0$ and $m + a(v)\, u \ne 0$. For $u, v \ge 0$ both denominators are positive.

Here $\omega$ is the maximal defence strength, $\phi$ the half-saturation constant of the defence, $\xi$ the conversion rate of eaten prey into predators, $\delta$ the death rate of the predators and $m$ the half-saturation constant of the Holling type II response.

## Remarks

The source's claims beyond the statement above. In this model prey $u$ grows logistically. Predators $v$ consume prey through a Holling type II response, but prey induce a defence that multiplies the attack rate by the factor $a(v)=1-\frac{\omega v}{\phi+v}$.

The Lean definition takes all real values of $\omega, \phi, \xi, \delta, m, u, v$ and reads a quotient with denominator zero as $0$; the conditions above are those of the model.

See [Nonnegativity and boundedness of solutions under inducible defence](nonnegativity-and-boundedness-under-inducible-defence.md).

## Sources

- Sangeeta Saha, Swadesh Pal and Roderick Melnik, "The Role of Inducible Defence in Ecological Models: Effects of Nonlocal Intraspecific Competition", *Studies in Applied Mathematics* 156 (2026), e70253, <https://doi.org/10.1111/sapm.70253>. Preprint version: arXiv:2411.10551 (2024), Section 2 (system (eq:det1), Theorems 2.1–2.2), <https://doi.org/10.48550/arXiv.2411.10551>.
