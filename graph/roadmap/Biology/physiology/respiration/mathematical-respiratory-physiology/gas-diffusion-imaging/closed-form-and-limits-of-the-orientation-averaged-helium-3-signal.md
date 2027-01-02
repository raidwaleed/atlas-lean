# Closed form and small-b limit of the orientation-averaged helium-3 signal

In the [anisotropic diffusion model of the helium-3 signal in acinar airways](anisotropic-diffusion-model-of-the-helium-3-signal-in-acinar-airways.md),
with $D_L > D_T > 0$ and $S_0 > 0$, let $\bar D = \tfrac13 D_L + \tfrac23 D_T$ and $D_{AN} = D_L - D_T$. For every $b > 0$

$$S(b) = S_0 \exp(-b \bar D) \left(\frac{\pi}{4 b D_{AN}}\right)^{1/2} \exp\Bigl(\frac{b D_{AN}}{3}\Bigr)\, \Phi\bigl[(b D_{AN})^{1/2}\bigr] = S_0\, e^{-b D_T} \left(\frac{\pi}{4 b D_{AN}}\right)^{1/2} \Phi\bigl[(b D_{AN})^{1/2}\bigr],$$

where $\Phi(x) = 1 - \operatorname{erfc}(x) = \frac{2}{\sqrt\pi}\int_0^x e^{-s^2}\,ds$ is the error function, with the [complementary error function](<../../../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/erfc.md>) $\operatorname{erfc}$. Writing $\mathrm{ADC}(b) = -\frac1b \ln\bigl(S(b)/S_0\bigr)$ for $b > 0$,

$$\lim_{b \to 0^+} \mathrm{ADC}(b) = \bar D .$$

## Proof sketch

The substitution $u = \cos\alpha$ in the voxel signal gives

$$\frac{S(b)}{S_0} = \int_0^\pi \frac{\sin\alpha}{2}\, e^{-b(D_L\cos^2\alpha + D_T\sin^2\alpha)}\,d\alpha = \frac{e^{-bD_T}}{2}\int_{-1}^1 e^{-bD_{AN}u^2}\,du ,$$

and the substitution $s = (bD_{AN})^{1/2}u$ gives the second form of $S(b)$. The first form is the same, since $D_T = \bar D - \tfrac13 D_{AN}$. For the limit, [differentiation under the integral sign](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md) shows that the orientation integral, as a function of $b$, has the value $1$ and the derivative $-\int_0^\pi \frac{\sin\alpha}{2}(D_L\cos^2\alpha + D_T\sin^2\alpha)\,d\alpha = -\bar D$ at $b = 0$. So its logarithm has the value $0$ and the derivative $-\bar D$ there.

## Remarks

The source obtains the closed form by averaging the single-airway signal over the uniform orientation density
$\sin\alpha/2$, and states that the apparent diffusion coefficient approaches the orientation-averaged diffusivity
$\bar D$ only in the limit of vanishing $b$.

The approach is from below: by Jensen's inequality $\mathrm{ADC}(b) < \bar D$ for every $b > 0$, since $D_L \ne D_T$.
This is not part of the formal theorem. The hypothesis $D_L > D_T > 0$ is a restriction of this page, under which
$(bD_{AN})^{1/2}$ is real.

## Sources

- D. A. Yablonskiy, A. L. Sukstanskii, J. C. Leawoods, D. S. Gierada, G. L. Bretthorst, S. S. Lefrak, J. D. Cooper and M. S. Conradi, "Quantitative in vivo assessment of lung microstructure at the alveolar level with hyperpolarized ³He diffusion MRI", *Proceedings of the National Academy of Sciences* 99(5) (2002), 3111–3116, <https://doi.org/10.1073/pnas.052594699>; published version (open access; PubMed Central <https://pmc.ncbi.nlm.nih.gov/articles/PMC122481/>), Theory, Equation 5 (the closed form with the error function, after the averaging over $g(\alpha) = \sin\alpha/2$: "Therefore, the signal $S$ can be written as") and the Discussion: the ADC "approaches the true orientation-average value $\bar D$ from below only in the limit of vanishing $b$". The hypothesis $D_L > D_T > 0$ is a page restriction, under which $(bD_{AN})^{1/2}$ is real.
- A. Sukstanskii and D. Yablonskiy, "In vivo lung morphometry with hyperpolarized 3He diffusion MRI: Theoretical background", *Journal of Magnetic Resonance* 190(2) (2008), 200–210, <https://doi.org/10.1016/j.jmr.2007.10.015>; accepted author manuscript in PubMed Central (<https://pmc.ncbi.nlm.nih.gov/articles/PMC2258216/>); equation numbers are those of that manuscript: Equation (2), the orientation-averaged signal in the second form displayed above.
