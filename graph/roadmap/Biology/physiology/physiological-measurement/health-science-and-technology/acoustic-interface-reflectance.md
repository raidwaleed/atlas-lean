# Intensity reflectance at an acoustic tissue interface

For real impedances $Z_1,Z_2$, define the total intensity-reflectance function:

$$
R(Z_1,Z_2)=\left(\frac{Z_2-Z_1}{Z_2+Z_1}\right)^2.
$$

When $Z_1+Z_2=0$, use $x/0=0$.

## Remarks

The source's claims beyond the statement above. A medium's acoustic impedance is its density times its sound speed (§17.7, equation (17.38)). For a plane wave of positive incident intensity at normal incidence on a flat interface, intensity reflectance is the ratio of reflected to incident intensity at the interface (equation (17.39)). With the textbook's rounded fat and muscle impedances of 1.34 and 1.70 in units of $10^6\,\mathrm{kg}/(\mathrm{m}^2\,\mathrm{s})$ (Table 17.5), $R\approx0.014$: about 1.4% of the incident intensity is reflected (Example 17.7).

The model on this page. The two sides are homogeneous, lossless fluids with positive densities $\rho_1,\rho_2$ and sound speeds $c_1,c_2>0$, so their characteristic acoustic impedances are $Z_i=\rho_i c_i$, and $Z_1+Z_2>0$.

This page's own remarks. Echo strength at an ideal interface is governed by acoustic impedance mismatch. The square distinguishes an intensity ratio from a signed pressure-amplitude ratio. An impedance match gives $R=0$ ([matched impedances](intensity-reflectance-self.md)), even when the densities differ. The intensity reflectance compares reflected intensity with incident intensity **at the interface**, not with the intensity of the echo that eventually reaches the receiver. This is not an estimate of the scanner's displayed brightness; return-path attenuation is outside this interface model.

## Sources

- P. P. Urone and R. Hinrichs, [College Physics 2e, §17.7, Ultrasound](https://openstax.org/books/college-physics-2e/pages/17-7-ultrasound), “Ultrasound in Medical Diagnostics,” Table 17.5 and the fat–muscle reflection example.
