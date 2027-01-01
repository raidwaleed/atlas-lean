# Transformed chemical potential of a species at specified pH and pMg

Use the data and notation of the [transformed Gibbs energy](transformed-gibbs-energy-at-specified-ph-and-pmg.md): an equilibrium state of a solution with the finite set $J$ of species, among them $\mathrm{H^+}$ and $\mathrm{Mg^{2+}}$, the molar chemical potentials $\mu_j$, the atom counts $N_{\mathrm H}(j)$ and $N_{\mathrm{Mg}}(j)$, and the potentials $\mu(\mathrm{H^+})$ and $\mu(\mathrm{Mg^{2+}})$ that the medium fixes for the two free ions. The transformed chemical potential of species $j$ is

$$
\mu_j'=\mu_j-N_{\mathrm H}(j)\,\mu(\mathrm{H^+})-N_{\mathrm{Mg}}(j)\,\mu(\mathrm{Mg^{2+}})\qquad(j\in J).
$$

See [Transformed chemical potentials of the free hydrogen and magnesium ions](transformed-potentials-of-the-free-hydrogen-and-magnesium-ions.md) for its values at the two free ions, and [Transformed Gibbs energy as a sum over species](transformed-gibbs-energy-as-a-sum-over-species.md) for its use in $G'$.

## Remarks

The source's claims beyond the statement above. At specified pH only, omit the magnesium term: $\mu_j'=\mu_j-N_{\mathrm H}(j)\,\mu(\mathrm{H^+})$. This variant needs no magnesium species in $J$.

## Sources

- R. A. Alberty, A. Cornish-Bowden, Q. H. Gibson, R. N. Goldberg, G. G. Hammes, W. Jencks, K. F. Tipton, R. Veech, H. V. Westerhoff and E. C. Webb (IUPAC–IUBMB Panel on Biochemical Thermodynamics), *Recommendations for nomenclature and tables in biochemical thermodynamics* (Recommendations 1994), Pure Appl. Chem. 66 (1994) 1641–1666, reprinted in Eur. J. Biochem. 240 (1996) 1–14. Equation numbers are those of the IUBMB web version, Section 5, <https://iubmb.qmul.ac.uk/thermod/noGreek/th5.html>: equation (48), the transformed potentials of the species with both terms subtracted.
- R. A. Alberty, A. Cornish-Bowden, R. N. Goldberg, G. G. Hammes, K. Tipton and H. V. Westerhoff, *Recommendations for terminology and databases for biochemical thermodynamics*, IUBMB Recommendations, Biophysical Chemistry 155 (2011) 89–103, <https://doi.org/10.1016/j.bpc.2011.03.007>. Section and equation numbers are those of the official IUBMB-hosted author manuscript (August 2010, 53 pages), <https://iubmb.qmul.ac.uk/thermod2/BiochemThermodynamics.pdf>: Section 5 for the transform at specified pH and Section 7 for the magnesium transform, whose sign is corrected here.
