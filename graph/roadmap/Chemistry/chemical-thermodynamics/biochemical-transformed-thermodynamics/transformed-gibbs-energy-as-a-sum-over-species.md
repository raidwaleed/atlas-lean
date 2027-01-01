# Transformed Gibbs energy as a sum over species

Use the data and notation of the [transformed Gibbs energy](transformed-gibbs-energy-at-specified-ph-and-pmg.md) $G'$ and the [transformed chemical potentials](transformed-chemical-potential-at-specified-ph-and-pmg.md) $\mu_j'$ of the species. Then

$$
G'=\sum_{j\in J}\mu_j'\,n_j .
$$

The chemical potentials of the free ions in the state need not equal the potentials that the medium fixes.

## Proof sketch

(outline; not compared with the source's proof)

The Euler relation $U=TS-PV+\sum_j\mu_jn_j$ gives $G=\sum_j\mu_jn_j$; substituting the definitions of $n_c(\mathrm H)$ and $n_c(\mathrm{Mg})$ and collecting the coefficient of each $n_j$ gives $\sum_j\mu_j'n_j$. The [Euler relation](../fundamental-relation-of-thermodynamics/euler-relation.md) is written with particle numbers and potentials per particle; with amounts in moles and molar potentials it is the same identity after rescaling both by the Avogadro constant.

## Remarks

The source's claims beyond the statement above. At specified pH only the same computation without the magnesium terms gives

$$
G-n_c(\mathrm H)\,\mu(\mathrm{H^+})=\sum_{j\in J}\bigl(\mu_j-N_{\mathrm H}(j)\,\mu(\mathrm{H^+})\bigr)\,n_j ,
$$

also for a solution without magnesium species.

## Sources

- R. A. Alberty, A. Cornish-Bowden, R. N. Goldberg, G. G. Hammes, K. Tipton and H. V. Westerhoff, *Recommendations for terminology and databases for biochemical thermodynamics*, IUBMB Recommendations, Biophysical Chemistry 155 (2011) 89–103, <https://doi.org/10.1016/j.bpc.2011.03.007>. Section and equation numbers are those of the official IUBMB-hosted author manuscript (August 2010, 53 pages), <https://iubmb.qmul.ac.uk/thermod2/BiochemThermodynamics.pdf>: Section 3, equations (3-1)–(3-4) for Legendre transforms and $G=\sum\mu_jn_j$; Section 5, equations (5-1) and (5-3); Section 7, equation (7-12).
- R. A. Alberty, A. Cornish-Bowden, Q. H. Gibson, R. N. Goldberg, G. G. Hammes, W. Jencks, K. F. Tipton, R. Veech, H. V. Westerhoff and E. C. Webb (IUPAC–IUBMB Panel on Biochemical Thermodynamics), *Recommendations for nomenclature and tables in biochemical thermodynamics* (Recommendations 1994), Pure Appl. Chem. 66 (1994) 1641–1666, reprinted in Eur. J. Biochem. 240 (1996) 1–14. Equation numbers are those of the IUBMB web version, Section 5, <https://iubmb.qmul.ac.uk/thermod/noGreek/th5.html>: equations (46) and (48).
