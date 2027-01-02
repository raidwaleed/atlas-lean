# Matched control contrasts and the missing cloud phase intervention

Compare two reference climates $b\in\{0,1\}$ in the same atmospheric model at fixed external forcing. Apply the same prescribed monthly sea surface temperature anomalies on corresponding grid cells. Hold sea ice at each control's own values. Matching the anomalies does not require matching the reference ice masks.

For a given comparison time, let $x_b$ be the anomaly pattern on the ice-free cells of control $b$. Assume a linear response $Y_b=L_b(x_b)$ for the change in globally averaged net downward flux at the top of the atmosphere. Let $T_b\ne0$ be the global mean surface temperature change, including the contributions from ice-free water, land and sea ice relative to that control. Write $R_b=Y_b/T_b$.

The two responses determine the contrast for the joint change of controls:

$$
R_1-R_0=\frac{Y_1-Y_0}{T_1}+Y_0\left(\frac1{T_1}-\frac1{T_0}\right).
$$

This is not in general a contrast for cloud phase alone. Let $R_*$ be the globally normalized response in a matched comparison that changes only the partition of cloud water between liquid and ice relative to control $0$. Require a nonzero global temperature change in that comparison. Then

$$
R_1-R_0=(R_*-R_0)+(R_1-R_*).
$$

The two control records alone do not in general determine $R_*-R_0$. If $x_0\ne0$ and the phase comparison permits any linear response map, there are two choices giving different contrasts for the same records, even with the pattern, mask and temperature change fixed at their control $0$ values. This is a statement about the model assumptions. Physical attribution requires a comparison or constraint isolating cloud phase and independent evidence for its radiative effect.

## Remarks

The source's claims beyond the statement above. The HadAM3 comparison is a protocol, not a measured contrast here (Bloch-Johnson et al., 2024, §§3.1–3.2.2, Fig. 4 (not read; unverified)). Use identical monthly AMIP sea surface temperature anomalies for 1871–2015 relative to 1971–2020, with forcing agents at preindustrial values. Switch both monthly control fields, sea surface temperature and ice fraction, from the HadCM3 preindustrial control to the 1971–2020 AMIP climatology. Keep sea ice at the respective control values within each experiment. This joint switch is not a cloud-phase intervention.

## Depends on

- [Effective global feedback without division by ocean warming](effective-global-feedback-without-division-by-ocean-warming.md): compute the global ratio separately for each control.
- [Green’s-function flux response to an ocean warming pattern](ocean-warming-pattern-response.md): each control has its own ice-free domain and response map.
- [Linear climate feedback decomposition and feedback gain](linear-climate-feedback-decomposition.md): use the net downward sign convention, not a positive damping convention.

## Proof depends on

- [Linear map](../../../Algebra/modules/linear-map.md): two models can share the same two control records but assign different linear responses to the phase-only comparison.

## Sources

The contrast identities and the non-identification result are derived here. The protocol supplies no numerical estimate or attribution in these statements.

- J. Bloch-Johnson et al., [*The Green’s Function Model Intercomparison Project (GFMIP) Protocol*](https://centaur.reading.ac.uk/115194/), J. Adv. Model. Earth Syst. 16 (2024), e2023MS003700. For anomalies and forcing, §3.1, pp. 9–10 (not read; unverified). For the two controls, §3.2.1, pp. 11–12, Fig. 4a–h (not read; unverified). For preindustrial forcing in the HadAM3 tests, §3.2.2, p. 12 (not read; unverified).
