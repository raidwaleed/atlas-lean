# Deferred acceptance with minority reserves

In the [school-choice model with minority reserves](school-choice-with-minority-reserves.md), the *student-proposing deferred acceptance algorithm with minority reserves* runs as follows. In step 1 every student applies to her most preferred acceptable school, if she has one. Each school $c$ first tentatively accepts, among its applicants, up to $r^m_c$ minority students of highest priority (all of them if there are fewer), then fills its remaining seats, up to capacity $q_c$, with the highest-priority applicants among the rest, and rejects the others. In step $k \ge 2$, every student rejected in step $k-1$ applies to her next acceptable choice, if she has one, and each school applies the same rule to its new applicants together with the students it held after step $k-1$. The algorithm stops at the first step with no rejection, and the tentative matching becomes final: each student gets the school that holds her at this step, or her outside option if no school holds her. The algorithm stops after finitely many steps, since no student applies twice to the same school.

See [Strategy-proof school-choice mechanism](strategy-proof-school-choice-mechanism.md), [Weakly group strategy-proof school-choice mechanism](weakly-group-strategy-proof-school-choice-mechanism.md) and [Strongly group strategy-proof school-choice mechanism](strongly-group-strategy-proof-school-choice-mechanism.md) for properties of mechanisms.

## Sources

- Isa E. Hafalir, M. Bumin Yenmez and Muhammed A. Yildirim, "Effective affirmative action in school choice", Theoretical Economics 8 (2013), 325–363, Sections 2 and 3. <https://doi.org/10.3982/TE1135>
