# Signature of a one-variable modal formula

A signature is a finite set of predicate symbols. The signature $\mathrm{sig}(\varphi)$ of a [formula of the one-variable fragment](formulas-of-the-one-variable-modal-fragment.md) $\varphi$ is the finite set of the predicate symbols that occur in $\varphi$. By recursion on the formula:

- $\mathrm{sig}(p(x))=\{p\}$ and $\mathrm{sig}(\top)=\varnothing$;
- $\mathrm{sig}(\neg\varphi)=\mathrm{sig}(\exists x\,\varphi)=\mathrm{sig}(\Diamond\varphi)=\mathrm{sig}(\varphi)$;
- $\mathrm{sig}(\varphi\wedge\psi)=\mathrm{sig}(\varphi)\cup\mathrm{sig}(\psi)$.

## Sources

- Agi Kurucz, Frank Wolter and Michael Zakharyaschev, "Deciding the existence of interpolants and definitions in first-order modal logic", *Logical Methods in Computer Science* 21(4):6, 2025, doi:10.46298/lmcs-21(4:6)2025; arXiv:2303.04598v4, <https://arxiv.org/abs/2303.04598v4>: Section 2 (the one-variable fragment).
