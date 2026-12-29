# Internalisation of finite sets of Lambek formulas

A meta-formula internalises a finite set of formulas in a bracketed calculus when it lets every formula of the set be used as often as needed, as an extra axiom, in the antecedent of a sequent, while its image in the Lambek calculus extended by an exponential is derivable from the exponentials of the formulas.

**Definition.** Fix two distinct variables $s$ and $q$. Sequents of the calculi below are written $\Xi \to C$.

1. ${!}\mathbf{L}^{*}$ is the calculus $\mathrm{SLC}^{\mathbf 1}_\Sigma$ of the [Lambek calculus with subexponentials](lambek-calculus-with-subexponentials.md) for a signature $\Sigma$ with one label, which allows weakening, contraction and exchange; ${!}$ denotes its modality. (The page on the [Lambek calculus with a relevant modality](lambek-calculus-with-a-relevant-modality.md) uses the same symbol for another calculus.)
2. Let $A$ range over the formulas of [Morrill's calculi](morrill-s-calculi-with-brackets-and-a.md) without the additive connectives $\wedge$ and $\vee$. The *$\pi_q$-projection* of such a formula is the formula of ${!}\mathbf{L}^{*}$ given by $\pi_q(q) = \mathbf 1$, $\pi_q(p) = p$ for every other variable $p$, $\pi_q(\mathbf 1) = \mathbf 1$, $\pi_q(A \cdot B) = \pi_q(A) \cdot \pi_q(B)$, $\pi_q(A \backslash B) = \pi_q(A) \backslash \pi_q(B)$, $\pi_q(B / A) = \pi_q(B) / \pi_q(A)$, $\pi_q({!}A) = {!}\pi_q(A)$ and $\pi_q(\langle\rangle A) = \pi_q([]^{-1}A) = \pi_q(A)$. On a meta-formula with no stoups, that is, a finite sequence of tree terms, it acts term by term and erases brackets: $\pi_q(\Gamma_1, \dots, \Gamma_k) = \pi_q(\Gamma_1), \dots, \pi_q(\Gamma_k)$ and $\pi_q([\Xi]) = \pi_q(\Xi)$. The projection of a sequent $\Xi \to C$ is $\pi_q(\Xi) \to \pi_q(C)$.
3. Let $\mathcal L$ be a calculus whose sequents are the sequents of Morrill's calculi with no stoups and no additive connectives. It is *$\pi_q$-sound in ${!}\mathbf{L}^{*}$* if the $\pi_q$-projection of every sequent derivable in $\mathcal L$ is derivable in ${!}\mathbf{L}^{*}$.
4. Let $\mathcal A = \{A_1, \dots, A_N\}$ be a finite set of formulas of ${!}\mathbf{L}^{*}$, that is, formulas without bracket modalities and additive connectives, and $\Phi$ a meta-formula with no stoup at any depth. Then $\Phi$ *internalises* $\mathcal A$ in $\mathcal L$ if
   - the sequent $\Phi, s \to s$ is derivable in $\mathcal L$;
   - for every $A_i \in \mathcal A$, all meta-formulas $\Delta_1$, $\Delta_2$ with no stoups and every formula $C$, if $\Phi, \Delta_1, A_i, \Delta_2 \to C$ is derivable in $\mathcal L$, then so is $\Phi, \Delta_1, \Delta_2 \to C$ (the *landing rule* is admissible in $\mathcal L$);
   - the sequent ${!}A_1, \dots, {!}A_N \to \prod \pi_q(\Phi)$ is derivable in ${!}\mathbf{L}^{*}$, where $\prod (E_1, \dots, E_k)$ is the product $E_1 \cdot \ldots \cdot E_k$, and $\mathbf 1$ for $k = 0$.
5. A *Lambek formula* is a formula built from variables other than $q$ by $\cdot$, $\backslash$ and $/$. The calculus $\mathcal L$ *internalises finite sets of Lambek formulas* if every finite set of Lambek formulas is internalised in $\mathcal L$ by some meta-formula.

## Depends on

- [Lambek calculus with subexponentials](lambek-calculus-with-subexponentials.md)
- [Morrill's calculi with brackets and a subexponential](morrill-s-calculi-with-brackets-and-a.md)

## Proof depends on

None.

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, "The multiplicative-additive Lambek calculus with subexponential and bracket modalities", *Journal of Logic, Language and Information* 30:31–88, 2021, doi:10.1007/s10849-020-09320-9; read as arXiv:2008.00075v2, <https://arxiv.org/abs/2008.00075v2>: Section 2 (pp. 5–6), Section 8, Definitions 2–4 (pp. 33–34), and Section 9, Definition 5 (pp. 36–37). The source's ${!}\mathbf{L}^{*}$ is the fragment without additive connectives of ${!}\mathbf{MALC}^{*}$, the multiplicative-additive Lambek calculus with an exponential that allows weakening, contraction and permutation, a particular case of the calculi with subexponentials (Section 2, pp. 5–6). The source defines the projections for the syntax without stoups, together with a variant $\pi$ that keeps $q$ (Definitions 2 and 3, p. 33), and soundness in ${!}\mathbf{MALC}^{*}$ for calculi with additives (Definition 4, p. 34). The source's ${!}\mathbf{MALC}^{*}$ has the cut rule and local contraction with permutation, and derives the same sequents as the cut-free calculus with non-local contraction used here (Section 2, p. 6). The source introduces $q$ as a fresh variable kept out of the grammar (Section 9, pp. 36–37) and does not spell out its Lambek formulae. The page reads the product of the empty sequence as $\mathbf 1$; the source leaves this implicit.
