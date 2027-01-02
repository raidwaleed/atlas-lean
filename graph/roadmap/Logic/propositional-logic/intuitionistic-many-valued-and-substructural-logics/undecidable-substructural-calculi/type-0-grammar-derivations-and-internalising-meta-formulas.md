# Derivations of a type-0 grammar match derivability from an internalising meta-formula

For a calculus that projects soundly into the Lambek calculus extended by an exponential, has the identity axioms for variables, the product rules and the left rule for right division, and internalises the formulas encoding the rules of a type-0 grammar, a word is derivable from the start symbol exactly when the internalising meta-formula followed by the word derives the start symbol.

**Lemma (Kanovich, Kuznetsov and Scedrov).** Let $s$ and $q$ be the designated variables and ${!}\mathbf{L}^{*}$ the calculus of the page on [internalisation of finite sets of Lambek formulas](internalisation-of-finite-sets-of-lambek-formulas.md). Let $\mathcal L$ be a calculus whose sequents are the sequents of [Morrill's calculi](morrill-s-calculi-with-brackets-and-a.md) with no stoups and no additive connectives, which is $\pi_q$-sound in ${!}\mathbf{L}^{*}$, derives the sequent $p \to p$ for every variable $p$, and admits the rules

$$
\frac{\Xi(\Delta_1, A, B, \Delta_2) \to D}{\Xi(\Delta_1, A \cdot B, \Delta_2) \to D}, \qquad \frac{\Delta \to A \quad \Gamma \to B}{\Delta, \Gamma \to A \cdot B}, \qquad \frac{\Gamma \to B \quad \Xi(\Delta_1, C, \Delta_2) \to D}{\Xi(\Delta_1, C / B, \Gamma, \Delta_2) \to D}.
$$

Let $G$ be an [unrestricted grammar](../../../../TheoryOfComputation/automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/csgrammar.md) over finite sets $T$ and $N$ whose productions all have nonempty left sides, whose symbols are named by pairwise distinct variables other than $q$, and whose initial nonterminal is $s$; write $\Rightarrow^*_G$ for [derivation](../../../../TheoryOfComputation/automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/derives.md) in $G$. Let $\mathcal A_G = \{A_1, \dots, A_N\}$ consist of the formula $(x_1 \cdot \ldots \cdot x_k) / (y_1 \cdot \ldots \cdot y_m)$ for each production $x_1 \cdots x_k \to y_1 \cdots y_m$ of $G$ with $m \ge 1$, and of $x_1 \cdot \ldots \cdot x_k$ for each production $x_1 \cdots x_k \to \varepsilon$, products being bracketed to the left. Let $\Phi_G$ be a meta-formula that internalises $\mathcal A_G$ in $\mathcal L$. Then for every $n \ge 0$ and all symbols $a_1, \dots, a_n$ of $G$ (for $n = 0$, the empty word) the following are equivalent:

1. $s \Rightarrow^*_G a_1 \cdots a_n$;
2. the sequent $\Phi_G, a_1, \dots, a_n \to s$ is derivable in $\mathcal L$;
3. the sequent $\Phi_G, \Delta \to s$ is derivable in $\mathcal L$ for some meta-formula $\Delta$ with no stoups that becomes $a_1, \dots, a_n$ when its brackets are erased;
4. the sequent ${!}A_1, \dots, {!}A_N, a_1, \dots, a_n \to s$ is derivable in ${!}\mathbf{L}^{*}$.

## Depends on

- [Internalisation of finite sets of Lambek formulas](internalisation-of-finite-sets-of-lambek-formulas.md)
- [Morrill's calculi with brackets and a subexponential](morrill-s-calculi-with-brackets-and-a.md)
- [Unrestricted grammar](../../../../TheoryOfComputation/automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/csgrammar.md)
- [Derivation in an unrestricted grammar](../../../../TheoryOfComputation/automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/derives.md)

## Proof depends on

- [Cut elimination for the multiplicative-additive Lambek calculus with subexponentials](contractive-subexponential-undecidability/cut-elimination.md): admissibility of cut in ${!}\mathbf{L}^{*}$, used to pass from item 3 to item 4.

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, "The multiplicative-additive Lambek calculus with subexponential and bracket modalities", *Journal of Logic, Language and Information* 30:31–88, 2021, doi:10.1007/s10849-020-09320-9; read as arXiv:2008.00075v2, <https://arxiv.org/abs/2008.00075v2>: Section 9, the type-0 grammars and the set $\mathcal A_G$ (pp. 36–37) and Lemma 1 with its proof (pp. 37–38). The source's type-0 grammars are rewriting systems with a designated starting symbol and terminal alphabet whose rules have nonempty left sides (Section 9, p. 36). The page brackets products to the left; the source writes them without brackets. The page adds the hypothesis that $\mathcal L$ derives $p \to p$ for every variable $p$, which the source's proof of Lemma 1 uses (p. 37) and its statement leaves implicit.
