# Cut elimination for the classical sequent calculus with single-formula succedents

Let $L$ be a first-order language and $X$ an infinite set of variables with decidable equality. A sequent $\Gamma \Rightarrow \varphi$ consists of a finite list $\Gamma$ of $L$-formulas with free variables in $X$ and one such formula $\varphi$; $\varphi, \Gamma$ denotes the list $\Gamma$ with $\varphi$ added in front. Every sequent that is derivable in the [classical sequent calculus with cut](sequent.md) is derivable in the [cut-free sequent calculus](cut-free-sequent.md).

Both calculi have assumption, ex falso, a right and a left rule for $\to$ and for $\forall$, reductio, reflexivity of equality, substitution of equal terms, and one structural rule: from $\Gamma \Rightarrow \varphi$ infer $\Delta \Rightarrow \varphi$ whenever every formula of $\Gamma$ occurs in $\Delta$. The calculus with cut has one more rule: from $\Gamma \Rightarrow \varphi$ and $\varphi, \Gamma \Rightarrow \psi$ infer $\Gamma \Rightarrow \psi$.

The proof is semantic. The finite lists of formulas are the worlds of a Kripke model: $\Delta$ is above $\Gamma$ when every formula of $\Gamma$ occurs in $\Delta$, and the domain is the set of $L$-terms with variables in $X$. A list $\Gamma$ forces

- $\bot$ or an atomic formula $\varphi$ if $\Gamma \Rightarrow \varphi$ is derivable without cut;
- $\varphi \to \psi$ if every list above $\Gamma$ that forces $\varphi$ also forces $\psi$;
- $\forall y\, \varphi(y)$ if it forces $\varphi(t)$ for every term $t$.

Every rule, cut included, preserves forcing: if $\Gamma \Rightarrow \varphi$ is derivable with cut, then for every substitution $\sigma$ of terms for the free variables, a list that forces $\sigma(\psi)$ for each $\psi$ in $\Gamma$ forces $\sigma(\varphi)$. For reductio, the reason is that a list that forces $\neg\neg\varphi$ forces $\varphi$. For the substitution of equal terms, it is that a list from which $s = t$ is derivable without cut forces $\varphi(s)$ if and only if it forces $\varphi(t)$.

By induction on the depth of $\varphi$, every list that contains $\varphi$ forces it, and if $\Gamma$ forces $\varphi$, then $\Gamma \Rightarrow \varphi$ is derivable without cut. For $\forall y\, \varphi(y)$ the second part takes a variable that is free neither in $\Gamma$ nor in $\varphi$; there is one because $X$ is infinite. So if $\Gamma \Rightarrow \varphi$ is derivable with cut, then $\Gamma$ forces its own members, hence $\varphi$, and $\Gamma \Rightarrow \varphi$ is derivable without cut.

## Sources

- G. Gentzen, "Untersuchungen über das logische Schließen I", *Mathematische Zeitschrift* 39:176–210, 1935, Section III: the Hauptsatz for the calculus LK, which has several formulas on the right instead of reductio and no rules for equality. Read in the English translation, "Investigations into logical deduction", in M. E. Szabo (ed.), *The Collected Papers of Gerhard Gentzen*, North-Holland, 1969, Section III, 2.5 and §3.
- S. R. Buss, "An introduction to proof theory", in S. R. Buss (ed.), *Handbook of Proof Theory*, Elsevier, 1998, Chapter I, Section 2.4.2: cut elimination for LK, <https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookI/ChapterI.pdf>
- H. Herbelin and G. Lee, "Forcing-based cut-elimination for Gentzen-style intuitionistic sequent calculus", in *Logic, Language, Information and Computation (WoLLIC 2009)*, Lecture Notes in Computer Science 5514, Springer, 2009, pp. 209–217, Definition 8 and Theorems 9 and 15: the method, for an intuitionistic calculus with $\to$ and $\forall$, <https://inria.hal.science/inria-00381554v1/file/wollic-HerLee09-kripke-cut-elim.pdf>
- The statement for the calculus with reductio and rules for equality, and its proof, are derived here.
