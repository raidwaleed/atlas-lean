# Letters of an iterated image are read by the automaton

Let $\eta \colon A \to A^*$ be a morphism
on an alphabet $A$, let $p \in \mathbb{N}$ and $x \in A$, and when $p \ge 1$ let
$(m_i, a_i)_{i = 0, \dots, p-1}$ be an $x$-admissible sequence (when $p = 0$, no admissible pair is
required). Put $\ell = \sum_{j=0}^{p-1} |\eta^j(m_j)|$, and let $\mathcal{A}_{\eta,x}$ be the
automaton of $\eta$ started at $x$. Then $\eta^p(x)$ has a letter at position $\ell$ (counting
from $0$) exactly when the run of $\mathcal{A}_{\eta,x}$ on the digit word
$|m_{p-1}|\,|m_{p-2}| \cdots |m_0|$ is defined, and in that case this letter is the state in which
the run ends (at $p = 0$, both sides return $x$).

In the source the digit word is $\mathrm{tail}_{\eta,p,x}(\ell)$; by Lemmas 3.3 and 3.9 the
$x$-admissible sequences correspond bijectively to the positions $\ell < |\eta^p(x)|$.

## Sources

- Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for ℤ*, INTEGERS 24 (2024), Article A112, Lemma 3.11, for a substitution $\eta$ and $p \ge 1$; the extension to an arbitrary morphism $\eta \colon A \to A^*$ and $p = 0$ is derived here.
