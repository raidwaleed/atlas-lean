# Memory satisfiability reduces to local bridge satisfiability

There is a computable translation from formulas of $\mathcal{ML}(\mathsf r,\mathsf k)$
to formulas of $\mathcal{ML}(\langle br\rangle)$ that preserves and reflects satisfiability.
On the source side, satisfiability uses initially empty memory. There is no normal form
assumption on the input.

**The translation.** Let $\varphi$ be a formula of $\mathcal{ML}(\mathsf r,\mathsf k)$ and $s$ a
propositional letter that does not occur in $\varphi$. Define $\tau$ on the formulas without $s$ by
$\tau(p)=p$, $\tau(\neg\psi)=\neg\tau(\psi)$, $\tau(\psi\wedge\chi)=\tau(\psi)\wedge\tau(\chi)$ and

$$
\begin{aligned}
\tau(\mathsf k)&=\Diamond s,\qquad \tau(\Diamond\psi)=\Diamond(\neg s\wedge\tau(\psi)),\\
\tau(\mathsf r\psi)&=\bigl(\Diamond s\wedge\tau(\psi)\bigr)\vee
 \bigl(\neg\Diamond s\wedge\langle br\rangle(s\wedge\langle br\rangle(\neg s\wedge\Diamond s\wedge\tau(\psi)))\bigr).
\end{aligned}
$$

Let $\sigma$ be the formula that says that there is [exactly one isolated spy world](isolated-spy-world-in-local-bridge-logic.md),
marked by $s$. Then $\varphi$ is satisfiable with initially empty memory if and only if
$\sigma\wedge\tau(\varphi)$ is satisfiable.

To remember a world not yet in memory, the local bridge steps add an edge to the spy world and
an edge back. The test for known is $\Diamond s$; the translation leaves an already remembered
world unchanged.

## Depends on

- [Monomodal memory logic](monomodal-memory-logic.md)
- [Relation-changing modal logics](relation-changing-modal-logics.md)
- [Kripke model](../../kripke-semantics/kripke-model.md)

## Proof depends on

- [A local bridge formula for exactly one isolated spy world](isolated-spy-world-in-local-bridge-logic.md)
- [Add rel](add-rel.md)
- [Update valuation](update-valuation.md)

## Expansion

First compare the translation with the one in the source, which uses a second letter for bridge worlds. A good expansion gives a page to the correspondence between the memories $S$ and the models in which the edges between $S$ and the spy world have been added in both directions.

**The source's translation.** Fervari, 2014, uses a second letter $b$ for bridge worlds, through which the evaluation enters the model. Here $s$ and $b$ are distinct letters that do not occur in $\varphi$.

- The translation is $\mathrm{Tr}(\varphi)=\langle br\rangle(b\wedge\langle br\rangle(\neg s\wedge(\varphi)'))$, where $(p)'=p$, $(\mathsf k)'=\Diamond s$, $(\neg\psi)'=\neg(\psi)'$, $(\psi\wedge\chi)'=(\psi)'\wedge(\chi)'$, $(\Diamond\psi)'=\Diamond(\neg s\wedge\neg b\wedge(\psi)')$ and $(\mathsf r\psi)'=(\neg\Diamond s\to\langle br\rangle(s\wedge\Diamond\neg s\wedge\langle br\rangle(\Diamond s\wedge(\psi)')))\wedge(\Diamond s\to(\psi)')$ (Definition 5.2.3).
- The extension of a model $(W,R,V)$ by two distinct worlds $e,f\notin W$ has the worlds $W\cup\{e,f\}$ and the relation $R\cup\{(e,e),(f,f)\}$. Its valuation agrees with $V$ on the letters of $\varphi$ and makes $s$ true exactly at $e$ and $b$ true exactly at $f$ (proof of Theorem 5.2.4).
- To prove: for every subformula $\psi$ of $\varphi$, every memory $M\subseteq W$ and every $w\in W$, $\psi$ holds at $w$ in $(W,R,V)$ with memory $M$ if and only if $(\psi)'$ holds at $w$ in the extension with the edge $(e,f)$ and the edges in both directions between $e$ and the worlds of $M$ added (not covered in the source).

**Its constraint.** $\mathit{Cond}_{s,b}$ is the conjunction of $s\wedge[br]\neg s$, $\Box[br]\neg s$, $\Box\Box s$, $\Box[br]\Box\neg s$, $\Box\neg b$ and $\langle br\rangle(b\wedge[br]\neg b\wedge\Box[br]\neg b\wedge\Box\Box b\wedge\Box[br]\Box\neg b\wedge\Box\neg s)$ (Definition 5.2.1). At a world $w$ it is meant to say that $V(s)$ and $V(b)$ are totally connected, that $w$ lies in $V(s)$ and not in $V(b)$, and that no edge joins $w$ to a world outside $V(s)$ or to a world of $V(b)$, in either direction (Proposition 5.2.2). But no world of any model satisfies it, the extension above included. So the proof of Theorem 5.2.4, which reads off a memory model from such a world, has a gap there, and this constraint cannot replace $\sigma$.

To see this, suppose it holds at $w$, and let $u$ be the world to which the last conjunct adds an edge from $w$. In the new model $u$ satisfies $b$ and $[br]\neg b$, so $(u,u)$ is an edge. It also satisfies $\Box\neg s$, and $s$ holds at $w$, so $(u,w)$ is not an edge. Since $u$ is a successor of itself, $\Box[br]\Box\neg b$ at $u$ says that after the edge $(u,w)$ is added, no successor of $w$ satisfies $b$. But $u$ is a successor of $w$.

**The converse in the source.** The proof of Theorem 5.2.4 takes a model $(W,R,V)$ and a world $w$ at which $\mathrm{Tr}(\varphi)\wedge\mathit{Cond}_{s,b}$ holds. It restricts $R$ and $V$ to $W'=\{v\in W:(w,v)\notin R\}$, starts there with empty memory, and puts $R(M_0)=R\cup\{(w,t),(t,w):t\in M_0\}$ for $M_0\subseteq W'$. The claim, by induction on $\psi$, is that for every subformula $\psi$ of $\varphi$, every $v\in W'$ and every $M_0\subseteq W'$, $\psi$ holds at $v$ in this restriction with memory $M_0$ if and only if $(\psi)'$ holds at $v$ in $(W,R(M_0),V)$. As there is no such $w$, the claim holds vacuously, and no memory model is obtained.

## Sources

- R. A. Fervari, *Relation-Changing Modal Logics*, PhD thesis, Universidad Nacional de Córdoba, 2014, §5.2, Definitions 5.2.1 and 5.2.3, Proposition 5.2.2 and Theorems 5.2.4–5.2.5, pp. 58–61, for a translation with two letters and for the representation of memory by edges to a spy world and back (read in the [thesis PDF](https://meals-project.eu/sites/default/files/thesis_0.pdf)). The translation given here, with one letter, its proof and the argument against $\mathit{Cond}_{s,b}$ are derived here.
