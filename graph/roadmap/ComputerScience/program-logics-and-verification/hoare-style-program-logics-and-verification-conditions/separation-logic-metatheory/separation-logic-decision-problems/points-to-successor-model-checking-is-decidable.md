# Model checking for separation logic with points-to, zero and successor is decidable

There is a single algorithm that, given a formula $A$ of $\mathrm{SL}_{\mathbb N}$, a finite partial heap $h:\mathbb N\rightharpoonup\mathbb N$, and the values of an assignment $\sigma$ on the free variables of $A$, decides whether $\sigma,h\models A$ in the standard interpretation. The algorithm accepts the heap as a finite list of address-value pairs with distinct addresses. For a sentence, the assignment input is empty. The heap may also be empty, and quantifiers still range over all of $\mathbb N$. In other words, satisfaction is a [decidable](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) predicate of the formula, the heap and these values, coded together as one natural number.

## Proof sketch

For the fixed heap $h$, a points-to atom can be eliminated by enumerating the graph of $h$. For each natural number $k$, let $\bar k$ denote the term obtained by applying successor $k$ times to zero. If $\operatorname{dom}(h)$ denotes the domain of $h$, replace $t_1\hookrightarrow t_2$ by

$$
\bigvee_{a\in\operatorname{dom}(h)}\bigl(t_1=\bar a\land t_2=\overline{h(a)}\bigr).
$$

Use false, for example $\neg(0=0)$, for the empty disjunction. The replacement is equivalent at the fixed heap for every assignment, so replacing every occurrence, including under quantifiers, preserves truth. This is a direct way to perform the finite-heap elimination behind Proposition 7.8. After substituting numerals for the given free-variable values, the result is a sentence of successor arithmetic. It is decidable by Presburger arithmetic, interpreting successor as addition of one.

**The source's proof, by splitting quantifiers.** The source reaches Proposition 7.8 in smaller steps. It clears the variables out of the points-to atoms, first out of the addresses and then out of the stored values, until each of these atoms is closed and can be evaluated. Substituting numerals for the given values of the free variables turns $A$ into a sentence with the same truth value at $(\sigma,h)$, so let $A$ be a sentence. Keep $h$ fixed, and call two formulas *equivalent at $h$* if they have the same truth value at $(\tau,h)$ for every assignment $\tau$. A variable is *address-free* in a formula if no points-to atom $t_1\hookrightarrow t_2$ of the formula has it in its address term $t_1$, and *value-free* if none has it in its value term $t_2$. If $h$ is empty, every points-to atom is false, and replacing each by $\neg(0=0)$ already gives a sentence of successor arithmetic, that is, one with equality, zero and successor only. Otherwise let $m=\max\operatorname{dom}(h)$ and $M=\max\{h(a):a\in\operatorname{dom}(h)\}$.

*Prenex form.* Every formula of $\mathrm{SL}_{\mathbb N}$, including one with free variables, has a prenex form with the same free variables and the same truth value for every assignment and every finite heap. Rename the bound variables apart and away from the free variables, push negations past quantifiers by duality, and pull quantifiers past conjunctions and disjunctions when the variable is not free in the other operand. These steps are valid because the domain $\mathbb N$ is nonempty. The source states this claim without proof (proof of Proposition 7.8, p. 22:26). At the fixed heap, $\hookrightarrow$ is a binary relation on $\mathbb N$, so $A$ is an ordinary first-order sentence. It is therefore equivalent at $h$ to a sentence $Q_1x_1\cdots Q_nx_n\,B$ in [prenex form](../../../../../Logic/first-order-logic/automated-deduction/prenex-transformation-preserves-equivalence.md), where $x_1,\ldots,x_n$ are distinct variables, each $Q_i$ is $\exists$ or $\forall$, and $B$ has no quantifier.

*One existential quantifier* (Lemma 7.4, p. 22:25). Let $V$ be a finite set of variables that are address-free in a formula $B$, and let $x$ be a variable that $B$ does not bind (if it does, first rename the bound $x$ to a fresh variable). Write $B^-$ for $B$ with $\neg(0=0)$ in place of every points-to atom whose address term contains $x$, and $s^{m+1}$ for successor applied $m+1$ times. Then $\exists x\,B$ is equivalent at $h$ to

$$
B[x:=\bar 0]\lor\cdots\lor B[x:=\bar m]\lor\exists x\,B^-[x:=s^{m+1}(x)],
$$

and every variable of $V\cup\{x\}$ is address-free in this formula. The first $m+1$ disjuncts cover the values of $x$ up to $m$, and the last one covers the values $k+m+1$ with $k\in\mathbb N$. At such a value of $x$, every address term that contains $x$ has a value above $m$, so its atom is false. The substitutions bring no variable into an address term.

*One universal quantifier.* By the same argument, $\forall x\,B$ is equivalent at $h$ to

$$
B[x:=\bar 0]\land\cdots\land B[x:=\bar m]\land\forall x\,B^-[x:=s^{m+1}(x)],
$$

and every variable of $V\cup\{x\}$ is address-free in this formula too. The source states this case without proof (Lemma 7.4, p. 22:25).

*The whole prefix* (Lemma 7.6 and its proof, p. 22:26). Every prenex formula $Q_1x_1\cdots Q_nx_n\,B$ is equivalent at $h$ to a formula that binds no other variable and in which $x_1,\ldots,x_n$ are all address-free. The proof is by induction on $n$, with nothing to show for $n=0$. For $n\ge 1$, the induction hypothesis gives such a formula for $Q_2x_2\cdots Q_nx_n\,B$, with $x_2,\ldots,x_n$ address-free. It is equivalent at $h$, hence for every value of $x_1$, so one more split, with $V=\{x_2,\ldots,x_n\}$, deals with $Q_1x_1$.

*Stored values.* If $x$ has a value above $M$, so has every value term that contains $x$, and no cell stores such a number. So the last three steps also hold for value terms, with *value-free* in place of *address-free* and $M$ in place of $m$. The source states this without proof (Lemma 7.7, p. 22:26). Apply them in this form to the result of the previous step, brought into prenex form again. Its address terms contain no variable, because $A$ is a sentence, and none of these steps puts one back.

*Closed atoms* (proof of Proposition 7.8, pp. 22:26–22:27). Every variable is now address-free and value-free, so every points-to atom is closed, of the form $\bar a\hookrightarrow\bar b$. It is true if and only if $a\in\operatorname{dom}(h)$ and $h(a)=b$. Replacing it by $0=0$ or $\neg(0=0)$ accordingly leaves a sentence of successor arithmetic that is true if and only if $\sigma,h\models A$, and it is decided as above. Every step can be computed from $A$, the given values and the list for $h$.

The source states its lemmas for a given $\sigma$ and $h$. The split formulas above, which depend only on $h$, and the case of the empty heap are worked out here.

## Depends on

- [Separation logic with points-to, zero and successor](points-to-zero-successor-fragment.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- Decidability of first-order successor arithmetic on the natural numbers, as a fragment of Presburger arithmetic. The source cites Presburger, 1929, for it (Section 7, p. 22:24), and [Quantifier elimination for Presburger arithmetic](../../../../../Logic/first-order-logic/quantifier-elimination-for-presburger-arithmetic/quantifier-elimination-for-presburger-arithmetic.md) states it for the larger theory of $(\mathbb N,0,S,+,<)$.

## Informally uses

- [Prenex transformation preserves equivalence](../../../../../Logic/first-order-logic/automated-deduction/prenex-transformation-preserves-equivalence.md): only for the source's proof.

## Sources

- Sohei Ito and Makoto Tatsuta, *Encoding Peano Arithmetic in a Minimal Fragment of Separation Logic*, Logical Methods in Computer Science 22(2), Article 22, 2026, pp. 22:1–22:30, <https://doi.org/10.46298/lmcs-22(2:22)2026>; read as [arXiv:2507.00465v4](https://arxiv.org/pdf/2507.00465v4.pdf) (published LMCS overlay PDF SHA-256 `93f8c1332e32bc1ead0e539cf03dfb566138a6f818415a707acb230bdc3221c5`). Definition 7.2 and Proposition 7.8 give model checking and its decidability; Section 7 gives the reduction to successor arithmetic, and Proposition 7.9 records the restriction to the free variables. Page numbers: Definition 7.2, p. 22:24; Lemma 7.4, p. 22:25; Lemmas 7.6 and 7.7, p. 22:26; Proposition 7.8, pp. 22:26–22:27; Proposition 7.9, p. 22:27.
