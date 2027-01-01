# Soundness and safety validation of LR(1) automata

**Grammar.** Fix a context-free grammar $G$ with start symbol $S$. Each symbol $X$ has a set of semantic values, and each production $A \to X_1 \cdots X_r$, with $r \ge 0$, has a semantic action, a function $f$ that sends values $v_1, \dots, v_r$ of $X_1, \dots, X_r$ to a value of $A$. A *token* $(a, v)$ consists of a terminal $a$ and a value $v$ of $a$. Write $X \xrightarrow{v} w$ when the symbol $X$ derives the word $w$ of tokens with semantic value $v$. This is the least relation with two properties: $a \xrightarrow{v} (a, v)$ for each token $(a, v)$; and, for each production as above, if $X_i \xrightarrow{v_i} w_i$ for $i = 1, \dots, r$, then $A \xrightarrow{f(v_1, \dots, v_r)} w_1 \cdots w_r$.

**Automaton.** An LR(1) automaton for $G$ has an initial state $\mathrm{init}$ and a set of non-initial states. It consists of the following data.

- The action table gives for each state and each terminal one action: shift to a non-initial state, reduce by a production, accept, or reject.
- The goto table is a partial map from pairs of a state and a nonterminal to non-initial states.
- Each non-initial state $q$ has an incoming symbol $\mathrm{incoming}(q)$. A shift on the terminal $a$ leads to a state with incoming symbol $a$, and a goto entry for the nonterminal $A$ is a state with incoming symbol $A$.
- Each non-initial state $q$ has two annotations: a word $\mathrm{pastSymbols}(q)$ of symbols, and a finite sequence $\mathrm{pastStates}(q)$ of finite sets of states. They are meant to describe the cells of the stack just below a cell with state $q$; nothing is assumed about them here.

**Interpreter.** The interpreter $\mathrm{parse}(\omega, n)$ runs the automaton on an infinite stream $\omega$ of tokens with fuel $n \in \mathbb{N}$. Its stack holds cells $(q, v)$ of a non-initial state $q$ and a value $v$ of $\mathrm{incoming}(q)$, and it is empty at the start. The current state is the state of the top cell, and it is $\mathrm{init}$ when the stack is empty. Without fuel the interpreter stops and reports that it is out of fuel. Otherwise it spends one unit of fuel and takes the action for the current state and the terminal of the next token.

- *Shift to $q$:* it consumes the next token $(a, v)$ and pushes the cell $(q, v)$.
- *Reduce by $A \to X_1 \cdots X_r$ with semantic action $f$:* it pops $r$ cells $(q_1, v_1), \dots, (q_r, v_r)$, listed from the lowest to the highest, checks that $\mathrm{incoming}(q_i) = X_i$ for each $i$, and pushes the cell $(q', f(v_1, \dots, v_r))$, where $q'$ is the goto entry for $A$ at the state that is current after popping.
- *Accept:* it pops one cell $(q, v)$, checks that $\mathrm{incoming}(q) = S$ and that the stack is now empty, and returns a parse with semantic value $v$ and the remaining input. The next token is not consumed.
- *Reject:* it returns a syntax error.

It returns an *internal error* when there are too few cells to pop, a check fails, or the goto entry is undefined. The checks compare symbols, so equality of terminals and equality of nonterminals are taken to be decidable.

**Safety conditions.** Let the *top symbols* of a non-initial state $q$ be the word $\mathrm{pastSymbols}(q)\,\mathrm{incoming}(q)$, and its *top states* the sequence $\mathrm{pastStates}(q)\,\{q\}$. The top symbols of $\mathrm{init}$ are the empty word, and its top states are the one-term sequence $\{\mathrm{init}\}$. A sequence of sets $\Sigma_m \cdots \Sigma_1$ is a *suffix up to inclusion* of $\Sigma'_r \cdots \Sigma'_1$ if $m \le r$ and $\Sigma_i \supseteq \Sigma'_i$ for $1 \le i \le m$. The safety validator accepts the automaton when the following conditions hold.

- For every shift entry and every goto entry that lead from a state $\sigma$ to a state $q$, $\mathrm{pastSymbols}(q)$ is a suffix of the top symbols of $\sigma$, and $\mathrm{pastStates}(q)$ is a suffix up to inclusion of the top states of $\sigma$.
- For every state $\sigma$ in which some terminal selects a reduction by $A \to \alpha$, $\alpha$ is a suffix of the top symbols of $\sigma$. Moreover, let $\Sigma_m \cdots \Sigma_0$ be the top states of $\sigma$ and $k = |\alpha|$. If $k \le m$, the goto table is defined on $A$ at every state of $\Sigma_k$. If $k > m$, it is defined on $A$ at every state of the automaton.
- Every state in which some terminal selects the action accept is a non-initial state $q$ with $\mathrm{incoming}(q) = S$ and $\mathrm{pastStates}(q) = \{\mathrm{init}\}$, a sequence with one term.

**Theorem.**

1. *Soundness.* If $\mathrm{parse}(\omega, n)$ returns a parse with semantic value $v$ and remaining input $\omega'$, then $\omega = w\omega'$ for a finite word $w$ of tokens with $S \xrightarrow{v} w$. This holds for every LR(1) automaton for $G$, whether or not the safety validator accepts it.
2. *Safety.* If the safety validator accepts the automaton, then $\mathrm{parse}(\omega, n)$ is not an internal error, for every stream $\omega$ of tokens and every fuel $n$.

## Remarks

See [The safety conditions of LR(1) automata ignore lookahead](safety-conditions-of-lr-1-automata-ignore-lookahead.md).

Part 2 also holds if the goto table is only asked to be defined on $A$ at every state that can lie $|\alpha|$ cells down the stack, for every reduction by $A \to \alpha$ in state $\sigma$, since a run needs goto entries at such states only. This is not part of the formal statement.

Both parts also hold if the sets in the annotations $\mathrm{pastStates}(q)$ may be infinite: the interpreter does not read the annotations, and the argument for part 2 uses only which states these sets contain. This is not part of the formal statement.

See [Completeness validation of LR(1) automata](completeness-validation-of-lr-1-automata.md) for the acceptance of the words that $S$ derives.

## Proof sketch

(outline; not compared with the source's proof)

For soundness, the invariant is that the symbols of the states on the stack derive the consumed input.

## Sources

- J.-H. Jourdan, F. Pottier and X. Leroy, "Validating LR(1) parsers", *ESOP 2012*, LNCS 7211, Springer, 2012, pp. 397–416, <https://xavierleroy.org/publi/validated-parser.pdf>: Section 3.1 (Theorem 1, soundness) and Section 3.2 (Theorem 2, safety, and the conditions checked by the safety validator).
