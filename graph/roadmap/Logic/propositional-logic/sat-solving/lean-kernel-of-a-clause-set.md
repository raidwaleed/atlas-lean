# Autarkies and the lean kernel of a finite clause set

A *literal* is a Boolean variable $x$ or its negation $\neg x$, and a *clause* is a finite set of literals. A *partial assignment* $\alpha$ gives truth values to the variables in some set $\operatorname{dom} \alpha$, which may be empty. It *touches* a clause if some variable of the clause lies in $\operatorname{dom} \alpha$, and it *satisfies* a clause if it makes some literal of the clause true. Let $F$ be a finite set of clauses. An *autarky* for $F$ is a partial assignment that satisfies every clause in $F$ that it touches. The set $F$ is *lean* if no autarky for $F$ touches a clause in $F$.

Among the subsets of $F$ that are lean there is a largest one, $N$, that is, $N$ is lean and every lean subset of $F$ is contained in $N$. It is called the *lean kernel* of $F$. There is an autarky for $F$ that satisfies every clause in $F \setminus N$ and touches no clause in $N$. Moreover, some assignment satisfies every clause in $F$ if and only if some assignment satisfies every clause in $N$.

## Expansion

If $\alpha$ and $\beta$ are autarkies for $F$, then so is the partial assignment that extends $\alpha$ by the values of $\beta$ at the variables outside $\operatorname{dom} \alpha$, and it touches every clause that $\alpha$ or $\beta$ touches. As $F$ is finite, there is an autarky $\alpha$ for $F$ that touches every clause in $F$ that some autarky for $F$ touches. Let $N$ be the set of the clauses in $F$ that $\alpha$ does not touch. An autarky for $N$ can be combined with $\alpha$ in the same way, so it touches no clause in $N$, and $N$ is lean. On a lean subset $M$ of $F$, the autarky $\alpha$ is an autarky for $M$, so it touches no clause in $M$, and $M \subseteq N$. An assignment that satisfies every clause in $N$ still does so after its values on $\operatorname{dom} \alpha$ have been replaced by those of $\alpha$, and then it satisfies the other clauses in $F$ as well. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Kullmann's article for the largest lean subset of a clause set, compare the statement with it, in particular the definition of an autarky and the treatment of the empty clause, and give the place.

## Depends on

- [Satisfaction of a clause](../normal-forms-and-cnf-transformations/conjunctive-normal-form/satisfies-2.md)
- [Satisfiability of a CNF formula](../normal-forms-and-cnf-transformations/conjunctive-normal-form/cnfsat.md)

## Proof depends on

- [Satisfaction depends only on the occurring variables](../normal-forms-and-cnf-transformations/conjunctive-normal-form/satisfies-congr.md)

## Sources

- O. Kullmann, "Investigations on autark assignments", *Discrete Applied Mathematics* 107 (2000), 99–137 (not read; unverified).
