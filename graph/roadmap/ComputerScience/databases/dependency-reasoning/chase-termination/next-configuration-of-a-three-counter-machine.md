# Next configuration of a three-counter machine with a time counter

Write $\mathbb N=\{0,1,2,\ldots\}$. Take a [three-counter machine](three-counter-machine.md) with state set $Q$ and partial transition function $\delta$. A *configuration* is an element $(s,v_1,v_2,t)$ of $Q\times\mathbb N^3$. In it, let $b_i=0$ if $v_i=0$ and $b_i=1$ otherwise, for $i\in\{1,2\}$. If $\delta(s,b_1,b_2)=(s',d_1,d_2)$, the **next configuration** is $(s',\max(0,v_1+d_1),\max(0,v_2+d_2),t+1)$. If the transition is undefined, there is no next configuration.

## Sources

- Lucas Larroque and Quentin Manière, “Will My Favorite Chases Terminate If Evaluating Conjunctive Queries Does? One Does Not Simply Decide This”, Proceedings of the Thirty-Fifth International Joint Conference on Artificial Intelligence (IJCAI 2026), pp. 3935–3942, doi:10.24963/ijcai.2026/438; arXiv:2605.12349v1, §2.1.
