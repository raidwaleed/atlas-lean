# Peterson's leader election on a ring

In Peterson's algorithm a process survives a phase only if its middle value is a local maximum, and no two consecutive active processes both survive. Here is the reason, for a phase with at least two active processes. Let the initial values be distinct. Let $A$ be the temporary value with which an active process starts the phase, $B$ that of the active process before it on the ring, and $C$ that of the one before this. The first value that the process receives is $B$, and the second, if it comes, is $\max(B,C)$; it need not come when a process has been elected and has stopped. The process survives the phase only if both come and $B$ is at least $A$ and $\max(B,C)$, so only if $B>A$ and $B>C$; the process before it survives only if $C>B$. The values with which the processes start a phase are distinct, since a survivor starts the next phase with the value with which the active process before it started this one. So at most half of the active processes survive the phase.

- [Modes of a process in Peterson's ring election](mode.md)
- [States of Peterson's ring election](state.md)
- [A delivery in Peterson's ring election](deliver.md)
- [Peterson's ring election as a labelled transition system](lts.md)
- [Initial state of Peterson's ring election](initial.md)
- [Reachable states of Peterson's ring election](reachable.md)
- [Message complexity of Peterson's ring election](peterson-message-complexity.md)
