# Chests, green glow and jars in Recursed

Treasure chests in Recursed behave like function calls and jars like continuations: going into a chest opens a fresh copy of the room inside it, while a jar leads back, a single time, into a saved copy of a room.

**Definition.** In a [level of Recursed](levels-of-recursed.md), on top of the [moves of the player](moves-of-the-player-in-recursed.md), the player is at every moment in the newest instance of a stack of *room instances* whose bottom instance is the starting room.

- *Green glow.* Each green glowing door or object has a single current state, namely its room, its position and, for a door, whether it is open, and every room instance shows that state, whether the instance is new, lower on the stack or saved in a jar: a change made in any instance, at any time, shows in all of them. The rules below for the other parts of a room apply to everything except green glowing doors and objects.
- *Entering a chest.* The player can jump into a treasure chest, with at most one object in hand. A new instance of the room the chest contains is then put on top of the stack, built from the level's description of that room whatever happened in its earlier instances, and the player appears at that room's entry point beside a *pink flame*. A chest may lie in an instance of the very room it contains.
- *Leaving through the pink flame.* At the pink flame the player may leave: the top instance is discarded, and the player comes back out of the chest it entered by, into the instance below, which is as the player left it; the player may carry one object out. The bottom instance, the starting room as the level begins, has no pink flame. An object carried into a chest and not brought out is lost, while an object brought out of a chest is new to the room below.
- *Green flames and jars.* Leaving the top instance through a green flame, which the player can do only with empty hands, works like leaving through the pink flame, except that the player comes out carrying a new *jar*, which it can carry, drop and throw like any other object; no level has a jar at the start. The player enters a jar that it carries, leaving the jar behind in the instance it leaves and taking no other object in, since its hands hold the jar; entering a jar that the player does not carry works as in the published game, Recursed (2016 release; the source's reference 15). Entering a jar takes the player back into the room instance where the jar was made, at the position of its green flame and in the state that instance had when the jar was made, except that this green flame is gone and gives no further jar. When the player later leaves that instance, it comes back to the instance in which it entered the jar, as it would from a chest and possibly carrying an object, and the jar is destroyed: each jar can be entered only once.
- *Other details.* Every other detail of how the player and objects move and collide, how objects are picked up, dropped and thrown, and how chests are entered, is as in the published game.

## Depends on

- [Levels of Recursed](levels-of-recursed.md)
- [Moves of the player in Recursed](moves-of-the-player-in-recursed.md)

## Proof depends on

None.

## Sources

- Erik D. Demaine, Justin Kopinsky and Jayson Lynch, "Recursed is not recursive: a jarring result", in *31st International Symposium on Algorithms and Computation (ISAAC 2020)*, Leibniz International Proceedings in Informatics 181, paper 50, pp. 50:1–50:15, 2020, doi:[10.4230/LIPIcs.ISAAC.2020.50](https://doi.org/10.4230/LIPIcs.ISAAC.2020.50); read in the open-access published version ([PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol181-isaac2020/LIPIcs.ISAAC.2020.50/LIPIcs.ISAAC.2020.50.pdf)), licensed CC BY: Sections 2.3 (chests), 2.4 (green glow) and 2.5 (green flames and jars), pp. 50:4–50:6, with footnote 4 (the entry point belongs to the room); Section 3.3.1, step 3 of the checking phase, p. 50:13 (the player goes into the jar it carries). The source does not say how a jar that the player does not carry is entered, whether the player can jump into a chest it carries, or from where it enters a chest; the page takes the published game's behaviour for these points and for every other detail it leaves open. For green glowing doors and objects the page follows Section 2.4, under which their state is kept wherever and whenever it is changed, and not the general rules of Sections 2.3 and 2.5 for the state of room instances.
