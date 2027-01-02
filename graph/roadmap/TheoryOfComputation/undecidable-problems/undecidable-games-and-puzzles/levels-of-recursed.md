# Levels of Recursed

Recursed is a puzzle platform game released in 2016 by the developer Portponky, in which treasure chests hold whole rooms; a level is the finite layout that a play of the game starts from.

**Definition.** A *level* of Recursed, with the features that Section 2 of the source keeps, consists of:

- finitely many *rooms*, each a grid of tiles of size at most $15\times20$ with a designated *entry point*; one of the rooms is the *starting room*, and one of its tiles is the player's *starting position*;
- in each room, *solid tiles*, which neither the player nor any object can move or pass through, forming its walls, floors and ceilings and a border around the room that counts toward its size; the border is complete, except that a tile of its bottom row may be missing when some tile above it in the same column holds a ledge; horizontal *ledges*; and *doors*, fixed obstacles one tile wide and three tiles high;
- *objects* lying in the rooms: *blocks*, *keys*, *rings* and *treasure chests*, where each chest contains one room of the level, fixed once and for all by the chest (several chests may contain the same room);
- *green flames*, exits that may stand anywhere in rooms other than the starting room;
- a marking of some doors, blocks, keys and rings as *green glowing*;
- exactly one *purple crystal*, in one of the rooms.

The goal of a level is to bring the player to its crystal. What the player can do is on the pages [Moves of the player in Recursed](moves-of-the-player-in-recursed.md) and [Chests, green glow and jars in Recursed](chests-green-glow-and-jars-in-recursed.md).

The source sets aside the game's other features, among them water, acid, cauldrons and cloud walls, because its construction does not use them (Section 2, footnote 3); the levels here are built from the features above only. In the same way they leave out rooms with other gaps in their borders, which the source allows (Section 2.1), and green glowing chests, whose further properties the source does not describe (Section 2.4).

A level is recorded as a finite list of natural numbers that gives, in a fixed order: the number of rooms; for each room, its width and height, what each tile holds (nothing, a solid tile, a ledge, part of a door, a green flame, the crystal, or an object, namely a block, a key, a ring, or a chest together with the room it contains), which doors and objects glow green, and its entry point; and the starting room and the starting position. Levels are coded by natural numbers through the standard primitive recursive coding of finite lists of natural numbers. This coding is computable in both directions: the code of a level is computable from the level, and from a number one can compute whether it codes a level and, if it does, the level. Its decoding is primitive recursive, so levels form a primcodable type. Decision problems about levels are problems about these codes.

## Depends on

None.

## Proof depends on

None.

## Sources

- Erik D. Demaine, Justin Kopinsky and Jayson Lynch, "Recursed is not recursive: a jarring result", in *31st International Symposium on Algorithms and Computation (ISAAC 2020)*, Leibniz International Proceedings in Informatics 181, paper 50, pp. 50:1–50:15, 2020, doi:[10.4230/LIPIcs.ISAAC.2020.50](https://doi.org/10.4230/LIPIcs.ISAAC.2020.50); read in the open-access published version ([PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol181-isaac2020/LIPIcs.ISAAC.2020.50/LIPIcs.ISAAC.2020.50.pdf)), licensed CC BY: Section 1, p. 50:1 (the game and its developer, with reference 15), and Section 2, pp. 50:3–50:6: Sections 2.1 (rooms, tiles, borders, ledges and the crystal), 2.2 (blocks, keys, doors and rings), 2.3 (chests), 2.4 (green glow) and 2.5 (green flames and jars), Figure 1, footnote 3, and footnote 4 (the entry point belongs to the room); Section 3.1, p. 50:6, with Figure 2, p. 50:7 (the player starts at a place in the starting room).
