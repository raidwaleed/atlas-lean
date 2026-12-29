# Moves of the player in Recursed

**Definition.** In a [level of Recursed](levels-of-recursed.md), the player character, called Rico in the source and two tiles tall, acts inside the room it is in as follows.

- *Running and falling.* It runs horizontally and jumps or falls vertically, and it falls from any height without harm. How far it can move sideways while it rises or falls is as in the published game, Recursed (2016 release; the source's reference 15).
- *Jumping.* Each jump rises three tiles, or two tiles while the player carries an object, unless a solid tile above the player's head stops the rise sooner, and the player passes upward through every ledge within that height. With empty hands it can touch a crystal up to five tiles above the floor it jumps from.
- *Blocks.* It can stand on a block and climb a stack of blocks, and blocks can be piled to any height; with $k$ stacked blocks the player gets up to height $k+3$ above the floor. Whether the player, or a falling object, can stand or land on a key, a ring, a chest, a jar or the top of a door is as in the published game.
- *Carrying.* It can pick up an object (a block, key, ring or chest) that it stands next to, and it carries at most one object at a time. It can drop the carried object, which then falls, or throw it: a thrown object moves along a straight horizontal or vertical line until it meets a solid tile or a door, or until the top of its flight if thrown upward, which is as high as the published game throws it, and then falls until it rests on a floor tile or leaves the room through its bottom edge. A key that meets a door opens it, as below, and any other object that meets a door stops there and falls. Other objects do not stop a horizontal throw, but a falling object can come to rest on a block.
- *Ledges.* The player can jump up through a ledge but can never pass down through it; dropped and thrown objects pass through ledges both ways.
- *Keys and doors.* Bringing a key to a door, or throwing a key at it, makes both disappear, after which the player can pass where the door stood; every key opens every door.
- *Rings.* A ring does nothing beyond being an object that can be carried.
- *Gaps in floors.* A player who falls through a gap in the bottom border of a room bounces back up as in the published game.
- *Other details.* Every other detail of how the player and objects move and collide, how objects are picked up, dropped and thrown, and how chests are entered, is as in the published game.

Going into chests and jars and leaving through flames are described on the page [Chests, green glow and jars in Recursed](chests-green-glow-and-jars-in-recursed.md).

## Depends on

- [Levels of Recursed](levels-of-recursed.md)

## Proof depends on

None.

## Sources

- Erik D. Demaine, Justin Kopinsky and Jayson Lynch, "Recursed is not recursive: a jarring result", in *31st International Symposium on Algorithms and Computation (ISAAC 2020)*, Leibniz International Proceedings in Informatics 181, paper 50, pp. 50:1–50:15, 2020, doi:[10.4230/LIPIcs.ISAAC.2020.50](https://doi.org/10.4230/LIPIcs.ISAAC.2020.50); read in the open-access published version ([PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol181-isaac2020/LIPIcs.ISAAC.2020.50/LIPIcs.ISAAC.2020.50.pdf)), licensed CC BY: Sections 2.1 and 2.2, pp. 50:3–50:4, and footnote 5, p. 50:6 (the player's height and reach); Sections 3.2.2 and 3.2.3, p. 50:8, and the caption of Figure 3, p. 50:9 (every jump rises its full height unless a tile stops it); the proof of Lemma 3.3, p. 50:11 (a thrown object stops at a door). The source does not fix how far the player moves sideways while rising or falling, how high it bounces after falling through a gap in a floor, how high an upward throw goes, whether the player and falling objects can stand or land on keys, rings, chests, jars and the tops of doors, whether blocks, keys, rings, chests and jars stop the player running or jumping into them, whether a door or an object overhead stops a jump, which objects count as next to the player for pickup, or where a dropped or thrown object starts; the page takes the published game's behaviour for these points and for every other detail it leaves open.
