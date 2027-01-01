# Sase Coroane

A grass-only hot seat map for 6 players, and the tool which generated it (seed 715).

To change the map: check out the `niveluri` branch, copy `maptool.cpp` and `maptool2.cpp` to `src/fheroes2/game`,
apply `hooks.patch`, build, then run with `MAPTOOL=gen|check|image|play` and `ARG=<seed or days>`.
`maptool2_xl.cpp` (instead of `maptool2.cpp`) makes the 144x144 version, "Sase Coroane XL" (seed 801).
`maptool2_lakes.cpp` makes the two maps with water, chosen with `MAPV`: 1 is "Insula Dragonilor" (seed 8), 2 is "Doua Lacuri" (seed 5).
`fast.c` is a preload library which skips animation waits for `play`. The original game data is needed and is not included.
