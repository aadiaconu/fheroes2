# Sase Coroane

A grass-only hot seat map for 6 players, and the tool which generated it (seed 715).

To change the map: check out the `niveluri` branch, copy `maptool.cpp` and `maptool2.cpp` to `src/fheroes2/game`,
apply `hooks.patch`, build, then run with `MAPTOOL=gen|check|image|play` and `ARG=<seed or days>`.
`fast.c` is a preload library which skips animation waits for `play`. The original game data is needed and is not included.
