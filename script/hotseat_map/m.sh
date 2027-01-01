#!/bin/bash
# m.sh seed mode arg
cd /home/user/run/s$1; export SDL_VIDEODRIVER=dummy SDL_RENDER_DRIVER=software SDL_AUDIODRIVER=dummy HOME=$PWD/home FHEROES2_DATA=$PWD
MAPTOOL=$2 ARG=$3 timeout -s KILL ${T:-50} ../fm7 2>$2.err; echo "rc $?"; grep -iE "assert|failed" $2.err | grep -v renderer | tail -3
