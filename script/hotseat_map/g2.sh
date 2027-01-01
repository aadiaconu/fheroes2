cd /home/user/run; export MAPV=$1; d=v$1_$2; mkdir -p s$d/maps s$d/home; ln -sfn ../data s$d/data; ln -sfn ../files s$d/files; rm -f s$d/c.txt
T=25 ./m.sh $d gen $2 > s$d/g.txt; if grep -q "^saved" s$d/g.txt; then ./m.sh $d check > s$d/c.txt; fi; echo "$d $(grep -vE '^T|region' s$d/g.txt|tail -4|tr '\n' ' '|cut -c1-150) | $(grep -E 'TOTAL|cut off|not grass' s$d/c.txt|tr '\n' ' ')"
