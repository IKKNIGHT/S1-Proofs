N=$1
for m in 3 4 5 6; do echo "262824c1 m=$m"; ./cubes $N 0 1 1 2 $m 3; done
echo "262824c2"; ./cubes $N 0 1 1 2 1 4
echo "262824c3"; ./cubes $N 0 1 1 2 3 4
echo "262824c4"; ./cubes $N 0 1 1 2 6 4
echo "262824c5"; ./cubes $N 0 2 1 4 1 4
for p in "1 2" "1 3" "1 4" "1 6" "2 2" "2 3" "2 4" "2 5" "2 6" "2 7" "2 20" "2 21" "2 34" "3 3" "3 4" "3 5" "3 6" "4 10"; do echo "262880c1 $p"; ./cubes $N 1 0 1 $p 3; done
for p in "3 4" "3 6" "4 8"; do set -- $p; echo "262880c2 $p"; ./cubes $N 2 0 2 $1 $2 3; done
