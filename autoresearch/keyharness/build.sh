# Build the driver as pqv_conformance.py builds its harness: pqv.c unchanged, same flags (sanitizers), same libs.
# usage: build.sh CLONE_G0_DIR   (WSL paths); output in .build/ next to this script.
set -e
KH=$(dirname "$(readlink -f "$0")")
cd "$1"
mkdir -p "$KH/.build"
FLAGS='-O1 -g -w -fsanitize=address,undefined -fno-sanitize-recover=all -Isrc -Ilib/secp256k1/include -Ilib/secp256k1/src -Ilib/secp256k1 -Ilib/g0crypto -DECMULT_WINDOW_SIZE=2 -DCOMB_BLOCKS=2 -DCOMB_TEETH=5 -DENABLE_MODULE_EXTRAKEYS=1 -DENABLE_MODULE_SCHNORRSIG=1 -DENABLE_MODULE_ECDH=1 -DENABLE_MODULE_RECOVERY=1 -DUSE_EXTERNAL_DEFAULT_CALLBACKS=1'
LIBS='lib/g0crypto/sha256.c lib/g0crypto/sha512.c lib/g0crypto/ripemd160.c lib/secp256k1/src/secp256k1.c lib/secp256k1/src/precomputed_ecmult.c lib/secp256k1/src/precomputed_ecmult_gen.c'
gcc $FLAGS -c src/pqv.c -o "$KH/.build/pqv.o"
gcc $FLAGS "$KH/driver.c" "$KH/.build/pqv.o" $LIBS -o "$KH/.build/driver"
