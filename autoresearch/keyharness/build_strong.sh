# Build driver_strong.c as build.sh builds driver.c: pqv.c unchanged, the same sanitizer flags and libs. The command layer
# (src/pqv_glue.inc) is compiled into the driver unchanged, as g0/tests/run_pqv.sh does for host_pqv_glue.c (-DFAV_PQV).
# hmac_sha512 is wrapped at link time (--wrap) so the driver can count its calls without touching pqv.c.
# usage: build_strong.sh CLONE_G0_DIR   (WSL paths); output in .build/ next to this script.
set -e
KH=$(dirname "$(readlink -f "$0")")
cd "$1"
mkdir -p "$KH/.build"
FLAGS='-O1 -g -w -fsanitize=address,undefined -fno-sanitize-recover=all -Isrc -Ilib/secp256k1/include -Ilib/secp256k1/src -Ilib/secp256k1 -Ilib/g0crypto -DECMULT_WINDOW_SIZE=2 -DCOMB_BLOCKS=2 -DCOMB_TEETH=5 -DENABLE_MODULE_EXTRAKEYS=1 -DENABLE_MODULE_SCHNORRSIG=1 -DENABLE_MODULE_ECDH=1 -DENABLE_MODULE_RECOVERY=1 -DUSE_EXTERNAL_DEFAULT_CALLBACKS=1'
LIBS='lib/g0crypto/sha256.c lib/g0crypto/sha512.c lib/g0crypto/ripemd160.c lib/secp256k1/src/secp256k1.c lib/secp256k1/src/precomputed_ecmult.c lib/secp256k1/src/precomputed_ecmult_gen.c'
gcc $FLAGS -c src/pqv.c -o "$KH/.build/pqv_strong.o"
gcc $FLAGS -DFAV_PQV -Wl,--wrap=hmac_sha512 "$KH/driver_strong.c" "$KH/.build/pqv_strong.o" $LIBS -o "$KH/.build/driver_strong"
