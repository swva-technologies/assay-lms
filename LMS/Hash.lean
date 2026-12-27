/-
Copyright (c) 2026 swva-technologies. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
module

public import LMS.Parameters
public import VCVio.Algorithms.Sha2
public import VCVio.Algorithms.Keccak

/-!
# Hash functions and byte strings

The hash `H` of each parameter set on byte arrays (VCVio's SHA-256 and SHAKE256), and the
big-endian integer encodings `u32str`, `u16str`, `u8str` of RFC 8554 § 3.1.1 with their
readers.
-/

@[expose] public section

namespace LMS

/-- The hash function on bytes: SHA-256, its first 24 bytes, or the first 32 or 24 bytes of
SHAKE256. -/
def HashFn.digest : HashFn → ByteArray → ByteArray
  | .sha256, x => VCVio.Algorithms.Sha2.sha256 x
  | .sha256_192, x => (VCVio.Algorithms.Sha2.sha256 x).extract 0 24
  | .shake256_256, x => VCVio.Algorithms.Keccak.shake256 x 32
  | .shake256_192, x => VCVio.Algorithms.Keccak.shake256 x 24

/-- `u32str(x)`: four bytes, big-endian. -/
def u32str (x : Nat) : ByteArray :=
  ⟨#[(x / 2 ^ 24 % 256).toUInt8, (x / 2 ^ 16 % 256).toUInt8, (x / 2 ^ 8 % 256).toUInt8,
    (x % 256).toUInt8]⟩

/-- `u16str(x)`: two bytes, big-endian. -/
def u16str (x : Nat) : ByteArray := ⟨#[(x / 2 ^ 8 % 256).toUInt8, (x % 256).toUInt8]⟩

/-- `u8str(x)`: one byte. -/
def u8str (x : Nat) : ByteArray := ⟨#[(x % 256).toUInt8]⟩

/-- The big-endian 32-bit integer at `off` (`strTou32`), `none` past the end. -/
def readU32 (b : ByteArray) (off : Nat) : Option Nat :=
  if off + 4 ≤ b.size then
    some ((b.get! off).toNat * 2 ^ 24 + (b.get! (off + 1)).toNat * 2 ^ 16 +
      (b.get! (off + 2)).toNat * 2 ^ 8 + (b.get! (off + 3)).toNat)
  else none

/-- The concatenation of a list of byte arrays. -/
def concatBytes (xs : List ByteArray) : ByteArray := xs.foldl (· ++ ·) ByteArray.empty

end LMS
