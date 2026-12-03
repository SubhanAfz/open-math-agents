import Mathlib

/-!
# The binary-gap algorithm for A329369

Source: https://mathoverflow.net/questions/471767

The source gives a recurrence for A329369 and asks whether a second algorithm
produces its values at every natural index. Read the bits of n from least to
most significant. Each 1 generates an update with exponent one plus its number
of preceding zeros since the last 1. This is the list consumed by the source's
outer loop: the extra low 1 of 2n+1 supplies the one unused sentinel entry.

Within a row of length B+1 write x=B-j+1 for the old entry j+1, so old entry
j is indexed by x+1. The new entry is indexed by x in the next row and is
(x+1)^s times old[x+1] minus x^s times old[x]. Numbering entries this way
removes the need to reverse the array. The final entry has x=1.
-/
namespace OMA.S_mo_471767

/-- Counts of zeros preceding each successive 1 in little-endian binary digits. -/
def gaps : List Bool → List ℕ
  | [] => []
  | true :: l => 0 :: gaps l
  | false :: l => match gaps l with
    | [] => []
    | g :: gs => (g + 1) :: gs

/-- The row with indices 1,...,B after processing a gap of g zeros. -/
def step (g : ℕ) (t : ℕ → ℤ) (x : ℕ) : ℤ :=
  ((x : ℤ) + 1) ^ (g + 1) * t (x + 1) - (x : ℤ) ^ (g + 1) * t x

/-- Apply the source's row updates in order, then read the last surviving entry.
Extending a row to a function is harmless: each read in the triangular array
is from an entry in the preceding finite row. -/
def run : List ℕ → (ℕ → ℤ) → ℤ
  | [], t => t 1
  | g :: gs, t => run gs (step g t)

def b (n : ℕ) : ℤ := run (gaps n.bits) (fun _ => 1)

theorem main : ∀ a : ℕ → ℤ, a 0 = 1 →
    (∀ m k : ℕ, a (2 ^ m * (2 * k + 1)) =
      ∑ j ∈ Finset.range (m + 1), ((m + 1).choose j : ℤ) * a (2 ^ j * k)) →
    ∀ n : ℕ, b n = a n := by
  sorry

end OMA.S_mo_471767
