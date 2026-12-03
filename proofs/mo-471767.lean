import OMAStatements.S_mo_471767

namespace OMA.P471767

open OMA.S_mo_471767

def decode : List ℕ → ℕ
  | [] => 0
  | g :: gs => 2 ^ g * (2 * decode gs + 1)

theorem decode_gaps (n : ℕ) : decode (gaps n.bits) = n := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b n ih =>
    cases b with
    | false =>
      change decode (gaps (2 * n).bits) = 2 * n
      by_cases hn : n = 0
      · subst n
        rfl
      rw [Nat.bit0_bits n hn]
      simp only [gaps]
      cases hg : gaps n.bits with
      | nil => simp [hg, decode] at ih; omega
      | cons g l =>
        rw [hg] at ih
        simp only [decode, pow_succ] at ih ⊢
        rw [← ih]
        ring
    | true =>
      change decode (gaps (2 * n + 1).bits) = 2 * n + 1
      simp [gaps, decode, ih]

theorem run_sum (gs : List ℕ) (N : ℕ) (c : ℕ → ℤ) (v : ℕ → ℕ → ℤ) :
    run gs (fun x => ∑ k ∈ Finset.range N, c k * v k x) =
      ∑ k ∈ Finset.range N, c k * run gs (v k) := by
  induction gs generalizing v with
  | nil => rfl
  | cons g gs ih =>
    simp only [run]
    rw [← ih (fun k => step g (v k))]
    apply congrArg (run gs)
    funext x
    simp only [step, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
    congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

theorem binomial_without_top (m : ℕ) (x : ℤ) :
    (x + 1) ^ (m + 1) - x ^ (m + 1) =
      ∑ i ∈ Finset.range (m + 1), ((m + 1).choose i : ℤ) * x ^ i := by
  rw [add_pow, Finset.sum_range_succ]
  simp [mul_comm]

theorem run_monomial (a : ℕ → ℤ) (h0 : a 0 = 1)
    (hrec : ∀ m k : ℕ, a (2 ^ m * (2 * k + 1)) =
      ∑ j ∈ Finset.range (m + 1), ((m + 1).choose j : ℤ) * a (2 ^ j * k))
    (gs : List ℕ) (j : ℕ) :
    run gs (fun x => (x : ℤ) ^ j) = a (2 ^ j * decode gs) := by
  induction gs generalizing j with
  | nil => simp [run, decode, h0]
  | cons g gs ih =>
    have hs : step g (fun x => (x : ℤ) ^ j) =
        fun (x : ℕ) => ∑ i ∈ Finset.range (j + g + 1), ((j + g + 1).choose i : ℤ) * (x : ℤ) ^ i := by
      funext x
      simp only [step, Nat.cast_add, Nat.cast_one]
      rw [← pow_add, ← pow_add, show g + 1 + j = j + g + 1 by omega]
      exact binomial_without_top _ _
    simp only [run, decode]
    rw [hs, run_sum, ← mul_assoc, ← pow_add, hrec]
    simp only [ih]

end OMA.P471767

theorem OMA.solution : type_of% @OMA.S_mo_471767.main := by
  intro a h0 hrec n
  simpa [OMA.S_mo_471767.b, OMA.P471767.decode_gaps] using
    OMA.P471767.run_monomial a h0 hrec (OMA.S_mo_471767.gaps n.bits) 0
