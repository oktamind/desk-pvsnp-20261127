import Mathlib
import PvsNP.Defs
import CookLevin

/-- An exponential bound can be rewritten in the campaign's normal form: with
`j = A + 2·D + f 0 + f 1`, for `n ≥ 2` we have `A ≤ n^A` and `(n+1)^D ≤ n^(2·D)`,
so `A·(n+1)^D ≤ n^j`; the cases `n = 0` and `n = 1` are covered by the added
`f 0 + f 1`. Pure arithmetic on `ℕ`, no machine involved. -/
theorem PvsNP.Units.m2_eb_final : ∀ f : ℕ → ℕ,
    (∃ A D : ℕ, ∀ n : ℕ, f n ≤ 2 ^ (A * (n + 1) ^ D)) →
      ∃ j : ℕ, ∀ n : ℕ, f n ≤ 2 ^ (n ^ j) + j := by
  intro f ⟨A, D, h⟩
  refine ⟨A + 2 * D + f 0 + f 1, fun n => ?_⟩
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · calc f 0 ≤ A + 2 * D + f 0 + f 1 := by omega
        _ ≤ 2 ^ (0 ^ (A + 2 * D + f 0 + f 1)) + (A + 2 * D + f 0 + f 1) :=
          Nat.le_add_left _ _
    · calc f 1 ≤ A + 2 * D + f 0 + f 1 := by omega
        _ ≤ 2 ^ (1 ^ (A + 2 * D + f 0 + f 1)) + (A + 2 * D + f 0 + f 1) :=
          Nat.le_add_left _ _
  · have hA : A ≤ n ^ A :=
      calc A ≤ 2 ^ A := Nat.le_of_lt A.lt_two_pow_self
        _ ≤ n ^ A := Nat.pow_le_pow_left (by omega) A
    have hbase : n + 1 ≤ n ^ 2 :=
      calc n + 1 ≤ 2 * n := by omega
        _ ≤ n * n := Nat.mul_le_mul hn (le_refl n)
        _ = n ^ 2 := (pow_two n).symm
    have hnp1 : (n + 1) ^ D ≤ n ^ (2 * D) :=
      calc (n + 1) ^ D ≤ (n ^ 2) ^ D := Nat.pow_le_pow_left hbase D
        _ = n ^ (2 * D) := (Nat.pow_mul n 2 D).symm
    have hmul : A * (n + 1) ^ D ≤ n ^ (A + 2 * D) :=
      calc A * (n + 1) ^ D ≤ n ^ A * n ^ (2 * D) := Nat.mul_le_mul hA hnp1
        _ = n ^ (A + 2 * D) := (Nat.pow_add n A (2 * D)).symm
    have hpow : n ^ (A + 2 * D) ≤ n ^ (A + 2 * D + f 0 + f 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    calc f n ≤ 2 ^ (A * (n + 1) ^ D) := h n
      _ ≤ 2 ^ (n ^ (A + 2 * D + f 0 + f 1)) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.le_trans hmul hpow)
      _ ≤ 2 ^ (n ^ (A + 2 * D + f 0 + f 1)) + (A + 2 * D + f 0 + f 1) :=
        Nat.le_add_right _ _
