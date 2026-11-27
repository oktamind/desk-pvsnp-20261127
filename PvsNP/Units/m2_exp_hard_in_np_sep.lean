import Mathlib
import PvsNP.Defs
import CookLevin
import PvsNP.Units.m2_exp_hard_not_in_p

/-- An NP language every exponential-time language reduces to would make
    P ≠ NP: the settled unit `m2_exp_hard_not_in_p` puts such an `L` outside P
    (some exponential-time language is outside P, and it reduces to `L`, so
    `L` cannot be in P either, by downward closure), while `L ∈ NP` by
    hypothesis, so `P = NP` would put `L` in P — a contradiction. -/
theorem PvsNP.Units.m2_exp_hard_in_np_sep :
    ∀ L : Language Bool,
      (∀ L' : Language Bool,
        (∃ k : ℕ, ∃ (f : List Bool → Bool) (M : Turing.TM2ComputableInTime PvsNP.encodeString PvsNP.encodeAnswer f),
              (∀ x : List Bool, x ∈ L' ↔ f x = true) ∧ ∀ n : ℕ, M.time n ≤ 2 ^ (n ^ k) + k) →
          PvsNP.KarpReducible L' L) →
      L ∈ PvsNP.NP → PvsNP.P ≠ PvsNP.NP := by
  intro L hL hNP hEq
  have hNotP : L ∉ PvsNP.P := PvsNP.Units.m2_exp_hard_not_in_p L hL
  rw [hEq] at hNotP
  exact hNotP hNP
