import Mathlib
import PvsNP.Defs
import CookLevin
import PvsNP.Units.m2_reverse_polytime

theorem PvsNP.Units.m2_x_composite_endian_karp_equiv :
    PvsNP.KarpReducible ({x : List Bool | ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a * b = Nat.ofDigits (2 : ℕ) (x.map Bool.toNat)} : Language Bool)
        ({x : List Bool | ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a * b = Nat.ofDigits (2 : ℕ) (x.reverse.map Bool.toNat)} : Language Bool) ∧
      PvsNP.KarpReducible ({x : List Bool | ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a * b = Nat.ofDigits (2 : ℕ) (x.reverse.map Bool.toNat)} : Language Bool)
        ({x : List Bool | ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a * b = Nat.ofDigits (2 : ℕ) (x.map Bool.toNat)} : Language Bool) := by
  constructor
  · refine ⟨fun x : List Bool => x.reverse, PvsNP.Units.m2_reverse_polytime, fun x => ?_⟩
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨a, b, ha, hb, h⟩
      exact ⟨a, b, ha, hb, by rw [List.reverse_reverse]; exact h⟩
    · rintro ⟨a, b, ha, hb, h⟩
      exact ⟨a, b, ha, hb, by rw [List.reverse_reverse] at h; exact h⟩
  · refine ⟨fun x : List Bool => x.reverse, PvsNP.Units.m2_reverse_polytime, fun x => ?_⟩
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨a, b, ha, hb, h⟩
      exact ⟨a, b, ha, hb, h⟩
    · rintro ⟨a, b, ha, hb, h⟩
      exact ⟨a, b, ha, hb, h⟩
