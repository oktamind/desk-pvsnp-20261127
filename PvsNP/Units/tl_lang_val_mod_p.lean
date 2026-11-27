import Mathlib
import PvsNP.Defs
import CookLevin
import PvsNP.Units.m2_dfa_in_p

namespace PvsNP.Units.tl_lang_val_mod_p

/-- Transition of the six-state automaton: the state `(r, p)` records the binary
    value read so far modulo 3 (`r`) and the parity of the next position (`p`).
    `Nat.ofDigits` reads the first bit as least significant, so the bit at
    position `i` has weight `2 ^ i mod 3`, alternating `1, 2, 1, 2, ...`. -/
def trans (s : Fin 3 × Bool) (b : Bool) : Fin 3 × Bool :=
  (s.1 + (if b then (if s.2 then 2 else 1) else 0), !s.2)

/-- What the automaton computes: the first component of the final state is the
    binary value of the input modulo 3, up to the parity weight of the suffix. -/
theorem fold_val (x : List Bool) (r : Fin 3) (p : Bool) :
    (x.foldl trans (r, p)).1.val
      = (r.val + Nat.ofDigits (2 : ℕ) (x.map Bool.toNat) * (if p then 2 else 1)) % 3 := by
  induction x generalizing r p with
  | nil => simp [Nat.mod_eq_of_lt r.isLt]
  | cons b xs ih =>
    cases b with
    | false =>
      have e : trans (r, p) false = (r, !p) := by simp [trans]
      rw [List.foldl_cons, e, ih r !p]
      simp only [List.map_cons, Bool.toNat_false, Nat.ofDigits_cons, Nat.zero_add]
      cases p <;> simp <;> omega
    | true =>
      have e : trans (r, p) true = (r + (if p then 2 else 1), !p) := by simp [trans]
      rw [List.foldl_cons, e, ih (r + (if p then 2 else 1)) !p]
      simp only [List.map_cons, Bool.toNat_true, Nat.ofDigits_cons]
      cases p <;> simp [Fin.val_add] <;> omega

end PvsNP.Units.tl_lang_val_mod_p

/-- The strings whose binary value is divisible by 3 are in P: a six-state
    automaton decides them, via the settled unit `m2_dfa_in_p`. The automaton
    tracks the value modulo 3 together with the parity of the next bit position,
    because `Nat.ofDigits` weights the bit at position `i` by `2 ^ i`, and
    `2 ^ i mod 3` alternates between 1 and 2. -/
theorem PvsNP.Units.tl_lang_val_mod_p :
    ({x : List Bool | Nat.ofDigits (2 : ℕ) (x.map Bool.toNat) % 3 = 0} : Language Bool) ∈ PvsNP.P := by
  have hset : ({x : List Bool | Nat.ofDigits (2 : ℕ) (x.map Bool.toNat) % 3 = 0} : Language Bool)
      = {x : List Bool | (fun s : Fin 3 × Bool => decide (s.1 = 0))
          (x.foldl PvsNP.Units.tl_lang_val_mod_p.trans (0, false)) = true} := by
    ext x
    simp only [Set.mem_setOf_eq, decide_eq_true_eq]
    have h0 := PvsNP.Units.tl_lang_val_mod_p.fold_val x 0 false
    simp only [Fin.val_zero, Nat.zero_add] at h0
    constructor
    · intro h
      apply Fin.ext
      rw [h0, h]
      rfl
    · intro h
      rw [← h0]
      exact congrArg Fin.val h
  rw [hset]
  exact PvsNP.Units.m2_dfa_in_p (Fin 3 × Bool)
    PvsNP.Units.tl_lang_val_mod_p.trans (0, false)
    (fun s => decide (s.1 = 0))
