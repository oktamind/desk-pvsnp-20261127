import Mathlib
import PvsNP.Defs
import CookLevin
import PvsNP.Units.m2_two_pass_polytime

/-- Sorting a binary string takes polynomial time (TM2): two filter-map passes, the
first keeping the falses and the second the trues, each kept list being a
`List.replicate` of the corresponding count. The two passes are the settled unit
`m2_two_pass_polytime`; the rest is pure list arithmetic. -/
theorem PvsNP.Units.tf_fun_sort :
    PvsNP.PolyTimeComputable PvsNP.encodeString PvsNP.encodeString
      (fun x : List Bool => List.replicate (x.count false) false ++ List.replicate (x.count true) true) := by
  have hfalse : ∀ x : List Bool,
      x.filterMap (fun b => if b = false then some false else none)
        = List.replicate (x.count false) false := by
    intro x
    induction x with
    | nil => rfl
    | cons b xs ih =>
      cases b <;> simp [List.replicate_succ, ih]
  have htrue : ∀ x : List Bool,
      x.filterMap (fun b => if b = true then some true else none)
        = List.replicate (x.count true) true := by
    intro x
    induction x with
    | nil => rfl
    | cons b xs ih =>
      cases b <;> simp [List.replicate_succ, ih]
  have key := PvsNP.Units.m2_two_pass_polytime
    (fun b => if b = false then some false else none)
    (fun b => if b = true then some true else none)
  have hfun : (fun x : List Bool =>
        x.filterMap (fun b => if b = false then some false else none) ++
          x.filterMap (fun b => if b = true then some true else none))
      = (fun x : List Bool =>
        List.replicate (x.count false) false ++ List.replicate (x.count true) true) := by
    funext x
    rw [hfalse x, htrue x]
  rw [← hfun]
  exact key
