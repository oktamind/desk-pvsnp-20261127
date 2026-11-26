import Mathlib
import PvsNP.Defs
import CookLevin
import PvsNP.Units.m2_polytime_comp

set_option autoImplicit false

/-- `P` is closed downward under Karp reductions: if `f` reduces `L₁` to `L₂` and `d`
decides `L₂` in polynomial time, then `d ∘ f` decides `L₁` in polynomial time (the
composite is polynomial-time computable by the composition theorem). -/
theorem PvsNP.Units.m2_p_down_closed :
    ∀ L₁ L₂ : Language Bool,
      PvsNP.KarpReducible L₁ L₂ → L₂ ∈ PvsNP.P → L₁ ∈ PvsNP.P := by
  intro L₁ L₂ ⟨f, hf, hred⟩ ⟨d, hd, hdec⟩
  refine ⟨d ∘ f,
    PvsNP.Units.m2_polytime_comp PvsNP.encodeString PvsNP.encodeString
      PvsNP.encodeAnswer f d hf hd, fun x => ?_⟩
  exact (hred x).trans (hdec (f x))
