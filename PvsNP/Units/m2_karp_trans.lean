import Mathlib
import PvsNP.Defs
import CookLevin
import PvsNP.Units.m2_polytime_comp

set_option autoImplicit false

/-- Karp reductions compose: given reductions `f : L₁ → L₂` and `g : L₂ → L₃`, the
composite `g ∘ f` is polynomial-time computable (by the composition theorem for
polynomial-time computable functions) and sends `x ∈ L₁` to `g (f x) ∈ L₃`. -/
theorem PvsNP.Units.m2_karp_trans :
    ∀ L₁ L₂ L₃ : Language Bool,
      PvsNP.KarpReducible L₁ L₂ → PvsNP.KarpReducible L₂ L₃ →
        PvsNP.KarpReducible L₁ L₃ := by
  intro L₁ L₂ L₃ ⟨f, hf, h₁₂⟩ ⟨g, hg, h₂₃⟩
  refine ⟨g ∘ f,
    PvsNP.Units.m2_polytime_comp PvsNP.encodeString PvsNP.encodeString
      PvsNP.encodeString f g hf hg, fun x => ?_⟩
  exact (h₁₂ x).trans (h₂₃ (f x))
