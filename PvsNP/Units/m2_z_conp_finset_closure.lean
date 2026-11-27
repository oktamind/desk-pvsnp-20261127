import Mathlib
import PvsNP.Defs
import CookLevin
import PvsNP.Units.m2_conp_list_closure

theorem PvsNP.Units.m2_z_conp_finset_closure :
    ∀ (S : Finset ℕ) (F : ℕ → Language Bool), (∀ i ∈ S, F i ∈ PvsNP.coNP) →
      ({x : List Bool | ∃ i ∈ S, x ∈ F i} : Language Bool) ∈ PvsNP.coNP ∧
        ({x : List Bool | ∀ i ∈ S, x ∈ F i} : Language Bool) ∈ PvsNP.coNP := by
  intro S F h
  have hmem : ∀ L ∈ S.toList.map F, L ∈ PvsNP.coNP := by
    intro L hL
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hL
    exact h i (Finset.mem_toList.mp hi)
  obtain ⟨hU, hI⟩ := PvsNP.Units.m2_conp_list_closure (S.toList.map F) hmem
  have eU : ({x : List Bool | ∃ i ∈ S, x ∈ F i} : Language Bool) =
      ({x : List Bool | ∃ L ∈ S.toList.map F, x ∈ L} : Language Bool) := by
    ext x
    constructor
    · rintro ⟨i, hi, hxi⟩
      exact ⟨F i, List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩, hxi⟩
    · rintro ⟨L, hL, hxL⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hL
      exact ⟨i, Finset.mem_toList.mp hi, hxL⟩
  have eI : ({x : List Bool | ∀ i ∈ S, x ∈ F i} : Language Bool) =
      ({x : List Bool | ∀ L ∈ S.toList.map F, x ∈ L} : Language Bool) := by
    ext x
    constructor
    · intro hx L hL
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hL
      exact hx i (Finset.mem_toList.mp hi)
    · intro hx i hi
      exact hx (F i) (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩)
  exact ⟨(congrArg (fun S : Language Bool => S ∈ PvsNP.coNP) eU).mpr hU,
    (congrArg (fun S : Language Bool => S ∈ PvsNP.coNP) eI).mpr hI⟩
