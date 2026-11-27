import Mathlib
import PvsNP.Defs
import CookLevin

open CookLevin.Lang

/-- 3SAT is NP-complete in the vendored model. Membership is the settled unit
`m3_3sat_in_np`; hardness composes the Cook-Levin hardness of `SATStr` with the
settled reduction `m3_sat_to_3sat`, joining the two vendored reductions through the
five settled model bridges (`m1_flat_to_st`, `m1_st_to_tm2`, `m2_karp_trans`,
`m1_tm2_to_st`, `m1_st_to_flat`). The vendored transitivity step itself is the
composition: vendored reduction to single-tape, single-tape to multi-tape, Karp
transitivity there, and back the same way. -/
theorem PvsNP.Units.m3_3sat_npcomplete :
    CookLevin.NPcomplete (fun x => (∀ C ∈ SATStr.cnfOf x, C.length ≤ 3) ∧ SAT (SATStr.cnfOf x)) := by
  refine ⟨?_, PvsNP.Units.m3_3sat_in_np⟩
  intro Q hQ
  obtain ⟨hhard, _⟩ := CookLevin.cook_levin
  obtain ⟨f, t1, M1, ht1, hM1, htape1, hcomp1, hiff1⟩ := hhard Q hQ
  obtain ⟨g, t2, M2, ht2, hM2, htape2, hcomp2, hiff2⟩ := PvsNP.Units.m3_sat_to_3sat
  have hf_st : PvsNP.SingleTape.PolyTimeComputable PvsNP.encodeString PvsNP.encodeString f :=
    PvsNP.Units.m1_flat_to_st f t1 M1 ht1 hM1 htape1 hcomp1
  have hf : PvsNP.PolyTimeComputable PvsNP.encodeString PvsNP.encodeString f :=
    PvsNP.Units.m1_st_to_tm2 PvsNP.encodeString PvsNP.encodeString f hf_st
  have hg_st : PvsNP.SingleTape.PolyTimeComputable PvsNP.encodeString PvsNP.encodeString g :=
    PvsNP.Units.m1_flat_to_st g t2 M2 ht2 hM2 htape2 hcomp2
  have hg : PvsNP.PolyTimeComputable PvsNP.encodeString PvsNP.encodeString g :=
    PvsNP.Units.m1_st_to_tm2 PvsNP.encodeString PvsNP.encodeString g hg_st
  have hkarp : PvsNP.KarpReducible {x | Q x}
      {x | (∀ C ∈ SATStr.cnfOf x, C.length ≤ 3) ∧ SAT (SATStr.cnfOf x)} :=
    PvsNP.Units.m2_karp_trans {x | Q x} {x | SATStr x}
      {x | (∀ C ∈ SATStr.cnfOf x, C.length ≤ 3) ∧ SAT (SATStr.cnfOf x)}
      ⟨f, hf, fun x => hiff1 x⟩ ⟨g, hg, fun x => hiff2 x⟩
  obtain ⟨h, hpoly, hiff⟩ := hkarp
  have hh_st : PvsNP.SingleTape.PolyTimeComputable PvsNP.encodeString PvsNP.encodeString h :=
    PvsNP.Units.m1_tm2_to_st PvsNP.encodeString PvsNP.encodeString h hpoly
  obtain ⟨t, M, ht, hM, htape, hcomp⟩ := PvsNP.Units.m1_st_to_flat h hh_st
  exact ⟨h, t, M, ht, hM, htape, hcomp, fun x => hiff x⟩
