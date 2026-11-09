/- Xia/Proofs/N8Links.lean — proofs of the rows ex_n8_count, ex_n8_all, ex_n8_norms, ex_n8_fibres of Xia/Paper/Statements.lean.
The count results of Xia/Proofs/CountN8.lean and Xia/Proofs/Cov2.lean take one solution of Xia's system as a
hypothesis; the plane PG(2,8) gives one (ex_n8_plane_proved), in the setting that
ex_n8_setting_nonempty_proved realises in GaloisField 3 12.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
import Xia.Proofs.PlaneN8
import Xia.Proofs.CountN8
import Xia.Proofs.Cov2

namespace Xia.Proofs

open Xia Finset

/-- Xia's system with `n = 8`, `σ = 2` has a solution: the vector of the plane PG(2,8), with the setting of
`ex_n8_setting_nonempty_proved`. -/
theorem N8_xia_nonempty : (XiaSet 8 2).Nonempty := by
  classical
  obtain ⟨χ, g, ϖ, ζ, φ, hg, hχg, hϖ, h3, hζ⟩ := ex_n8_setting_nonempty_proved
  obtain ⟨y, -, hy, -⟩ := ex_n8_plane_proved χ g hg hχg ϖ hϖ h3 ζ hζ φ
  exact ⟨y, hy⟩

theorem ex_n8_count_proved : Nat.card (XiaSet 8 2) = 16 :=
  ex_n8_count_of N8_xia_nonempty

theorem ex_n8_all_proved {M : Type*} [Field M] [DecidableEq M] (χ : MulChar (ZMod 73) M) (g : (ZMod 73)ˣ)
    (hg : ∀ x : (ZMod 73)ˣ, x ∈ Subgroup.zpowers g) (hχg : IsPrimitiveRoot (χ (g : ZMod 73)) 8)
    (ϖ : M) (hϖ : IsPrimitiveRoot ϖ 8) (h3 : χ 3 = ϖ ^ 2)
    {K : Type*} [Field K] [CharP K 3] (ζ : K) (hζ : IsPrimitiveRoot ζ 73) (φ : GaloisField 3 4 →+* K) :
    ∃ y : ZMod 8 → GaloisField 3 4,
      (∀ s : ZMod 8, φ (y s) = 8 * ∑ x ∈ univ.filter (fun x : ZMod 73 => x ≠ 0 ∧ χ x = ϖ ^ s.val), ζ ^ x.val) ∧
      Function.Injective (fun bs : ZMod 8 × Bool => if bs.2 then -yTrans bs.1 y else yTrans bs.1 y) ∧
      ∀ y' ∈ XiaSet 8 2, ∃ b : ZMod 8, y' = yTrans b y ∨ y' = -yTrans b y := by
  obtain ⟨y, hφ, hy, -⟩ := ex_n8_plane_proved χ g hg hχg ϖ hϖ h3 ζ hζ φ
  exact ⟨y, hφ, ex_n8_orbit y hy⟩

theorem ex_n8_norms_proved :
    (∀ y ∈ NFSet 8 2, Nm 8 (y 0) = -1 ↔ Nm 8 (y 1) = -1) ∧
      Nat.card {y : ZMod 8 → GaloisField 3 4 // y ∈ NFSet 8 2 ∧ Nm 8 (y 0) = -1} = 16 :=
  ex_n8_norms_of N8_xia_nonempty

theorem ex_n8_fibres_proved {L : Type*} [Field L] [Algebra (GaloisField 3 (8 / 2)) L] (ω : L)
    (hω : IsPrimitiveRoot ω 8) (ξ0 : GaloisField 3 (8 / 2)) (hξ0 : IsPrimitiveRoot ξ0 8) :
    (∀ y ∈ NFSet 8 2, fibre ω y = {y, yTrans 4 y} ∧ yTrans 4 y ≠ y ∧
      paramMap 8 ξ0 (yTrans 4 y) = (-(paramMap 8 ξ0 y).1, (paramMap 8 ξ0 y).2.1, (paramMap 8 ξ0 y).2.2)) ∧
    Nat.card (lowerData ω '' NFSet 8 2) = 16 ∧
    (∀ y ∈ XiaSet 8 2, fibre ω y ⊆ XiaSet 8 2) ∧
    Nat.card (lowerData ω '' XiaSet 8 2) = 8 :=
  ex_n8_fibres_of ex_n8_count_proved ω hω ξ0 hξ0

end Xia.Proofs

#print axioms Xia.Proofs.ex_n8_count_proved
#print axioms Xia.Proofs.ex_n8_all_proved
#print axioms Xia.Proofs.ex_n8_norms_proved
#print axioms Xia.Proofs.ex_n8_fibres_proved
