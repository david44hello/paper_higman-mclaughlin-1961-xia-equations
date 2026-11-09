/- Xia/Proofs/NotAllComplete.lean — proofs of the rows sec_4_not_all_complete of Xia/Paper/Statements.lean.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
import Xia.Defs.Layer0
import Xia.Proofs.Thm41Steps26
import Xia.Proofs.Thm41Steps57
import Xia.Proofs.Thm41

namespace Xia.Proofs

open Xia Finset

/-! Row sec_4_not_all_complete (RETIRED: no longer printed; still proved): when `n_odd > 1`, not every top datum can be completed on the bottom layer.

Proof: if every top datum `h` extends, fix one `h0` with a solution `f0` of (E1). For `g ∈ G`, Step 6 gives `λ ∈ 𝒟^0`
with `P_λ = g`; the datum `λ h0` extends by some `f`, and then `g' := f / f0 ∈ G` has `τ g' / g' = P_λ = g`. So
`(τ-1)G = G`, and the Step 7 identity `|(τ-1)G| · |G^τ| = |G|` forces `|G^τ| = 1`. But the map equal to `-1` on
`μ_{n_odd} ∖ {1}` (non-empty as `n_odd > 1`) and `1` elsewhere is a second element of `G^τ` (characteristic `3`). -/

section H46

variable {n a nodd : ℕ} [NeZero n] {L : Type*} [Field L]

/-- The map `-1` on `μ_{n_odd} ∖ {1}`, `1` elsewhere. -/
noncomputable def H46_c (n a : ℕ) [NeZero n] (L : Type*) [Field L] : ZMod n → L :=
  fun k => if k ∈ layer0' n a then -1 else 1

theorem H46_c_mem (hn : n = 2 ^ a * nodd) (h3 : ¬ 3 ∣ n) :
    H46_c n a L ∈ (Ggrp n a 3 : Set (ZMod n → L)) := by
  rw [H12_memG]
  refine ⟨fun k hk => ⟨?_, ?_⟩, fun k hk => ?_⟩
  · simp only [H46_c, ite_eq_left (H12_X_mul3 hn h3 hk), ite_eq_left hk]; ring
  · simp only [H46_c, ite_eq_left (H12_X_neg hn hk), ite_eq_left hk]; ring
  · simp only [H46_c, ite_eq_right hk]

theorem H46_c_tau (hn : n = 2 ^ a * nodd) (hodd : Odd nodd) : tauG n a (H46_c n a L) = H46_c n a L := by
  funext k
  by_cases hk : k ∈ layer0' n a
  · rw [H12_tau_mem _ hk]
    simp only [H46_c, ite_eq_left (H12_X_mul2 hn hodd hk), ite_eq_left hk]
  · rw [H12_tau_nmem _ hk]
    simp only [H46_c, ite_eq_right hk]

theorem H46_layer0_ne (hn : n = 2 ^ a * nodd) (hodd : Odd nodd) (h1 : 1 < nodd) :
    ((2 ^ a : ℕ) : ZMod n) ∈ layer0' n a := by
  have hlt : 2 ^ a < n := by
    have h3o : 3 ≤ nodd := by obtain ⟨j, rfl⟩ := hodd; omega
    rw [hn]
    have hp : 0 < 2 ^ a := Nat.two_pow_pos a
    nlinarith
  have hval : (((2 ^ a : ℕ) : ZMod n)).val = 2 ^ a := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  rw [H12_mem_X, hval]
  refine ⟨dvd_rfl, fun h0 => ?_⟩
  have := congrArg ZMod.val h0
  rw [hval, ZMod.val_zero] at this
  exact (Nat.two_pow_pos a).ne' this

theorem H46_c_ne_one [CharP L 3] (hn : n = 2 ^ a * nodd) (hodd : Odd nodd) (h1 : 1 < nodd) :
    H46_c n a L ≠ 1 := by
  intro h
  have e := congrFun h ((2 ^ a : ℕ) : ZMod n)
  simp only [H46_c, ite_eq_left (H46_layer0_ne hn hodd h1), Pi.one_apply] at e
  apply H12_two_ne (L := L) 2 (by norm_num)
  rw [Nat.cast_ofNat]
  linear_combination -e

/-- `|G^τ| ≠ 1` when `n_odd > 1`: both `1` and `H46_c` are fixed by `τ`. -/
theorem H46_fix_card_ne_one [CharP L 3] (hn : n = 2 ^ a * nodd) (hodd : Odd nodd) (h1 : 1 < nodd)
    (h3 : ¬ 3 ∣ n) :
    Nat.card {g : ZMod n → L // g ∈ (Ggrp n a 3 : Set (ZMod n → L)) ∧ tauG n a g = g} ≠ 1 := by
  intro hc
  obtain ⟨hsub, _⟩ := Nat.card_eq_one_iff_unique.mp hc
  have e := congrArg Subtype.val
    (Subsingleton.elim (α := {g : ZMod n → L // g ∈ (Ggrp n a 3 : Set (ZMod n → L)) ∧ tauG n a g = g})
      ⟨H46_c n a L, H46_c_mem hn h3, H46_c_tau hn hodd⟩
      ⟨1, H12_G_one, by funext k; by_cases hk : k ∈ layer0' n a
                        · rw [H12_tau_mem _ hk]; rfl
                        · rw [H12_tau_nmem _ hk]; rfl⟩)
  exact H46_c_ne_one hn hodd h1 e

/-- If `h0` extends by `f0`, `λ ∈ 𝒟^0`, and `λ h0` extends by `f`, then `P_λ = τ g' / g'` with `g' = f / f0 ∈ G`. -/
theorem H46_quot (hn : n = 2 ^ a * nodd) (ha : 3 ≤ a) (hodd : Odd nodd) (h3 : ¬ 3 ∣ n) {ω : L}
    (hω : IsPrimitiveRoot ω n) {h0 lam f0 f : ZMod n → L} (hh0 : h0 ∈ topData n 3 2 (1 : L) ω)
    (hf0 : f0 ∈ (Gprime n a 3 2 (1 : L) ω : Set (ZMod n → L)))
    (hE0 : ∀ k ∈ layer0' n a, f0 (2 * k) = Pmap n a h0 k * f0 k)
    (hf : f ∈ (Gprime n a 3 2 (1 : L) ω : Set (ZMod n → L)))
    (hE : ∀ k ∈ layer0' n a, f (2 * k) = Pmap n a (lam * h0) k * f k) :
    tauG n a (f / f0) / (f / f0) = Pmap n a lam := by
  have ha1 : 1 ≤ a := by omega
  have hω1 : ω ^ n = 1 := hω.pow_eq_one
  have hP0 : Pmap n a h0 ∈ (Gprime n a 3 2 (1 : L) ω : Set (ZMod n → L)) :=
    H16_Pmap_mem hn ha hodd h3 hω even_two h0 hh0
  funext k
  by_cases hk : k ∈ layer0' n a
  · rw [Pi.div_apply, H12_tau_mem _ hk, Pi.div_apply, Pi.div_apply, hE k hk, hE0 k hk, H16_Pmap_mul,
      Pi.mul_apply]
    have e1 := H12_Gp_ne hn ha1 hω1 hf k
    have e2 := H12_Gp_ne hn ha1 hω1 hf0 k
    have e3 := H12_Gp_ne hn ha1 hω1 hP0 k
    field_simp
  · rw [Pi.div_apply, H12_tau_nmem _ hk, Pi.div_apply, ((H12_memGp hn ha1 hω1).mp hf).2 k hk,
      ((H12_memGp hn ha1 hω1).mp hf0).2 k hk]
    unfold Pmap
    rw [ite_eq_right hk]
    norm_num

end H46

theorem sec_4_not_all_complete_proved (n a nodd : ℕ) [NeZero n] (hn : n = 2 ^ a * nodd) (ha : 3 ≤ a) (hodd : Odd nodd)
    (h1 : 1 < nodd) (h3 : ¬ 3 ∣ n) {L : Type*} [Field L] [CharP L 3] [IsAlgClosed L] (ω : L)
    (hω : IsPrimitiveRoot ω n) :
    ∃ h ∈ topData n 3 2 (1 : L) ω,
      ¬ ∃ f ∈ (Gprime n a 3 2 (1 : L) ω : Set (ZMod n → L)), ∀ k ∈ layer0' n a, f (2 * k) = Pmap n a h k * f k := by
  by_contra hall
  have hext : ∀ h ∈ topData n 3 2 (1 : L) ω,
      ∃ f ∈ (Gprime n a 3 2 (1 : L) ω : Set (ZMod n → L)), ∀ k ∈ layer0' n a, f (2 * k) = Pmap n a h k * f k :=
    fun h hh => by_contra fun hc => hall ⟨h, hh, hc⟩
  have ha1 : 1 ≤ a := by omega
  have hω1 : ω ^ n = 1 := hω.pow_eq_one
  have hω0 : ω ≠ 0 := hω.ne_zero (NeZero.ne n)
  -- a first top datum `h0` and its completion `f0`
  have hcard := (thm_4_1_step2_proved n a nodd hn ha hodd h3 ω hω).1
  have hpos : 0 < Nat.card (topData n 3 2 (1 : L) ω) := by rw [hcard]; exact H16_pairProd_pos hn ha
  obtain ⟨⟨h0, hh0⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  obtain ⟨f0, hf0, hE0⟩ := hext h0 hh0
  -- every `g ∈ G` is `τ g' / g'`
  have hsurj : (fun g => tauG n a g / g) '' (Ggrp n a 3 : Set (ZMod n → L)) = (Ggrp n a 3 : Set (ZMod n → L)) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨g, hg, rfl⟩
      exact H12_G_div (H12_tau_G hn hodd h3 hg) hg
    · intro g hg
      obtain ⟨lam, hlam, rfl⟩ := (thm_4_1_step6_proved n a nodd hn ha hodd h3 (L := L)).2.2 hg
      obtain ⟨f, hf, hE⟩ := hext (lam * h0) (H16_topData_mul lam h0 hlam hh0)
      exact ⟨f / f0, H12_Gp_div hn ha1 hω0 hω1 hf0 hf, H46_quot hn ha hodd h3 hω hh0 hf0 hE0 hf hE⟩
  -- Step 7: `|(τ-1)G| · |G^τ| = |G|`, so `|G^τ| = 1`
  have h7 := thm_4_1_step7_part1 n a nodd hn hodd h3 (L := L)
  rw [hsurj] at h7
  have hGfin : (Ggrp n a 3 : Set (ZMod n → L)).Finite := H12_G_finite hn h3
  have hGpos : 0 < Nat.card (Ggrp n a 3 : Set (ZMod n → L)) := by
    have : Finite (Ggrp n a 3 : Set (ZMod n → L)) := hGfin.to_subtype
    exact Nat.card_pos_iff.mpr ⟨⟨⟨1, H12_G_one⟩⟩, this⟩
  have hfix : Nat.card {g : ZMod n → L // g ∈ (Ggrp n a 3 : Set (ZMod n → L)) ∧ tauG n a g = g} = 1 := by
    exact Nat.eq_of_mul_eq_mul_left hGpos (h7.trans (mul_one _).symm)
  exact H46_fix_card_ne_one hn hodd h1 h3 hfix

end Xia.Proofs

#print axioms Xia.Proofs.sec_4_not_all_complete_proved
