/- Xia/Proofs/Cov2.lean — proofs of the rows intro_count_pow2, fig1_caption_sign, sec_5_top_inv, rem_2_5_gauss, ex_n8_fibres (with Xia/Proofs/N8Links.lean) of Xia/Paper/Statements.lean.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
import Xia.Defs.Symmetry
import Xia.Defs.Layer0
import Xia.Proofs.PrimRoot
import Xia.Proofs.Pow2Arith
import Xia.Proofs.Prop24
import Xia.Proofs.Coverage
import Xia.Proofs.Sec22
import Xia.Proofs.Sec5
import Xia.Proofs.Thm41
import Xia.Proofs.Thm41Steps26
import Xia.Proofs.Thm41Steps57
import Xia.Proofs.FibreCount
import Xia.Proofs.Links

/-!
Five coverage rows: intro_count_pow2, fig1_caption_sign, sec_5_top_inv, ex_n8_fibres (as
`ex_n8_fibres_of`, given the count `|XiaSet 8 2| = 16`), rem_2_5_gauss.
-/

namespace Xia.Proofs

open Xia Finset

/-! ## The count of Theorem 4.1 / Proposition 4.3 from the four step rows (all proved) -/

theorem H49_step7 (n a nodd : ℕ) [NeZero n] (hn : n = 2 ^ a * nodd) (ha : 3 ≤ a) (hodd : Odd nodd)
    (h3 : ¬ 3 ∣ n) {L : Type*} [Field L] [CharP L 3] [IsAlgClosed L] :
    Nat.card ((fun g => tauG n a g / g) '' (Ggrp n a 3 : Set (ZMod n → L))) *
        Nat.card {g : ZMod n → L // g ∈ (Ggrp n a 3 : Set (ZMod n → L)) ∧ tauG n a g = g} =
      Nat.card (Ggrp n a 3 : Set (ZMod n → L)) ∧
    Nat.card {lam : ZMod n → L // (∀ k, lam (3 * k) = lam k ^ 3) ∧ (∀ k, lam k * lam (-k) = 1) ∧
      ∀ k, lam k * lam (k + half n) = lam (half n) * lam (2 * k)} = 4 * pairProd n 3 :=
  (L10_exists_prim_algclosed n h3 (L := L)).elim fun ω hω =>
    thm_4_1_step7_of n a nodd hn ha hodd h3 ω hω (thm_4_1_step2_proved n a nodd hn ha hodd h3 ω hω)
      (thm_4_1_step6_proved n a nodd hn ha hodd h3)

theorem H49_prop43even (n a nodd : ℕ) [NeZero n] (hn : n = 2 ^ a * nodd) (ha : 3 ≤ a) (hodd : Odd nodd)
    (h3 : ¬ 3 ∣ n) (σ : ℕ) (hσ : σ ∣ n) (hσe : Even σ) : Nat.card (NFSet n σ) = 4 * pairProd n 3 :=
  prop_4_3_even_of n a nodd hn ha hodd h3 σ hσ hσe (thm_4_1_step2_proved n a nodd hn ha hodd h3)
    (thm_4_1_step5_proved n a nodd hn ha hodd h3) (thm_4_1_step6_proved n a nodd hn ha hodd h3)
    (H49_step7 n a nodd hn ha hodd h3)

theorem H49_count (n a nodd : ℕ) [NeZero n] (hn : n = 2 ^ a * nodd) (ha : 3 ≤ a) (hodd : Odd nodd)
    (h3 : ¬ 3 ∣ n) :
    Nat.card (NFSet n 2) = 4 * pairProd n 3 ∧ (NFSet n 2).Nonempty ∧
      (Nat.card (NFSet n 2) : ℚ) = 4 * 3 ^ (n / 4) * ∏ P ∈ topPairs n 3, (1 - (3 : ℚ) ^ (-(pairLen P : ℤ))) :=
  thm_4_1_count_of_steps n a nodd hn ha hodd h3 (thm_4_1_step2_proved n a nodd hn ha hodd h3)
    (thm_4_1_step5_proved n a nodd hn ha hodd h3) (thm_4_1_step6_proved n a nodd hn ha hodd h3)
    (H49_step7 n a nodd hn ha hodd h3)

/-! ## intro_count_pow2 -/

/-- Coverage — P10s_main.tex:134-136: the norm-free system with shift `σ` has exactly `4 ∏_i (3^{L_i}-1)` solutions
"for every even `σ`"; "for `n = 2^e` the count is `4(3^{n/4}-1)`" (rows thm_A, thm_4_1_pow2: one pair, `L_1 = n/4`). -/
theorem intro_count_pow2_proved (n e : ℕ) [NeZero n] (hne : n = 2 ^ e) (he : 3 ≤ e) :
    ∀ σ : ℕ, σ ∣ n → Even σ → Nat.card (NFSet n σ) = 4 * (3 ^ (n / 4) - 1) := by
  intro σ hσ hσe
  have hn : n = 2 ^ e * 1 := by rw [mul_one]; exact hne
  rw [H49_prop43even n e 1 hn he odd_one (H4_not3_of_pow2 hne) σ hσ hσe]
  obtain ⟨hc, hl⟩ := thm_4_1_pow2_proved n e hne he
  obtain ⟨P, hP⟩ := Finset.card_eq_one.mp hc
  unfold pairProd
  rw [hP, prod_singleton, hl P (by rw [hP]; exact mem_singleton_self P)]

/-! ## sec_5_top_inv -/

/-- Coverage row sec_5_top_inv — RETIRED (no longer printed; still proved): on the top layer
`ŷ(ξ^{-k}) = -ŷ(ξ^k)^{-1}` ((F3) with `ξ^{k n/2} = -1`). -/
theorem sec_5_top_inv_proved (n : ℕ) [NeZero n] (hn : Even n) (h3 : ¬ 3 ∣ n) {L : Type*} [Field L]
    [Algebra (GaloisField 3 (n / 2)) L] (ω : L) (hω : IsPrimitiveRoot ω n) (y : ZMod n → GaloisField 3 (n / 2))
    (hy : y ∈ NFSet n 2) (k : ZMod n) (hk : Odd k.val) :
    dftA ω y (-k) = -(dftA ω y k)⁻¹ := by
  obtain ⟨-, hL3, hR, -⟩ := hy
  have hF3 := (prop_2_4_F3_proved n hn h3 ω hω y).mp ⟨hL3, hR⟩ k
  have hm : (ω ^ k.val) ^ (n / 2) = -1 := by
    rw [← pow_mul, mul_comm k.val (n / 2), pow_mul, H7_pow_half_eq_neg_one hn hω, hk.neg_one_pow]
  rw [hm] at hF3
  have hne : dftA ω y k ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hF3
    exact one_ne_zero (neg_eq_zero.mp hF3.symm)
  calc dftA ω y (-k) = (dftA ω y k)⁻¹ * (dftA ω y k * dftA ω y (-k)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    _ = -(dftA ω y k)⁻¹ := by rw [hF3, mul_neg_one]

/-! ## fig1_caption_sign -/

section Sign

variable {n : ℕ} [NeZero n] {L : Type*} [Field L] [Algebra (GaloisField 3 (n / 2)) L]

omit [NeZero n] in
theorem H49_yMinus_bar (h4 : 4 ∣ n) (x : GaloisField 3 (n / 2)) : yMinus n (bar n x) = -yMinus n x := by
  unfold yMinus
  rw [(sec_2_2_norm_proved n h4 x).2.2]
  ring

omit [NeZero n] in
theorem H49_L1_trans {K : Type*} [CommRing K] {y : ZMod n → K} (hL1 : L1 3 ((2 : ℕ) : ℤ) y) (c : ZMod n) :
    L1 3 ((2 : ℕ) : ℤ) (yTrans c y) := by
  intro s
  simp only [yTrans]
  rw [← hL1 (s + c), add_right_comm]

/-- In a fibre, two points with `N(y_t) = -1` have equal `t`-th coordinates, or the second one has the `t`-th
coordinate of the translate by `m` of the first one. -/
theorem H49_sign_core (h4 : 4 ∣ n) (h3 : ¬ 3 ∣ n)
    (hFI : ∀ (ω' : L), IsPrimitiveRoot ω' n → (n : L) ≠ 0 → ∀ y : ZMod n → L,
      (∀ t : ZMod n, y t = (n : L)⁻¹ * ∑ k : ZMod n, dft ω' y k * ((ω' ^ k.val)⁻¹) ^ t.val) ∧
        dft ω' y (half n) = S y)
    {ω : L} (hω : IsPrimitiveRoot ω n) {y1 y2 : ZMod n → GaloisField 3 (n / 2)}
    (hL1a : L1 3 ((2 : ℕ) : ℤ) y1) (hL1b : L1 3 ((2 : ℕ) : ℤ) y2)
    (hD : ∀ k : ZMod n, Even k.val → dftA ω y2 k = dftA ω y1 k) (t : ZMod n)
    (hN1 : Nm n (y1 t) = -1) (hN2 : Nm n (y2 t) = -1) :
    y2 t - y1 t = 0 ∨ y2 t - yTrans (half n) y1 t = 0 := by
  have hev : Even n := even_iff_two_dvd.mpr (dvd_trans (by norm_num) h4)
  obtain ⟨hdiff, hplus⟩ := H19_yMinus_diff h4 h3 hFI hω hL1b hL1a hD t
  have hs1 : yMinus n (y1 t) ^ 2 = yPlus n (y1 t) ^ 2 + 1 := by
    rw [H19_norm_split n h4] at hN1; linear_combination -hN1
  have hs2 : yMinus n (y2 t) ^ 2 = yPlus n (y1 t) ^ 2 + 1 := by
    rw [H19_norm_split n h4, hplus] at hN2; linear_combination -hN2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hs2.trans hs1.symm) with h | h
  · left
    rw [← hdiff, h, sub_self]
  · right
    have hD' : ∀ k : ZMod n, Even k.val → dftA ω y2 k = dftA ω (yTrans (half n) y1) k := by
      intro k hk
      rw [H19_dftA_trans hev hω, hk.neg_one_pow, one_mul, hD k hk]
    have e := (H19_yMinus_diff h4 h3 hFI hω hL1b (H49_L1_trans hL1a (half n)) hD' t).1
    rw [← e]
    show yMinus n (y2 t) - yMinus n (y1 (t + half n)) = 0
    rw [← H19_bar_shift h4 hL1a t, H49_yMinus_bar h4, h, sub_self]

end Sign

/-- Coverage row fig1_caption_sign — RETIRED (no longer printed; still proved): two points of a
fibre with `N(y_0) = -1` have equal or opposite `V_+`-components, and likewise for `N(y_1) = -1`
and `V_-`. -/
theorem fig1_caption_sign_proved (n : ℕ) [NeZero n] (hn : n % 24 = 8) {L : Type*} [Field L]
    [Algebra (GaloisField 3 (n / 2)) L] (ω : L) (hω : IsPrimitiveRoot ω n) (y : ZMod n → GaloisField 3 (n / 2))
    (_hy : y ∈ NFSet n 2) :
    let gp : (ZMod n → GaloisField 3 (n / 2)) → ZMod n → L :=
      fun y' ρ => if Odd ρ.val then dftA ω y' ρ + dftA ω y' (ρ + half n) else 0
    let gm : (ZMod n → GaloisField 3 (n / 2)) → ZMod n → L :=
      fun y' ρ => if Odd ρ.val then dftA ω y' ρ - dftA ω y' (ρ + half n) else 0
    (∀ y1 ∈ fibre ω y, ∀ y2 ∈ fibre ω y, Nm n (y1 0) = -1 → Nm n (y2 0) = -1 → gp y2 = gp y1 ∨ gp y2 = -gp y1) ∧
      ∀ y1 ∈ fibre ω y, ∀ y2 ∈ fibre ω y, Nm n (y1 1) = -1 → Nm n (y2 1) = -1 → gm y2 = gm y1 ∨ gm y2 = -gm y1 := by
  intro gp gm
  have h8 : 8 ∣ n := by omega
  have h4 : 4 ∣ n := dvd_trans (by norm_num) h8
  have h2 : 2 ∣ n := dvd_trans (by norm_num) h4
  have hev : Even n := even_iff_two_dvd.mpr h2
  have h3 : ¬ 3 ∣ n := by omega
  have hFI : ∀ (ω' : L), IsPrimitiveRoot ω' n → (n : L) ≠ 0 → ∀ y : ZMod n → L,
      (∀ t : ZMod n, y t = (n : L)⁻¹ * ∑ k : ZMod n, dft ω' y k * ((ω' ^ k.val)⁻¹) ^ t.val) ∧
        dft ω' y (half n) = S y :=
    fun ω' hω' hnL z => fourier_inversion_proved n hev ω' hω' hnL z
  -- the data of two points of the fibre
  have hfib : ∀ y1 ∈ fibre ω y, ∀ y2 ∈ fibre ω y,
      L1 3 ((2 : ℕ) : ℤ) y1 ∧ L1 3 ((2 : ℕ) : ℤ) y2 ∧ ∀ k : ZMod n, Even k.val → dftA ω y2 k = dftA ω y1 k := by
    rintro y1 ⟨⟨hL1a, -, -, -⟩, hf1⟩ y2 ⟨⟨hL1b, -, -, -⟩, hf2⟩
    exact ⟨hL1a, hL1b, fun k hk => by rw [hf1 k hk, hf2 k hk]⟩
  -- the translate by `m` has the same even values and opposite odd values
  have hD' : ∀ y1 ∈ fibre ω y, ∀ y2 ∈ fibre ω y,
      ∀ k : ZMod n, Even k.val → dftA ω y2 k = dftA ω (yTrans (half n) y1) k := by
    intro y1 hy1 y2 hy2 k hk
    rw [H19_dftA_trans hev hω, hk.neg_one_pow, one_mul, (hfib y1 hy1 y2 hy2).2.2 k hk]
  have hodd : ∀ (y1 : ZMod n → GaloisField 3 (n / 2)) (ρ : ZMod n), Odd ρ.val →
      dftA ω (yTrans (half n) y1) ρ = -dftA ω y1 ρ ∧
        dftA ω (yTrans (half n) y1) (ρ + half n) = -dftA ω y1 (ρ + half n) := by
    intro y1 ρ hρ
    rw [H19_dftA_trans hev hω, H19_dftA_trans hev hω, hρ.neg_one_pow, (H19_odd_add_half h2 h4 hρ).neg_one_pow]
    exact ⟨neg_one_mul _, neg_one_mul _⟩
  refine ⟨fun y1 hy1 y2 hy2 hN1 hN2 => ?_, fun y1 hy1 y2 hy2 hN1 hN2 => ?_⟩
  · obtain ⟨hA, hB, hD⟩ := hfib y1 hy1 y2 hy2
    rcases H49_sign_core h4 h3 hFI hω hA hB hD 0 hN1 hN2 with h | h
    · left
      have hc := (H19_d_core h4 h3 hFI hω hB hA hD).1.mp h
      funext ρ
      simp only [gp]
      split_ifs with hρ
      · exact hc ρ hρ
      · rfl
    · right
      have hc := (H19_d_core h4 h3 hFI hω hB (H49_L1_trans hA (half n)) (hD' y1 hy1 y2 hy2)).1.mp h
      funext ρ
      simp only [gp, Pi.neg_apply]
      split_ifs with hρ
      · rw [hc ρ hρ, (hodd y1 ρ hρ).1, (hodd y1 ρ hρ).2]; ring
      · rw [neg_zero]
  · obtain ⟨hA, hB, hD⟩ := hfib y1 hy1 y2 hy2
    rcases H49_sign_core h4 h3 hFI hω hA hB hD 1 hN1 hN2 with h | h
    · left
      have hc := (H19_d_core h4 h3 hFI hω hB hA hD).2.mp h
      funext ρ
      simp only [gm]
      split_ifs with hρ
      · exact hc ρ hρ
      · rfl
    · right
      have hc := (H19_d_core h4 h3 hFI hω hB (H49_L1_trans hA (half n)) (hD' y1 hy1 y2 hy2)).2.mp h
      funext ρ
      simp only [gm, Pi.neg_apply]
      split_ifs with hρ
      · rw [hc ρ hρ, (hodd y1 ρ hρ).1, (hodd y1 ρ hρ).2]; ring
      · rw [neg_zero]

/-! ## ex_n8_fibres (given `|XiaSet 8 2| = 16`) -/

theorem H49_half8 : (half 8 : ZMod 8) = 4 := by decide

theorem H49_fibreSize8 : fibreSize 8 = 2 := by
  obtain ⟨B0, hB0⟩ := Finset.card_eq_one.mp H18_n8_Bcard
  have hlen : blockLen B0 = 2 := by
    have h := H18_n8_Bmap
    rw [hB0] at h
    simpa using h
  unfold fibreSize
  rw [Finset.card_eq_zero.mp H18_n8_Acard, Finset.card_eq_zero.mp H18_n8_Ccard, hB0, prod_empty, prod_empty,
    prod_singleton]
  unfold qO
  rw [hlen]
  norm_num

/-- One step of Remark 3.3 at `n = 8`, componentwise. -/
theorem H49_step8 (ξ0 : GaloisField 3 (8 / 2)) (hξ0 : IsPrimitiveRoot ξ0 8) (z : ZMod 8 → GaloisField 3 (8 / 2))
    (hz : z ∈ NFSet 8 2) :
    yTrans 1 z ∈ NFSet 8 2 ∧ dft ξ0 (yTrans 1 z) 1 = ξ0⁻¹ * dft ξ0 z 1 ∧ S (yTrans 1 z) = -S z ∧
      dft ξ0 (yTrans 1 z) 0 = dft ξ0 z 0 := by
  obtain ⟨h1, h2, -⟩ := rem_3_3_proved 8 3 (by norm_num) le_rfl ξ0 hξ0 z hz
  simp only [paramMap, Prod.mk.injEq] at h2
  exact ⟨h1, h2⟩

theorem H49_trans4 {K : Type*} (y : ZMod 8 → K) :
    yTrans 1 (yTrans 1 (yTrans 1 (yTrans 1 y))) = yTrans 4 y := by
  funext t
  simp only [yTrans]
  congr 1
  ring

/-- Coverage — s5_twonorms.tex:113-116, `n = 8`, PROVED GIVEN `|XiaSet 8 2| = 16` (hypothesis `hX`). -/
theorem ex_n8_fibres_of (hX : Nat.card (XiaSet 8 2) = 16) {L : Type*} [Field L] [Algebra (GaloisField 3 (8 / 2)) L]
    (ω : L) (hω : IsPrimitiveRoot ω 8)
    (ξ0 : GaloisField 3 (8 / 2)) (hξ0 : IsPrimitiveRoot ξ0 8) :
    (∀ y ∈ NFSet 8 2, fibre ω y = {y, yTrans 4 y} ∧ yTrans 4 y ≠ y ∧
      paramMap 8 ξ0 (yTrans 4 y) = (-(paramMap 8 ξ0 y).1, (paramMap 8 ξ0 y).2.1, (paramMap 8 ξ0 y).2.2)) ∧
    Nat.card (lowerData ω '' NFSet 8 2) = 16 ∧
    (∀ y ∈ XiaSet 8 2, fibre ω y ⊆ XiaSet 8 2) ∧
    Nat.card (lowerData ω '' XiaSet 8 2) = 8 := by
  have hev : Even 8 := ⟨4, rfl⟩
  have hn8 : (8 : ℕ) = 2 ^ 3 * 1 := by norm_num
  have h38 : ¬ 3 ∣ 8 := by norm_num
  have hc := thm_5_1_c_count_of 8 3 1 hn8 le_rfl odd_one h38 ω hω (H49_count 8 3 1 hn8 le_rfl odd_one h38)
  -- the fibre of a point of `NF(8)`
  have hfib : ∀ y ∈ NFSet 8 2, fibre ω y = {y, yTrans 4 y} ∧ yTrans 4 y ≠ y ∧
      paramMap 8 ξ0 (yTrans 4 y) = (-(paramMap 8 ξ0 y).1, (paramMap 8 ξ0 y).2.1, (paramMap 8 ξ0 y).2.2) := by
    intro y hy
    obtain ⟨n1, a1, b1, c1⟩ := H49_step8 ξ0 hξ0 y hy
    obtain ⟨n2, a2, b2, c2⟩ := H49_step8 ξ0 hξ0 _ n1
    obtain ⟨n3, a3, b3, c3⟩ := H49_step8 ξ0 hξ0 _ n2
    obtain ⟨n4, a4, b4, c4⟩ := H49_step8 ξ0 hξ0 _ n3
    rw [H49_trans4] at n4 a4 b4 c4
    have hmem : yTrans 4 y ∈ fibre ω y := by
      refine ⟨n4, fun k hk => ?_⟩
      rw [← H49_half8, H19_dftA_trans hev hω, hk.neg_one_pow, one_mul]
    have hne : yTrans 4 y ≠ y := by
      intro heq
      have e := H19_dftA_trans hev hω y 1
      rw [H49_half8, heq, show (1 : ZMod 8).val = 1 from rfl, pow_one, neg_one_mul] at e
      have h2 : (2 : L) * dftA ω y 1 = 0 := by linear_combination e
      exact H19_dftA_ne_zero hev hω hy 1 ((mul_eq_zero.mp h2).resolve_left (H19_two_ne_zero 8))
    refine ⟨?_, hne, ?_⟩
    · have hsub : ({y, yTrans 4 y} : Set (ZMod 8 → GaloisField 3 (8 / 2))) ⊆ fibre ω y := by
        intro z hz
        rcases hz with rfl | hz
        · exact ⟨hy, fun _ _ => rfl⟩
        · rw [Set.mem_singleton_iff.mp hz]; exact hmem
      have hcard : (fibre ω y).ncard = 2 := by
        rw [← Nat.card_coe_set_eq, hc.1 y hy, H49_fibreSize8]
      refine (Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)).symm
      rw [hcard, Set.ncard_pair hne.symm]
    · have hξ4 : ξ0⁻¹ * (ξ0⁻¹ * (ξ0⁻¹ * (ξ0⁻¹ * dft ξ0 y 1))) = -dft ξ0 y 1 := by
        have h4 : ξ0 ^ 4 = -1 := H7_pow_half_eq_neg_one hev hξ0
        have hne0 : ξ0 ≠ 0 := hξ0.ne_zero (by norm_num)
        have hinv : ξ0⁻¹ ^ 4 = -1 := by rw [inv_pow, h4, inv_neg, inv_one]
        calc ξ0⁻¹ * (ξ0⁻¹ * (ξ0⁻¹ * (ξ0⁻¹ * dft ξ0 y 1))) = ξ0⁻¹ ^ 4 * dft ξ0 y 1 := by ring
          _ = -dft ξ0 y 1 := by rw [hinv, neg_one_mul]
      simp only [paramMap, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩
      · rw [a4, a3, a2, a1, hξ4]
      · rw [b4, b3, b2, b1, neg_neg, neg_neg]
      · rw [c4, c3, c2, c1]
  -- Xia's set is a union of whole fibres
  have hXsub : ∀ y ∈ XiaSet 8 2, fibre ω y ⊆ XiaSet 8 2 := by
    intro y hy
    have hyN : y ∈ NFSet 8 2 := xia_sub_nf_proved 8 (by norm_num) 2 (by norm_num) hy
    rw [(hfib y hyN).1]
    intro z hz
    rcases hz with rfl | hz
    · exact hy
    · rw [Set.mem_singleton_iff.mp hz, ← H49_half8]
      exact H19_xia_trans (by norm_num) hy
  refine ⟨hfib, by rw [hc.2.1, H18_n8_fp], hXsub, ?_⟩
  have hfw := H22_card_fiberwise (XiaSet 8 2) (Set.toFinite _) (lowerData ω) 2 (fun x hx => ?_)
  · rw [hX] at hfw
    omega
  · have hxN : x ∈ NFSet 8 2 := xia_sub_nf_proved 8 (by norm_num) 2 (by norm_num) hx
    have hset : {x' | x' ∈ XiaSet 8 2 ∧ lowerData ω x' = lowerData ω x} = fibre ω x := by
      rw [← H22_fibre_eq]
      ext x'
      constructor
      · rintro ⟨hx'X, hx'l⟩
        exact ⟨xia_sub_nf_proved 8 (by norm_num) 2 (by norm_num) hx'X, hx'l⟩
      · rintro ⟨hx'N, hx'l⟩
        refine ⟨hXsub x hx ?_, hx'l⟩
        rw [← H22_fibre_eq]
        exact ⟨hx'N, hx'l⟩
    rw [hset, hc.1 x hxN, H49_fibreSize8]

/-! ## rem_2_5_gauss -/

/-- For `x ≠ 0` exactly one `s : ℤ/n` has `χ(x) = ϖ^s`. -/
theorem H49_unique_s (n : ℕ) [NeZero n] [NeZero (pp n)] (hp : (pp n).Prime) {M : Type*} [Field M] [DecidableEq M]
    (χ : MulChar (ZMod (pp n)) M) (g : (ZMod (pp n))ˣ) (hg : ∀ x : (ZMod (pp n))ˣ, x ∈ Subgroup.zpowers g)
    (hχg : IsPrimitiveRoot (χ (g : ZMod (pp n))) n) (ϖ : M) (hϖ : IsPrimitiveRoot ϖ n)
    (x : ZMod (pp n)) (hx : x ≠ 0) :
    ∃ s0 : ZMod n, univ.filter (fun s : ZMod n => χ x = ϖ ^ s.val) = {s0} := by
  have : Fact (pp n).Prime := ⟨hp⟩
  obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 x hx)))
  have hxg : x = (g : ZMod (pp n)) ^ m := by
    rw [← Units.val_pow_eq_pow_val, hm, Units.val_mk0]
  have hxn : χ x ^ n = 1 := by
    rw [hxg, map_pow, ← pow_mul, mul_comm, pow_mul, hχg.pow_eq_one, one_pow]
  obtain ⟨i, hi, hiq⟩ := hϖ.eq_pow_of_pow_eq_one hxn
  have hiv : ((i : ℕ) : ZMod n).val = i := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi]
  refine ⟨(i : ZMod n), ?_⟩
  ext s
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro hs
    have hsi : s.val = i := hϖ.pow_inj (ZMod.val_lt s) hi (by rw [← hs, hiq])
    exact ZMod.val_injective n (by rw [hsi, hiv])
  · rintro rfl
    rw [hiv, hiq]

/-- Coverage — Section 2.2 (s2_xia.tex:79-81): "the Fourier transform `ŷ(ξ_j) = ∑_s y_s ξ_j^s` of Section 1.5 is the
reduction of `n g(χ^j)`" (`n` times the Gauss sum `g(χ^j)`), in the characteristic-3 model of Section 2.2. -/
theorem rem_2_5_gauss_proved (n : ℕ) [NeZero n] [NeZero (pp n)] (hp : (pp n).Prime) {M : Type*} [Field M] [DecidableEq M]
    (χ : MulChar (ZMod (pp n)) M) (g : (ZMod (pp n))ˣ) (hg : ∀ x : (ZMod (pp n))ˣ, x ∈ Subgroup.zpowers g)
    (hχg : IsPrimitiveRoot (χ (g : ZMod (pp n))) n) (ϖ : M) (hϖ : IsPrimitiveRoot ϖ n)
    {K : Type*} [Field K] [CharP K 3] (ζ : K) (ξ : K) (_hξ : IsPrimitiveRoot ξ n) (j : ℕ) :
    ∑ s : ZMod n, ((n : K) * ∑ x ∈ univ.filter (fun x : ZMod (pp n) => x ≠ 0 ∧ χ x = ϖ ^ s.val), ζ ^ x.val) *
        ξ ^ (j * s.val) =
      (n : K) * ∑ x ∈ univ.filter (fun x : ZMod (pp n) => x ≠ 0),
        (∑ s ∈ univ.filter (fun s : ZMod n => χ x = ϖ ^ s.val), ξ ^ s.val) ^ j * ζ ^ x.val := by
  have hL : ∑ s : ZMod n, ((n : K) * ∑ x ∈ univ.filter (fun x : ZMod (pp n) => x ≠ 0 ∧ χ x = ϖ ^ s.val),
      ζ ^ x.val) * ξ ^ (j * s.val) =
      (n : K) * ∑ s : ZMod n, ∑ x ∈ univ.filter (fun x : ZMod (pp n) => x ≠ 0 ∧ χ x = ϖ ^ s.val),
        ζ ^ x.val * ξ ^ (j * s.val) := by
    rw [mul_sum]
    refine sum_congr rfl (fun s _ => ?_)
    rw [mul_assoc, sum_mul]
  rw [hL]
  congr 1
  rw [sum_comm' (t' := univ.filter (fun x : ZMod (pp n) => x ≠ 0))
    (s' := fun x => univ.filter (fun s : ZMod n => χ x = ϖ ^ s.val))
    (fun s x => by simp only [mem_filter, mem_univ, true_and]; tauto)]
  refine sum_congr rfl (fun x hx => ?_)
  obtain ⟨s0, hs0⟩ := H49_unique_s n hp χ g hg hχg ϖ hϖ x (mem_filter.mp hx).2
  rw [hs0, sum_singleton, sum_singleton, ← pow_mul, mul_comm s0.val j, mul_comm]

end Xia.Proofs

#print axioms Xia.Proofs.intro_count_pow2_proved
#print axioms Xia.Proofs.fig1_caption_sign_proved
#print axioms Xia.Proofs.sec_5_top_inv_proved
#print axioms Xia.Proofs.ex_n8_fibres_of
#print axioms Xia.Proofs.rem_2_5_gauss_proved
