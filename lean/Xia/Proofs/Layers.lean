/- Xia/Proofs/Layers.lean — proofs of the rows sec_2_3_layers of Xia/Paper/Statements.lean.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
import Xia.Defs.Symmetry
import Xia.Defs.Layer0
import Xia.Proofs.Thm31

namespace Xia.Proofs

open Xia Finset

set_option linter.unusedSectionVars false

section H43

variable {n : ℕ} [NeZero n]

/-- `v_2(n) = a` for `n = 2^a * nodd`, `nodd` odd. -/
lemma H43_v2_n {a nodd : ℕ} (hn : n = 2 ^ a * nodd) (hodd : Odd nodd) : padicValNat 2 n = a := by
  have h1 : (2 : ℕ) ^ a ≠ 0 := by positivity
  have h2 : nodd ≠ 0 := by
    obtain ⟨m, hm⟩ := hodd
    omega
  have h3 : ¬ 2 ∣ nodd := fun h => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)
  rw [hn, padicValNat.mul h1 h2, padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd h3, add_zero]

/-- The order of every element of `ZMod n` divides `n`. -/
lemma H43_ord_dvd (k : ZMod n) : addOrderOf k ∣ n := by
  apply addOrderOf_dvd_of_nsmul_eq_zero
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

lemma H43_ord_ne_zero (k : ZMod n) : addOrderOf k ≠ 0 :=
  ne_zero_of_dvd_ne_zero (NeZero.ne n) (H43_ord_dvd k)

/-- `v_2(ord k) = 0` iff `ord k` is odd. -/
lemma H43_v2_zero_iff (k : ZMod n) : padicValNat 2 (addOrderOf k) = 0 ↔ ¬ 2 ∣ addOrderOf k := by
  rw [padicValNat.eq_zero_iff]
  constructor
  · rintro (h | h | h)
    · exact absurd h (by norm_num)
    · exact absurd h (H43_ord_ne_zero k)
    · exact h
  · exact fun h => Or.inr (Or.inr h)

lemma H43_two_mul (k : ZMod n) : 2 * k = 2 • k := by rw [two_mul, two_nsmul]

/-- `ord (2k) = ord k / gcd (ord k, 2)`. -/
lemma H43_ord_two_mul (k : ZMod n) : addOrderOf (2 * k) = addOrderOf k / Nat.gcd (addOrderOf k) 2 := by
  rw [H43_two_mul]
  exact addOrderOf_nsmul' k (by norm_num)

/-- Doubling lowers `v_2` of the order by one when it is positive. -/
lemma H43_v2_double {k : ZMod n} (hk : 1 ≤ padicValNat 2 (addOrderOf k)) :
    padicValNat 2 (addOrderOf (2 * k)) = padicValNat 2 (addOrderOf k) - 1 := by
  have h2 : 2 ∣ addOrderOf k := dvd_of_one_le_padicValNat hk
  rw [H43_ord_two_mul, Nat.gcd_eq_right h2, padicValNat.div h2]

/-- Doubling keeps an odd order odd. -/
lemma H43_v2_double_zero {k : ZMod n} (hk : padicValNat 2 (addOrderOf k) = 0) :
    padicValNat 2 (addOrderOf (2 * k)) = 0 := by
  rw [H43_v2_zero_iff] at hk ⊢
  intro h
  apply hk
  refine dvd_trans h ?_
  rw [H43_ord_two_mul]
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

/-- Conjunct 1: `v_2(ord k) ≤ a`. -/
lemma H43_le {a nodd : ℕ} (hn : n = 2 ^ a * nodd) (hodd : Odd nodd) (k : ZMod n) :
    padicValNat 2 (addOrderOf k) ≤ a := by
  rw [← H43_v2_n hn hodd]
  exact (padicValNat_dvd_iff_le (NeZero.ne n)).1 (dvd_trans pow_padicValNat_dvd (H43_ord_dvd k))

/-- An element of odd `val` has `v_2(ord) = a`. -/
lemma H43_top_of_odd {a nodd : ℕ} (hn : n = 2 ^ a * nodd) (hodd : Odd nodd) (k : ZMod n)
    (hk : Odd k.val) : padicValNat 2 (addOrderOf k) = a := by
  have hord : addOrderOf k = n / n.gcd k.val := by
    rw [← ZMod.addOrderOf_coe k.val (NeZero.ne n), ZMod.natCast_zmod_val]
  have hg : ¬ 2 ∣ n.gcd k.val := fun h =>
    (Nat.not_even_iff_odd.mpr hk) (even_iff_two_dvd.mpr (dvd_trans h (Nat.gcd_dvd_right _ _)))
  rw [hord, padicValNat.div_of_dvd (Nat.gcd_dvd_left _ _), padicValNat.eq_zero_of_not_dvd hg,
    Nat.sub_zero, H43_v2_n hn hodd]

/-- An element of even `val` has `v_2(ord) < a`. -/
lemma H43_lt_of_even {a nodd : ℕ} (hn : n = 2 ^ a * nodd) (ha : 1 ≤ a) (hodd : Odd nodd) (k : ZMod n)
    (hk : ¬ Odd k.val) : padicValNat 2 (addOrderOf k) < a := by
  have hk0 := H4_two_mul_hf k hk
  have hle := H43_le hn hodd ((k.val / 2 : ℕ) : ZMod n)
  rcases Nat.eq_zero_or_pos (padicValNat 2 (addOrderOf ((k.val / 2 : ℕ) : ZMod n))) with h0 | hpos
  · rw [← hk0, H43_v2_double_zero h0]
    omega
  · rw [← hk0, H43_v2_double hpos]
    omega

/-- Conjunct 2 pointwise: `v_2(ord k) = a ↔ Odd k.val`. -/
lemma H43_top_iff {a nodd : ℕ} (hn : n = 2 ^ a * nodd) (ha : 1 ≤ a) (hodd : Odd nodd) (k : ZMod n) :
    padicValNat 2 (addOrderOf k) = a ↔ Odd k.val := by
  constructor
  · intro h
    by_contra hk
    have := H43_lt_of_even hn ha hodd k hk
    omega
  · exact H43_top_of_odd hn hodd k

/-- Conjunct 3 pointwise: `v_2(ord k) = 0 ↔ nodd * k = 0`. -/
lemma H43_bot_iff {a nodd : ℕ} (hn : n = 2 ^ a * nodd) (hodd : Odd nodd) (k : ZMod n) :
    padicValNat 2 (addOrderOf k) = 0 ↔ (nodd : ZMod n) * k = 0 := by
  rw [H43_v2_zero_iff, ← nsmul_eq_mul, ← addOrderOf_dvd_iff_nsmul_eq_zero]
  constructor
  · intro h
    have hco : Nat.Coprime (addOrderOf k) (2 ^ a) :=
      Nat.Coprime.pow_right a ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h).symm
    have hd : addOrderOf k ∣ 2 ^ a * nodd := dvd_trans (H43_ord_dvd k) (dvd_of_eq hn)
    exact hco.dvd_of_dvd_mul_left hd
  · intro h h2
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (dvd_trans h2 h))

/-- `n / 2` has additive order `2` in `ZMod n` when `n` is even. -/
lemma H43_ord_half (h2 : 2 ∣ n) : addOrderOf ((n / 2 : ℕ) : ZMod n) = 2 := by
  rw [ZMod.addOrderOf_coe _ (NeZero.ne n), Nat.gcd_eq_right (Nat.div_dvd_of_dvd h2),
    Nat.div_div_self h2 (NeZero.ne n)]

lemma H43_two_mul_half (h2 : 2 ∣ n) : (2 : ZMod n) * ((n / 2 : ℕ) : ZMod n) = 0 := by
  have h : ((2 * (n / 2) : ℕ) : ZMod n) = 0 := by
    rw [Nat.mul_div_cancel' h2, ZMod.natCast_self]
  rw [← h]
  push_cast
  ring

/-- A preimage under doubling, in layer `1`, of an element of odd order. -/
lemma H43_lift_odd (h2 : 2 ∣ n) {k0 : ZMod n} (hk0 : padicValNat 2 (addOrderOf k0) = 0) :
    padicValNat 2 (addOrderOf (k0 + ((n / 2 : ℕ) : ZMod n))) = 1 := by
  have hodd : ¬ 2 ∣ addOrderOf k0 := (H43_v2_zero_iff k0).1 hk0
  have hco : Nat.Coprime (addOrderOf k0) (addOrderOf ((n / 2 : ℕ) : ZMod n)) := by
    rw [H43_ord_half h2]
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hodd).symm
  rw [(AddCommute.all _ _).addOrderOf_add_eq_mul_addOrderOf_of_coprime hco, H43_ord_half h2,
    padicValNat.mul (H43_ord_ne_zero k0) (by norm_num), hk0, padicValNat_self]

/-- Conjunct 4 pointwise, the surjectivity half. -/
lemma H43_lift {a nodd : ℕ} (hn : n = 2 ^ a * nodd) (ha : 1 ≤ a) (hodd : Odd nodd) {j : ℕ}
    (hj1 : 1 ≤ j) (hja : j ≤ a) (k' : ZMod n) (hk' : padicValNat 2 (addOrderOf k') = j - 1) :
    ∃ k : ZMod n, padicValNat 2 (addOrderOf k) = j ∧ 2 * k = k' := by
  have heven : ¬ Odd k'.val := by
    intro h
    have := H43_top_of_odd hn hodd k' h
    omega
  have hk0 := H4_two_mul_hf k' heven
  set k0 : ZMod n := ((k'.val / 2 : ℕ) : ZMod n) with hk0def
  rcases Nat.eq_zero_or_pos (padicValNat 2 (addOrderOf k0)) with h0 | hpos
  · have h2 : 2 ∣ n := by
      rw [hn]
      exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    have hj : j = 1 := by
      rw [← hk0, H43_v2_double_zero h0] at hk'
      omega
    refine ⟨k0 + ((n / 2 : ℕ) : ZMod n), by rw [hj]; exact H43_lift_odd h2 h0, ?_⟩
    rw [mul_add, H43_two_mul_half h2, add_zero, hk0]
  · refine ⟨k0, ?_, hk0⟩
    rw [← hk0, H43_v2_double hpos] at hk'
    omega

end H43

theorem sec_2_3_layers_proved (n a nodd : ℕ) [NeZero n] (hn : n = 2 ^ a * nodd) (ha : 1 ≤ a) (hodd : Odd nodd) :
    (∀ k : ZMod n, padicValNat 2 (addOrderOf k) ≤ a) ∧
    univ.filter (fun k : ZMod n => padicValNat 2 (addOrderOf k) = a) = topLayer n ∧
    univ.filter (fun k : ZMod n => padicValNat 2 (addOrderOf k) = 0) =
      univ.filter (fun k : ZMod n => (nodd : ZMod n) * k = 0) ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ a →
      (univ.filter (fun k : ZMod n => padicValNat 2 (addOrderOf k) = j)).image (fun k => 2 * k) =
        univ.filter (fun k : ZMod n => padicValNat 2 (addOrderOf k) = j - 1) := by
  refine ⟨H43_le hn hodd, ?_, ?_, ?_⟩
  · ext k
    simp only [topLayer, mem_filter, mem_univ, true_and]
    exact H43_top_iff hn ha hodd k
  · ext k
    simp only [mem_filter, mem_univ, true_and]
    exact H43_bot_iff hn hodd k
  · intro j hj1 hja
    ext k'
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rw [H43_v2_double (by omega), hk]
    · exact H43_lift hn ha hodd hj1 hja k'

end Xia.Proofs

#print axioms Xia.Proofs.sec_2_3_layers_proved
