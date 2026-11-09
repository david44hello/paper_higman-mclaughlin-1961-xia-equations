/- Xia/Proofs/CountN8.lean — proofs of the rows ex_n8_symm, ex_n8_count, ex_n8_all, ex_n8_norms (the last three with Xia/Proofs/N8Links.lean) of Xia/Paper/Statements.lean.
Elementary route (no Fourier beyond |NF(8)| = 32 from Theorem 3.1): the flip `y ↦ y - ε` (`ε = ∑ y`) is an involution
of NF(8) that never keeps `N(y_0) = -1`, so at most 16 points of NF(8) have `N(y_0) = -1`; the 8 translates of a
solution and their negatives are 16 distinct solutions.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
import Xia.Proofs.Sec22
import Xia.Proofs.Thm31
import Xia.Proofs.Prop24
import Xia.Proofs.Pow2Arith

namespace Xia.Proofs

open Xia Finset

local notation "𝔽" => GaloisField 3 (8 / 2)

/-! ## Basic facts for `n = 8` -/

theorem H48_three : (3 : 𝔽) = 0 := by
  exact_mod_cast CharP.cast_eq_zero 𝔽 3

theorem H48_half : half 8 = (4 : ZMod 8) := by decide

theorem H48_even8 : Even 8 := ⟨4, rfl⟩

theorem H48_hn : (8 : ℕ) % 24 = 8 := rfl

/-- `R(s)` written as in (L3). -/
theorem H48_R_eq {K : Type*} [CommRing K] (y : ZMod 8 → K) (s : ZMod 8) :
    R y s = ∑ t, y t * y (s + t) := by
  unfold R; simp only [add_comm s]

/-- `|NF(8)| = 32` (Theorem 3.1 with `n = 8`, `Q = 9`). -/
theorem H48_card_nf : Nat.card (NFSet 8 2) = 32 := by
  rw [thm_3_1_card_of 8 3 rfl le_rfl (thm_3_1_xi0_proved 8 3 rfl le_rfl)
    (fun ω hω => prop_2_4_bij_proved 8 H48_even8 (by decide) ω hω)
    (thm_3_1_step1_proved 8 3 rfl le_rfl) (thm_3_1_theta_set_proved 8 3 rfl le_rfl)]
  rfl

/-- XiaSet ⊆ NF for `n = 8`. -/
theorem H48_xia_nf {y : ZMod 8 → 𝔽} (hy : y ∈ XiaSet 8 2) : y ∈ NFSet 8 2 :=
  xia_sub_nf_proved 8 H48_hn 2 ⟨4, rfl⟩ hy

/-! ## `ε = ∑ y` on NF(8): `ε^2 = 1` -/

/-- `(∑ y)^2 = ∑_s R(s)`. -/
theorem H48_sq_sum {K : Type*} [CommRing K] (y : ZMod 8 → K) : (∑ t, y t) ^ 2 = ∑ s, R y s := by
  calc (∑ t, y t) ^ 2 = ∑ t, ∑ s, y t * y (t + s) := by
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        exact (Fintype.sum_equiv (Equiv.addLeft t) _ _ (fun s => rfl)).symm
    _ = ∑ s, R y s := by rw [Finset.sum_comm]; rfl

theorem H48_eps_sq (y : ZMod 8 → 𝔽) (hy : y ∈ NFSet 8 2) : (∑ t, y t) ^ 2 = 1 := by
  obtain ⟨_, h3, hR, _⟩ := hy
  rw [H48_sq_sum, Fintype.sum_eq_single (half 8) (fun s hs => H2_R_zero H48_even8 y h3 s hs)]
  exact hR

/-! ## The key algebraic step -/

/-- If `ab = -1`, `b = a^9`, `ε^2 = 1` and `(a-ε)(b-ε) = -1` in `F_81`, contradiction. -/
theorem H48_key (a b e : 𝔽) (he : e ^ 2 = 1) (hab : a * b = -1) (hb : b = a ^ 9)
    (hflip : (a - e) * (b - e) = -1) : False := by
  have h3 := H48_three
  have h1 : e * (a + b) = 1 := by linear_combination -hflip + hab + he
  have hsum : a + b = e := by linear_combination e * h1 - (a + b) * he
  have hsq : a ^ 2 = e * a + 1 := by linear_combination -hab + a * hsum
  have hcube : a ^ 3 = e - a := by linear_combination (a + e) * hsq + a * he + a * h3
  have h9 : a ^ 9 = a := by
    linear_combination (a ^ 6 + a ^ 3 * (e - a) + (e - a) ^ 2 - 1) * hcube + e * he +
      (e * a ^ 2 - e ^ 2 * a) * h3
  have hba : b = a := hb.trans h9
  have he2 : e = -a := by linear_combination -hsum + hba + a * h3
  have ha2 : a ^ 2 = 1 := by linear_combination he + (a - e) * he2
  have h10 : (1 : 𝔽) = 0 := by linear_combination h3 - hab + a * hba + ha2
  exact one_ne_zero h10

/-! ## The flip `y ↦ y - ε` -/

/-- The flip `y_t ↦ y_t - ∑_u y_u`. -/
def H48_flip {K : Type*} [CommRing K] (y : ZMod 8 → K) : ZMod 8 → K := fun t => y t - ∑ u, y u

theorem H48_flip_R {K : Type*} [CommRing K] (y : ZMod 8 → K) (s : ZMod 8) :
    R (H48_flip y) s = R y s + 6 * (∑ u, y u) ^ 2 := by
  have hs : ∑ t, y (t + s) = ∑ u, y u := H2_sum_shift y s
  simp only [R, H48_flip]
  generalize hc : ∑ u, y u = c at hs ⊢
  have e1 : ∀ t, (y t - c) * (y (t + s) - c) = y t * y (t + s) - c * y (t + s) - c * y t + c ^ 2 :=
    fun t => by ring
  simp only [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs, hc,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  push_cast
  ring

theorem H48_sgn_sum : ∑ t : ZMod 8, (sgn t : 𝔽) = 0 := by
  have h : ∑ t : ZMod 8, (sgn t : 𝔽) = ∑ t : ZMod 8, -(sgn t : 𝔽) :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun t => H2_sgn_succ H48_even8 rfl t)
  rw [Finset.sum_neg_distrib] at h
  generalize ∑ t : ZMod 8, (sgn t : 𝔽) = x at h ⊢
  linear_combination -h + x * H48_three

theorem H48_par : ∀ s u : ZMod 8, (2 * s - u).val % 2 = u.val % 2 := by decide

theorem H48_sgn_refl (s u : ZMod 8) : (sgn (2 * s - u) : 𝔽) = sgn u := by
  unfold sgn
  rw [neg_one_pow_eq_pow_mod_two, H48_par, ← neg_one_pow_eq_pow_mod_two]

theorem H48_sum_sgn_refl (y : ZMod 8 → 𝔽) (s : ZMod 8) : ∑ t, (sgn t : 𝔽) * y (2 * s - t) = S y := by
  unfold S
  exact Fintype.sum_equiv (Equiv.subLeft (2 * s)) _ _ (fun t => by
    simp only [Equiv.subLeft_apply]; rw [H48_sgn_refl])

theorem H48_flip_L4 (y : ZMod 8 → 𝔽) (s : ZMod 8) :
    ∑ t, sgn t * H48_flip y t * H48_flip y (2 * s - t) -
        (H48_flip y s + H48_flip y (s + half 8)) * S (H48_flip y) =
      ∑ t, sgn t * y t * y (2 * s - t) - (y s + y (s + half 8)) * S y := by
  have hS := H48_sum_sgn_refl y s
  have h0 := H48_sgn_sum
  simp only [H48_flip, S] at hS ⊢
  generalize ∑ u, y u = c
  have e1 : ∀ t, (sgn t : 𝔽) * (y t - c) * (y (2 * s - t) - c) = sgn t * y t * y (2 * s - t) -
      c * (sgn t * y (2 * s - t)) - c * (sgn t * y t) + c ^ 2 * sgn t := fun t => by ring
  have e2 : ∀ t, (sgn t : 𝔽) * (y t - c) = sgn t * y t - c * sgn t := fun t => by ring
  simp only [e1]
  simp only [e2]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hS, h0]
  ring

theorem H48_flip_nf (y : ZMod 8 → 𝔽) (hy : y ∈ NFSet 8 2) : H48_flip y ∈ NFSet 8 2 := by
  have he2 := H48_eps_sq y hy
  have h6 : (6 : 𝔽) = 0 := by linear_combination 2 * H48_three
  obtain ⟨h1, h3, hR, h4⟩ := hy
  refine ⟨fun s => ?_, fun s hs => ?_, ?_, fun s hs => ?_⟩
  · have he3 : (∑ u, y u) ^ 3 = ∑ u, y u := by linear_combination (∑ u, y u) * he2
    show y (s + _) - ∑ u, y u = (y s - ∑ u, y u) ^ 3
    rw [h1 s, sub_pow_char, he3]
  · rw [← H48_R_eq (H48_flip y) s, H48_flip_R, H48_R_eq y s, h3 s hs, h6]
    ring
  · rw [H48_flip_R, hR, h6]
    ring
  · have h := H48_flip_L4 y s
    linear_combination h + h4 s hs

theorem H48_flip_sum {K : Type*} [CommRing K] (y : ZMod 8 → K) :
    ∑ t, H48_flip y t = ∑ u, y u - 8 * ∑ u, y u := by
  simp only [H48_flip, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  push_cast
  ring

theorem H48_flip_flip (y : ZMod 8 → 𝔽) : H48_flip (H48_flip y) = y := by
  funext t
  show H48_flip y t - ∑ u, H48_flip y u = y t
  rw [H48_flip_sum]
  simp only [H48_flip]
  linear_combination (2 * ∑ u, y u) * H48_three

/-- `y` and its flip cannot both satisfy `N(y_0) = -1`. -/
theorem H48_no_both (x : ZMod 8 → 𝔽) (hx : x ∈ NFSet 8 2) (h0 : Nm 8 (x 0) = -1)
    (hf : Nm 8 (H48_flip x 0) = -1) : False := by
  have he := H48_eps_sq x hx
  have hfx := H48_flip_nf x hx
  have hab : x 0 * x (half 8) = -1 := by
    have h := H2_nm_eq H48_hn hx.1 0
    rw [zero_add, h0] at h
    exact h
  have hb : x (half 8) = x 0 ^ 9 := by
    have h := H2_shift_half H48_hn hx.1 0
    rw [zero_add] at h
    rw [h]
    norm_num
  have hfl : (x 0 - ∑ u, x u) * (x (half 8) - ∑ u, x u) = -1 := by
    have h := H2_nm_eq H48_hn hfx.1 0
    rw [zero_add, hf] at h
    exact h
  exact H48_key (x 0) (x (half 8)) (∑ u, x u) he hab hb hfl

/-- At most 16 points of NF(8) have `N(y_0) = -1`. -/
theorem H48_A_le : Set.ncard {y : ZMod 8 → 𝔽 | y ∈ NFSet 8 2 ∧ Nm 8 (y 0) = -1} ≤ 16 := by
  set A := {y : ZMod 8 → 𝔽 | y ∈ NFSet 8 2 ∧ Nm 8 (y 0) = -1} with hA
  have hinj : Function.Injective (H48_flip : (ZMod 8 → 𝔽) → (ZMod 8 → 𝔽)) := fun a b h => by
    rw [← H48_flip_flip a, h, H48_flip_flip]
  have hdisj : Disjoint A (H48_flip '' A) := by
    rw [Set.disjoint_left]
    rintro y hy ⟨x, hx, rfl⟩
    exact H48_no_both x hx.1 hx.2 hy.2
  have hsub : A ∪ H48_flip '' A ⊆ NFSet 8 2 := by
    rintro y (hy | ⟨x, hx, rfl⟩)
    · exact hy.1
    · exact H48_flip_nf x hx.1
  have hle := Set.ncard_le_ncard hsub
  rw [Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ hinj, ← Nat.card_coe_set_eq (NFSet 8 2),
    H48_card_nf] at hle
  omega

/-! ## Translations and negation -/

theorem H48_trans1_nf (y : ZMod 8 → 𝔽) (hy : y ∈ NFSet 8 2) : yTrans 1 y ∈ NFSet 8 2 := by
  obtain ⟨ξ0, hξ0⟩ := (thm_3_1_xi0_proved 8 3 rfl le_rfl).1
  exact (rem_3_3_proved 8 3 rfl le_rfl ξ0 hξ0 y hy).1

theorem H48_trans_nat_nf (y : ZMod 8 → 𝔽) (hy : y ∈ NFSet 8 2) (k : ℕ) :
    yTrans (k : ZMod 8) y ∈ NFSet 8 2 := by
  induction k with
  | zero =>
    have e : yTrans ((0 : ℕ) : ZMod 8) y = y := by funext t; simp [yTrans]
    rw [e]; exact hy
  | succ k ih =>
    have e : yTrans ((k + 1 : ℕ) : ZMod 8) y = yTrans 1 (yTrans (k : ZMod 8) y) := by
      funext t; simp only [yTrans]; congr 1; push_cast; ring
    rw [e]; exact H48_trans1_nf _ ih

theorem H48_trans_nf (y : ZMod 8 → 𝔽) (hy : y ∈ NFSet 8 2) (b : ZMod 8) : yTrans b y ∈ NFSet 8 2 := by
  have h := H48_trans_nat_nf y hy b.val
  rwa [ZMod.natCast_zmod_val] at h

theorem H48_trans_xia (b : ZMod 8) (y : ZMod 8 → 𝔽) (hy : y ∈ XiaSet 8 2) : yTrans b y ∈ XiaSet 8 2 := by
  obtain ⟨h1, h3, _, h4⟩ := H48_trans_nf y (H48_xia_nf hy) b
  refine ⟨h1, fun s _ => ?_, h3, h4⟩
  simp only [yTrans]
  rw [add_right_comm]
  exact H2_L2_all H48_even8 y hy.2.1 (s + b)

theorem H48_neg_xia (y : ZMod 8 → 𝔽) (hy : y ∈ XiaSet 8 2) : -y ∈ XiaSet 8 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := hy
  refine ⟨fun s => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · simp only [Pi.neg_apply]; rw [h1 s]; ring
  · simp only [Pi.neg_apply, neg_mul_neg]; exact h2 s hs
  · simp only [Pi.neg_apply, neg_mul_neg]; exact h3 s hs
  · have hS : S (-y) = -S y := by
      unfold S; rw [← Finset.sum_neg_distrib]; simp only [Pi.neg_apply, mul_neg]
    have hL : ∑ t, sgn t * (-y) t * (-y) (2 * s - t) = ∑ t, sgn t * y t * y (2 * s - t) := by
      simp only [Pi.neg_apply, mul_neg, neg_mul, neg_neg]
    rw [hL, hS, h4 s hs]
    simp only [Pi.neg_apply]
    ring

/-! ## The 16 translates and negatives are distinct -/

theorem H48_mul4 : ∀ b : ZMod 8, b ≠ 0 → ∃ k : ZMod 8, k * b = 4 := by decide

/-- A non-zero translation fixes no point of NF(8). -/
theorem H48_stab (y : ZMod 8 → 𝔽) (hy : y ∈ NFSet 8 2) (b : ZMod 8) (hb : yTrans b y = y) : b = 0 := by
  by_contra hb0
  obtain ⟨_, h3, hR, _⟩ := hy
  have hper : ∀ m : ℕ, ∀ t, y (t + (m : ZMod 8) * b) = y t := by
    intro m
    induction m with
    | zero => intro t; simp
    | succ m ih =>
      intro t
      have h := congrFun hb (t + (m : ZMod 8) * b)
      simp only [yTrans] at h
      rw [show t + ((m + 1 : ℕ) : ZMod 8) * b = t + (m : ZMod 8) * b + b by push_cast; ring, h, ih]
  obtain ⟨k, hk⟩ := H48_mul4 b hb0
  have h4 : ∀ t, y (t + 4) = y t := fun t => by
    have h := hper k.val t
    rwa [ZMod.natCast_zmod_val, hk] at h
  have hR0 : R y 0 = 0 := H2_R_zero H48_even8 y h3 0 (by decide)
  have hRR : R y (half 8) = R y 0 := by
    unfold R
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [H48_half, h4, add_zero]
  rw [hR, hR0] at hRR
  exact one_ne_zero hRR

theorem H48_trans_inj (y : ZMod 8 → 𝔽) (hy : y ∈ NFSet 8 2) (b1 b2 : ZMod 8)
    (h : yTrans b1 y = yTrans b2 y) : b1 = b2 := by
  have hst : yTrans (b1 - b2) y = y := by
    funext t
    have h' := congrFun h (t - b2)
    simp only [yTrans] at h' ⊢
    rw [show t + (b1 - b2) = t - b2 + b1 by ring, h', sub_add_cancel]
  exact sub_eq_zero.mp (H48_stab y hy _ hst)

theorem H48_sum_trans {K : Type*} [AddCommMonoid K] (y : ZMod 8 → K) (b : ZMod 8) :
    ∑ t, yTrans b y t = ∑ t, y t :=
  H2_sum_shift y b

theorem H48_trans_ne_neg (y : ZMod 8 → 𝔽) (hy : y ∈ NFSet 8 2) (b1 b2 : ZMod 8) :
    yTrans b1 y ≠ -yTrans b2 y := by
  intro h
  have he := H48_eps_sq y hy
  have hs : ∑ t, yTrans b1 y t = ∑ t, (-yTrans b2 y) t := by rw [h]
  simp only [Pi.neg_apply, Finset.sum_neg_distrib] at hs
  rw [H48_sum_trans, H48_sum_trans] at hs
  generalize ∑ t, y t = c at hs he
  have h10 : (1 : 𝔽) = 0 := by linear_combination -he + c ^ 2 * H48_three - c * hs
  exact one_ne_zero h10

/-- The orbit map `(b, sign) ↦ ±(y translated by b)`. -/
noncomputable def H48_orb (y : ZMod 8 → 𝔽) : ZMod 8 × Bool → (ZMod 8 → 𝔽) :=
  fun bs => if bs.2 then -yTrans bs.1 y else yTrans bs.1 y

theorem H48_orb_inj (y : ZMod 8 → 𝔽) (hy : y ∈ NFSet 8 2) : Function.Injective (H48_orb y) := by
  rintro ⟨b1, s1⟩ ⟨b2, s2⟩ h
  cases s1 <;> cases s2
  · change yTrans b1 y = yTrans b2 y at h
    rw [H48_trans_inj y hy b1 b2 h]
  · change yTrans b1 y = -yTrans b2 y at h
    exact absurd h (H48_trans_ne_neg y hy b1 b2)
  · change -yTrans b1 y = yTrans b2 y at h
    exact absurd h.symm (H48_trans_ne_neg y hy b2 b1)
  · change -yTrans b1 y = -yTrans b2 y at h
    rw [H48_trans_inj y hy b1 b2 (neg_injective h)]

theorem H48_orb_mem (y : ZMod 8 → 𝔽) (hy : y ∈ XiaSet 8 2) (bs : ZMod 8 × Bool) :
    H48_orb y bs ∈ XiaSet 8 2 := by
  unfold H48_orb
  split
  · exact H48_neg_xia _ (H48_trans_xia bs.1 y hy)
  · exact H48_trans_xia bs.1 y hy

/-! ## Counting -/

theorem H48_xia_sub_A : XiaSet 8 2 ⊆ {y : ZMod 8 → 𝔽 | y ∈ NFSet 8 2 ∧ Nm 8 (y 0) = -1} := by
  intro y hy
  rw [(sec_2_2_xia_eq_proved 8 H48_hn).2] at hy
  exact ⟨hy.1, hy.2.1⟩

theorem H48_xia_sub_B : XiaSet 8 2 ⊆ {y : ZMod 8 → 𝔽 | y ∈ NFSet 8 2 ∧ Nm 8 (y 1) = -1} := by
  intro y hy
  rw [(sec_2_2_xia_eq_proved 8 H48_hn).2] at hy
  exact ⟨hy.1, hy.2.2⟩

theorem H48_xia_le : (XiaSet 8 2).ncard ≤ 16 :=
  (Set.ncard_le_ncard H48_xia_sub_A).trans H48_A_le

theorem H48_B_le_A :
    Set.ncard {y : ZMod 8 → 𝔽 | y ∈ NFSet 8 2 ∧ Nm 8 (y 1) = -1} ≤
      Set.ncard {y : ZMod 8 → 𝔽 | y ∈ NFSet 8 2 ∧ Nm 8 (y 0) = -1} := by
  refine Set.ncard_le_ncard_of_injOn (yTrans 1) (fun y hy => ⟨H48_trans1_nf y hy.1, ?_⟩) ?_
  · show Nm 8 (y (0 + 1)) = -1
    rw [zero_add]; exact hy.2
  · intro a _ b _ h
    funext t
    have h' := congrFun h (t - 1)
    simpa [yTrans] using h'

theorem H48_range (y : ZMod 8 → 𝔽) (hy : y ∈ XiaSet 8 2) : Set.range (H48_orb y) = XiaSet 8 2 := by
  have hsub : Set.range (H48_orb y) ⊆ XiaSet 8 2 := by
    rintro _ ⟨bs, rfl⟩; exact H48_orb_mem y hy bs
  have hcard : (Set.range (H48_orb y)).ncard = 16 := by
    rw [Set.ncard_range_of_injective (H48_orb_inj y (H48_xia_nf hy)), Nat.card_eq_fintype_card]
    rfl
  exact Set.eq_of_subset_of_ncard_le hsub (by rw [hcard]; exact H48_xia_le)

theorem H48_xia_card (y : ZMod 8 → 𝔽) (hy : y ∈ XiaSet 8 2) : (XiaSet 8 2).ncard = 16 := by
  rw [← H48_range y hy, Set.ncard_range_of_injective (H48_orb_inj y (H48_xia_nf hy)),
    Nat.card_eq_fintype_card]
  rfl

/-! ## The rows -/

theorem ex_n8_symm_proved (y : ZMod 8 → GaloisField 3 4) (hy : y ∈ XiaSet 8 2) (b : ZMod 8) :
    yTrans b y ∈ XiaSet 8 2 ∧ (-y) ∈ XiaSet 8 2 :=
  ⟨H48_trans_xia b y hy, H48_neg_xia y hy⟩

theorem ex_n8_count_of (h : (XiaSet 8 2).Nonempty) : Nat.card (XiaSet 8 2) = 16 := by
  obtain ⟨y, hy⟩ := h
  rw [Nat.card_coe_set_eq]
  exact H48_xia_card y hy

theorem ex_n8_orbit (y : ZMod 8 → GaloisField 3 4) (hy : y ∈ XiaSet 8 2) :
    Function.Injective (fun bs : ZMod 8 × Bool => if bs.2 then -yTrans bs.1 y else yTrans bs.1 y) ∧
      ∀ y' ∈ XiaSet 8 2, ∃ b : ZMod 8, y' = yTrans b y ∨ y' = -yTrans b y := by
  refine ⟨H48_orb_inj y (H48_xia_nf hy), fun y' hy' => ?_⟩
  rw [← H48_range y hy] at hy'
  obtain ⟨⟨b, s⟩, hbs⟩ := hy'
  refine ⟨b, ?_⟩
  cases s
  · left; exact hbs.symm
  · right; exact hbs.symm

theorem ex_n8_norms_of (h : (XiaSet 8 2).Nonempty) :
    (∀ y ∈ NFSet 8 2, Nm 8 (y 0) = -1 ↔ Nm 8 (y 1) = -1) ∧
      Nat.card {y : ZMod 8 → GaloisField 3 4 // y ∈ NFSet 8 2 ∧ Nm 8 (y 0) = -1} = 16 := by
  obtain ⟨y0, hy0⟩ := h
  have hX := H48_xia_card y0 hy0
  have hA : XiaSet 8 2 = {y : ZMod 8 → 𝔽 | y ∈ NFSet 8 2 ∧ Nm 8 (y 0) = -1} :=
    Set.eq_of_subset_of_ncard_le H48_xia_sub_A (by rw [hX]; exact H48_A_le)
  have hB : XiaSet 8 2 = {y : ZMod 8 → 𝔽 | y ∈ NFSet 8 2 ∧ Nm 8 (y 1) = -1} :=
    Set.eq_of_subset_of_ncard_le H48_xia_sub_B (by rw [hX]; exact H48_B_le_A.trans H48_A_le)
  refine ⟨fun y hy => ?_, ?_⟩
  · have hAB := Set.ext_iff.mp (hA.symm.trans hB) y
    exact ⟨fun h0 => (hAB.mp ⟨hy, h0⟩).2, fun h1 => (hAB.mpr ⟨hy, h1⟩).2⟩
  · have hc : ({y : ZMod 8 → 𝔽 | y ∈ NFSet 8 2 ∧ Nm 8 (y 0) = -1} : Set _).ncard = 16 := by
      rw [← hA, hX]
    exact (Nat.card_coe_set_eq _).trans hc

#print axioms ex_n8_symm_proved
#print axioms ex_n8_count_of
#print axioms ex_n8_orbit
#print axioms ex_n8_norms_of

end Xia.Proofs
