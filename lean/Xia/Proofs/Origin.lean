/- Xia/Proofs/Origin.lean — proofs of the rows origin_xia_system, aux_primes_nf of Xia/Paper/Statements.lean.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
import Xia.Proofs.Thm34b
import Xia.Proofs.Lemma41
import Xia.Proofs.PlaneN8

namespace Xia.Proofs

open Xia Finset

/-! ## (A) Cosets of a character of order `n` on `F_q` (any prime `q ≡ 1 mod n`): sizes, and `ind(-1)` -/

section H50A

variable {p n : ℕ} [Fact p.Prime] [NeZero n] {M : Type*} [Field M]
variable {χ : MulChar (ZMod p) M} {g : (ZMod p)ˣ} {μ : M}

/-- Every coset `C_t` has the size of `C_0` (`x C_0 = C_{ind x}`). -/
theorem H50_card_C_eq (hc : H31_Ctx n χ g μ) (t : ZMod n) : (H31_C n χ μ t).card = (H31_C n χ μ 0).card := by
  obtain ⟨x, hx⟩ := H31_C_nonempty hc t
  rw [H31_mem_C] at hx
  rw [← hx.2, ← add_zero (H31_ind n χ μ x), ← H31_image hc hx.1,
    card_image_of_injective _ (mul_right_injective₀ hx.1)]

/-- `n |C_0| = p - 1`: the `n` cosets partition `F_p^×`. -/
theorem H50_card_C0_mul (hc : H31_Ctx n χ g μ) : n * (H31_C n χ μ 0).card = p - 1 := by
  have e := H31_sum_cosets (n := n) (χ := χ) (μ := μ) (A := ℕ) (fun _ _ => 1)
  simp only [sum_const, smul_eq_mul, mul_one] at e
  rw [sum_congr rfl (fun t _ => H50_card_C_eq hc t), sum_const, card_univ, ZMod.card, smul_eq_mul,
    card_erase_of_mem (mem_univ _), card_univ, ZMod.card] at e
  exact e

/-- `|C_t| = (p - 1)/n` for every `t`. -/
theorem H50_card_C (hc : H31_Ctx n χ g μ) (t : ZMod n) : (H31_C n χ μ t).card = (p - 1) / n := by
  rw [H50_card_C_eq hc t, ← H50_card_C0_mul hc, Nat.mul_div_cancel_left _ (NeZero.pos n)]

omit [NeZero n] in
/-- `-1` is not an `n`-th power when `(p - 1)/n` is odd. -/
theorem H50_neg_one_not_mem (hp2 : p ≠ 2) (hn : n ∣ p - 1) (hodd : Odd ((p - 1) / n)) :
    (-1 : ZMod p) ∉ Hpow p n := by
  rintro ⟨b, hb, hb1⟩
  have h1 := ZMod.pow_card_sub_one_eq_one hb
  rw [← Nat.mul_div_cancel' hn, pow_mul, ← hb1, hodd.neg_one_pow] at h1
  exact H31_two_ne_zero hp2 (by linear_combination -h1)

/-- `ind(-1) = n/2` when `-1` is not an `n`-th power (the proof of `H31_ind_neg_one`, hypothesis made explicit). -/
theorem H50_ind_neg_one (hc : H31_Ctx n χ g μ) (hneg : (-1 : ZMod p) ∉ Hpow p n) :
    H31_ind n χ μ (-1 : ZMod p) = half n := by
  have hm0 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have h2t : H31_ind n χ μ (-1 : ZMod p) + H31_ind n χ μ (-1 : ZMod p) = 0 := by
    rw [← H31_ind_mul hc hm0 hm0, neg_one_mul, neg_neg, H31_ind_one hc]
  have ht0 : H31_ind n χ μ (-1 : ZMod p) ≠ 0 := by
    intro h0
    exact hneg ((H31_mem_C0 hc _).1 ((H31_mem_C _ _).2 ⟨hm0, h0⟩))
  set t := H31_ind n χ μ (-1 : ZMod p) with ht
  have hv : (t + t).val = 0 := by rw [h2t, ZMod.val_zero]
  rw [ZMod.val_add] at hv
  have hlt := ZMod.val_lt t
  have hpos : t.val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
  obtain ⟨c, hcd⟩ := Nat.dvd_of_mod_eq_zero hv
  have hc1 : c = 1 := by
    rcases c with _ | _ | c
    · omega
    · rfl
    · nlinarith
  subst hc1
  apply ZMod.val_injective n
  rw [H31_half_val]
  omega

/-- `ind 2 = 0` when `2` is an `n`-th power. -/
theorem H50_ind_two (hc : H31_Ctx n χ g μ) (h2 : (2 : ZMod p) ∈ Hpow p n) : H31_ind n χ μ (2 : ZMod p) = 0 := by
  have h20 : (2 : ZMod p) ≠ 0 := by
    obtain ⟨b, hb, hb2⟩ := h2
    rw [hb2]
    exact pow_ne_zero _ hb
  exact ((H31_mem_C _ _).1 ((H31_mem_C0 hc _).2 h2)).2

/-- The statement's filter `{x ≠ 0 : χ x = μ^s}` is the coset `C_s`. -/
theorem H50_C_eq [DecidableEq M] (hc : H31_Ctx n χ g μ) (s : ZMod n) :
    H31_C n χ μ s = univ.filter (fun x : ZMod p => x ≠ 0 ∧ χ x = μ ^ s.val) := by
  ext x
  rw [H31_mem_C, mem_filter]
  simp only [mem_univ, true_and]
  constructor
  · rintro ⟨hx0, hxs⟩
    exact ⟨hx0, by rw [H31_ind_spec' hc hx0, hxs]⟩
  · rintro ⟨hx0, hxs⟩
    exact ⟨hx0, H31_ind_eq hc.hμ hxs⟩

end H50A

/-! ## (B) Gauss periods for cosets of common size `k` with `ind(-1) = n/2` (Thm34b's (L3), (L4) without the
difference set; any field `K`) -/

section H50B

variable {p n : ℕ} [Fact p.Prime] [NeZero p] [NeZero n] {M : Type*} [Field M] {K : Type*} [Field K]
variable {χ : MulChar (ZMod p) M} {g : (ZMod p)ˣ} {μ : M} {ζ : K}

omit [NeZero p] in
/-- `η_{s + n/2} = ∑_{z ∈ C_s} e(-z)`. -/
theorem H50_eta_half (hc : H31_Ctx n χ g μ) (hneg : H31_ind n χ μ (-1 : ZMod p) = half n) (s : ZMod n) :
    H31_eta n χ μ ζ (s + half n) = ∑ z ∈ H31_C n χ μ s, H31_e ζ (-1 * z) := by
  unfold H31_eta
  rw [← hneg, add_comm, H31_sum_shift hc (neg_ne_zero.2 one_ne_zero)]

/-- Correlation of periods: `∑_t η_t η_{s+t} = ∑_{w ∈ C_s} ∑_{x ≠ 0} e((1+w)x)`. -/
theorem H50_corr (hc : H31_Ctx n χ g μ) (hζ : IsPrimitiveRoot ζ p) (s : ZMod n) :
    ∑ t, H31_eta n χ μ ζ t * H31_eta n χ μ ζ (s + t) =
      ∑ w ∈ H31_C n χ μ s, ∑ x ∈ univ.erase (0 : ZMod p), H31_e ζ ((1 + w) * x) := by
  have e1 : ∑ t, H31_eta n χ μ ζ t * H31_eta n χ μ ζ (s + t) =
      ∑ t, ∑ x ∈ H31_C n χ μ t, H31_e ζ x * H31_eta n χ μ ζ (s + t) := by
    refine sum_congr rfl (fun t _ => ?_)
    rw [H31_eta, sum_mul]
  have e2 : ∑ t, ∑ x ∈ H31_C n χ μ t, H31_e ζ x * H31_eta n χ μ ζ (s + t) =
      ∑ x ∈ univ.erase 0, H31_e ζ x * H31_eta n χ μ ζ (s + H31_ind n χ μ x) :=
    H31_sum_cosets (fun t x => H31_e ζ x * H31_eta n χ μ ζ (s + t))
  have e3 : ∀ x ∈ univ.erase (0 : ZMod p), H31_e ζ x * H31_eta n χ μ ζ (s + H31_ind n χ μ x) =
      ∑ w ∈ H31_C n χ μ s, H31_e ζ ((1 + w) * x) := by
    intro x hx
    rw [H31_eta, add_comm, H31_sum_shift hc (ne_of_mem_erase hx), mul_sum]
    refine sum_congr rfl (fun w _ => ?_)
    rw [← H31_e_add hζ]
    congr 1
    ring
  rw [e1, e2, sum_congr rfl e3, sum_comm]

/-- (L3) for the periods: `∑_t η_t η_{s+t} = -k` for `s ≠ n/2`. -/
theorem H50_eta_L3 (hc : H31_Ctx n χ g μ) (hζ : IsPrimitiveRoot ζ p)
    (hneg : H31_ind n χ μ (-1 : ZMod p) = half n) (k : ℕ) (hk : ∀ t, (H31_C n χ μ t).card = k)
    (s : ZMod n) (hs : s ≠ half n) :
    ∑ t, H31_eta n χ μ ζ t * H31_eta n χ μ ζ (s + t) = -(k : K) := by
  have e4 : ∀ w ∈ H31_C n χ μ s, ∑ x ∈ univ.erase (0 : ZMod p), H31_e ζ ((1 + w) * x) = -1 := by
    intro w hw
    rw [H31_mem_C] at hw
    refine H31_sum_e_nz hζ (fun h0 => hs ?_)
    have hw1 : w = -1 := by linear_combination h0
    rw [← hw.2, hw1, hneg]
  rw [H50_corr hc hζ s, sum_congr rfl e4, sum_const, hk s, nsmul_eq_mul]
  ring

/-- `R(n/2)` for the periods: `∑_t η_t η_{n/2+t} = p - k` (the term `w = -1` gives `p - 1`, the others `-1`). -/
theorem H50_eta_R (hc : H31_Ctx n χ g μ) (hζ : IsPrimitiveRoot ζ p)
    (hneg : H31_ind n χ μ (-1 : ZMod p) = half n) (k : ℕ) (hk : ∀ t, (H31_C n χ μ t).card = k) :
    ∑ t, H31_eta n χ μ ζ t * H31_eta n χ μ ζ (half n + t) = (p : K) - k := by
  have hm : (-1 : ZMod p) ∈ H31_C n χ μ (half n) := (H31_mem_C _ _).2 ⟨neg_ne_zero.2 one_ne_zero, hneg⟩
  have e4 : ∀ w ∈ (H31_C n χ μ (half n)).erase (-1),
      ∑ x ∈ univ.erase (0 : ZMod p), H31_e ζ ((1 + w) * x) = -1 := by
    intro w hw
    refine H31_sum_e_nz hζ (fun h0 => (ne_of_mem_erase hw) ?_)
    linear_combination h0
  have e5 : ∑ x ∈ univ.erase (0 : ZMod p), H31_e ζ ((1 + -1) * x) = ((p - 1 : ℕ) : K) := by
    simp only [add_neg_cancel, zero_mul, H31_e_zero, sum_const, card_erase_of_mem (mem_univ _), card_univ,
      ZMod.card, nsmul_eq_mul, mul_one]
  have hk1 : 1 ≤ k := by
    rw [← hk (half n)]
    exact card_pos.2 ⟨_, hm⟩
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  rw [H50_corr hc hζ (half n), ← add_sum_erase _ _ hm, e5, sum_congr rfl e4, sum_const, card_erase_of_mem hm, hk,
    nsmul_eq_mul, Nat.cast_sub hp1, Nat.cast_sub hk1]
  push_cast
  ring

omit [NeZero p] in
/-- `(z/2)^2` is injective on `C_s` (`-1 ∉ C_0`). -/
theorem H50_sq_injOn (hc : H31_Ctx n χ g μ) (hp2 : p ≠ 2) (hev : Even n)
    (hneg : H31_ind n χ μ (-1 : ZMod p) = half n) (s : ZMod n) :
    Set.InjOn (fun z : ZMod p => (z * 2⁻¹) ^ 2) (H31_C n χ μ s : Set (ZMod p)) := by
  have h2 : (2 : ZMod p)⁻¹ ≠ 0 := inv_ne_zero (H31_two_ne_zero hp2)
  intro z hz z' hz' hzz
  simp only [mem_coe, H31_mem_C] at hz hz'
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hzz with h | h
  · exact mul_right_cancel₀ h2 h
  · exfalso
    have hz1 : z = -1 * z' := mul_right_cancel₀ h2 (by rw [h]; ring)
    have hi := congrArg (H31_ind n χ μ) hz1
    rw [H31_ind_mul hc (neg_ne_zero.2 one_ne_zero) hz'.1, hneg, hz.2, hz'.2] at hi
    have hh : half n = (0 : ZMod n) := by linear_combination -hi
    have hv := congrArg ZMod.val hh
    rw [H31_half_val, ZMod.val_zero] at hv
    have hn0 : n ≠ 0 := NeZero.ne n
    obtain ⟨r, hr⟩ := hev
    omega

omit [NeZero p] in
/-- `(z/2)^2` maps `C_s` onto `C_{2s - 2 ind 2}`. -/
theorem H50_sq_image (hc : H31_Ctx n χ g μ) (hp2 : p ≠ 2) (hev : Even n)
    (hneg : H31_ind n χ μ (-1 : ZMod p) = half n) (k : ℕ) (hk : ∀ t, (H31_C n χ μ t).card = k) (s : ZMod n) :
    (H31_C n χ μ s).image (fun z : ZMod p => (z * 2⁻¹) ^ 2) = H31_C n χ μ (2 * s - 2 * H31_ind n χ μ 2) := by
  have h2 : (2 : ZMod p) ≠ 0 := H31_two_ne_zero hp2
  have hsub : (H31_C n χ μ s).image (fun z : ZMod p => (z * 2⁻¹) ^ 2) ⊆ H31_C n χ μ (2 * s - 2 * H31_ind n χ μ 2) := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hw
    rw [H31_mem_C] at hz ⊢
    have hz2 : z * 2⁻¹ ≠ 0 := mul_ne_zero hz.1 (inv_ne_zero h2)
    refine ⟨pow_ne_zero _ hz2, ?_⟩
    rw [H31_ind_sq hc hz2, H31_ind_mul hc hz.1 (inv_ne_zero h2), H31_ind_inv hc h2, hz.2]
    ring
  refine eq_of_subset_of_card_le hsub ?_
  rw [card_image_of_injOn (H50_sq_injOn hc hp2 hev hneg s), hk, hk]

/-- (L4) for the periods (Salié's evaluation), cosets of common size `k`, `ind(-1) = n/2`:
`∑_t (-1)^t η_t η_{u-t} = (η_s + η_{s+n/2}) ∑_t (-1)^t η_t`, `u = 2s - 2 ind 2`. Proof of `H31_eta_L4`. -/
theorem H50_eta_L4 (hc : H31_Ctx n χ g μ) (hζ : IsPrimitiveRoot ζ p) (hp2 : p ≠ 2) (hev : Even n)
    (hneg : H31_ind n χ μ (-1 : ZMod p) = half n) (k : ℕ) (hk : ∀ t, (H31_C n χ μ t).card = k) (s : ZMod n) :
    ∑ t, (-1 : K) ^ t.val * H31_eta n χ μ ζ t * H31_eta n χ μ ζ (2 * s - 2 * H31_ind n χ μ 2 - t) =
      (H31_eta n χ μ ζ s + H31_eta n χ μ ζ (s + half n)) * ∑ t, (-1 : K) ^ t.val * H31_eta n χ μ ζ t := by
  have h2 : (2 : ZMod p) ≠ 0 := H31_two_ne_zero hp2
  have h2i : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
  have hz0 : H31_psi K (0 : ZMod p) * H31_e ζ (0 : ZMod p) = 0 := by rw [H31_psi_zero, zero_mul]
  have hGt : ∑ t, (-1 : K) ^ t.val * H31_eta n χ μ ζ t = ∑ x : ZMod p, H31_psi K x * H31_e ζ x := by
    have e1 : ∑ t, (-1 : K) ^ t.val * H31_eta n χ μ ζ t =
        ∑ t, ∑ x ∈ H31_C n χ μ t, (-1 : K) ^ t.val * H31_e ζ x := by
      refine sum_congr rfl (fun t _ => ?_)
      rw [H31_eta, mul_sum]
    have e2 : ∑ t, ∑ x ∈ H31_C n χ μ t, (-1 : K) ^ t.val * H31_e ζ x =
        ∑ x ∈ univ.erase 0, (-1 : K) ^ (H31_ind n χ μ x).val * H31_e ζ x :=
      H31_sum_cosets (fun t x => (-1 : K) ^ t.val * H31_e ζ x)
    rw [e1, e2, ← sum_erase (univ : Finset (ZMod p)) (f := fun x => H31_psi K x * H31_e ζ x) hz0]
    exact sum_congr rfl (fun x hx => by rw [H31_sgn_ind hc hp2 hev (ne_of_mem_erase hx)])
  rw [hGt]
  have e1 : ∑ t, (-1 : K) ^ t.val * H31_eta n χ μ ζ t * H31_eta n χ μ ζ (2 * s - 2 * H31_ind n χ μ 2 - t) =
      ∑ t, ∑ x ∈ H31_C n χ μ t,
        (-1 : K) ^ t.val * H31_e ζ x * H31_eta n χ μ ζ (2 * s - 2 * H31_ind n χ μ 2 - t) := by
    refine sum_congr rfl (fun t _ => ?_)
    rw [H31_eta, mul_sum, sum_mul]
  have e2 : ∑ t, ∑ x ∈ H31_C n χ μ t,
        (-1 : K) ^ t.val * H31_e ζ x * H31_eta n χ μ ζ (2 * s - 2 * H31_ind n χ μ 2 - t) =
      ∑ x ∈ univ.erase 0, (-1 : K) ^ (H31_ind n χ μ x).val * H31_e ζ x *
        H31_eta n χ μ ζ (2 * s - 2 * H31_ind n χ μ 2 - H31_ind n χ μ x) :=
    H31_sum_cosets (fun t x => (-1 : K) ^ t.val * H31_e ζ x * H31_eta n χ μ ζ (2 * s - 2 * H31_ind n χ μ 2 - t))
  have e3 : ∀ x ∈ univ.erase (0 : ZMod p), (-1 : K) ^ (H31_ind n χ μ x).val * H31_e ζ x *
      H31_eta n χ μ ζ (2 * s - 2 * H31_ind n χ μ 2 - H31_ind n χ μ x) =
      ∑ w ∈ H31_C n χ μ (2 * s - 2 * H31_ind n χ μ 2), H31_psi K x * H31_e ζ (x + w * x⁻¹) := by
    intro x hx
    have hx0 := ne_of_mem_erase hx
    rw [H31_sgn_ind hc hp2 hev hx0,
      show 2 * s - 2 * H31_ind n χ μ 2 - H31_ind n χ μ x = H31_ind n χ μ x⁻¹ + (2 * s - 2 * H31_ind n χ μ 2) by
        rw [H31_ind_inv hc hx0]; ring,
      H31_eta, H31_sum_shift hc (inv_ne_zero hx0), mul_sum]
    refine sum_congr rfl (fun w _ => ?_)
    rw [mul_assoc, ← H31_e_add hζ]
    congr 2
    ring
  rw [e1, e2, sum_congr rfl e3, sum_comm]
  rw [sum_congr rfl (fun (w : ZMod p) _ => sum_erase (univ : Finset (ZMod p))
    (f := fun x => H31_psi K x * H31_e ζ (x + w * x⁻¹)) (by rw [H31_psi_zero, zero_mul]))]
  rw [← H50_sq_image hc hp2 hev hneg k hk s, sum_image (H50_sq_injOn hc hp2 hev hneg s)]
  rw [sum_congr rfl (fun z hz => H31_salie hp2 (H31_e ζ) (H31_e_add hζ)
    (mul_ne_zero ((H31_mem_C _ _).1 hz).1 (inv_ne_zero h2)))]
  have hfin : ∀ z ∈ H31_C n χ μ s, (∑ x : ZMod p, H31_psi K x * H31_e ζ x) *
      (H31_e ζ (2 * (z * 2⁻¹)) + H31_e ζ (-(2 * (z * 2⁻¹)))) =
      (∑ x : ZMod p, H31_psi K x * H31_e ζ x) * (H31_e ζ z + H31_e ζ (-1 * z)) := by
    intro z _
    rw [show 2 * (z * 2⁻¹) = z by linear_combination z * h2i,
      show -z = -1 * z by ring]
  rw [sum_congr rfl hfin, ← mul_sum, sum_add_distrib, H50_eta_half hc hneg, H31_eta]
  ring

end H50B

/-! ## (C) Descent to `F_{3^{n/σ}}` and the shift -/

section H50C

/-- A vector `Y ∈ K^n` (`K` of characteristic 3) with `Y_{s+σ} = Y_s^3`, `σ ∣ n`, has all its entries in the image of
any embedding `φ : F_{3^{n/σ}} → K` (`Y_s^{3^{n/σ}} = Y_{s + n} = Y_s`; `H31_mem_range`). -/
theorem H50_descent {n : ℕ} [NeZero n] {K : Type*} [Field K] [CharP K 3] (σ : ℕ) (hσ : σ ∣ n) (hσ0 : 0 < σ)
    (Y : ZMod n → K) (hY1 : ∀ s, Y (s + (σ : ZMod n)) = Y s ^ 3) (φ : GaloisField 3 (n / σ) →+* K) :
    ∃ y : ZMod n → GaloisField 3 (n / σ), ∀ s, φ (y s) = Y s := by
  have hd0 : n / σ ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hσ) hσ0).ne'
  let : Fintype (GaloisField 3 (n / σ)) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 3 (n / σ)) = 3 ^ (n / σ) := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 3 _ hd0]
  have hiter : ∀ j : ℕ, ∀ s, Y s ^ (3 ^ j) = Y (s + ((j * σ : ℕ) : ZMod n)) := by
    intro j
    induction j with
    | zero =>
      intro s
      simp
    | succ j ih =>
      intro s
      rw [pow_succ, pow_mul, ih, ← hY1]
      congr 1
      push_cast
      ring
  have hfix : ∀ s, Y s ^ Fintype.card (GaloisField 3 (n / σ)) = Y s := by
    intro s
    rw [hcard, hiter, Nat.div_mul_cancel hσ, ZMod.natCast_self, add_zero]
  choose y hy using fun s => H31_mem_range φ (Y s) (hfix s)
  exact ⟨y, hy⟩

/-- Xia's shift for a suitable primitive root: for a primitive `n`-th root `w` and any `c`, some primitive `n`-th root
`ϖ` and divisor `σ = gcd(c, n)` of `n` give `w^c = ϖ^σ` (the units of `ℤ/n` map onto those of `ℤ/(n/σ)`). -/
theorem H50_exists_shift {n : ℕ} [NeZero n] {M : Type*} [Field M] (w : M) (hw : IsPrimitiveRoot w n) (c : ℕ) :
    ∃ (ϖ : M) (σ : ℕ), IsPrimitiveRoot ϖ n ∧ σ ∣ n ∧ 0 < σ ∧ w ^ c = ϖ ^ σ := by
  have hn0 : 0 < n := NeZero.pos n
  set d := Nat.gcd c n with hd
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_right c hn0
  have hcop : Nat.Coprime (c / d) (n / d) := Nat.coprime_div_gcd_div_gcd hd0
  have hdvd : n / d ∣ n := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right c n)
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hdvd (ZMod.unitOfCoprime (c / d) hcop)
  set k := (u : ZMod n).val with hk
  have hkc : k ≡ c / d [MOD n / d] := by
    have e := congrArg (fun v : (ZMod (n / d))ˣ => (v : ZMod (n / d))) hu
    simp only [ZMod.unitsMap, Units.coe_map, MonoidHom.coe_ofClass, ZMod.coe_unitOfCoprime] at e
    rw [← ZMod.natCast_zmod_val (u : ZMod n), ZMod.castHom_apply, ZMod.cast_natCast hdvd] at e
    exact (ZMod.natCast_eq_natCast_iff _ _ _).1 e
  refine ⟨w ^ k, d, hw.pow_of_coprime k (ZMod.val_coe_unit_coprime u), Nat.gcd_dvd_right c n, hd0, ?_⟩
  have h1 := Nat.ModEq.mul_right' d hkc.symm
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_left c n), Nat.div_mul_cancel (Nat.gcd_dvd_right c n)] at h1
  rw [← pow_mul, pow_eq_pow_mod c hw.pow_eq_one, pow_eq_pow_mod (k * d) hw.pow_eq_one, show c % n = k * d % n from h1]

/-- `(n : K)^2 = 1` in characteristic 3 when `3 ∤ n`. -/
theorem H50_nsq {K : Type*} [Field K] [CharP K 3] (n : ℕ) (h3 : ¬ 3 ∣ n) : (n : K) ^ 2 = 1 := by
  have hK : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  have hr : n % 3 = 1 ∨ n % 3 = 2 := by omega
  have hn : (n : K) = 3 * (n / 3 : ℕ) + (n % 3 : ℕ) := by
    rw [← Nat.cast_ofNat, ← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]
  set q : K := ((n / 3 : ℕ) : K)
  rcases hr with h | h
  · rw [hn, h, Nat.cast_one]
    linear_combination (3 * q ^ 2 + 2 * q) * hK
  · rw [hn, h, Nat.cast_ofNat]
    linear_combination (3 * q ^ 2 + 4 * q + 1) * hK

/-- `(n : K) = -1` in characteristic 3 when `n ≡ 2 (mod 3)`. -/
theorem H50_n_neg_one {K : Type*} [Field K] [CharP K 3] (n : ℕ) (h : n % 3 = 2) : (n : K) = -1 := by
  have hK : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  have hn : (n : K) = 3 * (n / 3 : ℕ) + (n % 3 : ℕ) := by
    rw [← Nat.cast_ofNat, ← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]
  rw [hn, h, Nat.cast_ofNat]
  linear_combination (((n / 3 : ℕ) : K) + 1) * hK

/-- A natural number divisible by 3 is `0` in characteristic 3. -/
theorem H50_cast_three_dvd {K : Type*} [Field K] [CharP K 3] {m : ℕ} (h : 3 ∣ m) : (m : K) = 0 := by
  obtain ⟨j, rfl⟩ := h
  push_cast
  rw [show (3 : K) = 0 by exact_mod_cast CharP.cast_eq_zero K 3, zero_mul]

end H50C

/-! ## (D) Row origin_xia_system: the plane's own prime `p = n^2+n+1`, characteristic 3 -/

section H50D

variable {M : Type*} [Field M] {K : Type*} [Field K] [CharP K 3]

/-- The four equations of Xia's system (1) for `Y_s = n η_s ∈ K` (`ζ` a primitive `p`-th root, `p = n^2+n+1`). -/
theorem H50_origin_Y_eqs (n : ℕ) [NeZero n] [NeZero (pp n)] (hn : n % 24 = 8) [hpF : Fact (pp n).Prime]
    (hD : IsDiffSet (pp n) (Hpow (pp n) n) (n + 1) 1) (χ : MulChar (ZMod (pp n)) M) (g : (ZMod (pp n))ˣ) (ϖ : M)
    (hc : H31_Ctx n χ g ϖ) (σ : ℕ) (h3 : χ 3 = ϖ ^ σ) {ζ : K} (hζ : IsPrimitiveRoot ζ (pp n)) :
    (∀ s, (n : K) * H31_eta n χ ϖ ζ (s + (σ : ZMod n)) = ((n : K) * H31_eta n χ ϖ ζ s) ^ 3) ∧
    (∀ s, (n : K) * H31_eta n χ ϖ ζ s * ((n : K) * H31_eta n χ ϖ ζ (s + half n)) = -1) ∧
    (∀ s, s ≠ half n → ∑ t, (n : K) * H31_eta n χ ϖ ζ t * ((n : K) * H31_eta n χ ϖ ζ (s + t)) = 0) ∧
    (∀ s, ∑ t, (-1 : K) ^ t.val * ((n : K) * H31_eta n χ ϖ ζ t) * ((n : K) * H31_eta n χ ϖ ζ (2 * s - t)) =
      ((n : K) * H31_eta n χ ϖ ζ s + (n : K) * H31_eta n χ ϖ ζ (s + half n)) *
        ∑ t, (-1 : K) ^ t.val * ((n : K) * H31_eta n χ ϖ ζ t)) := by
  have hp : (pp n).Prime := hpF.out
  have hev : Even n := ⟨n / 2, by omega⟩
  have hp3 : 3 < pp n := by
    have h8 : 8 ≤ n := by omega
    unfold pp
    nlinarith
  have h3ne : ((3 : ℕ) : ZMod (pp n)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  have h3' : χ ((3 : ℕ) : ZMod (pp n)) = ϖ ^ σ := by rw [Nat.cast_ofNat]; exact h3
  have h2 : χ 2 = ϖ ^ 0 := by
    obtain ⟨b, hb, hb2⟩ := H30_two_mem n ⟨n / 2, by omega⟩ (by omega) hp hD
    rw [hb2, map_pow, H31_chi_pow_n hc hb, pow_zero]
  obtain ⟨KL1, KL2, KL3, KL4⟩ := H47_Y_eqs 3 (p := pp n) (n := n) hev rfl χ g ϖ hc hD σ 0 h3ne h3' h2 hζ
  have hnK : (n : K) = -1 := H50_n_neg_one n (by omega)
  have hpK : (pp n : K) = 1 := by
    unfold pp
    push_cast
    rw [hnK]
    ring
  simp only [Nat.cast_zero, mul_zero, sub_zero] at KL4
  refine ⟨KL1, fun s => ?_, fun s hs => ?_, KL4⟩
  · rw [KL2 s, hnK]
    ring
  · rw [KL3 s hs, hpK, sub_self, mul_zero]

end H50D

/-- Row origin_xia_system — Section 2.2 (s2_xia.tex:70-103). -/
theorem origin_xia_system_proved (n : ℕ) [NeZero n] [NeZero (pp n)] (hn : n % 24 = 8) (hp : (pp n).Prime)
    (hD : IsDiffSet (pp n) (Hpow (pp n) n) (n + 1) 1) {M : Type*} [Field M] [DecidableEq M]
    (χ : MulChar (ZMod (pp n)) M) (g : (ZMod (pp n))ˣ) (hg : ∀ x : (ZMod (pp n))ˣ, x ∈ Subgroup.zpowers g)
    (hχg : IsPrimitiveRoot (χ (g : ZMod (pp n))) n) (ϖ : M) (hϖ : IsPrimitiveRoot ϖ n) (σ : ℕ) (hσ : σ ∣ n)
    (hσ0 : 0 < σ) (h3 : χ 3 = ϖ ^ σ)
    {K : Type*} [Field K] [CharP K 3] (ζ : K) (hζ : IsPrimitiveRoot ζ (pp n)) (φ : GaloisField 3 (n / σ) →+* K) :
    ∃ y : ZMod n → GaloisField 3 (n / σ),
      (∀ s : ZMod n, φ (y s) = n * ∑ x ∈ univ.filter (fun x : ZMod (pp n) => x ≠ 0 ∧ χ x = ϖ ^ s.val), ζ ^ x.val) ∧
      y ∈ XiaSet n σ := by
  have : Fact (pp n).Prime := ⟨hp⟩
  have hc : H31_Ctx n χ g ϖ := ⟨hg, hχg, hϖ⟩
  obtain ⟨KL1, KL2, KL3, KL4⟩ := H50_origin_Y_eqs n hn hD χ g ϖ hc σ h3 hζ
  obtain ⟨y, hy⟩ := H50_descent σ hσ hσ0 (fun s => (n : K) * H31_eta n χ ϖ ζ s) KL1 φ
  have hne_half : ∀ s : ZMod n, s.val < n / 2 → s ≠ half n := by
    intro s hs h
    rw [h, H31_half_val] at hs
    exact lt_irrefl _ hs
  refine ⟨y, fun s => ?_, ⟨fun s => ?_, fun s _ => ?_, fun s hs => ?_, fun s _ => ?_⟩⟩
  · rw [hy s]
    show (n : K) * ∑ x ∈ H31_C n χ ϖ s, H31_e ζ x = _
    rw [H50_C_eq hc s]
    rfl
  · apply φ.injective
    rw [map_pow, hy, hy, Int.cast_natCast]
    exact KL1 s
  · apply φ.injective
    rw [map_mul, hy, hy, map_neg, map_one]
    exact KL2 s
  · apply φ.injective
    simp only [map_sum, map_mul, map_zero, hy]
    exact KL3 s (hne_half s hs)
  · apply φ.injective
    unfold S sgn
    simp only [map_sum, map_mul, map_add, map_pow, map_neg, map_one, hy]
    exact KL4 s

/-! ## (E) Row aux_primes_nf: auxiliary primes `p' ≡ 1 (mod 3n)`, characteristic 3 -/

section H50E

variable {M : Type*} [Field M] {K : Type*} [Field K] [CharP K 3]

/-- The equations of the norm-free system for `Y_s = n η'_s ∈ K`: cosets of `H' = H_{p',n}` with `(p'-1)/n` odd and
`2 ∈ H'`, `ζ` a primitive `p'`-th root, `3 ∤ n`. -/
theorem H50_aux_Y_eqs (n : ℕ) [NeZero n] (hev : Even n) (h3 : ¬ 3 ∣ n) (p' : ℕ) [Fact p'.Prime] [NeZero p']
    (h3n : 3 * n ∣ p' - 1) (hodd : Odd ((p' - 1) / n)) (h2 : (2 : ZMod p') ∈ Hpow p' n)
    (χ : MulChar (ZMod p') M) (g : (ZMod p')ˣ) (ϖ : M) (hc : H31_Ctx n χ g ϖ) (σ : ℕ) (h3σ : χ 3 = ϖ ^ σ)
    {ζ : K} (hζ : IsPrimitiveRoot ζ p') :
    (∀ s, (n : K) * H31_eta n χ ϖ ζ (s + (σ : ZMod n)) = ((n : K) * H31_eta n χ ϖ ζ s) ^ 3) ∧
    (∀ s, s ≠ half n → ∑ t, (n : K) * H31_eta n χ ϖ ζ t * ((n : K) * H31_eta n χ ϖ ζ (s + t)) = 0) ∧
    (∑ t, (n : K) * H31_eta n χ ϖ ζ t * ((n : K) * H31_eta n χ ϖ ζ (t + half n)) = 1) ∧
    (∀ s, ∑ t, (-1 : K) ^ t.val * ((n : K) * H31_eta n χ ϖ ζ t) * ((n : K) * H31_eta n χ ϖ ζ (2 * s - t)) =
      ((n : K) * H31_eta n χ ϖ ζ s + (n : K) * H31_eta n χ ϖ ζ (s + half n)) *
        ∑ t, (-1 : K) ^ t.val * ((n : K) * H31_eta n χ ϖ ζ t)) := by
  have hp' : p'.Prime := Fact.out
  have hn0 : 0 < n := NeZero.pos n
  have hp1 : 1 ≤ p' := hp'.one_lt.le
  have hn : n ∣ p' - 1 := (Dvd.intro_left 3 rfl).trans h3n
  have h3p : 3 ∣ p' - 1 := (Dvd.intro n rfl).trans h3n
  have hbig : 3 * n ≤ p' - 1 := Nat.le_of_dvd (by have := hp'.two_le; omega) h3n
  have hp2 : p' ≠ 2 := by omega
  have h3ne : ((3 : ℕ) : ZMod p') ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  have hkK : (((p' - 1) / n : ℕ) : K) = 0 := by
    apply H50_cast_three_dvd
    have e : n * ((p' - 1) / n) = p' - 1 := Nat.mul_div_cancel' hn
    rw [← e, mul_comm 3 n] at h3n
    exact Nat.dvd_of_mul_dvd_mul_left hn0 h3n
  have hpK : (p' : K) = 1 := by
    have e : ((p' - 1 : ℕ) : K) = 0 := H50_cast_three_dvd h3p
    rw [Nat.cast_sub hp1, Nat.cast_one, sub_eq_zero] at e
    exact e
  have hk := H50_card_C (n := n) hc
  have hneg := H50_ind_neg_one hc (H50_neg_one_not_mem hp2 hn hodd)
  have hi3 : H31_ind n χ ϖ ((3 : ℕ) : ZMod p') = (σ : ZMod n) :=
    H31_ind_eq hc.hμ (by rw [H31_pow_natCast_val ϖ hc.hμ.pow_eq_one, Nat.cast_ofNat]; exact h3σ)
  have hi2 := H50_ind_two hc h2
  have hnsq : (n : K) ^ 2 = 1 := H50_nsq n h3
  have hnc : (n : K) ^ 3 = n := by
    have e := map_natCast (frobenius K 3) n
    rwa [frobenius_def] at e
  refine ⟨fun s => ?_, fun s hs => ?_, ?_, fun s => ?_⟩
  · rw [← hi3, H47_eta_frob 3 hc hζ h3ne, mul_pow, hnc]
  · have e := H50_eta_L3 (K := K) hc hζ hneg _ hk s hs
    rw [show ∑ t, (n : K) * H31_eta n χ ϖ ζ t * ((n : K) * H31_eta n χ ϖ ζ (s + t)) =
        (n : K) ^ 2 * ∑ t, H31_eta n χ ϖ ζ t * H31_eta n χ ϖ ζ (s + t) by
          rw [mul_sum]; exact sum_congr rfl (fun t _ => by ring), e, hkK]
    ring
  · have e := H50_eta_R (K := K) hc hζ hneg _ hk
    rw [show ∑ t, (n : K) * H31_eta n χ ϖ ζ t * ((n : K) * H31_eta n χ ϖ ζ (t + half n)) =
        (n : K) ^ 2 * ∑ t, H31_eta n χ ϖ ζ t * H31_eta n χ ϖ ζ (half n + t) by
          rw [mul_sum]; exact sum_congr rfl (fun t _ => by rw [add_comm t]; ring), e, hkK, hpK, hnsq]
    ring
  · have e := H50_eta_L4 (K := K) hc hζ hp2 hev hneg _ hk s
    rw [hi2, mul_zero, sub_zero] at e
    rw [show ∑ t, (-1 : K) ^ t.val * ((n : K) * H31_eta n χ ϖ ζ t) * ((n : K) * H31_eta n χ ϖ ζ (2 * s - t)) =
        (n : K) ^ 2 * ∑ t, (-1 : K) ^ t.val * H31_eta n χ ϖ ζ t * H31_eta n χ ϖ ζ (2 * s - t) by
          rw [mul_sum]; exact sum_congr rfl (fun t _ => by ring),
      show ∑ t, (-1 : K) ^ t.val * ((n : K) * H31_eta n χ ϖ ζ t) =
        (n : K) * ∑ t, (-1 : K) ^ t.val * H31_eta n χ ϖ ζ t by
          rw [mul_sum]; exact sum_congr rfl (fun t _ => by ring), e]
    ring

end H50E

/-- Row aux_primes_nf — Section 2.2, auxiliary primes (s2_xia.tex:108-113). -/
theorem aux_primes_nf_proved (n : ℕ) [NeZero n] (h8 : 8 ∣ n) (h3 : ¬ 3 ∣ n) (p' : ℕ) [NeZero p'] (hp' : p'.Prime)
    (h3n : 3 * n ∣ p' - 1) (hodd : Odd ((p' - 1) / n)) (h2 : (2 : ZMod p') ∈ Hpow p' n)
    {M : Type*} [Field M] [DecidableEq M] (χ : MulChar (ZMod p') M) (g : (ZMod p')ˣ)
    (hg : ∀ x : (ZMod p')ˣ, x ∈ Subgroup.zpowers g) (hχg : IsPrimitiveRoot (χ (g : ZMod p')) n)
    {K : Type*} [Field K] [CharP K 3] (ζ : K) (hζ : IsPrimitiveRoot ζ p') :
    (∃ (ϖ : M) (σ : ℕ), IsPrimitiveRoot ϖ n ∧ σ ∣ n ∧ 0 < σ ∧ χ 3 = ϖ ^ σ) ∧
    ∀ (ϖ : M) (σ : ℕ), IsPrimitiveRoot ϖ n → σ ∣ n → 0 < σ → χ 3 = ϖ ^ σ →
      ∀ φ : GaloisField 3 (n / σ) →+* K, ∃ y : ZMod n → GaloisField 3 (n / σ),
        (∀ s : ZMod n, φ (y s) = n * ∑ x ∈ univ.filter (fun x : ZMod p' => x ≠ 0 ∧ χ x = ϖ ^ s.val), ζ ^ x.val) ∧
        y ∈ NFSet n σ := by
  have : Fact p'.Prime := ⟨hp'⟩
  have hev : Even n := even_iff_two_dvd.2 ((by norm_num : 2 ∣ 8).trans h8)
  refine ⟨?_, fun ϖ σ hϖ hσ hσ0 h3σ φ => ?_⟩
  · have h30 : (3 : ZMod p') ≠ 0 := by
      have hbig : 3 * n ≤ p' - 1 := Nat.le_of_dvd (by have := hp'.two_le; omega) h3n
      have hn0 := NeZero.pos n
      intro h
      have h' : ((3 : ℕ) : ZMod p') = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at h'
      have := Nat.le_of_dvd (by norm_num) h'
      omega
    obtain ⟨c, hc⟩ := H31_exists_pow g hg 3 h30
    rw [← hc, map_pow]
    exact H50_exists_shift _ hχg c
  · have hc : H31_Ctx n χ g ϖ := ⟨hg, hχg, hϖ⟩
    obtain ⟨KL1, KL3, KR, KL4⟩ := H50_aux_Y_eqs n hev h3 p' h3n hodd h2 χ g ϖ hc σ h3σ hζ
    obtain ⟨y, hy⟩ := H50_descent σ hσ hσ0 (fun s => (n : K) * H31_eta n χ ϖ ζ s) KL1 φ
    have hne_half : ∀ s : ZMod n, s.val < n / 2 → s ≠ half n := by
      intro s hs h
      rw [h, H31_half_val] at hs
      exact lt_irrefl _ hs
    refine ⟨y, fun s => ?_, ⟨fun s => ?_, fun s hs => ?_, ?_, fun s _ => ?_⟩⟩
    · rw [hy s]
      show (n : K) * ∑ x ∈ H31_C n χ ϖ s, H31_e ζ x = _
      rw [H50_C_eq hc s]
      rfl
    · apply φ.injective
      rw [map_pow, hy, hy, Int.cast_natCast]
      exact KL1 s
    · apply φ.injective
      simp only [map_sum, map_mul, map_zero, hy]
      exact KL3 s (hne_half s hs)
    · apply φ.injective
      unfold R
      simp only [map_sum, map_mul, map_one, hy]
      exact KR
    · apply φ.injective
      unfold S sgn
      simp only [map_sum, map_mul, map_add, map_pow, map_neg, map_one, hy]
      exact KL4 s

end Xia.Proofs

#print axioms Xia.Proofs.origin_xia_system_proved
#print axioms Xia.Proofs.aux_primes_nf_proved
