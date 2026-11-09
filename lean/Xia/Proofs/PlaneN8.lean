/- Xia/Proofs/PlaneN8.lean — proofs of the rows ex_n8_H, ex_n8_plane, ex_n8_setting_nonempty of Xia/Paper/Statements.lean.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
import Xia.Proofs.Thm34b
import Xia.Proofs.Coverage

namespace Xia.Proofs

open Xia Finset

set_option linter.unusedSectionVars false

/-- `73` is prime (used as a local `Fact` instance inside proofs only, so that the target statements elaborate
exactly as in the statements file). -/
theorem H47_prime_73 : Nat.Prime 73 := by norm_num

/-! ## (A) Row ex_n8_H: `H = ⟨2⟩ ≤ (ZMod 73)ˣ` is a planar difference set -/

/-- The nine elements of `H`, as a `Finset`. -/
def H47_Hfin : Finset (ZMod 73) := {1, 2, 4, 8, 16, 32, 37, 55, 64}

/-- The non-zero `8`-th powers of `ZMod 73` are exactly the elements of `H47_Hfin` (a finite check). -/
theorem H47_Hpow_iff : ∀ a : ZMod 73, (∃ b : ZMod 73, b ≠ 0 ∧ a = b ^ 8) ↔ a ∈ H47_Hfin := by
  decide +kernel

theorem H47_Hpow_eq : Hpow 73 8 = ((H47_Hfin : Finset (ZMod 73)) : Set (ZMod 73)) := by
  ext a
  rw [Finset.mem_coe, ← H47_Hpow_iff a]
  rfl

/-- `H` is the set of powers of `2` (`2` has order `9` modulo `73`). -/
theorem H47_range (a : ZMod 73) : a ∈ H47_Hfin ↔ ∃ k : ℕ, (2 : ZMod 73) ^ k = a := by
  constructor
  · intro ha
    have key : ∀ b ∈ H47_Hfin, ∃ k : Fin 9, (2 : ZMod 73) ^ (k : ℕ) = b := by decide +kernel
    obtain ⟨k, hk⟩ := key a ha
    exact ⟨k, hk⟩
  · rintro ⟨k, rfl⟩
    have h9 : (2 : ZMod 73) ^ 9 = 1 := by decide +kernel
    rw [pow_eq_pow_mod k h9]
    have key : ∀ r : Fin 9, (2 : ZMod 73) ^ (r : ℕ) ∈ H47_Hfin := by decide +kernel
    exact key ⟨k % 9, Nat.mod_lt _ (by norm_num)⟩

/-- `H` is the set of `9`-th roots of unity of `ZMod 73`. -/
theorem H47_mem_iff_pow9 : ∀ a : ZMod 73, a ∈ H47_Hfin ↔ a ^ 9 = 1 := by
  decide +kernel

/-- Finite checks used later inside proofs that carry a local `Fact` instance (where `decide` refuses the free
instance variable). -/
theorem H47_two_mem : (2 : ZMod 73) ∈ H47_Hfin := by decide +kernel

theorem H47_three_ne : ((3 : ℕ) : ZMod 73) ≠ 0 := by decide +kernel

theorem H47_diffSet : IsDiffSet 73 (Hpow 73 8) 9 1 := by
  rw [H47_Hpow_eq]
  refine ⟨?_, fun d hd => ?_⟩
  · rw [Set.ncard_coe_finset]
    decide +kernel
  · obtain ⟨hh, hhP, hhU⟩ := intro_planar_2_8_proved.2 d hd
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨hh, ?_⟩, fun pr => Subtype.ext (hhU pr.1 ?_)⟩
    · rw [Finset.mem_coe, Finset.mem_coe, H47_mem_iff_pow9, H47_mem_iff_pow9]
      exact hhP
    · obtain ⟨h1, h2, h3⟩ := pr.2
      rw [Finset.mem_coe, H47_mem_iff_pow9] at h1 h2
      exact ⟨h1, h2, h3⟩

theorem ex_n8_H_proved :
    pp 8 = 73 ∧ Nat.Prime 73 ∧
      Hpow 73 8 = ({1, 2, 4, 8, 16, 32, 37, 55, 64} : Set (ZMod 73)) ∧
      Hpow 73 8 = Set.range (fun k : ℕ => (2 : ZMod 73) ^ k) ∧
      IsDiffSet 73 (Hpow 73 8) 9 1 := by
  refine ⟨rfl, by norm_num, ?_, ?_, H47_diffSet⟩
  · rw [H47_Hpow_eq]
    simp only [H47_Hfin, Finset.coe_insert, Finset.coe_singleton]
  · rw [H47_Hpow_eq]
    ext a
    rw [Finset.mem_coe, H47_range a, Set.mem_range]

/-! ## (B) Periods in characteristic `r` (Thm34b's `H31_eta_frob`, `H31_Y_eqs` with `5` replaced by any prime `r`) -/

section H47B

variable {p n : ℕ} [Fact p.Prime] [NeZero p] [NeZero n] {M : Type*} [Field M] {K : Type*} [Field K]
variable {χ : MulChar (ZMod p) M} {g : (ZMod p)ˣ} {μ : M} {ζ : K}

/-- (L1) for the periods in characteristic `r`: `η_{s + ind r} = η_s^r`. -/
theorem H47_eta_frob (r : ℕ) [Fact r.Prime] [CharP K r] (hc : H31_Ctx n χ g μ) (hζ : IsPrimitiveRoot ζ p)
    (hr : (r : ZMod p) ≠ 0) (s : ZMod n) :
    H31_eta n χ μ ζ (s + H31_ind n χ μ (r : ZMod p)) = H31_eta n χ μ ζ s ^ r := by
  unfold H31_eta
  rw [add_comm, H31_sum_shift hc hr, sum_pow_char]
  exact sum_congr rfl (fun w _ => H31_e_natmul hζ r w)

end H47B

section H47C

/-- The four equations for `Y_t := n η_t` in a field `K` of characteristic `r` (`r` prime, `r ≠ 0` in `ZMod p`),
`p = n^2 + n + 1`, `ζ` a primitive `p`-th root of unity in `K`. -/
theorem H47_Y_eqs (r : ℕ) [Fact r.Prime] {p n : ℕ} [Fact p.Prime] [NeZero p] [NeZero n] (hev : Even n)
    (hpn : p = n ^ 2 + n + 1) {M : Type*} [Field M] (χ : MulChar (ZMod p) M) (g : (ZMod p)ˣ) (μ : M)
    (hc : H31_Ctx n χ g μ) (hD : IsDiffSet p (Hpow p n) (n + 1) 1) (σ θ : ℕ) (hrp : (r : ZMod p) ≠ 0)
    (hr : χ (r : ZMod p) = μ ^ σ) (h2 : χ 2 = μ ^ θ)
    {K : Type*} [Field K] [CharP K r] {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    (∀ s, (n : K) * H31_eta n χ μ ζ (s + (σ : ZMod n)) = ((n : K) * H31_eta n χ μ ζ s) ^ r) ∧
    (∀ s, (n : K) * H31_eta n χ μ ζ s * ((n : K) * H31_eta n χ μ ζ (s + half n)) = (n : K) ^ 3) ∧
    (∀ s, s ≠ half n → ∑ t, (n : K) * H31_eta n χ μ ζ t * ((n : K) * H31_eta n χ μ ζ (s + t)) =
      (n : K) * (1 - (p : K))) ∧
    (∀ s, ∑ t, (-1 : K) ^ t.val * ((n : K) * H31_eta n χ μ ζ t) *
        ((n : K) * H31_eta n χ μ ζ (2 * s - 2 * (θ : ZMod n) - t)) =
      ((n : K) * H31_eta n χ μ ζ s + (n : K) * H31_eta n χ μ ζ (s + half n)) *
        ∑ t, (-1 : K) ^ t.val * ((n : K) * H31_eta n χ μ ζ t)) := by
  have hp7 : 7 ≤ p := by
    have h2n : 2 ≤ n := by
      obtain ⟨k, hk⟩ := hev
      have := NeZero.ne n
      omega
    have : 4 ≤ n ^ 2 := by nlinarith
    rw [hpn]
    omega
  have hp2 : p ≠ 2 := by omega
  have hir : H31_ind n χ μ (r : ZMod p) = (σ : ZMod n) :=
    H31_ind_eq hc.hμ (by rw [H31_pow_natCast_val μ hc.hμ.pow_eq_one, hr])
  have hi2 : H31_ind n χ μ (2 : ZMod p) = (θ : ZMod n) :=
    H31_ind_eq hc.hμ (by rw [H31_pow_natCast_val μ hc.hμ.pow_eq_one, h2])
  have hnr : (n : K) ^ r = n := by
    have e := map_natCast (frobenius K r) n
    rwa [frobenius_def] at e
  refine ⟨fun s => ?_, fun s => ?_, fun s hs => ?_, fun s => ?_⟩
  · rw [← hir, H47_eta_frob r hc hζ hrp, mul_pow, hnr]
  · have e := H31_eta_L2 hc hζ hp2 hpn hev hD s
    linear_combination (n : K) ^ 2 * e
  · have e := H31_eta_L3 hc hζ hp2 hpn hev hD s hs
    have e' : ∑ t, (n : K) * H31_eta n χ μ ζ t * ((n : K) * H31_eta n χ μ ζ (s + t)) =
        (n : K) ^ 2 * ∑ t, H31_eta n χ μ ζ t * H31_eta n χ μ ζ (s + t) := by
      rw [mul_sum]
      refine sum_congr rfl (fun t _ => ?_)
      ring
    rw [e', e, hpn]
    push_cast
    ring
  · have e := H31_eta_L4 hc hζ hp2 hpn hev hD s
    rw [hi2] at e
    have e' : ∑ t, (-1 : K) ^ t.val * ((n : K) * H31_eta n χ μ ζ t) *
        ((n : K) * H31_eta n χ μ ζ (2 * s - 2 * (θ : ZMod n) - t)) =
        (n : K) ^ 2 * ∑ t, (-1 : K) ^ t.val * H31_eta n χ μ ζ t *
          H31_eta n χ μ ζ (2 * s - 2 * (θ : ZMod n) - t) := by
      rw [mul_sum]
      refine sum_congr rfl (fun t _ => ?_)
      ring
    have e'' : ∑ t, (-1 : K) ^ t.val * ((n : K) * H31_eta n χ μ ζ t) =
        (n : K) * ∑ t, (-1 : K) ^ t.val * H31_eta n χ μ ζ t := by
      rw [mul_sum]
      refine sum_congr rfl (fun t _ => ?_)
      ring
    rw [e', e'', e]
    ring

end H47C

/-! ## (C) Row ex_n8_plane: `n = 8`, `p = 73`, characteristic `3`, descent to `F_81 = GaloisField 3 4` -/

section H47D

variable {M : Type*} [Field M] {K : Type*} [Field K] [CharP K 3]

/-- `3 = 0` in `K`. -/
theorem H47_three : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3

/-- The coset `C_s` of `H31_C` is the statement's filter `{x ≠ 0 : χ x = ϖ^s}`. -/
theorem H47_C_eq [Fact (Nat.Prime 73)] [DecidableEq M] (χ : MulChar (ZMod 73) M) (g : (ZMod 73)ˣ) (ϖ : M) (hc : H31_Ctx 8 χ g ϖ)
    (s : ZMod 8) : H31_C 8 χ ϖ s = univ.filter (fun x : ZMod 73 => x ≠ 0 ∧ χ x = ϖ ^ s.val) := by
  ext x
  rw [H31_mem_C, mem_filter]
  simp only [mem_univ, true_and]
  constructor
  · rintro ⟨hx0, hxs⟩
    exact ⟨hx0, by rw [H31_ind_spec' hc hx0, hxs]⟩
  · rintro ⟨hx0, hxs⟩
    exact ⟨hx0, H31_ind_eq hc.hμ hxs⟩

/-- `χ 2 = 1` (`2 ∈ H = ker χ`). -/
theorem H47_chi_two [Fact (Nat.Prime 73)] (χ : MulChar (ZMod 73) M) (g : (ZMod 73)ˣ) (ϖ : M) (hc : H31_Ctx 8 χ g ϖ) :
    χ 2 = ϖ ^ 0 := by
  have h2mem : (2 : ZMod 73) ∈ Hpow 73 8 := by
    rw [H47_Hpow_eq, Finset.mem_coe]
    exact H47_two_mem
  obtain ⟨b, hb, hb2⟩ := h2mem
  rw [hb2, map_pow, H31_chi_pow_n hc hb, pow_zero]

/-- The sum of all periods: `∑_s η_s = ∑_{x ≠ 0} ζ^x = -1`. -/
theorem H47_sum_eta [Fact (Nat.Prime 73)] (χ : MulChar (ZMod 73) M) (ϖ : M) {ζ : K} (hζ : IsPrimitiveRoot ζ 73) :
    ∑ s, H31_eta 8 χ ϖ ζ s = -1 := by
  have e := H31_sum_cosets (n := 8) (χ := χ) (μ := ϖ) (fun _ x => H31_e ζ x)
  have e1 := H31_sum_e_nz hζ (one_ne_zero (α := ZMod 73))
  simp only [one_mul] at e1
  unfold H31_eta
  rw [e, e1]

/-- The vector `Y_s = 8 η_s ∈ K` solves Xia's system with `σ = 2` (in `K`). -/
theorem H47_Y8_eqs [Fact (Nat.Prime 73)] (χ : MulChar (ZMod 73) M) (g : (ZMod 73)ˣ) (ϖ : M) (hc : H31_Ctx 8 χ g ϖ)
    (h3 : χ 3 = ϖ ^ 2) {ζ : K} (hζ : IsPrimitiveRoot ζ 73) :
    (∀ s, (8 : K) * H31_eta 8 χ ϖ ζ (s + 2) = ((8 : K) * H31_eta 8 χ ϖ ζ s) ^ 3) ∧
    (∀ s, (8 : K) * H31_eta 8 χ ϖ ζ s * ((8 : K) * H31_eta 8 χ ϖ ζ (s + half 8)) = -1) ∧
    (∀ s, s ≠ half 8 → ∑ t, (8 : K) * H31_eta 8 χ ϖ ζ t * ((8 : K) * H31_eta 8 χ ϖ ζ (s + t)) = 0) ∧
    (∀ s, ∑ t, (-1 : K) ^ t.val * ((8 : K) * H31_eta 8 χ ϖ ζ t) * ((8 : K) * H31_eta 8 χ ϖ ζ (2 * s - t)) =
      ((8 : K) * H31_eta 8 χ ϖ ζ s + (8 : K) * H31_eta 8 χ ϖ ζ (s + half 8)) *
        ∑ t, (-1 : K) ^ t.val * ((8 : K) * H31_eta 8 χ ϖ ζ t)) := by
  have h3' : χ ((3 : ℕ) : ZMod 73) = ϖ ^ 2 := by rw [Nat.cast_ofNat]; exact h3
  have h3ne : ((3 : ℕ) : ZMod 73) ≠ 0 := H47_three_ne
  obtain ⟨KL1, KL2, KL3, KL4⟩ := H47_Y_eqs 3 (p := 73) (n := 8) ⟨4, rfl⟩ (by norm_num) χ g ϖ hc H47_diffSet 2 0
    h3ne h3' (H47_chi_two χ g ϖ hc) hζ
  have hK := H47_three (K := K)
  simp only [Nat.cast_ofNat, Nat.cast_zero, mul_zero, sub_zero] at KL1 KL2 KL3 KL4
  refine ⟨KL1, fun s => ?_, fun s hs => ?_, KL4⟩
  · rw [KL2 s]
    linear_combination (171 : K) * hK
  · rw [KL3 s hs]
    linear_combination (-192 : K) * hK

end H47D

theorem ex_n8_plane_proved {M : Type*} [Field M] [DecidableEq M] (χ : MulChar (ZMod 73) M) (g : (ZMod 73)ˣ)
    (hg : ∀ x : (ZMod 73)ˣ, x ∈ Subgroup.zpowers g) (hχg : IsPrimitiveRoot (χ (g : ZMod 73)) 8)
    (ϖ : M) (hϖ : IsPrimitiveRoot ϖ 8) (h3 : χ 3 = ϖ ^ 2)
    {K : Type*} [Field K] [CharP K 3] (ζ : K) (hζ : IsPrimitiveRoot ζ 73) (φ : GaloisField 3 4 →+* K) :
    ∃ y : ZMod 8 → GaloisField 3 4,
      (∀ s : ZMod 8, φ (y s) = 8 * ∑ x ∈ univ.filter (fun x : ZMod 73 => x ≠ 0 ∧ χ x = ϖ ^ s.val), ζ ^ x.val) ∧
      y ∈ XiaSet 8 2 ∧ ∑ s, y s = 1 := by
  have : Fact (Nat.Prime 73) := ⟨H47_prime_73⟩
  have hc : H31_Ctx 8 χ g ϖ := ⟨hg, hχg, hϖ⟩
  obtain ⟨hY1, hY2, hY3, hY4⟩ := H47_Y8_eqs χ g ϖ hc h3 hζ
  set Y : ZMod 8 → K := fun s => (8 : K) * H31_eta 8 χ ϖ ζ s with hYdef
  -- descent: `Y_s^{3^j} = Y_{s + 2j}`, so `Y_s^{81} = Y_s`, and `Y_s` lies in the image of `F_81`
  let : Fintype (GaloisField 3 4) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 3 4) = 3 ^ 4 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 3 4 (by norm_num)]
  have hiter : ∀ j : ℕ, ∀ s, Y s ^ (3 ^ j) = Y (s + ((2 * j : ℕ) : ZMod 8)) := by
    intro j
    induction j with
    | zero =>
      intro s
      simp
    | succ j ih =>
      intro s
      rw [pow_succ, pow_mul, ih]
      have e := hY1 (s + ((2 * j : ℕ) : ZMod 8))
      rw [← e]
      congr 2
      push_cast
      ring
  have hfix : ∀ s, Y s ^ Fintype.card (GaloisField 3 4) = Y s := by
    intro s
    rw [hcard, hiter, show ((2 * 4 : ℕ) : ZMod 8) = 0 by decide, add_zero]
  choose y hy using fun s => H31_mem_range φ (Y s) (hfix s)
  have hne_half : ∀ s : ZMod 8, s.val < 8 / 2 → s ≠ half 8 := by
    intro s hs h
    rw [h, H31_half_val] at hs
    exact lt_irrefl _ hs
  have hK := H47_three (K := K)
  refine ⟨y, fun s => ?_, ⟨fun s => ?_, fun s _ => ?_, fun s hs => ?_, fun s _ => ?_⟩, ?_⟩
  · rw [hy s, hYdef]
    show (8 : K) * ∑ x ∈ H31_C 8 χ ϖ s, H31_e ζ x = _
    rw [H47_C_eq χ g ϖ hc s]
    rfl
  · apply φ.injective
    rw [map_pow, hy, hy, show (((2 : ℕ) : ℤ) : ZMod 8) = 2 by decide]
    exact hY1 s
  · apply φ.injective
    rw [map_mul, hy, hy, map_neg, map_one]
    exact hY2 s
  · apply φ.injective
    simp only [map_sum, map_mul, map_zero, hy]
    exact hY3 s (hne_half s hs)
  · apply φ.injective
    unfold S sgn
    simp only [map_sum, map_mul, map_add, map_pow, map_neg, map_one, hy]
    exact hY4 s
  · apply φ.injective
    rw [map_sum, map_one]
    simp only [hy, hYdef]
    rw [← mul_sum, H47_sum_eta χ ϖ hζ]
    linear_combination (-3 : K) * hK

/-! ## (D) Row ex_n8_setting_nonempty: the setting is realised in `F_{3^12} = GaloisField 3 12` -/

/-- The unit `5` of `ZMod 73` (`5 · 44 = 1`). -/
def H47_g : (ZMod 73)ˣ := ⟨5, 44, by decide, by decide⟩

theorem H47_g_val : ((H47_g : (ZMod 73)ˣ) : ZMod 73) = 5 := rfl

/-- `3 = 5^6` in `ZMod 73` (the index of `3` with respect to the generator `5` is `6`). -/
theorem H47_three_eq : (3 : ZMod 73) = (H47_g : ZMod 73) ^ 6 := by
  rw [H47_g_val]
  decide +kernel

/-- The primes dividing `72` are `2` and `3`. -/
theorem H47_primes_72 (q : ℕ) (hq : q.Prime) (hdvd : q ∣ 72) : q = 2 ∨ q = 3 := by
  have h : q ∣ 2 ^ 3 * 3 ^ 2 := by norm_num; exact hdvd
  rcases (Nat.Prime.dvd_mul hq).1 h with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 (hq.dvd_of_dvd_pow h))

/-- `5` is a primitive root modulo `73`. -/
theorem H47_g_gen : ∀ x : (ZMod 73)ˣ, x ∈ Subgroup.zpowers H47_g := by
  have hval : ∀ k : ℕ, ((H47_g ^ k : (ZMod 73)ˣ) : ZMod 73) = (5 : ZMod 73) ^ k := by
    intro k
    rw [Units.val_pow_eq_pow_val, H47_g_val]
  have hord : orderOf H47_g = 72 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · apply Units.ext
      rw [hval, Units.val_one]
      decide +kernel
    · intro q hq hdvd h
      have h' := congrArg Units.val h
      rw [hval, Units.val_one] at h'
      rcases H47_primes_72 q hq hdvd with rfl | rfl
      · revert h'
        decide +kernel
      · revert h'
        decide +kernel
  have : Fact (Nat.Prime 73) := ⟨H47_prime_73⟩
  have htop : Subgroup.zpowers H47_g = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hord, Nat.card_units, Nat.card_zmod]
  intro x
  rw [htop]
  exact Subgroup.mem_top x

/-- `(GaloisField 3 12)ˣ` contains a primitive `k`-th root of unity for each `k ∣ 3^12 - 1 = 531440`. -/
theorem H47_exists_prim (k m : ℕ) (hkm : k * m = 531440) :
    ∃ u : (GaloisField 3 12)ˣ, IsPrimitiveRoot u k := by
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (GaloisField 3 12)ˣ)
  have hcard : Nat.card (GaloisField 3 12)ˣ = 531440 := by
    rw [Nat.card_units, GaloisField.card 3 12 (by norm_num)]
    norm_num
  rw [hcard] at hγ
  have hprim : IsPrimitiveRoot γ 531440 := hγ ▸ IsPrimitiveRoot.orderOf γ
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hkm
  have h := hprim.pow_of_dvd hm0 ⟨k, by rw [← hkm, mul_comm]⟩
  rw [← hkm, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hm0)] at h
  exact ⟨γ ^ m, h⟩

theorem ex_n8_setting_nonempty_proved :
    ∃ (χ : MulChar (ZMod 73) (GaloisField 3 12)) (g : (ZMod 73)ˣ) (ϖ ζ : GaloisField 3 12)
      (_φ : GaloisField 3 4 →+* GaloisField 3 12),
      (∀ x : (ZMod 73)ˣ, x ∈ Subgroup.zpowers g) ∧ IsPrimitiveRoot (χ (g : ZMod 73)) 8 ∧ IsPrimitiveRoot ϖ 8 ∧
        χ 3 = ϖ ^ 2 ∧ IsPrimitiveRoot ζ 73 := by
  have : Fact (Nat.Prime 73) := ⟨H47_prime_73⟩
  obtain ⟨u8, hu8⟩ := H47_exists_prim 8 66430 (by norm_num)
  obtain ⟨u73, hu73⟩ := H47_exists_prim 73 7280 (by norm_num)
  have hcard : Fintype.card (ZMod 73)ˣ = 72 := by
    rw [Fintype.card_eq_nat_card, Nat.card_units, Nat.card_zmod]
  have hmem : u8 ∈ rootsOfUnity (Fintype.card (ZMod 73)ˣ) (GaloisField 3 12) := by
    rw [mem_rootsOfUnity, hcard]
    exact (hu8.pow_eq_one_iff_dvd 72).2 (by norm_num)
  set χ := MulChar.ofRootOfUnity hmem H47_g_gen with hχ
  have hχg : χ (H47_g : ZMod 73) = (u8 : GaloisField 3 12) := MulChar.ofRootOfUnity_spec hmem H47_g_gen
  have hprim8 : IsPrimitiveRoot (u8 : GaloisField 3 12) 8 := IsPrimitiveRoot.coe_units_iff.2 hu8
  have hfin : Module.finrank (ZMod 3) (GaloisField 3 4) ∣ Module.finrank (ZMod 3) (GaloisField 3 12) := by
    rw [GaloisField.finrank 3 (by norm_num : (4 : ℕ) ≠ 0), GaloisField.finrank 3 (by norm_num : (12 : ℕ) ≠ 0)]
    norm_num
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hfin
  refine ⟨χ, H47_g, (u8 : GaloisField 3 12) ^ 3, (u73 : GaloisField 3 12), φ.toRingHom, H47_g_gen, ?_, ?_, ?_,
    IsPrimitiveRoot.coe_units_iff.2 hu73⟩
  · rw [hχg]
    exact hprim8
  · exact hprim8.pow_of_coprime 3 (by norm_num)
  · rw [H47_three_eq, map_pow, hχg, ← pow_mul]

end Xia.Proofs

#print axioms Xia.Proofs.ex_n8_H_proved
#print axioms Xia.Proofs.ex_n8_plane_proved
#print axioms Xia.Proofs.ex_n8_setting_nonempty_proved
