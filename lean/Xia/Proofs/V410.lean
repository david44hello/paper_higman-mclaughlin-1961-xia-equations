/- Xia/Proofs/V410.lean — proofs of the rows cor_6_5_sign_chain, xia_lemma_3_5_four, xia_sub_nf_even and the
lemma behind fig2_n32 of Xia/Paper/Statements.lean.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
import Xia.Defs.Symmetry
import Xia.Defs.Fourier
import Xia.Proofs.Sec5
import Xia.Proofs.Sec22
import Xia.Proofs.Prop61

namespace Xia.Proofs

open Xia Finset

/-- Corollary 6.5's two equalities: `(-1)^{σ_r} = ((-1)^{n/2} p / r)` (Xia's Lemma 3.5) and `((-1)^{n/2} p / r) = (p / r)`
(as `4 ∣ n`). -/
theorem cor_6_5_sign_chain_proved (n a nodd r : ℕ) [NeZero n] [Fact r.Prime] (hn : n = 2 ^ a * nodd) (ha : 3 ≤ a)
    (hodd : Odd nodd) (hp : (pp n).Prime) (hr : ¬ r ∣ pp n * n) {M : Type*} [Field M] (χ : MulChar (ZMod (pp n)) M)
    (g : (ZMod (pp n))ˣ) (hg : ∀ x : (ZMod (pp n))ˣ, x ∈ Subgroup.zpowers g)
    (hχg : IsPrimitiveRoot (χ (g : ZMod (pp n))) n) (μ : M) (hμ : IsPrimitiveRoot μ n) (σr : ℤ)
    (hχr : χ (r : ZMod (pp n)) = μ ^ σr) :
    (-1 : ℤ) ^ σr.natAbs = legendreSym r ((-1) ^ (n / 2) * (pp n : ℤ)) ∧
      legendreSym r ((-1) ^ (n / 2) * (pp n : ℤ)) = legendreSym r (pp n : ℤ) := by
  refine ⟨xia_lemma_3_5 n a nodd r hn ha hodd hp hr χ g hg hχg μ hμ σr hχr μ σr hμ hχr, ?_⟩
  obtain ⟨k, hk⟩ := H19_four_dvd hn ha
  have he : Even (n / 2) := ⟨k, by omega⟩
  rw [he.neg_one_pow, one_mul]

/-- Xia's Lemma 3.5 for `q = p = n^2+n+1` prime and `4 ∣ n` (s6_primes.tex:169), with the second equality of
Corollary 6.5: `(-1)^{σ_r} = ((-1)^{n/2} p / r) = (p / r)`. Route as in `xia_lemma_3_5`: `χ(r)^{n/2} = (-1)^{σ_r}` and
`= (-1)^k = (r/p)` (`r = g^k`, `g` a non-square); `(r/p) = (p/r)` by quadratic reciprocity (`p ≡ 1 mod 4` as `4 ∣ n`);
`(-1)^{n/2} = 1`. -/
theorem xia_lemma_3_5_four_proved (n r : ℕ) [NeZero n] [Fact r.Prime] (h4 : 4 ∣ n) (hp : (pp n).Prime)
    (hr : ¬ r ∣ pp n * n) {M : Type*} [Field M] (χ : MulChar (ZMod (pp n)) M) (g : (ZMod (pp n))ˣ)
    (hg : ∀ x : (ZMod (pp n))ˣ, x ∈ Subgroup.zpowers g) (hχg : IsPrimitiveRoot (χ (g : ZMod (pp n))) n)
    (μ : M) (hμ : IsPrimitiveRoot μ n) (σr : ℤ) (hχr : χ (r : ZMod (pp n)) = μ ^ σr) :
    (-1 : ℤ) ^ σr.natAbs = legendreSym r ((-1) ^ (n / 2) * (pp n : ℤ)) ∧
      legendreSym r ((-1) ^ (n / 2) * (pp n : ℤ)) = legendreSym r (pp n : ℤ) := by
  have : Fact (pp n).Prime := ⟨hp⟩
  have hn0 : n ≠ 0 := NeZero.ne n
  obtain ⟨x, hx⟩ := h4
  have h2 : 2 ∣ n := ⟨2 * x, by omega⟩
  have hn2 : Even (n / 2) := ⟨x, by omega⟩
  have hp4 : pp n % 4 = 1 := by
    have : pp n = 4 * (4 * x ^ 2 + x) + 1 := by unfold pp; rw [hx]; ring
    omega
  have hr2 : r ≠ 2 := by
    rintro rfl
    exact hr (Dvd.dvd.mul_left h2 _)
  have hp2 : pp n ≠ 2 := by omega
  have hr0 : (r : ZMod (pp n)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq hp (Fact.out : r.Prime)).1 hd
    exact hr (this ▸ Dvd.dvd.mul_right (dvd_refl _) _)
  obtain ⟨k, hk⟩ := H17_exists_pow (pp n) g hg (r : ZMod (pp n)) hr0
  have hM : (-1 : M) ≠ 1 := by
    intro h
    have := H17_pow_half n hn0 h2 _ hχg
    rw [h] at this
    exact hχg.pow_ne_one_of_pos_of_lt (by omega) (by omega) this
  have hσ : χ (r : ZMod (pp n)) ^ (n / 2) = (-1 : M) ^ σr := by
    rw [hχr, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, H17_pow_half n hn0 h2 μ hμ]
  have hkM : χ (r : ZMod (pp n)) ^ (n / 2) = (-1 : M) ^ k := by
    rw [← hk, H17_chi_pow, ← pow_mul, mul_comm, pow_mul, H17_pow_half n hn0 h2 _ hχg]
  have hpar := H17_parity hM σr k (hσ.symm.trans hkM)
  have hleg : legendreSym (pp n) (r : ℤ) = (-1) ^ k := by
    unfold legendreSym
    rw [Int.cast_natCast, ← hk, H17_legendre_gen (pp n) hp2 g hg k]
  rw [hn2.neg_one_pow, one_mul]
  exact ⟨by rw [legendreSym.quadratic_reciprocity_one_mod_four hp4 hr2, hleg, hpar], rfl⟩

/-- Row xia_sub_nf_even (P10s_main.tex:133-134, s2_xia.tex:141): for EVERY even `n` with `n ≡ 2 (mod 3)` and every divisor `σ` of `n`, every solution of
Xia's system (1) with shift `σ` solves the norm-free system with shift `σ` (summing (L2) gives `R(n/2) = -n = 1`). -/
theorem xia_sub_nf_even_proved (n : ℕ) [NeZero n] (hev : Even n) (h2 : n % 3 = 2) (σ : ℕ) (_hσ : σ ∣ n) :
    XiaSet n σ ⊆ NFSet n σ := by
  intro y hy
  obtain ⟨h1, hL2, h3, h4⟩ := hy
  refine ⟨h1, h3, ?_, h4⟩
  have hn1 : ((n + 1 : ℕ) : GaloisField 3 (n / σ)) = 0 :=
    (CharP.cast_eq_zero_iff (GaloisField 3 (n / σ)) 3 _).mpr (Nat.dvd_of_mod_eq_zero (by omega))
  push_cast at hn1
  rw [H2_R_half hev y hL2, mul_neg_one]
  linear_combination -hn1

/-- `n = 32`: from Theorem 5.1(c)'s count (`|NF| = Φ · #fibres`, `#fibres = 4 fibreProd`) and Table 4 (`|NF| = 26240`,
`16 fibreProd = 1280`): every non-empty fibre has `82` points and there are `320` non-empty fibres. -/
theorem fig2_n32_of {L : Type*} [Field L] [Algebra (GaloisField 3 (32 / 2)) L] (ω : L)
    (hcount : (∀ y ∈ NFSet 32 2, Nat.card (fibre ω y) = fibreSize 32) ∧
      Nat.card (lowerData ω '' NFSet 32 2) = 4 * fibreProd 32 ∧
      Nat.card (NFSet 32 2) = fibreSize 32 * (4 * fibreProd 32))
    (hL3 : Nat.card (NFSet 32 2) = 26240 ∧ 16 * fibreProd 32 = 1280) :
    (∀ y ∈ NFSet 32 2, Nat.card (fibre ω y) = 82) ∧ Nat.card (lowerData ω '' NFSet 32 2) = 320 := by
  obtain ⟨h1, h2, h3⟩ := hcount
  obtain ⟨hN, hF⟩ := hL3
  have hfp : fibreProd 32 = 80 := by omega
  have hfs : fibreSize 32 = 82 := by
    rw [hN, hfp] at h3
    omega
  exact ⟨fun y hy => by rw [h1 y hy, hfs], by rw [h2, hfp]⟩

end Xia.Proofs

#print axioms Xia.Proofs.cor_6_5_sign_chain_proved
#print axioms Xia.Proofs.xia_lemma_3_5_four_proved
#print axioms Xia.Proofs.xia_sub_nf_even_proved
#print axioms Xia.Proofs.fig2_n32_of
