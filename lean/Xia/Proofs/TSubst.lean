/- Xia/Proofs/TSubst.lean — proofs of the rows sec_3_3_T_subst of Xia/Paper/Statements.lean.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
import Xia.Defs.Symmetry
import Xia.Proofs.Combinatorics
import Xia.Proofs.Thm34bc

namespace Xia.Proofs

open Xia Finset

/-- (eq:qmodn) `3^{n/8} = 1 + n/2` in `ℤ/n` for `n = 2^e`, `e ≥ 4`. -/
theorem H45_three_pow_eighth (n e : ℕ) [NeZero n] (hne : n = 2 ^ e) (he : 4 ≤ e) :
    (3 : ZMod n) ^ (n / 8) = 1 + half n := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 4 := ⟨e - 4, by omega⟩
  have hdivs := H8_divs (k + 1) n hne
  have hn2 : n / 2 = 2 ^ (k + 3) := hdivs.1
  have hn8 : n / 8 = 2 ^ (k + 1) := hdivs.2.2
  obtain ⟨m, hm⟩ := H8_three_pow k
  have hnat : 3 ^ (n / 8) = 1 + n / 2 + n * m := by
    rw [hn8, hm, hn2, hne]; ring
  have hcast : ((3 ^ (n / 8) : ℕ) : ZMod n) = 1 + half n := by
    rw [hnat, Nat.cast_add, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, Nat.cast_one]
    rfl
  rw [← hcast, Nat.cast_pow, Nat.cast_ofNat]

/-- `4 ∣ n` for `n = 2^e`, `e ≥ 2`. -/
theorem H45_four_dvd (n e : ℕ) (hne : n = 2 ^ e) (he : 2 ≤ e) : 4 ∣ n := by
  rw [hne, show (4 : ℕ) = 2 ^ 2 by norm_num]
  exact Nat.pow_dvd_pow 2 he

theorem sec_3_3_T_subst_proved (n e : ℕ) [NeZero n] (hne : n = 2 ^ e) (he : 4 ≤ e) (ξ0 : GaloisField 3 (n / 2))
    (hξ0 : IsPrimitiveRoot ξ0 n) (y : ZMod n → GaloisField 3 (n / 2)) (hy : y ∈ NFSet n 2) :
    dft ξ0 (ySubst y) 1 = Tmap n ξ0 (dft ξ0 y 1) := by
  obtain ⟨-, -, -, -, hιq, -, -, -, -, h8, -⟩ := H8_setup n e hne he ξ0 hξ0
  have h4 : 4 ∣ n := H45_four_dvd n e hne (by omega)
  have h2 : 2 ∣ n := dvd_trans (by norm_num) h4
  have hω1 : ξ0 ^ n = 1 := hξ0.pow_eq_one
  -- (1) the substitution: `ŷ^{(u)}(ξ_0) = ŷ(ξ_0^{1+n/2})`
  have hsub : dft ξ0 (ySubst y) 1 = dft ξ0 y ((1 + half n) * 1) := by
    unfold ySubst
    exact H6_dft_subst h2 h4 hω1 y 1
  -- (2) (F1) iterated `n/8` times at `ξ_0`
  have hF1 : ∀ k : ZMod n, dft ξ0 y (3 * k) = (ξ0 ^ k.val) ^ 6 * dft ξ0 y k ^ 3 := H13_F1 hω1 y hy.1
  have hit := H4_F1_iter hω1 hF1 (n / 8) 1
  -- (3) `3^{n/8} = 1 + n/2` and `ι^q = ι`
  rw [mul_one, H4_pow_one_val hω1, H45_three_pow_eighth n e hne he, h8, pow_mul] at hit
  have hιq' : (ξ0 ^ (n / 4)) ^ (3 ^ (n / 8)) = ξ0 ^ (n / 4) := hιq
  rw [hιq'] at hit
  rw [hsub, mul_one, hit]
  rfl

#print axioms sec_3_3_T_subst_proved

end Xia.Proofs
