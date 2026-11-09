/- Xia/Proofs/BlocksMinimal.lean — proofs of the rows sec_5_blocks_minimal of Xia/Paper/Statements.lean.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
import Xia.Proofs.VBlocks

namespace Xia.Proofs

open Xia Finset

set_option linter.unusedSectionVars false

/-! # Blocks of the top layer: cover, disjointness, closure and minimality

The top layer `{k : Odd k.val}` splits into the unions `B.biUnion id` of the blocks `B ∈ blocks n`
(`blockOf O = {O, O^{-1}, -O, -O^{-1}}`). These unions cover the top layer, are pairwise disjoint, are
closed under `k ↦ 3k`, `k ↦ -k`, `k ↦ k + n/2`, and are the smallest non-empty sets with these closures. -/

section H44Blocks

variable {n : ℕ} [NeZero n]

theorem H44_even {a nodd : ℕ} (hn : n = 2 ^ a * nodd) (ha : 3 ≤ a) : Even n :=
  even_iff_two_dvd.mpr (dvd_trans (by norm_num) (H19_four_dvd hn ha))

/-- An element `x` of the union of a block `B` is odd, its orbit is a member of `B`, and `B` is the block of
its orbit. -/
theorem H44_rep_of_mem {a nodd : ℕ} (hn : n = 2 ^ a * nodd) (ha : 3 ≤ a) (h3 : ¬ 3 ∣ n)
    {B : Finset (Finset (ZMod n))} (hB : B ∈ blocks n) {x : ZMod n} (hx : x ∈ B.biUnion id) :
    Odd x.val ∧ orbit 3 x ∈ B ∧ B = blockOf (orbit 3 x) := by
  obtain ⟨O, hO, hxO⟩ := mem_biUnion.mp hx
  obtain ⟨hoddx, hOeq, hBeq⟩ := H29_rep hn ha h3 hB hO hxO
  refine ⟨hoddx, ?_, hBeq⟩
  rw [← hOeq]
  exact hO

/-- The unions of the blocks cover the top layer. -/
theorem H44_cover {a nodd : ℕ} (hn : n = 2 ^ a * nodd) (ha : 3 ≤ a) (h3 : ¬ 3 ∣ n) :
    (blocks n).biUnion (fun B => B.biUnion id) = topLayer n := by
  ext x
  simp only [topLayer, mem_filter, mem_univ, true_and]
  constructor
  · intro hx
    obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hx
    exact (H44_rep_of_mem hn ha h3 hB hxB).1
  · intro hoddx
    exact mem_biUnion.mpr ⟨_, H22_blockOf_mem_blocks hoddx,
      mem_biUnion.mpr ⟨_, H22_self_mem_blockOf _, H6_self_mem 3 x⟩⟩

/-- The unions of two distinct blocks are disjoint. -/
theorem H44_disj {a nodd : ℕ} (hn : n = 2 ^ a * nodd) (ha : 3 ≤ a) (h3 : ¬ 3 ∣ n)
    {B B' : Finset (Finset (ZMod n))} (hB : B ∈ blocks n) (hB' : B' ∈ blocks n) (hne : B ≠ B') :
    Disjoint (B.biUnion id) (B'.biUnion id) := by
  rw [disjoint_left]
  intro x hx hx'
  exact hne ((H44_rep_of_mem hn ha h3 hB hx).2.2.trans (H44_rep_of_mem hn ha h3 hB' hx').2.2.symm)

/-- The union of a block contains the orbit of each of its elements and is closed under `k ↦ -k` and
`k ↦ k + n/2`. -/
theorem H44_closed {a nodd : ℕ} (hn : n = 2 ^ a * nodd) (ha : 3 ≤ a) (h3 : ¬ 3 ∣ n)
    {B : Finset (Finset (ZMod n))} (hB : B ∈ blocks n) {k : ZMod n} (hk : k ∈ B.biUnion id) :
    orbit 3 k ⊆ B.biUnion id ∧ -k ∈ B.biUnion id ∧ k + half n ∈ B.biUnion id := by
  have hev := H44_even hn ha
  obtain ⟨-, hkB, hBeq⟩ := H44_rep_of_mem hn ha h3 hB hk
  refine ⟨subset_biUnion_of_mem id hkB, ?_, ?_⟩
  · rw [hBeq] at hk ⊢
    exact H29_U_neg hev hk
  · rw [hBeq] at hk ⊢
    exact H29_U_add_half hev hk

/-- Minimality: a non-empty subset of the union of a block that contains the orbit of each of its elements
and is closed under `k ↦ -k` and `k ↦ k + n/2` is the whole union. -/
theorem H44_minimal {a nodd : ℕ} (hn : n = 2 ^ a * nodd) (ha : 3 ≤ a) (h3 : ¬ 3 ∣ n)
    {B : Finset (Finset (ZMod n))} (hB : B ∈ blocks n) {X : Finset (ZMod n)} (hX : X.Nonempty)
    (hXU : X ⊆ B.biUnion id) (hcl : ∀ k ∈ X, orbit 3 k ⊆ X ∧ -k ∈ X ∧ k + half n ∈ X) :
    X = B.biUnion id := by
  have hev := H44_even hn ha
  obtain ⟨x, hxX⟩ := hX
  obtain ⟨-, -, hBeq⟩ := H44_rep_of_mem hn ha h3 hB (hXU hxX)
  rw [hBeq] at hXU ⊢
  refine Subset.antisymm hXU (fun y hy => ?_)
  have hnx : -x ∈ X := (hcl x hxX).2.1
  have hhx : x + half n ∈ X := (hcl x hxX).2.2
  have hnhx : -x + half n ∈ X := (hcl _ hnx).2.2
  rcases (H29_mem_U hev x y).mp hy with h | h | h | h
  · exact (hcl _ hxX).1 h
  · exact (hcl _ hnx).1 h
  · exact (hcl _ hhx).1 h
  · exact (hcl _ hnhx).1 h

end H44Blocks

/-- Coverage — P10s_main.tex:248-250: the orbits of `ξ ↦ ξ^3` on the top layer are grouped into blocks; the blocks
are the smallest unions of top orbits closed under `ξ ↦ ξ^{-1}` and `ξ ↦ -ξ` (exponent model). -/
theorem sec_5_blocks_minimal_proved (n a nodd : ℕ) [NeZero n] (hn : n = 2 ^ a * nodd) (ha : 3 ≤ a) (_hodd : Odd nodd)
    (h3 : ¬ 3 ∣ n) :
    (blocks n).biUnion (fun B => B.biUnion id) = topLayer n ∧
    (∀ B ∈ blocks n, ∀ B' ∈ blocks n, B ≠ B' → Disjoint (B.biUnion id) (B'.biUnion id)) ∧
    (∀ B ∈ blocks n, ∀ k ∈ B.biUnion id, orbit 3 k ⊆ B.biUnion id ∧ -k ∈ B.biUnion id ∧ k + half n ∈ B.biUnion id) ∧
    ∀ B ∈ blocks n, ∀ X : Finset (ZMod n), X.Nonempty → X ⊆ B.biUnion id →
      (∀ k ∈ X, orbit 3 k ⊆ X ∧ -k ∈ X ∧ k + half n ∈ X) → X = B.biUnion id := by
  refine ⟨H44_cover hn ha h3, fun B hB B' hB' hne => H44_disj hn ha h3 hB hB' hne,
    fun B hB k hk => H44_closed hn ha h3 hB hk, fun B hB X hX hXU hcl => H44_minimal hn ha h3 hB hX hXU hcl⟩

end Xia.Proofs

#print axioms Xia.Proofs.sec_5_blocks_minimal_proved
