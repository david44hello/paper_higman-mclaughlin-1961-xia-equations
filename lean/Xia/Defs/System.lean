/- Xia/Defs/System.lean — unified definitions for Xia's equations (matching RegistryChallenge.lean in order).
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib

@[expose] public section

namespace Xia

open Finset

/-! ### Definitions from `Xia/Defs/System.lean` -/

/-- `5` is prime (needed for `GaloisField 5 _`; Mathlib registers only 2 and 3). -/
instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

section Equations

variable {K : Type*} [CommRing K] {n : ℕ} [NeZero n]

/-- `(-1)^t` for `t ∈ ℤ/n`, computed on the representative `t.val ∈ {0,…,n-1}` (the paper's sums run over
`t = 0,…,n-1`; for even `n` this is the same as any other representative). -/
def sgn (t : ZMod n) : K := (-1) ^ t.val

/-- The index `n/2` in `ℤ/n` (the paper's `m = n/2`). -/
def half (n : ℕ) : ZMod n := ((n / 2 : ℕ) : ZMod n)

/-- Periodic autocorrelation `R(s) := ∑_t y_t y_{t+s}`, `s ∈ ℤ/n` (P10s_main.tex:122-123; s2_xia.tex:59). -/
def R (y : ZMod n → K) (s : ZMod n) : K := ∑ t, y t * y (t + s)

/-- `S := ∑_{t=0}^{n-1} (-1)^t y_t` (s2_xia.tex:62; s6_primes.tex:26). -/
def S (y : ZMod n → K) : K := ∑ t, sgn t * y t

/-- (L1) with shift `σ` and exponent `r`: `y_{s+σ} = y_s^r` for EVERY `s ∈ ℤ/n` (eq:xia12 (L1) for `r = 3`;
(L1_5) s6_primes.tex:23 with `σ = 1`; (L1_r) s6_primes.tex:128 with any integer `σ_r`). -/
def L1 (r : ℕ) (σ : ℤ) (y : ZMod n → K) : Prop := ∀ s : ZMod n, y (s + σ) = y s ^ r

/-- (L2) with constant `c`: `y_s y_{s+n/2} = c` for `s = 0,1,…,n/2-1` ONLY (eq:xia12 (L2), `c = -1`;
(L2_5)/(L2_r), `c = n^3`). -/
def L2 (c : K) (y : ZMod n → K) : Prop := ∀ s : ZMod n, s.val < n / 2 → y s * y (s + half n) = c

/-- (L3) with constant `c`: `∑_{t=0}^{n-1} y_t y_{s+t} = c` for `s = 0,1,…,n/2-1` ONLY (eq:xia12 (L3), `c = 0`;
(L3_5)/(L3_r), `c = n(1-p)`). Index range matters: for all `s` it would force `R(n/2) = c`. -/
def L3 (c : K) (y : ZMod n → K) : Prop := ∀ s : ZMod n, s.val < n / 2 → ∑ t, y t * y (s + t) = c

/-- (L4): `∑_{t=0}^{n-1} (-1)^t y_t y_{2s-t} = (y_s + y_{s+n/2}) ∑_{t=0}^{n-1} (-1)^t y_t` for `s = 0,1,…,n/2-1`
ONLY (eq:xia12 (L4); the factor multiplies the whole alternating sum, s2_xia.tex:14). -/
def L4 (y : ZMod n → K) : Prop :=
  ∀ s : ZMod n, s.val < n / 2 → ∑ t, sgn t * y t * y (2 * s - t) = (y s + y (s + half n)) * S y

/-- Xia's system (1) = eq:xia12 (P10s_main.tex:90) with shift `σ`: (L1) `y_{s+σ} = y_s^3`, (L2) `= -1`,
(L3) `= 0`, (L4). -/
def XiaEqs (σ : ℤ) (y : ZMod n → K) : Prop := L1 3 σ y ∧ L2 (-1) y ∧ L3 0 y ∧ L4 y

/-- Definition 2.3 (s2_xia.tex:64): the norm-free system with shift `σ` = (L1), (L3), `R(m) = 1`, (L4). -/
def NormFreeEqs (σ : ℤ) (y : ZMod n → K) : Prop := L1 3 σ y ∧ L3 0 y ∧ R y (half n) = 1 ∧ L4 y

/-- `p := n^2 + n + 1` (s2_xia.tex:8). -/
def pp (n : ℕ) : ℕ := n ^ 2 + n + 1

/-- Xia's system in characteristic `r` (s6_primes.tex:128; eq:xia125 for `r = 5`, `σ_r = 1`):
(L1_r) `y_{s+σ_r} = y_s^r`, (L2_r) `y_s y_{s+m} = n^3`, (L3_r) `∑_t y_t y_{s+t} = n(1-p)`, (L4_r) = (L4). -/
def RSysEqs (r : ℕ) (σr : ℤ) (y : ZMod n → K) : Prop :=
  L1 r σr y ∧ L2 ((n : K) ^ 3) y ∧ L3 ((n : K) * (1 - (pp n : K))) y ∧ L4 y

/-- The norm-free `r`-system (s6_primes.tex:45 for `r = 5`; :132 in general): (L1_r), (L3_r), `R(m) = n^4`, (L4_r). -/
def NFrEqs (r : ℕ) (σr : ℤ) (y : ZMod n → K) : Prop :=
  L1 r σr y ∧ L3 ((n : K) * (1 - (pp n : K))) y ∧ R y (half n) = (n : K) ^ 4 ∧ L4 y

end Equations

section Sets

variable (n : ℕ) [NeZero n]

/-- Solutions of Xia's system (1) with shift `σ` in `F_{3^{n/σ}}^n` (Thm 2.1, s2_xia.tex:11). -/
def XiaSet (σ : ℕ) : Set (ZMod n → GaloisField 3 (n / σ)) := {y | XiaEqs (σ : ℤ) y}

/-- Solutions of the norm-free system with shift `σ` in `F_{3^{n/σ}}^n` (Def 2.3). For `σ = 2` this is
`NF(n) ⊂ F^n`, `F = F_{3^{n/2}}` (s4_normfree.tex:7). -/
def NFSet (σ : ℕ) : Set (ZMod n → GaloisField 3 (n / σ)) := {y | NormFreeEqs (σ : ℤ) y}

/-- Solutions of eq:xia125 (s6_primes.tex:21) in `F_{5^n}^n`: Xia's `r = 5` system with `σ_5 = 1`. -/
def Xia5Set : Set (ZMod n → GaloisField 5 n) := {y | RSysEqs 5 1 y}

/-- Solutions of the norm-free `r = 5` system (s6_primes.tex:45) in `F_{5^n}^n`. -/
def NF5Set : Set (ZMod n → GaloisField 5 n) := {y | NFrEqs 5 1 y}

/-- Solutions of the norm-free `r`-system with any integer shift `σ_r` in `F_{r^{n/g}}^n`, `g = gcd(σ_r, n)`
(s6_primes.tex:132). -/
def NFrSet (r : ℕ) [Fact r.Prime] (σr : ℤ) : Set (ZMod n → GaloisField r (n / Int.gcd σr n)) :=
  {y | NFrEqs r σr y}

end Sets

section Norms

variable {K : Type*} [Monoid K]

/-- `N(x) := x^{1+3^{n/4}}`, the norm from `F_{3^{n/2}}` to `F_{3^{n/4}}` (P10s_main.tex:127; s2_xia.tex:53
`N(x) = x x̄`, `x̄ = x^Q`, `Q = 3^{m/2}`). -/
def Nm (n : ℕ) (x : K) : K := x ^ (1 + 3 ^ (n / 4))

/-- `N_5(x) := x^{1+5^{n/2}}` (s6_primes.tex:108). -/
def Nm5 (n : ℕ) (x : K) : K := x ^ (1 + 5 ^ (n / 2))

/-- `x̄ := x^Q`, `Q = 3^{n/4}` (s2_xia.tex:52; the involution of `F` over `k_0`). -/
def bar (n : ℕ) (x : K) : K := x ^ (3 ^ (n / 4))

end Norms

/-! ### Definitions from `Xia/Defs/Fourier.lean` -/

section DFT

variable {n : ℕ} [NeZero n] {L : Type*} [CommRing L]

/-- `ŷ(ξ) := ∑_{t ∈ ℤ/n} y_t ξ^t` at `ξ = ω^k` (P10s_main.tex:145; s2_xia.tex:75). -/
def dft (ω : L) (y : ZMod n → L) (k : ZMod n) : L := ∑ t, y t * (ω ^ k.val) ^ t.val

/-- `ŷ` of a sequence `y ∈ F^n`, computed in an extension `L ⊇ F` that contains `μ_n`. -/
def dftA {F : Type*} [CommRing F] [Algebra F L] (ω : L) (y : ZMod n → F) (k : ZMod n) : L :=
  dft ω (fun t => algebraMap F L (y t)) k

end DFT

section Laws

variable {n : ℕ} [NeZero n] {L : Type*} [Field L]

/-- (F1_σ) with exponent `r` (`ξ = ω^k`): `ŷ(ξ^r) = ξ^{rσ} ŷ(ξ)^r`. `r = 3, σ = 2` is (F1) of Prop 2.4
(s2_xia.tex:83); `r = 3` is (F1_σ) (s4_normfree.tex:155); general `r` is (F1_r) (s6_primes.tex:134). -/
def F1 (r : ℕ) (σ : ℤ) (ω : L) (h : ZMod n → L) : Prop :=
  ∀ k : ZMod n, h ((r : ZMod n) * k) = (ω ^ k.val) ^ ((r : ℤ) * σ) * h k ^ r

/-- (F3): `ŷ(ξ) ŷ(ξ^{-1}) = ξ^m` for all `ξ ∈ μ_n` (s2_xia.tex:84). -/
def F3 (ω : L) (h : ZMod n → L) : Prop := ∀ k : ZMod n, h k * h (-k) = (ω ^ k.val) ^ (n / 2)

/-- (F4): `ŷ(ξ) ŷ(-ξ) = ŷ(-1) ŷ(ξ^2)` for all `ξ ∈ μ_n` (s2_xia.tex:85; = (F4_r)). -/
def F4 (h : ZMod n → L) : Prop := ∀ k : ZMod n, h k * h (k + half n) = h (half n) * h (2 * k)

/-- (F3_r) with constant `κ`: `ŷ(ξ) ŷ(ξ^{-1}) = κ ξ^m` for `ξ ≠ 1`, and `ŷ(1)^2 = n^2` (s6_primes.tex:56, :134). -/
def F3r (κ : L) (ω : L) (h : ZMod n → L) : Prop :=
  (∀ k : ZMod n, k ≠ 0 → h k * h (-k) = κ * (ω ^ k.val) ^ (n / 2)) ∧ h 0 ^ 2 = (n : L) ^ 2

end Laws

section Orbits

variable {n : ℕ} [NeZero n]

open Classical in
/-- The orbit `{r^i k : i ∈ ℕ}` of `k ∈ ℤ/n` under `k ↦ rk` (exponent model of `ξ ↦ ξ^r`). -/
noncomputable def orbit (r : ℕ) (k : ZMod n) : Finset (ZMod n) :=
  univ.filter (fun j => ∃ i : ℕ, j = (r : ZMod n) ^ i * k)

variable (n) in
/-- The top layer `𝓛_a` (exponent model): `ξ = ω^k` has order divisible by `2^a` iff `k` is odd
(P10s_main.tex:143; s4_normfree.tex:11). -/
def topLayer : Finset (ZMod n) := univ.filter (fun k => Odd k.val)

variable (n) in
/-- The orbits of `ξ ↦ ξ^r` on the top layer. -/
noncomputable def topOrbits (r : ℕ) : Finset (Finset (ZMod n)) := (topLayer n).image (orbit r)

/-- `O^{-1}` (exponent model: negation). -/
def inv (O : Finset (ZMod n)) : Finset (ZMod n) := O.image Neg.neg

/-- `-O` (exponent model: add `n/2`). -/
def negO (O : Finset (ZMod n)) : Finset (ZMod n) := O.image (· + half n)

variable (n) in
/-- The index set `I` of pairs `{O, O^{-1}}` of top orbits (P10s_main.tex:143-144; s4_normfree.tex:15). -/
noncomputable def topPairs (r : ℕ) : Finset (Finset (Finset (ZMod n))) :=
  (topOrbits n r).image (fun O => {O, inv O})

/-- The common length `L_i` of a pair `{O, O^{-1}}`: half the size of `O ∪ O^{-1}` (equal to `|O|` once
`O ≠ O^{-1}` and `|O| = |O^{-1}|`, which Thm 4.1 states). -/
def pairLen (P : Finset (Finset (ZMod n))) : ℕ := (P.biUnion id).card / 2

variable (n) in
/-- `∏_{i ∈ I} (r^{L_i} - 1)` (Thm A, Thm 4.1, Thm 6.4). -/
noncomputable def pairProd (r : ℕ) : ℕ := ∏ P ∈ topPairs n r, (r ^ pairLen P - 1)

/-- Case A orbit (s5_twonorms.tex:20): `-O = O`. -/
def IsCaseA (O : Finset (ZMod n)) : Prop := negO O = O

/-- Case B orbit (s5_twonorms.tex:20): `-O = O^{-1}`. -/
def IsCaseB (O : Finset (ZMod n)) : Prop := negO O = inv O

/-- The block of an orbit: `{O, O^{-1}}` in cases A and B, `{O, O^{-1}, -O, -O^{-1}}` in case C (as a set of orbits,
the same formula covers all three cases). -/
def blockOf (O : Finset (ZMod n)) : Finset (Finset (ZMod n)) := {O, inv O, negO O, negO (inv O)}

variable (n) in
/-- All blocks of the top orbits for `r = 3` (s5_twonorms.tex:21). -/
noncomputable def blocks : Finset (Finset (Finset (ZMod n))) := (topOrbits n 3).image blockOf

/-- Orbit length `L` of a block: size of its union divided by its number of orbits. -/
def blockLen (B : Finset (Finset (ZMod n))) : ℕ := (B.biUnion id).card / B.card

open Classical in
variable (n) in
/-- The blocks of case A (`𝒜`), of case B (`ℬ`), of case C (`𝒞`). -/
noncomputable def blocksA : Finset (Finset (Finset (ZMod n))) := (blocks n).filter (fun B => ∃ O ∈ B, IsCaseA O)

open Classical in
variable (n) in
noncomputable def blocksB : Finset (Finset (Finset (ZMod n))) := (blocks n).filter (fun B => ∃ O ∈ B, IsCaseB O)

open Classical in
variable (n) in
noncomputable def blocksC : Finset (Finset (Finset (ZMod n))) :=
  (blocks n).filter (fun B => ∀ O ∈ B, ¬ IsCaseA O ∧ ¬ IsCaseB O)

/-- `q_O := 3^{L/2}` for a block of case A or B (s5_twonorms.tex:22). -/
def qO (B : Finset (Finset (ZMod n))) : ℕ := 3 ^ (blockLen B / 2)

variable (n) in
/-- Size `Φ` of a non-empty fibre (Thm 5.1(c)): `∏_𝒜 (q_O+1) ∏_ℬ (q_O-1) ∏_𝒞 (3^L-1)`. -/
noncomputable def fibreSize : ℕ :=
  (∏ B ∈ blocksA n, (qO B + 1)) * (∏ B ∈ blocksB n, (qO B - 1)) * (∏ B ∈ blocksC n, (3 ^ blockLen B - 1))

variable (n) in
/-- `∏_𝒜 (q_O-1) ∏_ℬ (q_O+1) ∏_𝒞 (3^L-1)`: the number of non-empty fibres is 4 times it (Thm 5.1(c)), the bound of
Cor 5.2 is 16 times it. -/
noncomputable def fibreProd : ℕ :=
  (∏ B ∈ blocksA n, (qO B - 1)) * (∏ B ∈ blocksB n, (qO B + 1)) * (∏ B ∈ blocksC n, (3 ^ blockLen B - 1))

end Orbits

/-! ### Definitions from `Xia/Defs/Decoupling.lean` -/

section Decoupling

variable (n : ℕ) {F : Type*} [Field F]

/-- `Q := 3^{m/2} = 3^{n/4}` (s2_xia.tex:52). -/
def QQ : ℕ := 3 ^ (n / 4)

/-- `q := 3^{m/4} = 3^{n/8}` (s3_pow2.tex:85). -/
def qq : ℕ := 3 ^ (n / 8)

/-- `ι := ξ_0^{n/4}` (s3_pow2.tex:85). -/
def iota (ξ0 : F) : F := ξ0 ^ (n / 4)

/-- `V := {x ∈ F : x^Q = -x}` (s3_pow2.tex:85). -/
def Vsp : Set F := {x | x ^ QQ n = -x}

/-- `T(x) := ι x^q` (Thm 3.4(a), s3_pow2.tex:106). -/
def Tmap (ξ0 x : F) : F := iota n ξ0 * x ^ qq n

/-- `V_+ := {x ∈ V : T x = x}` (Thm 3.4(a)). -/
def Vplus (ξ0 : F) : Set F := {x | x ∈ Vsp n ∧ Tmap n ξ0 x = x}

/-- `V_- := {x ∈ V : T x = -x}` (Thm 3.4(a)). -/
def Vminus (ξ0 : F) : Set F := {x | x ∈ Vsp n ∧ Tmap n ξ0 x = -x}

/-- `Λ_ν(x) := ∑_{k=0}^{m/4-1} (ξ_0^{2k3^k} - ξ_0^{-2k3^k} (ιν)^{-3^k}) x^{3^k}` (s3_pow2.tex:99; `m/4 = n/8`). -/
def Lam (ξ0 ν x : F) : F :=
  ∑ k ∈ range (n / 8),
    (ξ0 ^ ((2 * k * 3 ^ k : ℕ) : ℤ) - ξ0 ^ (-((2 * k * 3 ^ k : ℕ) : ℤ)) * (iota n ξ0 * ν) ^ (-((3 ^ k : ℕ) : ℤ)))
      * x ^ (3 ^ k)

/-- `Λ'_ν(x) := ∑_{k=0}^{m/4-1} (ξ_0^{(2k-1)3^k} + ξ_0^{-(2k-1)3^k} (ιν)^{-3^k}) x^{3^k}` (s3_pow2.tex:100). -/
def Lam' (ξ0 ν x : F) : F :=
  ∑ k ∈ range (n / 8),
    (ξ0 ^ ((2 * (k : ℤ) - 1) * 3 ^ k) + ξ0 ^ (-((2 * (k : ℤ) - 1) * 3 ^ k)) * (iota n ξ0 * ν) ^ (-((3 ^ k : ℕ) : ℤ)))
      * x ^ (3 ^ k)

/-- `x^+ := (x + x̄)/2` (Remark 2.6; s3_pow2.tex:94: `y_j^± = (y_j ± \overline{y_j})/2`). -/
noncomputable def yPlus (x : F) : F := (x + bar n x) / 2

/-- `x^- := (x - x̄)/2`. -/
noncomputable def yMinus (x : F) : F := (x - bar n x) / 2

/-- The parameter map of Theorem 3.1: `y ↦ (ŷ(ξ_0), S, ŷ(1))` (`ξ_0 = ω^1`, `1 = ω^0`). -/
def paramMap [NeZero n] (ξ0 : F) (y : ZMod n → F) : F × F × F := (dft ξ0 y 1, S y, dft ξ0 y 0)

end Decoupling

/-! ### Definitions from `Xia/Defs/Symmetry.lean` -/

section Symmetry

variable {n : ℕ} [NeZero n] {K : Type*}

/-- The substitution `y^{(u)}_t := y_{ut}`, `u := 1 + n/2` (P10s_main.tex:182; s5_twonorms.tex:10). -/
def ySubst (y : ZMod n → K) : ZMod n → K := fun t => y ((1 + half n) * t)

/-- The translation `y_t ↦ y_{t+c}` (Remark 3.3 with `c = 1`; `c = n/2` gives `ȳ` on the norm-free system). -/
def yTrans (c : ZMod n) (y : ZMod n → K) : ZMod n → K := fun t => y (t + c)

/-- A fibre (Theorem B, P10s_main.tex:183-184; s5_twonorms.tex:74): the solutions of the norm-free system whose `ŷ` has
the same values as `ŷ` of `y` on the lower layers `μ_{n/2}` (exponent model: even `k`). -/
noncomputable def fibre {L : Type*} [Field L] [Algebra (GaloisField 3 (n / 2)) L] (ω : L) (y : ZMod n → GaloisField 3 (n / 2)) :
    Set (ZMod n → GaloisField 3 (n / 2)) :=
  {y' | y' ∈ NFSet n 2 ∧ ∀ k : ZMod n, Even k.val → dftA ω y' k = dftA ω y k}

/-- `ŷ` restricted to the lower layers `μ_{n/2}` (even `k`): the label of a fibre. -/
noncomputable def lowerData {L : Type*} [Field L] [Algebra (GaloisField 3 (n / 2)) L] (ω : L) (y : ZMod n → GaloisField 3 (n / 2)) :
    {k : ZMod n // Even k.val} → L :=
  fun k => dftA ω y k.1

variable (n) in
/-- `κ := n^2 p` in a ring (s6_primes.tex:47, :133). -/
def kappa (K : Type*) [CommRing K] : K := (n : K) ^ 2 * (pp n : K)

end Symmetry

/-! ### Definitions from `Xia/Defs/BlockSpace.lean` -/

section BlockSpace

variable {n : ℕ} [NeZero n] {L : Type*} [Field L]

/-- The `ν`-data of a function on `ℤ/n`: `k ↦ h(k) h(k+m)` (`= ŷ(ρ)ŷ(-ρ)` at `ρ = ω^k`; s5_twonorms.tex:26-31). -/
def nuData (h : ZMod n → L) (k : ZMod n) : L := h k * h (k + half n)

/-- The top data of a sequence: its transform on the top layer (odd `k`), `0` on the lower layers. -/
noncomputable def topOf {F : Type*} [CommRing F] [Algebra F L] (ω : L) (y : ZMod n → F) : ZMod n → L :=
  fun k => if Odd k.val then dftA ω y k else 0

/-- `V` of the fibre with `ν`-data `ν` (s5_twonorms.tex:32 and :170-173): the formal top functions. -/
def Vfib (ω : L) (ν : ZMod n → L) : Set (ZMod n → L) :=
  {h | (∀ k : ZMod n, Even k.val → h k = 0) ∧
    (∀ k : ZMod n, Odd k.val → h (3 * k) = (ω ^ k.val) ^ 6 * h k ^ 3) ∧
    ∀ k : ZMod n, Odd k.val → h (-k) * ν k = -h (k + half n)}

/-- `T`: the substitution `y ↦ y^{(u)}` on formal top functions, `top_{Tv}(ξ) = top_v(-ξ)` ((P2), s5_twonorms.tex:186). -/
def Tsh (h : ZMod n → L) : ZMod n → L := fun k => h (k + half n)

/-- The `+1` and `-1` eigenspaces `V_±` of `T` on `Vfib` (Thm 5.1(d)). -/
def VfibPlus (ω : L) (ν : ZMod n → L) : Set (ZMod n → L) := {h | h ∈ Vfib ω ν ∧ Tsh h = h}

def VfibMinus (ω : L) (ν : ZMod n → L) : Set (ZMod n → L) := {h | h ∈ Vfib ω ν ∧ Tsh h = -h}

/-- `𝒴_s(v) := y^-_s(v) = n^{-1} ∑_{ξ ∈ 𝓛_a} top_v(ξ) ξ^{-s}` (s5_twonorms.tex:180-182); `𝒴_0`, `𝒴_1` are `s = 0, 1`.
(`h` vanishes off the top layer on `Vfib`, so the sum over all `k` is the sum over `𝓛_a`.) -/
def Ycoef (ω : L) (s : ℕ) (h : ZMod n → L) : L := (n : L)⁻¹ * ∑ k : ZMod n, h k * ((ω ^ k.val)⁻¹) ^ s

/-- The block subspace of `Vfib` for a block `B` (functions supported on the orbits of `B`). -/
def VfibBlock (ω : L) (ν : ZMod n → L) (B : Finset (Finset (ZMod n))) : Set (ZMod n → L) :=
  {h | h ∈ Vfib ω ν ∧ ∀ k : ZMod n, k ∉ B.biUnion id → h k = 0}

/-- Restriction of `h` to the orbits of a block (zero elsewhere). -/
noncomputable def restrictBlock (B : Finset (Finset (ZMod n))) (h : ZMod n → L) : ZMod n → L :=
  fun k => if k ∈ B.biUnion id then h k else 0

end BlockSpace

/-! ### Definitions from `Xia/Defs/DiffSet.lean` -/

section DiffSet

variable (p : ℕ)

/-- `H_{q,m} := {a^m : a ∈ F_q^×}`, the non-zero `m`-th powers (Xia v7 p. 2; `H_{v,n}` in Prop 1.2). -/
def Hpow (m : ℕ) : Set (ZMod p) := {a | ∃ b : ZMod p, b ≠ 0 ∧ a = b ^ m}

/-- `D` is a `(|G|, k, λ)`-difference set in `F_p^+` (Xia v7 p. 2: `|D| = k` and every non-identity `a` is `a_s - a_t`
for exactly `λ` ordered pairs `(a_s, a_t) ∈ D × D`). -/
def IsDiffSet (D : Set (ZMod p)) (k lam : ℕ) : Prop :=
  D.ncard = k ∧ ∀ d : ZMod p, d ≠ 0 → Nat.card {pr : ZMod p × ZMod p // pr.1 ∈ D ∧ pr.2 ∈ D ∧ pr.1 - pr.2 = d} = lam

end DiffSet

end Xia
