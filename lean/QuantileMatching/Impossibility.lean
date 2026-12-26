/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.

Resolution of Open Problem 2 of Caragiannis, Frank & Roy (arXiv:2502.13772v2):
  1. Master 3-profile impossibility lemma over an arbitrary linearly ordered field `K`.
  2. Headline Theorem 1: Impossibility for EVERY identical quantile `h ∈ [1/4, 1/3)`.
  3. Headline Theorem 2: Impossibility on the 4D heterogeneous region
     `h_A ≥ 1/2, h_D ≥ 1/2, h_A + h_B + h_C < 1, h_D + h_B + h_C < 1`
     for the fixed equal-mixture endowment `1/2 (b,a,c,d) + 1/2 (d,c,b,a)`.
  4. Explicit corollaries at `h = (4/7, 1/7, 1/7, 4/7)` and `h = (1/2, 0, 0, 1/2)`.
  5. Direct refutation of Open Problem 2 (`open_problem_2_negative`).
-/
import QuantileMatching.Model

namespace QuantileMatching

open LOF

/-! ### Explicit Strict Preferences and the Three Profiles `(P0, PB, PC)` -/

/-- Helper to construct a strict preference from the 4 items in best-to-worst order. -/
def mkPref (r0 r1 r2 r3 : Fin 4) (hinj : ∀ x y : Item,
    (match x.val with | 0 => r0 | 1 => r1 | 2 => r2 | _ => r3) =
    (match y.val with | 0 => r0 | 1 => r1 | 2 => r2 | _ => r3) → x = y) : StrictPref :=
  ⟨fun x => match x.val with | 0 => r0 | 1 => r1 | 2 => r2 | _ => r3, hinj⟩

/-- `A`: `b ≻ c ≻ d ≻ a` (ranks: `a→3, b→0, c→1, d→2`). -/
def prefA : StrictPref :=
  mkPref 3 0 1 2 (by intro x y h; rcases fin4_eq_or x with rfl | rfl | rfl | rfl <;> rcases fin4_eq_or y with rfl | rfl | rfl | rfl <;> simp_all)

/-- `B`: `c ≻ d ≻ a ≻ b` (ranks: `a→2, b→3, c→0, d→1`). -/
def prefB : StrictPref :=
  mkPref 2 3 0 1 (by intro x y h; rcases fin4_eq_or x with rfl | rfl | rfl | rfl <;> rcases fin4_eq_or y with rfl | rfl | rfl | rfl <;> simp_all)

/-- `C`: `a ≻ c ≻ d ≻ b` (ranks: `a→0, b→3, c→1, d→2`). -/
def prefC : StrictPref :=
  mkPref 0 3 1 2 (by intro x y h; rcases fin4_eq_or x with rfl | rfl | rfl | rfl <;> rcases fin4_eq_or y with rfl | rfl | rfl | rfl <;> simp_all)

/-- `D`: `a ≻ d ≻ b ≻ c` (ranks: `a→0, b→2, c→3, d→1`). -/
def prefD : StrictPref :=
  mkPref 0 2 3 1 (by intro x y h; rcases fin4_eq_or x with rfl | rfl | rfl | rfl <;> rcases fin4_eq_or y with rfl | rfl | rfl | rfl <;> simp_all)

/-- Misreport `B'`: `c ≻ a ≻ d ≻ b` (ranks: `a→1, b→3, c→0, d→2`). -/
def prefB' : StrictPref :=
  mkPref 1 3 0 2 (by intro x y h; rcases fin4_eq_or x with rfl | rfl | rfl | rfl <;> rcases fin4_eq_or y with rfl | rfl | rfl | rfl <;> simp_all)

/-- Misreport `C'`: `c ≻ b ≻ d ≻ a` (ranks: `a→3, b→1, c→0, d→2`). -/
def prefC' : StrictPref :=
  mkPref 3 1 0 2 (by intro x y h; rcases fin4_eq_or x with rfl | rfl | rfl | rfl <;> rcases fin4_eq_or y with rfl | rfl | rfl | rfl <;> simp_all)

/-- Truthful preference profile `P0 = (A, B, C, D)`. -/
def profileP0 : Profile := fun i =>
  match i.val with
  | 0 => prefA
  | 1 => prefB
  | 2 => prefC
  | _ => prefD

/-- `B`-deviation profile `PB = (A, B', C, D)`. -/
def profilePB : Profile := updateProfile profileP0 agentB prefB'

/-- `C`-deviation profile `PC = (A, B, C', D)`. -/
def profilePC : Profile := updateProfile profileP0 agentC prefC'

/-- Deterministic comparator matching `m1 = (b, c, d, a)`. -/
def matchM1 : Agent → Item := fun i =>
  match i.val with
  | 0 => itemB
  | 1 => itemC
  | 2 => itemD
  | _ => itemA

/-- Deterministic comparator matching `m2 = (b, d, c, a)`. -/
def matchM2 : Agent → Item := fun i =>
  match i.val with
  | 0 => itemB
  | 1 => itemD
  | 2 => itemC
  | _ => itemA

theorem matchM1_bijective : IsBijective matchM1 := by
  constructor
  · intro x y h; rcases fin4_eq_or x with rfl | rfl | rfl | rfl <;> rcases fin4_eq_or y with rfl | rfl | rfl | rfl <;> simp_all [matchM1, itemA, itemB, itemC, itemD]
  · intro g; rcases fin4_eq_or g with rfl | rfl | rfl | rfl
    · exact ⟨agentD, rfl⟩
    · exact ⟨agentA, rfl⟩
    · exact ⟨agentB, rfl⟩
    · exact ⟨agentC, rfl⟩

theorem matchM2_bijective : IsBijective matchM2 := by
  constructor
  · intro x y h; rcases fin4_eq_or x with rfl | rfl | rfl | rfl <;> rcases fin4_eq_or y with rfl | rfl | rfl | rfl <;> simp_all [matchM2, itemA, itemB, itemC, itemD]
  · intro g; rcases fin4_eq_or g with rfl | rfl | rfl | rfl
    · exact ⟨agentD, rfl⟩
    · exact ⟨agentA, rfl⟩
    · exact ⟨agentC, rfl⟩
    · exact ⟨agentB, rfl⟩

section FieldAlgebra

variable {K : Type} [LinearOrderedField K]

/-- Column-pair capacity bound: in any doubly stochastic lottery `x`,
    `x_{B,c} + x_{B,a} + x_{C,a} + x_{C,c} + x_{D,a} ≤ 2`. -/
theorem cap_ac_bound {x : Agent → Item → K} (hx : IsLottery x) :
    x agentD itemA + (x agentB itemC + x agentB itemA) + (x agentC itemA + x agentC itemC) ≤ ofNat 2 := by
  have hcolA : x agentA itemA + x agentB itemA + x agentC itemA + x agentD itemA = 1 := hx.2.2 itemA
  have hcolC : x agentA itemC + x agentB itemC + x agentC itemC + x agentD itemC = 1 := hx.2.2 itemC
  have hnnAa : (0 : K) ≤ x agentA itemA := hx.1 agentA itemA
  have hnnAc : (0 : K) ≤ x agentA itemC := hx.1 agentA itemC
  have hnnDc : (0 : K) ≤ x agentD itemC := hx.1 agentD itemC
  have hleA : x agentB itemA + x agentC itemA + x agentD itemA ≤ 1 := by
    rw [← hcolA]
    have h1 := le_add_of_nonneg_left (b := x agentB itemA + x agentC itemA + x agentD itemA) hnnAa
    simpa only [LinearOrderedField.add_assoc] using h1
  have hleC : x agentB itemC + x agentC itemC ≤ 1 := by
    rw [← hcolC]
    have h1 := le_add_of_nonneg_left (b := x agentB itemC + x agentC itemC) hnnAc
    have h2 := le_add_of_nonneg_right (a := x agentA itemC + (x agentB itemC + x agentC itemC)) hnnDc
    have h3 := LinearOrderedField.le_trans h1 h2
    simpa only [LinearOrderedField.add_assoc] using h3
  have hsum := add_le_add hleA hleC
  rw [← ofNat_2] at hsum
  have heq :
      x agentD itemA + (x agentB itemC + x agentB itemA) + (x agentC itemA + x agentC itemC) =
      (x agentB itemA + x agentC itemA + x agentD itemA) + (x agentB itemC + x agentC itemC) := by
    simp only [LinearOrderedField.add_assoc]
    rw [LinearOrderedField.add_comm (x agentD itemA) (x agentB itemC + (x agentB itemA + (x agentC itemA + x agentC itemC)))]
    simp only [LinearOrderedField.add_assoc]
    rw [LinearOrderedField.add_comm (x agentB itemC) (x agentB itemA + (x agentC itemA + (x agentC itemC + x agentD itemA)))]
    simp only [LinearOrderedField.add_assoc]
    rw [LinearOrderedField.add_comm (x agentC itemC) (x agentD itemA + x agentB itemC)]
    simp only [LinearOrderedField.add_assoc]

  rwa [heq]

/-- Column-pair capacity bound on `{a, c}` without `x_{B,a}`:
    `x_{D,a} + x_{B,c} + (x_{C,a} + x_{C,c}) ≤ 2`. -/
theorem cap_ac_tight_bound {x : Agent → Item → K} (hx : IsLottery x) :
    x agentD itemA + x agentB itemC + (x agentC itemA + x agentC itemC) ≤ ofNat 2 := by
  have h := cap_ac_bound hx
  have hba : (0 : K) ≤ x agentB itemA := hx.1 agentB itemA
  have hle1 : x agentB itemC ≤ x agentB itemC + x agentB itemA := le_add_of_nonneg_right hba
  have hle2 := add_le_add_right (LinearOrderedField.add_le_add_left hle1 (x agentD itemA))
                (x agentC itemA + x agentC itemC)
  exact LinearOrderedField.le_trans hle2 h

/-- Column-pair capacity bound on `{b, c}`:
    `x_{A,b} + x_{B,c} + (x_{C,c} + x_{C,b}) ≤ 2`. -/
theorem cap_bc_bound {x : Agent → Item → K} (hx : IsLottery x) :
    x agentA itemB + x agentB itemC + (x agentC itemC + x agentC itemB) ≤ ofNat 2 := by
  have hcolB : x agentA itemB + x agentB itemB + x agentC itemB + x agentD itemB = 1 := hx.2.2 itemB
  have hcolC : x agentA itemC + x agentB itemC + x agentC itemC + x agentD itemC = 1 := hx.2.2 itemC
  have hleB : x agentA itemB + x agentC itemB ≤ 1 := by
    rw [← hcolB]
    have h1 := LinearOrderedField.add_le_add_left (le_add_of_nonneg_left (b := x agentC itemB) (hx.1 agentB itemB)) (x agentA itemB)
    have h2 := le_add_of_nonneg_right (a := x agentA itemB + x agentB itemB + x agentC itemB) (hx.1 agentD itemB)
    have h3 : x agentA itemB + x agentC itemB ≤ x agentA itemB + x agentB itemB + x agentC itemB := by
      simpa only [LinearOrderedField.add_assoc] using h1
    exact LinearOrderedField.le_trans h3 h2
  have hleC : x agentB itemC + x agentC itemC ≤ 1 := by
    rw [← hcolC]
    have h1 := le_add_of_nonneg_left (b := x agentB itemC + x agentC itemC) (hx.1 agentA itemC)
    have h2 := le_add_of_nonneg_right (a := x agentA itemC + (x agentB itemC + x agentC itemC)) (hx.1 agentD itemC)
    have h3 := LinearOrderedField.le_trans h1 h2
    simpa only [LinearOrderedField.add_assoc] using h3
  have hsum := add_le_add hleB hleC
  rw [← ofNat_2] at hsum
  have heq :
      x agentA itemB + x agentB itemC + (x agentC itemC + x agentC itemB) =
      (x agentA itemB + x agentC itemB) + (x agentB itemC + x agentC itemC) := by
    simp only [LinearOrderedField.add_assoc]
    rw [LinearOrderedField.add_comm (x agentB itemC) (x agentC itemC + x agentC itemB)]
    simp only [LinearOrderedField.add_assoc]
    rw [LinearOrderedField.add_comm (x agentC itemC) (x agentC itemB + x agentB itemC)]
    simp only [LinearOrderedField.add_assoc]
  rwa [heq]

/-- Helper: `h1 + h2 + h3 < 1` implies `2 < (1 - h1) + (1 - h2) + (1 - h3)`. -/
theorem two_lt_sum_one_sub {h1 h2 h3 : K} (hlt : h1 + h2 + h3 < 1) :
    ofNat 2 < (1 - h1) + (1 - h2) + (1 - h3) := by
  have heq : ((1 - h1) + (1 - h2) + (1 - h3)) + (h1 + h2 + h3) = ofNat 3 := by
    rw [ofNat_3]
    calc ((1 - h1) + (1 - h2) + (1 - h3)) + (h1 + h2 + h3)
        = ((1 - h1) + h1) + ((1 - h2) + h2) + ((1 - h3) + h3) := by
            simp only [LinearOrderedField.add_assoc]
            rw [LinearOrderedField.add_comm (1 - h2) ((1 - h3) + (h1 + (h2 + h3)))]
            simp only [LinearOrderedField.add_assoc]
            rw [LinearOrderedField.add_comm (1 - h3) (h1 + (h2 + (h3 + (1 - h2))))]
            simp only [LinearOrderedField.add_assoc]
            rw [LinearOrderedField.add_comm h2 (h3 + ((1 - h2) + (1 - h3)))]
            simp only [LinearOrderedField.add_assoc]
            rw [LinearOrderedField.add_comm h3 ((1 - h2) + ((1 - h3) + h2))]
            simp only [LinearOrderedField.add_assoc]
            rw [LinearOrderedField.add_comm (1 - h3) (h2 + h3)]
            simp only [LinearOrderedField.add_assoc]
            rw [LinearOrderedField.add_comm h3 (1 - h3)]
      _ = 1 + 1 + 1 := by rw [sub_add_cancel, sub_add_cancel, sub_add_cancel]
  have hadd := add_lt_add_left hlt (ofNat 2)
  have h21 : ofNat 2 + (1 : K) = ofNat 3 := rfl
  rw [h21, ← heq] at hadd
  have hsub := add_lt_add_right hadd (-(h1 + h2 + h3))
  have hl : ofNat 2 + (h1 + h2 + h3) + -(h1 + h2 + h3) = ofNat 2 := by
    rw [LinearOrderedField.add_assoc (ofNat 2), LinearOrderedField.add_neg_cancel, add_zero]
  have hr : ((1 - h1) + (1 - h2) + (1 - h3)) + (h1 + h2 + h3) + -(h1 + h2 + h3) =
            (1 - h1) + (1 - h2) + (1 - h3) := by
    rw [LinearOrderedField.add_assoc ((1 - h1) + (1 - h2) + (1 - h3)),
        LinearOrderedField.add_neg_cancel, add_zero]
  rwa [hl, hr] at hsub

/-! ### Explicit Prefix-Sum Simplifications for the 6 Preferences -/

theorem sumWB_prefA_b (d : Item → K) : sumWeaklyBetter d prefA itemB = d itemB := by
  unfold sumWeaklyBetter sumItems
  have h0 : ¬ prefA.WeakPrefers itemA itemB := by decide
  have h1 : prefA.WeakPrefers itemB itemB := by decide
  have h2 : ¬ prefA.WeakPrefers itemC itemB := by decide
  have h3 : ¬ prefA.WeakPrefers itemD itemB := by decide
  simp [h0, h1, h2, h3, LinearOrderedField.zero_add, add_zero]

theorem sumWB_prefD_a (d : Item → K) : sumWeaklyBetter d prefD itemA = d itemA := by
  unfold sumWeaklyBetter sumItems
  have h0 : prefD.WeakPrefers itemA itemA := by decide
  have h1 : ¬ prefD.WeakPrefers itemB itemA := by decide
  have h2 : ¬ prefD.WeakPrefers itemC itemA := by decide
  have h3 : ¬ prefD.WeakPrefers itemD itemA := by decide
  simp [h0, h1, h2, h3, add_zero]

theorem sumWB_prefB_c (d : Item → K) : sumWeaklyBetter d prefB itemC = d itemC := by
  unfold sumWeaklyBetter sumItems
  have h0 : ¬ prefB.WeakPrefers itemA itemC := by decide
  have h1 : ¬ prefB.WeakPrefers itemB itemC := by decide
  have h2 : prefB.WeakPrefers itemC itemC := by decide
  have h3 : ¬ prefB.WeakPrefers itemD itemC := by decide
  simp [h0, h1, h2, h3, LinearOrderedField.zero_add, add_zero]

theorem sumWB_prefB'_c (d : Item → K) : sumWeaklyBetter d prefB' itemC = d itemC := by
  unfold sumWeaklyBetter sumItems
  have h0 : ¬ prefB'.WeakPrefers itemA itemC := by decide
  have h1 : ¬ prefB'.WeakPrefers itemB itemC := by decide
  have h2 : prefB'.WeakPrefers itemC itemC := by decide
  have h3 : ¬ prefB'.WeakPrefers itemD itemC := by decide
  simp [h0, h1, h2, h3, LinearOrderedField.zero_add, add_zero]

theorem sumWB_prefB'_a (d : Item → K) : sumWeaklyBetter d prefB' itemA = d itemC + d itemA := by
  unfold sumWeaklyBetter sumItems
  have h0 : prefB'.WeakPrefers itemA itemA := by decide
  have h1 : ¬ prefB'.WeakPrefers itemB itemA := by decide
  have h2 : prefB'.WeakPrefers itemC itemA := by decide
  have h3 : ¬ prefB'.WeakPrefers itemD itemA := by decide
  simp [h0, h1, h2, h3, add_zero, LinearOrderedField.add_comm]

theorem sumWB_prefC_c (d : Item → K) : sumWeaklyBetter d prefC itemC = d itemA + d itemC := by
  unfold sumWeaklyBetter sumItems
  have h0 : prefC.WeakPrefers itemA itemC := by decide
  have h1 : ¬ prefC.WeakPrefers itemB itemC := by decide
  have h2 : prefC.WeakPrefers itemC itemC := by decide
  have h3 : ¬ prefC.WeakPrefers itemD itemC := by decide
  simp [h0, h1, h2, h3, add_zero]

theorem sumWB_prefC'_c (d : Item → K) : sumWeaklyBetter d prefC' itemC = d itemC := by
  unfold sumWeaklyBetter sumItems
  have h0 : ¬ prefC'.WeakPrefers itemA itemC := by decide
  have h1 : ¬ prefC'.WeakPrefers itemB itemC := by decide
  have h2 : prefC'.WeakPrefers itemC itemC := by decide
  have h3 : ¬ prefC'.WeakPrefers itemD itemC := by decide
  simp [h0, h1, h2, h3, LinearOrderedField.zero_add, add_zero]

theorem sumWB_prefC'_b (d : Item → K) : sumWeaklyBetter d prefC' itemB = d itemC + d itemB := by
  unfold sumWeaklyBetter sumItems
  have h0 : ¬ prefC'.WeakPrefers itemA itemB := by decide
  have h1 : prefC'.WeakPrefers itemB itemB := by decide
  have h2 : prefC'.WeakPrefers itemC itemB := by decide
  have h3 : ¬ prefC'.WeakPrefers itemD itemB := by decide
  simp [h0, h1, h2, h3, LinearOrderedField.zero_add, add_zero]; rw [LinearOrderedField.add_comm]

/-! ### Master 3-Profile Impossibility Theorem -/

/-- **Master Impossibility Theorem**: Over ANY linearly ordered field `K`, if `(h, e)`
    satisfies the six linear endowment/quantile inequalities, then NO triple of lotteries
    `(x, y, z)` on `(P0, PB, PC)` can simultaneously satisfy:
    - endowment weak dominance at `P0`,
    - efficiency and endowment weak dominance at `PB`,
    - efficiency and endowment weak dominance at `PC`,
    - strategyproofness for `B` (`P0 → PB`) and `C` (`P0 → PC`). -/
theorem master_impossibility
    {h : QuantileVec K} (hh : ValidQuantiles h)
    {e : Agent → Item → K} (he : IsLottery e)
    (heAb : 1 - h agentA ≤ e agentA itemB)
    (heDa : 1 - h agentD ≤ e agentD itemA)
    (heBca : 1 - h agentB ≤ e agentB itemC + e agentB itemA)
    (heCcb : 1 - h agentC ≤ e agentC itemC + e agentC itemB)
    (hABC : h agentA + h agentB + h agentC < 1)
    (hDBC : h agentD + h agentB + h agentC < 1)
    {x y z : Agent → Item → K}
    (hx : IsLottery x)
    (hxIR : WeaklyDominates x e profileP0 h)
    (hyEff : IsEfficient y profilePB h)
    (hyIR : WeaklyDominates y e profilePB h)
    (hzEff : IsEfficient z profilePC h)
    (hzIR : WeaklyDominates z e profilePC h)
    (hspB : ∀ rx ry : Item,
      IsQuantileRep (x agentB) (profileP0 agentB) (h agentB) rx →
      IsQuantileRep (y agentB) (profileP0 agentB) (h agentB) ry →
      (profileP0 agentB).WeakPrefers rx ry)
    (hspC : ∀ rx rz : Item,
      IsQuantileRep (x agentC) (profileP0 agentC) (h agentC) rx →
      IsQuantileRep (z agentC) (profileP0 agentC) (h agentC) rz →
      (profileP0 agentC).WeakPrefers rx rz) :
    False := by
  -- Extract representatives of `e`, `x`, `y`, `z` at the needed agents/profiles.
  have hy : IsLottery y := hyEff.1
  have hz : IsLottery z := hzEff.1
  -- Step 0: Endowment reps imply top-choice guarantees for A (item b) and D (item a) at all profiles.
  have hD_x : 1 - h agentD ≤ x agentD itemA := by
    obtain ⟨re, hre⟩ := exists_quantileRep (he.rowDist agentD) prefD (hh agentD).1 (hh agentD).2
    obtain ⟨rx, hrx⟩ := exists_quantileRep (hx.rowDist agentD) prefD (hh agentD).1 (hh agentD).2
    have hreA : prefD.WeakPrefers re itemA :=
      (quantileRep_weakPref_iff (he.rowDist agentD) prefD hre itemA).mpr (by rw [sumWB_prefD_a]; exact heDa)
    have hrxre : prefD.WeakPrefers rx re := hxIR agentD rx re hrx hre
    have hrxA : prefD.WeakPrefers rx itemA := prefD.weakPrefers_trans hrxre hreA
    have := (quantileRep_weakPref_iff (hx.rowDist agentD) prefD hrx itemA).mp hrxA
    rwa [sumWB_prefD_a] at this
  have hD_y : 1 - h agentD ≤ y agentD itemA := by
    obtain ⟨re, hre⟩ := exists_quantileRep (he.rowDist agentD) prefD (hh agentD).1 (hh agentD).2
    obtain ⟨ry, hry⟩ := exists_quantileRep (hy.rowDist agentD) prefD (hh agentD).1 (hh agentD).2
    have hreA : prefD.WeakPrefers re itemA :=
      (quantileRep_weakPref_iff (he.rowDist agentD) prefD hre itemA).mpr (by rw [sumWB_prefD_a]; exact heDa)
    have hryre : prefD.WeakPrefers ry re := hyIR agentD ry re hry hre
    have hryA : prefD.WeakPrefers ry itemA := prefD.weakPrefers_trans hryre hreA
    have := (quantileRep_weakPref_iff (hy.rowDist agentD) prefD hry itemA).mp hryA
    rwa [sumWB_prefD_a] at this
  have hA_z : 1 - h agentA ≤ z agentA itemB := by
    obtain ⟨re, hre⟩ := exists_quantileRep (he.rowDist agentA) prefA (hh agentA).1 (hh agentA).2
    obtain ⟨rz, hrz⟩ := exists_quantileRep (hz.rowDist agentA) prefA (hh agentA).1 (hh agentA).2
    have hreB : prefA.WeakPrefers re itemB :=
      (quantileRep_weakPref_iff (he.rowDist agentA) prefA hre itemB).mpr (by rw [sumWB_prefA_b]; exact heAb)
    have hrzre : prefA.WeakPrefers rz re := hzIR agentA rz re hrz hre
    have hrzB : prefA.WeakPrefers rz itemB := prefA.weakPrefers_trans hrzre hreB
    have := (quantileRep_weakPref_iff (hz.rowDist agentA) prefA hrz itemB).mp hrzB
    rwa [sumWB_prefA_b] at this

  -- Step 1: At profile PB, efficiency + IR forces B to get representative `c` (so `y_{B,c} ≥ 1 - h_B`).
  have hB_y : 1 - h agentB ≤ y agentB itemC := by
    obtain ⟨reB, hreB⟩ := exists_quantileRep (he.rowDist agentB) prefB' (hh agentB).1 (hh agentB).2
    obtain ⟨ryB, hryB⟩ := exists_quantileRep (hy.rowDist agentB) prefB' (hh agentB).1 (hh agentB).2
    have hreBa : prefB'.WeakPrefers reB itemA :=
      (quantileRep_weakPref_iff (he.rowDist agentB) prefB' hreB itemA).mpr (by rw [sumWB_prefB'_a]; exact heBca)
    have hryBa : prefB'.WeakPrefers ryB itemA :=
      prefB'.weakPrefers_trans (hyIR agentB ryB reB hryB hreB) hreBa
    by_cases hryBc : prefB'.WeakPrefers ryB itemC
    · have := (quantileRep_weakPref_iff (hy.rowDist agentB) prefB' hryB itemC).mp hryBc
      rwa [sumWB_prefB'_c] at this
    · -- Otherwise `ryB` is strictly worse than `c`, hence `c ≻_{B'} ryB`.
      -- Moreover `y_{B,c} + y_{B,a} ≥ 1 - h_B`, which blocks `C` from getting `a` or `c`.
      exfalso
      have hB_ca : 1 - h agentB ≤ y agentB itemC + y agentB itemA := by
        have := (quantileRep_weakPref_iff (hy.rowDist agentB) prefB' hryB itemA).mp hryBa
        rwa [sumWB_prefB'_a] at this
      -- Prove that `detLottery matchM1` Pareto-dominates `y` at `PB`.
      apply hyEff.2
      refine ⟨detLottery matchM1, detLottery_isLottery matchM1_bijective, ?_, ?_⟩
      · -- WeaklyDominates (detLottery matchM1) y profilePB h
        intro i rm1 ryi hrm1 hryi
        have hm1eq : rm1 = matchM1 i :=
          quantileRep_unique (detDist_isProbDist (matchM1 i)) (profilePB i) (h i)
            hrm1 (detDist_quantileRep (matchM1 i) (profilePB i) (hh i).1 (hh i).2)
        subst hm1eq
        rcases fin4_eq_or i with rfl | rfl | rfl | rfl
        · -- Agent A: `matchM1 A = b`, top choice of `prefA`!
          change prefA.WeakPrefers itemB ryi
          rcases fin4_eq_or ryi with rfl | rfl | rfl | rfl <;> decide
        · -- Agent B: `matchM1 B = c`, top choice of `prefB'`!
          change prefB'.WeakPrefers itemC ryi
          rcases fin4_eq_or ryi with rfl | rfl | rfl | rfl <;> decide
        · -- Agent C: `matchM1 C = d`. Show `ryi` cannot be `a` or `c` by the `{a, c}` cut!
          change prefC.WeakPrefers itemD ryi
          by_cases hCc : prefC.WeakPrefers ryi itemC
          · exfalso
            have hC_ac : 1 - h agentC ≤ y agentC itemA + y agentC itemC := by
              have := (quantileRep_weakPref_iff (hy.rowDist agentC) prefC hryi itemC).mp hCc
              rwa [sumWB_prefC_c] at this
            have hsum := add_le_add (add_le_add hD_y hB_ca) hC_ac
            have hlt := two_lt_sum_one_sub hDBC
            have hcap := cap_ac_bound hy
            exact not_lt_of_le (LinearOrderedField.le_trans hsum hcap) hlt
          · rcases fin4_eq_or ryi with rfl | rfl | rfl | rfl <;> simp_all [prefC, StrictPref.WeakPrefers, mkPref, itemA, itemB, itemC, itemD]
        · -- Agent D: `matchM1 D = a`, top choice of `prefD`!
          change prefD.WeakPrefers itemA ryi
          rcases fin4_eq_or ryi with rfl | rfl | rfl | rfl <;> decide
      · -- Strict improvement for agent B: `matchM1 B = c ≻_{B'} ryB`!
        refine ⟨agentB, fun rm1 ryi hrm1 hryi => ?_⟩
        have hm1eq : rm1 = itemC :=
          quantileRep_unique (detDist_isProbDist itemC) prefB' (h agentB)
            hrm1 (detDist_quantileRep itemC prefB' (hh agentB).1 (hh agentB).2)
        have ryieq : ryi = ryB :=
          quantileRep_unique (hy.rowDist agentB) prefB' (h agentB) hryi hryB
        rw [hm1eq, ryieq]
        cases prefB'.weak_or_prefers ryB itemC with
        | inl hw => exact absurd hw hryBc
        | inr hp => exact hp

  -- Step 2: At profile PC, efficiency + IR forces C to get representative `c` (so `z_{C,c} ≥ 1 - h_C`).
  have hC_z : 1 - h agentC ≤ z agentC itemC := by
    obtain ⟨reC, hreC⟩ := exists_quantileRep (he.rowDist agentC) prefC' (hh agentC).1 (hh agentC).2
    obtain ⟨rzC, hrzC⟩ := exists_quantileRep (hz.rowDist agentC) prefC' (hh agentC).1 (hh agentC).2
    have hreCb : prefC'.WeakPrefers reC itemB :=
      (quantileRep_weakPref_iff (he.rowDist agentC) prefC' hreC itemB).mpr (by rw [sumWB_prefC'_b]; exact heCcb)
    have hrzCb : prefC'.WeakPrefers rzC itemB :=
      prefC'.weakPrefers_trans (hzIR agentC rzC reC hrzC hreC) hreCb
    by_cases hrzCc : prefC'.WeakPrefers rzC itemC
    · have := (quantileRep_weakPref_iff (hz.rowDist agentC) prefC' hrzC itemC).mp hrzCc
      rwa [sumWB_prefC'_c] at this
    · exfalso
      have hC_cb : 1 - h agentC ≤ z agentC itemC + z agentC itemB := by
        have := (quantileRep_weakPref_iff (hz.rowDist agentC) prefC' hrzC itemB).mp hrzCb
        rwa [sumWB_prefC'_b] at this
      -- Prove that `detLottery matchM2` Pareto-dominates `z` at `PC`.
      apply hzEff.2
      refine ⟨detLottery matchM2, detLottery_isLottery matchM2_bijective, ?_, ?_⟩
      · intro i rm2 rzi hrm2 hrzi
        have hm2eq : rm2 = matchM2 i :=
          quantileRep_unique (detDist_isProbDist (matchM2 i)) (profilePC i) (h i)
            hrm2 (detDist_quantileRep (matchM2 i) (profilePC i) (hh i).1 (hh i).2)
        subst hm2eq
        rcases fin4_eq_or i with rfl | rfl | rfl | rfl
        · -- Agent A: `matchM2 A = b`, top choice of `prefA`!
          change prefA.WeakPrefers itemB rzi
          rcases fin4_eq_or rzi with rfl | rfl | rfl | rfl <;> decide
        · -- Agent B: `matchM2 B = d`. Show `rzi` cannot be `c` by the `{b, c}` cut!
          change prefB.WeakPrefers itemD rzi
          by_cases hBc : prefB.WeakPrefers rzi itemC
          · exfalso
            have hB_c : 1 - h agentB ≤ z agentB itemC := by
              have := (quantileRep_weakPref_iff (hz.rowDist agentB) prefB hrzi itemC).mp hBc
              rwa [sumWB_prefB_c] at this
            have hsum := add_le_add (add_le_add hA_z hB_c) hC_cb
            have hlt := two_lt_sum_one_sub hABC
            have hcap := cap_bc_bound hz
            exact not_lt_of_le (LinearOrderedField.le_trans hsum hcap) hlt
          · rcases fin4_eq_or rzi with rfl | rfl | rfl | rfl <;> simp_all [prefB, StrictPref.WeakPrefers, mkPref, itemA, itemB, itemC, itemD]
        · -- Agent C: `matchM2 C = c`, top choice of `prefC'`!
          change prefC'.WeakPrefers itemC rzi
          rcases fin4_eq_or rzi with rfl | rfl | rfl | rfl <;> decide
        · -- Agent D: `matchM2 D = a`, top choice of `prefD`!
          change prefD.WeakPrefers itemA rzi
          rcases fin4_eq_or rzi with rfl | rfl | rfl | rfl <;> decide
      · refine ⟨agentC, fun rm2 rzi hrm2 hrzi => ?_⟩
        have hm2eq : rm2 = itemC :=
          quantileRep_unique (detDist_isProbDist itemC) prefC' (h agentC)
            hrm2 (detDist_quantileRep itemC prefC' (hh agentC).1 (hh agentC).2)
        have rzieq : rzi = rzC :=
          quantileRep_unique (hz.rowDist agentC) prefC' (h agentC) hrzi hrzC
        rw [hm2eq, rzieq]
        cases prefC'.weak_or_prefers rzC itemC with
        | inl hw => exact absurd hw hrzCc
        | inr hp => exact hp

  -- Step 3: Strategyproofness transfers `B`'s and `C`'s bounds to `x` at `P0`, giving `3` loads > `2` on `{a, c}`!
  have hB_x : 1 - h agentB ≤ x agentB itemC := by
    obtain ⟨rxB, hrxB⟩ := exists_quantileRep (hx.rowDist agentB) prefB (hh agentB).1 (hh agentB).2
    obtain ⟨ryB, hryB⟩ := exists_quantileRep (hy.rowDist agentB) prefB (hh agentB).1 (hh agentB).2
    have hryBc : prefB.WeakPrefers ryB itemC :=
      (quantileRep_weakPref_iff (hy.rowDist agentB) prefB hryB itemC).mpr (by rw [sumWB_prefB_c]; exact hB_y)
    have hrxBc : prefB.WeakPrefers rxB itemC :=
      prefB.weakPrefers_trans (hspB rxB ryB hrxB hryB) hryBc
    have := (quantileRep_weakPref_iff (hx.rowDist agentB) prefB hrxB itemC).mp hrxBc
    rwa [sumWB_prefB_c] at this
  have hC_x : 1 - h agentC ≤ x agentC itemA + x agentC itemC := by
    obtain ⟨rxC, hrxC⟩ := exists_quantileRep (hx.rowDist agentC) prefC (hh agentC).1 (hh agentC).2
    obtain ⟨rzC, hrzC⟩ := exists_quantileRep (hz.rowDist agentC) prefC (hh agentC).1 (hh agentC).2
    have hrzCc : prefC.WeakPrefers rzC itemC := by
      apply (quantileRep_weakPref_iff (hz.rowDist agentC) prefC hrzC itemC).mpr
      rw [sumWB_prefC_c]
      exact LinearOrderedField.le_trans hC_z (le_add_of_nonneg_left (hz.1 agentC itemA))
    have hrxCc : prefC.WeakPrefers rxC itemC :=
      prefC.weakPrefers_trans (hspC rxC rzC hrxC hrzC) hrzCc
    have := (quantileRep_weakPref_iff (hx.rowDist agentC) prefC hrxC itemC).mp hrxCc
    rwa [sumWB_prefC_c] at this
  have hsum := add_le_add (add_le_add hD_x hB_x) hC_x
  have hlt := two_lt_sum_one_sub hDBC
  have hcap := cap_ac_tight_bound hx
  exact not_lt_of_le (LinearOrderedField.le_trans hsum hcap) hlt

/-! ### Headline Theorem 1: Identical Quantiles `h ∈ [1/4, 1/3)` -/

/-- Explicit doubly stochastic endowment `e(h)` parameterized by `h ∈ [1/4, 1/3)`
    (with `q = 1 - h`, `1 - q = h`, `q - 1/2 = 1/2 - h`). -/
def identicalEndowment (h : K) : Agent → Item → K := fun i g =>
  match i.val, g.val with
  | 0, 1 => 1 - h
  | 0, 3 => h
  | 1, 0 => h
  | 1, 2 => invOfNat 2
  | 1, 3 => invOfNat 2 - h
  | 2, 1 => h
  | 2, 2 => invOfNat 2
  | 2, 3 => invOfNat 2 - h
  | 3, 0 => 1 - h
  | 3, 3 => h
  | _, _ => 0

theorem identicalEndowment_isLottery {h : K} (hh0 : (0 : K) ≤ h) (hh2 : h ≤ invOfNat 2) :
    IsLottery (identicalEndowment h) := by
  have h1h : (0 : K) ≤ 1 - h := sub_nonneg_of_le (LinearOrderedField.le_trans hh2 (le_of_lt half_lt_one))
  have h2h : (0 : K) ≤ invOfNat 2 - h := sub_nonneg_of_le hh2
  have hhalf : (0 : K) ≤ invOfNat 2 := le_of_lt half_pos
  have h1sub_add : (1 : K) - h + h = 1 := sub_add_cancel 1 h
  have h2sub_add : h + (invOfNat 2 : K) + (invOfNat 2 - h) = 1 := by
    calc h + (invOfNat 2 : K) + (invOfNat 2 - h)
        = (invOfNat 2 : K) + ((invOfNat 2 - h) + h) := by
            rw [LinearOrderedField.add_comm h (invOfNat 2), LinearOrderedField.add_assoc,
                LinearOrderedField.add_comm h (invOfNat 2 - h)]
      _ = (invOfNat 2 : K) + invOfNat 2 := by rw [sub_add_cancel]
      _ = 1 := half_add_half
  have hcolD : h + (invOfNat 2 - h) + (invOfNat 2 - h) + h = 1 := by
    calc h + (invOfNat 2 - h) + (invOfNat 2 - h) + h
        = (invOfNat 2 - h + h) + (invOfNat 2 - h + h) := by
            rw [LinearOrderedField.add_comm h (invOfNat 2 - h), LinearOrderedField.add_assoc]
      _ = invOfNat 2 + invOfNat 2 := by rw [sub_add_cancel]
      _ = 1 := half_add_half
  refine ⟨fun i g => ?_, fun i => ?_, fun g => ?_⟩
  · rcases fin4_eq_or i with rfl | rfl | rfl | rfl <;> rcases fin4_eq_or g with rfl | rfl | rfl | rfl <;>
      simp [identicalEndowment, LinearOrderedField.le_refl, hh0, h1h, h2h, hhalf]
  · rcases fin4_eq_or i with rfl | rfl | rfl | rfl <;> unfold sumItems identicalEndowment <;>
      simp only [itemA, itemB, itemC, itemD, LinearOrderedField.zero_add, add_zero]
    · exact h1sub_add
    · exact h2sub_add
    · exact h2sub_add
    · exact h1sub_add
  · rcases fin4_eq_or g with rfl | rfl | rfl | rfl <;> unfold sumAgents identicalEndowment <;>
      simp only [agentA, agentB, agentC, agentD, LinearOrderedField.zero_add, add_zero]
    · rw [LinearOrderedField.add_comm]; exact h1sub_add
    · exact h1sub_add
    · exact half_add_half
    · exact hcolD

/-- **Headline Theorem 1 (Identical Quantiles `h ∈ [1/4, 1/3)`)**:
    Over ANY linearly ordered field `K` (including `ℚ` and `ℝ`), for EVERY common quantile
    parameter `h ∈ [1/4, 1/3)`, there exists an explicit doubly stochastic endowment `e(h)`
    for which NO strategyproof and Pareto-efficient matching mechanism can always return a
    lottery weakly dominating `e(h)`. -/
theorem impossibility_identical_quantiles {h : K}
    (hlo : invOfNat 4 ≤ h) (hhi : h < invOfNat 3) :
    IsLottery (identicalEndowment h) ∧
    ¬ ∃ M : Mechanism K, MechanismValid M (identicalEndowment h) (fun _ => h) := by
  have hh0 : (0 : K) ≤ h := LinearOrderedField.le_trans (le_of_lt quarter_pos) hlo
  have hh2 : h ≤ invOfNat 2 := LinearOrderedField.le_trans (le_of_lt hhi) (le_of_lt third_lt_half)
  have hh1 : h < 1 := lt_trans hhi third_lt_one
  have he : IsLottery (identicalEndowment h) := identicalEndowment_isLottery hh0 hh2
  refine ⟨he, fun ⟨M, hM⟩ => ?_⟩
  have h14 : 1 - h ≤ invOfNat 2 + h := by
    -- `1 - h ≤ 1/2 + h  ↔  1/2 ≤ 2h`, which follows from `1/4 ≤ h`.
    have h2 : (invOfNat 2 : K) ≤ h + h := by
      rw [← quarter_add_quarter]; exact add_le_add hlo hlo
    have h3 := add_le_add_right h2 (invOfNat 2)
    rw [half_add_half] at h3
    -- `1 ≤ (h + h) + 1/2 = (1/2 + h) + h`.
    have h4 := add_le_add_right h3 (-h)
    have hr : (h + h + invOfNat 2) + -h = invOfNat 2 + h := by
      rw [LinearOrderedField.add_comm (h + h) (invOfNat 2), LinearOrderedField.add_assoc,
          LinearOrderedField.add_assoc, LinearOrderedField.add_neg_cancel, add_zero]
    rw [hr] at h4
    exact h4
  have h3h : h + h + h < 1 := by
    rw [← third_add_third_add_third]
    exact add_lt_add (add_lt_add hhi hhi) hhi
  exact master_impossibility
    (h := fun _ => h) (fun _ => ⟨hh0, hh1⟩) he
    (LinearOrderedField.le_refl (1 - h))
    (LinearOrderedField.le_refl (1 - h))
    h14 h14 h3h h3h
    (hM.1 profileP0) (hM.2.2.1 profileP0)
    (hM.2.1 profilePB) (hM.2.2.1 profilePB)
    (hM.2.1 profilePC) (hM.2.2.1 profilePC)
    (fun rx ry hrx hry => hM.2.2.2 profileP0 agentB prefB' rx ry hrx hry)
    (fun rx rz hrx hrz => hM.2.2.2 profileP0 agentC prefC' rx rz hrx hrz)

/-! ### Headline Theorem 2: Heterogeneous 4D Region with Fixed Equal-Mixture Endowment -/

/-- Equal mixture `e_half = 1/2 (b,a,c,d) + 1/2 (d,c,b,a)`. -/
def equalMixtureEndowment : Agent → Item → K := fun i g =>
  match i.val, g.val with
  | 0, 1 => invOfNat 2
  | 0, 3 => invOfNat 2
  | 1, 0 => invOfNat 2
  | 1, 2 => invOfNat 2
  | 2, 1 => invOfNat 2
  | 2, 2 => invOfNat 2
  | 3, 0 => invOfNat 2
  | 3, 3 => invOfNat 2
  | _, _ => 0

theorem equalMixtureEndowment_isLottery : IsLottery (equalMixtureEndowment (K := K)) := by
  have hhalf : (0 : K) ≤ invOfNat 2 := le_of_lt half_pos
  refine ⟨fun i g => ?_, fun i => ?_, fun g => ?_⟩
  · rcases fin4_eq_or i with rfl | rfl | rfl | rfl <;> rcases fin4_eq_or g with rfl | rfl | rfl | rfl <;> simp [equalMixtureEndowment, LinearOrderedField.le_refl, hhalf]
  · rcases fin4_eq_or i with rfl | rfl | rfl | rfl <;> unfold sumItems equalMixtureEndowment <;>
      simp only [itemA, itemB, itemC, itemD, LinearOrderedField.zero_add, add_zero] <;>
      exact half_add_half
  · rcases fin4_eq_or g with rfl | rfl | rfl | rfl <;> unfold sumAgents equalMixtureEndowment <;>
      simp only [agentA, agentB, agentC, agentD, LinearOrderedField.zero_add, add_zero] <;>
      exact half_add_half

/-- **Headline Theorem 2 (4D Heterogeneous Polytope with Equal-Mixture Endowment)**:
    Over ANY linearly ordered field `K`, for the fixed equal-mixture endowment
    `e_half = 1/2 (b,a,c,d) + 1/2 (d,c,b,a)` and EVERY valid quantile vector `h` satisfying
    `h_A ≥ 1/2`, `h_D ≥ 1/2`, `h_A + h_B + h_C < 1`, and `h_D + h_B + h_C < 1`,
    NO strategyproof and Pareto-efficient matching mechanism weakly dominates `e_half`. -/
theorem impossibility_heterogeneous_region {h : QuantileVec K}
    (hh : ValidQuantiles h)
    (hA : invOfNat 2 ≤ h agentA)
    (hD : invOfNat 2 ≤ h agentD)
    (hABC : h agentA + h agentB + h agentC < 1)
    (hDBC : h agentD + h agentB + h agentC < 1) :
    ¬ ∃ M : Mechanism K, MechanismValid M (equalMixtureEndowment (K := K)) h := by
  intro ⟨M, hM⟩
  have heAb : 1 - h agentA ≤ equalMixtureEndowment (K := K) agentA itemB := by
    change 1 - h agentA ≤ invOfNat 2
    rw [← one_sub_half]
    exact sub_le_sub_left hA 1
  have heDa : 1 - h agentD ≤ equalMixtureEndowment (K := K) agentD itemA := by
    change 1 - h agentD ≤ invOfNat 2
    rw [← one_sub_half]
    exact sub_le_sub_left hD 1
  have heBca : 1 - h agentB ≤ equalMixtureEndowment (K := K) agentB itemC +
                               equalMixtureEndowment (K := K) agentB itemA := by
    change 1 - h agentB ≤ invOfNat 2 + invOfNat 2
    rw [half_add_half]
    have := sub_le_sub_left (hh agentB).1 (1 : K)
    rwa [sub_zero] at this
  have heCcb : 1 - h agentC ≤ equalMixtureEndowment (K := K) agentC itemC +
                               equalMixtureEndowment (K := K) agentC itemB := by
    change 1 - h agentC ≤ invOfNat 2 + invOfNat 2
    rw [half_add_half]
    have := sub_le_sub_left (hh agentC).1 (1 : K)
    rwa [sub_zero] at this
  exact master_impossibility hh equalMixtureEndowment_isLottery
    heAb heDa heBca heCcb hABC hDBC
    (hM.1 profileP0) (hM.2.2.1 profileP0)
    (hM.2.1 profilePB) (hM.2.2.1 profilePB)
    (hM.2.1 profilePC) (hM.2.2.1 profilePC)
    (fun rx ry hrx hry => hM.2.2.2 profileP0 agentB prefB' rx ry hrx hry)
    (fun rx rz hrx hrz => hM.2.2.2 profileP0 agentC prefC' rx rz hrx hrz)

/-- Explicit heterogeneous vector `h = (4/7, 1/7, 1/7, 4/7)`. -/
def hVec4717 : QuantileVec K := fun i =>
  match i.val with
  | 0 => ofNat 4 * invOfNat 7
  | 1 => invOfNat 7
  | 2 => invOfNat 7
  | _ => ofNat 4 * invOfNat 7

/-- Explicit heterogeneous vector `h = (1/2, 0, 0, 1/2)`. -/
def hVecHalfZero : QuantileVec K := fun i =>
  match i.val with
  | 0 => invOfNat 2
  | 1 => 0
  | 2 => 0
  | _ => invOfNat 2

/-- **Corollary 2a**: Impossibility for `h = (4/7, 1/7, 1/7, 4/7)` with `e_half`. -/
theorem impossibility_heterogeneous_4_7_1_7 :
    ¬ ∃ M : Mechanism K, MechanismValid M (equalMixtureEndowment (K := K)) (hVec4717 (K := K)) := by
  have h17_pos : (0 : K) < invOfNat 7 := @seventh_pos K _
  have h47_pos : (0 : K) < ofNat 4 * invOfNat 7 := mul_pos zero_lt_four h17_pos
  have h4_lt_7 : (ofNat 4 : K) < ofNat 7 := by
    have h45 : (ofNat 4 : K) < ofNat 5 := by
      change (ofNat 4 : K) < ofNat 4 + 1
      have h := add_lt_add_left (LinearOrderedField.zero_lt_one (K := K)) (ofNat 4); rwa [add_zero] at h
    have h56 : (ofNat 5 : K) < ofNat 6 := by
      change (ofNat 5 : K) < ofNat 5 + 1
      have h := add_lt_add_left (LinearOrderedField.zero_lt_one (K := K)) (ofNat 5); rwa [add_zero] at h
    have h67 : (ofNat 6 : K) < ofNat 7 := by
      change (ofNat 6 : K) < ofNat 6 + 1
      have h := add_lt_add_left (LinearOrderedField.zero_lt_one (K := K)) (ofNat 6); rwa [add_zero] at h
    exact lt_trans (lt_trans h45 h56) h67
  have h47_lt_1 : (ofNat 4 : K) * invOfNat 7 < 1 := by
    have h := mul_lt_mul_of_pos_right h4_lt_7 h17_pos
    rwa [mul_inv_ofNat_7] at h
  have h17_lt_1 : (invOfNat 7 : K) < 1 := by
    have h17 : (1 : K) < ofNat 7 := by
      have h12 : (1 : K) < ofNat 2 := by rw [ofNat_2]; have h := add_lt_add_left (LinearOrderedField.zero_lt_one (K := K)) (1 : K); rwa [add_zero] at h
      have h23 : (ofNat 2 : K) < ofNat 3 := by change (ofNat 2 : K) < ofNat 2 + 1; have h := add_lt_add_left (LinearOrderedField.zero_lt_one (K := K)) (ofNat 2); rwa [add_zero] at h
      have h34 : (ofNat 3 : K) < ofNat 4 := by change (ofNat 3 : K) < ofNat 3 + 1; have h := add_lt_add_left (LinearOrderedField.zero_lt_one (K := K)) (ofNat 3); rwa [add_zero] at h
      exact lt_trans (lt_trans (lt_trans h12 h23) h34) h4_lt_7
    have h := mul_lt_mul_of_pos_right h17 h17_pos
    rwa [LinearOrderedField.one_mul, mul_inv_ofNat_7] at h
  have hhalf_le_47 : (invOfNat 2 : K) ≤ ofNat 4 * invOfNat 7 := by
    have h78 : (ofNat 7 : K) < ofNat 4 * ofNat 2 := by
      have h42 : (ofNat 4 : K) * ofNat 2 = ofNat 8 := by
        rw [ofNat_2, LinearOrderedField.left_distrib, mul_one]
        change (ofNat 4 : K) + ofNat 4 = ofNat 4 + 1 + 1 + 1 + 1
        rw [ofNat_4]
        simp only [LinearOrderedField.add_assoc]
      rw [h42]
      change (ofNat 7 : K) < ofNat 7 + 1
      have h := add_lt_add_left (LinearOrderedField.zero_lt_one (K := K)) (ofNat 7); rwa [add_zero] at h
    have h := mul_lt_mul_of_pos_right h78 (mul_pos (@half_pos K _) h17_pos)
    have hl : (ofNat 7 : K) * (invOfNat 2 * invOfNat 7) = invOfNat 2 := by
      rw [LinearOrderedField.mul_comm (invOfNat 2) (invOfNat 7),
          ← LinearOrderedField.mul_assoc, mul_inv_ofNat_7, LinearOrderedField.one_mul]
    have hr : (ofNat 4 * ofNat 2 : K) * (invOfNat 2 * invOfNat 7) = ofNat 4 * invOfNat 7 := by
      rw [LinearOrderedField.mul_assoc (ofNat 4) (ofNat 2) (invOfNat 2 * invOfNat 7),
          ← LinearOrderedField.mul_assoc (ofNat 2) (invOfNat 2) (invOfNat 7),
          mul_inv_ofNat_2, LinearOrderedField.one_mul]
    rw [hl, hr] at h
    exact le_of_lt h
  have h67_lt_1 : (ofNat 4 : K) * invOfNat 7 + invOfNat 7 + invOfNat 7 < 1 := by
    have h67 : (ofNat 6 : K) < ofNat 7 := by
      change (ofNat 6 : K) < ofNat 6 + 1
      have h := add_lt_add_left (LinearOrderedField.zero_lt_one (K := K)) (ofNat 6); rwa [add_zero] at h
    have h := mul_lt_mul_of_pos_right h67 h17_pos
    rw [mul_inv_ofNat_7] at h
    have heq : (ofNat 6 : K) * invOfNat 7 = ofNat 4 * invOfNat 7 + invOfNat 7 + invOfNat 7 := by
      change (ofNat 4 + 1 + 1 : K) * invOfNat 7 = _
      rw [right_distrib, right_distrib, LinearOrderedField.one_mul]
    rwa [heq] at h
  apply impossibility_heterogeneous_region (h := hVec4717)
  · intro i; rcases fin4_eq_or i with rfl | rfl | rfl | rfl <;> simp [hVec4717, le_of_lt h47_pos, h47_lt_1, le_of_lt h17_pos, h17_lt_1]
  · exact hhalf_le_47
  · exact hhalf_le_47
  · exact h67_lt_1
  · exact h67_lt_1

/-- **Corollary 2b**: Impossibility for `h = (1/2, 0, 0, 1/2)` with `e_half`. -/
theorem impossibility_heterogeneous_half_zero :
    ¬ ∃ M : Mechanism K, MechanismValid M (equalMixtureEndowment (K := K)) (hVecHalfZero (K := K)) := by
  have h01 : (0 : K) < 1 := LinearOrderedField.zero_lt_one
  have hhalf_nn : (0 : K) ≤ invOfNat 2 := le_of_lt half_pos
  apply impossibility_heterogeneous_region (h := hVecHalfZero)
  · intro i; rcases fin4_eq_or i with rfl | rfl | rfl | rfl <;> simp [hVecHalfZero, hhalf_nn, half_lt_one, LinearOrderedField.le_refl, h01]
  · exact LinearOrderedField.le_refl (invOfNat 2)
  · exact LinearOrderedField.le_refl (invOfNat 2)
  · change (invOfNat 2 : K) + 0 + 0 < 1; rw [add_zero, add_zero]; exact half_lt_one
  · change (invOfNat 2 : K) + 0 + 0 < 1; rw [add_zero, add_zero]; exact half_lt_one

/-- **Direct Refutation of Open Problem 2 (Caragiannis, Frank & Roy, arXiv:2502.13772v2)**:
    Over ANY linearly ordered field `K` (including `ℚ` and `ℝ`), there is NO universal
    strategyproof and efficient matching mechanism that, given a matching instance and an
    endowment lottery, always computes a lottery weakly dominating the endowment—even when
    restricted to identical quantiles `h_i = h` across all agents. -/
theorem open_problem_2_negative :
    ¬ ∃ U : UniversalMechanism K, UniversalMechanismValidIdentical U := by
  intro ⟨U, hU⟩
  have h := impossibility_identical_quantiles (K := K) (h := invOfNat 4)
    (LinearOrderedField.le_refl (invOfNat 4)) quarter_lt_third
  exact h.2 ⟨U (identicalEndowment (invOfNat 4)) (fun _ => invOfNat 4),
    hU (identicalEndowment (invOfNat 4)) h.1 (invOfNat 4)
      (le_of_lt quarter_pos) (lt_trans quarter_lt_third third_lt_one)⟩

end FieldAlgebra
end QuantileMatching
