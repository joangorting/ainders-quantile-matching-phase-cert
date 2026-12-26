/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.

Upper boundary tightness and minimality boundaries for the 3-profile impossibility obstruction:
  1. Upper boundary `h = 1/3`: explicit feasible, Pareto-efficient, endowment-dominating,
     bidirectionally strategyproof triple `(xThird, xThird, detLottery matchM2)` on `{P0, PB, PC}`,
     with exact representative and rank-vector witnesses `(1,1,2,1)` at `P0`/`PB` and `(1,2,1,1)` at `PC`.
  2. Single-deviation minimality ablations: dropping either `PC` or `PB` restores full
     efficiency + endowment dominance + bidirectional strategyproofness via `detLottery matchM1` or
     `detLottery matchM2` across the entire identical-quantile interval `[1/4, 1/3)`.
-/
import QuantileMatching.Impossibility

namespace QuantileMatching

open LOF

section Boundaries

variable {K : Type} [LinearOrderedField K]

/-! ### Helper: Single-Column Capacity Cuts & Preference Helpers -/

theorem col_c_pair_bound {w : Agent → Item → K} (hw : IsLottery w) :
    w agentB itemC + w agentC itemC ≤ 1 := by
  have hcol : w agentA itemC + w agentB itemC + w agentC itemC + w agentD itemC = 1 := hw.2.2 itemC
  rw [← hcol]
  have h1 := le_add_of_nonneg_left (b := w agentB itemC + w agentC itemC) (hw.1 agentA itemC)
  have h2 := le_add_of_nonneg_right (a := w agentA itemC + (w agentB itemC + w agentC itemC)) (hw.1 agentD itemC)
  have h3 := LinearOrderedField.le_trans h1 h2
  simpa only [LinearOrderedField.add_assoc] using h3

theorem col_a_pair_bound {w : Agent → Item → K} (hw : IsLottery w) :
    w agentC itemA + w agentD itemA ≤ 1 := by
  have hcol : w agentA itemA + w agentB itemA + w agentC itemA + w agentD itemA = 1 := hw.2.2 itemA
  rw [← hcol]
  have h1 := le_add_of_nonneg_left (b := w agentC itemA + w agentD itemA) (hw.1 agentB itemA)
  have h2 := le_add_of_nonneg_left (b := w agentB itemA + (w agentC itemA + w agentD itemA)) (hw.1 agentA itemA)
  have h3 := LinearOrderedField.le_trans h1 h2
  simpa only [LinearOrderedField.add_assoc] using h3

theorem sumWB_prefC_a (d : Item → K) : sumWeaklyBetter d prefC itemA = d itemA := by
  unfold sumWeaklyBetter sumItems
  have h0 : prefC.WeakPrefers itemA itemA := by decide
  have h1 : ¬ prefC.WeakPrefers itemB itemA := by decide
  have h2 : ¬ prefC.WeakPrefers itemC itemA := by decide
  have h3 : ¬ prefC.WeakPrefers itemD itemA := by decide
  simp [h0, h1, h2, h3, add_zero]

private theorem not_prefers_top (p : StrictPref) {t o : Item} (ht : p.rank t = ⟨0, by decide⟩) :
    ¬ p.Prefers o t := by
  intro hp
  unfold StrictPref.Prefers at hp
  rw [ht] at hp
  exact Nat.not_lt_zero _ hp

private theorem eq_itemA_of_prefC_prefers_c {o : Item} (hp : prefC.Prefers o itemC) : o = itemA := by
  rcases fin4_eq_or o with rfl | rfl | rfl | rfl
  · rfl
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)

private theorem eq_itemC_of_prefB_prefers_d {o : Item} (hp : prefB.Prefers o itemD) : o = itemC := by
  rcases fin4_eq_or o with rfl | rfl | rfl | rfl
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · rfl
  · exact absurd hp (by decide)

private theorem prefC_weak_c_of_prefers_d {o : Item} (hp : prefC.Prefers o itemD) :
    prefC.WeakPrefers o itemC := by
  rcases fin4_eq_or o with rfl | rfl | rfl | rfl
  · decide
  · exact absurd hp (by decide)
  · decide
  · exact absurd hp (by decide)

private theorem prefC_weak_c_of_ne_a {o : Item} (hne : o ≠ itemA) : prefC.WeakPrefers itemC o := by
  rcases fin4_eq_or o with rfl | rfl | rfl | rfl
  · exact absurd rfl hne
  · decide
  · decide
  · decide

private theorem prefB_weak_d_of_ne_c {o : Item} (hne : o ≠ itemC) : prefB.WeakPrefers itemD o := by
  rcases fin4_eq_or o with rfl | rfl | rfl | rfl
  · decide
  · decide
  · exact absurd rfl hne
  · decide

private theorem prefC_weak_d_of_not_weak_c {o : Item} (hn : ¬ prefC.WeakPrefers o itemC) :
    prefC.WeakPrefers itemD o := by
  rcases fin4_eq_or o with rfl | rfl | rfl | rfl
  · exact absurd (by decide) hn
  · decide
  · exact absurd (by decide) hn
  · decide

/-! ### 1. Sharp Upper Boundary `h = 1/3` -/

/-- Explicit witness lottery `xThird` at `h = 1/3` (`q = 2/3`):
    `A: (0, 1, 0, 0)`, `B: (0, 0, 2/3, 1/3)`, `C: (1/3, 0, 1/3, 1/3)`, `D: (2/3, 0, 0, 1/3)`. -/
def xThird : Agent → Item → K := fun i g =>
  match i.val, g.val with
  | 0, 1 => 1
  | 1, 2 => invOfNat 3 + invOfNat 3
  | 1, 3 => invOfNat 3
  | 2, 0 => invOfNat 3
  | 2, 2 => invOfNat 3
  | 2, 3 => invOfNat 3
  | 3, 0 => invOfNat 3 + invOfNat 3
  | 3, 3 => invOfNat 3
  | _, _ => 0

theorem xThird_isLottery : IsLottery (xThird (K := K)) := by
  have h13 : (0 : K) ≤ invOfNat 3 := le_of_lt third_pos
  have h23 : (0 : K) ≤ invOfNat 3 + invOfNat 3 := add_nonneg h13 h13
  have h1 : (0 : K) ≤ 1 := le_of_lt (LinearOrderedField.zero_lt_one (K := K))
  refine ⟨fun i g => ?_, fun i => ?_, fun g => ?_⟩
  · rcases fin4_eq_or i with rfl | rfl | rfl | rfl <;>
    rcases fin4_eq_or g with rfl | rfl | rfl | rfl <;>
      simp [xThird, LinearOrderedField.le_refl, h1, h13, h23]
  · rcases fin4_eq_or i with rfl | rfl | rfl | rfl
    · change (0 : K) + 1 + 0 + 0 = 1; rw [LinearOrderedField.zero_add, add_zero, add_zero]
    · change (0 : K) + 0 + (invOfNat 3 + invOfNat 3) + invOfNat 3 = 1
      rw [LinearOrderedField.zero_add, LinearOrderedField.zero_add]; exact third_add_third_add_third
    · change (invOfNat 3 : K) + 0 + invOfNat 3 + invOfNat 3 = 1
      rw [add_zero]; exact third_add_third_add_third
    · change (invOfNat 3 + invOfNat 3 : K) + 0 + 0 + invOfNat 3 = 1
      rw [add_zero, add_zero]; exact third_add_third_add_third
  · rcases fin4_eq_or g with rfl | rfl | rfl | rfl
    · change (0 : K) + 0 + invOfNat 3 + (invOfNat 3 + invOfNat 3) = 1
      rw [LinearOrderedField.zero_add, LinearOrderedField.zero_add, LinearOrderedField.add_comm]
      exact third_add_third_add_third
    · change (1 : K) + 0 + 0 + 0 = 1; rw [add_zero, add_zero, add_zero]
    · change (0 : K) + (invOfNat 3 + invOfNat 3) + invOfNat 3 + 0 = 1
      rw [LinearOrderedField.zero_add, add_zero]; exact third_add_third_add_third
    · change (0 : K) + invOfNat 3 + invOfNat 3 + invOfNat 3 = 1
      rw [LinearOrderedField.zero_add]; exact third_add_third_add_third

theorem one_sub_third : (1 : K) - invOfNat 3 = invOfNat 3 + invOfNat 3 := by
  apply add_right_cancel (c := (invOfNat 3 : K))
  rw [sub_add_cancel, third_add_third_add_third]

theorem two_thirds_add_two_thirds_gt_one :
    (1 : K) < (1 - invOfNat 3) + (1 - invOfNat 3) := by
  rw [one_sub_third, ← third_add_third_add_third]
  have h : (invOfNat 3 : K) + invOfNat 3 + invOfNat 3 + 0 <
           (invOfNat 3 + invOfNat 3 + invOfNat 3) + invOfNat 3 :=
    add_lt_add_left (@third_pos K _) _
  rw [add_zero] at h
  have heq : (invOfNat 3 : K) + invOfNat 3 + (invOfNat 3 + invOfNat 3) =
             invOfNat 3 + invOfNat 3 + invOfNat 3 + invOfNat 3 := by
    simp only [LinearOrderedField.add_assoc]
  rwa [heq]

private theorem xThird_rep_A : IsQuantileRep (xThird (K := K) agentA) prefA (invOfNat 3) itemB := by
  have h := detDist_quantileRep (K := K) itemB prefA (le_of_lt third_pos) third_lt_one
  have heq : xThird (K := K) agentA = detDist itemB := by
    funext g; rcases fin4_eq_or g with rfl | rfl | rfl | rfl <;> rfl
  rwa [heq]

private theorem xThird_rep_B_P0 : IsQuantileRep (xThird (K := K) agentB) prefB (invOfNat 3) itemC := by
  constructor
  · have h : sumStrictlyWorse (xThird (K := K) agentB) prefB itemC = invOfNat 3 := by
      change (0 : K) + 0 + 0 + invOfNat 3 = invOfNat 3
      rw [LinearOrderedField.zero_add, LinearOrderedField.zero_add, LinearOrderedField.zero_add]
    rw [h]; exact LinearOrderedField.le_refl _
  · have h : sumWeaklyWorse (xThird (K := K) agentB) prefB itemC = 1 := by
      change (0 : K) + 0 + (invOfNat 3 + invOfNat 3) + invOfNat 3 = 1
      rw [LinearOrderedField.zero_add, LinearOrderedField.zero_add]; exact third_add_third_add_third
    rw [h]; exact third_lt_one

private theorem xThird_rep_B_PB : IsQuantileRep (xThird (K := K) agentB) prefB' (invOfNat 3) itemC := by
  constructor
  · have h : sumStrictlyWorse (xThird (K := K) agentB) prefB' itemC = invOfNat 3 := by
      change (0 : K) + 0 + 0 + invOfNat 3 = invOfNat 3
      rw [LinearOrderedField.zero_add, LinearOrderedField.zero_add, LinearOrderedField.zero_add]
    rw [h]; exact LinearOrderedField.le_refl _
  · have h : sumWeaklyWorse (xThird (K := K) agentB) prefB' itemC = 1 := by
      change (0 : K) + 0 + (invOfNat 3 + invOfNat 3) + invOfNat 3 = 1
      rw [LinearOrderedField.zero_add, LinearOrderedField.zero_add]; exact third_add_third_add_third
    rw [h]; exact third_lt_one

private theorem xThird_rep_C_P0 : IsQuantileRep (xThird (K := K) agentC) prefC (invOfNat 3) itemC := by
  constructor
  · have h : sumStrictlyWorse (xThird (K := K) agentC) prefC itemC = invOfNat 3 := by
      change (0 : K) + 0 + 0 + invOfNat 3 = invOfNat 3
      rw [LinearOrderedField.zero_add, LinearOrderedField.zero_add, LinearOrderedField.zero_add]
    rw [h]; exact LinearOrderedField.le_refl _
  · have h : sumWeaklyWorse (xThird (K := K) agentC) prefC itemC = invOfNat 3 + invOfNat 3 := by
      change (0 : K) + 0 + invOfNat 3 + invOfNat 3 = invOfNat 3 + invOfNat 3
      rw [LinearOrderedField.zero_add, LinearOrderedField.zero_add]
    rw [h]
    have hlt := add_lt_add_left (@third_pos K _) (invOfNat 3)
    rwa [add_zero] at hlt

private theorem xThird_rep_C_PC : IsQuantileRep (xThird (K := K) agentC) prefC' (invOfNat 3) itemD := by
  constructor
  · have h : sumStrictlyWorse (xThird (K := K) agentC) prefC' itemD = invOfNat 3 := by
      change (invOfNat 3 : K) + 0 + 0 + 0 = invOfNat 3
      rw [add_zero, add_zero, add_zero]
    rw [h]; exact LinearOrderedField.le_refl _
  · have h : sumWeaklyWorse (xThird (K := K) agentC) prefC' itemD = invOfNat 3 + invOfNat 3 := by
      change (invOfNat 3 : K) + 0 + 0 + invOfNat 3 = invOfNat 3 + invOfNat 3
      rw [add_zero, add_zero]
    rw [h]
    have hlt := add_lt_add_left (@third_pos K _) (invOfNat 3)
    rwa [add_zero] at hlt

private theorem xThird_rep_D : IsQuantileRep (xThird (K := K) agentD) prefD (invOfNat 3) itemA := by
  constructor
  · have h : sumStrictlyWorse (xThird (K := K) agentD) prefD itemA = invOfNat 3 := by
      change (0 : K) + 0 + 0 + invOfNat 3 = invOfNat 3
      rw [LinearOrderedField.zero_add, LinearOrderedField.zero_add, LinearOrderedField.zero_add]
    rw [h]; exact LinearOrderedField.le_refl _
  · have h : sumWeaklyWorse (xThird (K := K) agentD) prefD itemA = 1 := by
      change (invOfNat 3 + invOfNat 3 : K) + 0 + 0 + invOfNat 3 = 1
      rw [add_zero, add_zero]; exact third_add_third_add_third
    rw [h]; exact third_lt_one

/-- **Upper Boundary Tightness Theorem (`h = 1/3`)**:
    At `h = 1/3`, the triple `(xThird, xThird, detLottery matchM2)` on `(P0, PB, PC)` is
    feasible, Pareto-efficient at all three profiles, weakly dominates `identicalEndowment (1/3)`
    at all three profiles, and is bidirectionally strategyproof between `P0 ↔ PB` and `P0 ↔ PC`. -/
theorem upper_boundary_third_feasible :
    let h3 : QuantileVec K := fun _ => invOfNat 3
    let e3 := identicalEndowment (K := K) (invOfNat 3)
    let x := xThird (K := K)
    let z := detLottery (K := K) matchM2
    IsLottery e3 ∧
    IsEfficient x profileP0 h3 ∧ WeaklyDominates x e3 profileP0 h3 ∧
    IsEfficient x profilePB h3 ∧ WeaklyDominates x e3 profilePB h3 ∧
    IsEfficient z profilePC h3 ∧ WeaklyDominates z e3 profilePC h3 ∧
    -- Exact representative and 1-based rank-vector witnesses (1,1,2,1) at P0/PB, (1,2,1,1) at PC (0-based Fin 4: (0,0,1,0), (0,1,0,0))
    (IsQuantileRep (x agentA) (profileP0 agentA) (h3 agentA) itemB ∧
     IsQuantileRep (x agentB) (profileP0 agentB) (h3 agentB) itemC ∧
     IsQuantileRep (x agentC) (profileP0 agentC) (h3 agentC) itemC ∧
     IsQuantileRep (x agentD) (profileP0 agentD) (h3 agentD) itemA ∧
     ((profileP0 agentA).rank itemB).val = 0 ∧ ((profileP0 agentB).rank itemC).val = 0 ∧
     ((profileP0 agentC).rank itemC).val = 1 ∧ ((profileP0 agentD).rank itemA).val = 0) ∧
    (IsQuantileRep (x agentA) (profilePB agentA) (h3 agentA) itemB ∧
     IsQuantileRep (x agentB) (profilePB agentB) (h3 agentB) itemC ∧
     IsQuantileRep (x agentC) (profilePB agentC) (h3 agentC) itemC ∧
     IsQuantileRep (x agentD) (profilePB agentD) (h3 agentD) itemA ∧
     ((profilePB agentA).rank itemB).val = 0 ∧ ((profilePB agentB).rank itemC).val = 0 ∧
     ((profilePB agentC).rank itemC).val = 1 ∧ ((profilePB agentD).rank itemA).val = 0) ∧
    (IsQuantileRep (z agentA) (profilePC agentA) (h3 agentA) itemB ∧
     IsQuantileRep (z agentB) (profilePC agentB) (h3 agentB) itemD ∧
     IsQuantileRep (z agentC) (profilePC agentC) (h3 agentC) itemC ∧
     IsQuantileRep (z agentD) (profilePC agentD) (h3 agentD) itemA ∧
     ((profilePC agentA).rank itemB).val = 0 ∧ ((profilePC agentB).rank itemD).val = 1 ∧
     ((profilePC agentC).rank itemC).val = 0 ∧ ((profilePC agentD).rank itemA).val = 0) ∧
    -- Bidirectional strategyproofness across both unilateral deviations (P0 ↔ PB and P0 ↔ PC)
    (∀ rx ry, IsQuantileRep (x agentB) (profileP0 agentB) (h3 agentB) rx →
              IsQuantileRep (x agentB) (profileP0 agentB) (h3 agentB) ry →
              (profileP0 agentB).WeakPrefers rx ry) ∧
    (∀ ry rx, IsQuantileRep (x agentB) (profilePB agentB) (h3 agentB) ry →
              IsQuantileRep (x agentB) (profilePB agentB) (h3 agentB) rx →
              (profilePB agentB).WeakPrefers ry rx) ∧
    (∀ rx rz, IsQuantileRep (x agentC) (profileP0 agentC) (h3 agentC) rx →
              IsQuantileRep (z agentC) (profileP0 agentC) (h3 agentC) rz →
              (profileP0 agentC).WeakPrefers rx rz) ∧
    (∀ rz rx, IsQuantileRep (z agentC) (profilePC agentC) (h3 agentC) rz →
              IsQuantileRep (x agentC) (profilePC agentC) (h3 agentC) rx →
              (profilePC agentC).WeakPrefers rz rx) := by
  intro h3 e3 x z
  have he3 : IsLottery e3 := identicalEndowment_isLottery (le_of_lt third_pos) (le_of_lt third_lt_half)
  have hx : IsLottery x := xThird_isLottery
  have hz : IsLottery z := detLottery_isLottery matchM2_bijective
  have hxEff_P0 : IsEfficient x profileP0 h3 := by
    refine ⟨hx, fun ⟨w, hw, hwDom, i, hi⟩ => ?_⟩
    obtain ⟨rwD, hrwD⟩ := exists_quantileRep (hw.rowDist agentD) prefD (le_of_lt third_pos) third_lt_one
    have hD_w : 1 - invOfNat 3 ≤ w agentD itemA := by
      have hle := hwDom agentD rwD itemA hrwD xThird_rep_D
      have := (quantileRep_weakPref_iff (hw.rowDist agentD) prefD hrwD itemA).mp hle
      rwa [sumWB_prefD_a] at this
    rcases fin4_eq_or i with rfl | rfl | rfl | rfl
    · obtain ⟨rwA, hrwA⟩ := exists_quantileRep (hw.rowDist agentA) prefA (le_of_lt third_pos) third_lt_one
      exact not_prefers_top prefA rfl (hi rwA itemB hrwA xThird_rep_A)
    · obtain ⟨rwB, hrwB⟩ := exists_quantileRep (hw.rowDist agentB) prefB (le_of_lt third_pos) third_lt_one
      exact not_prefers_top prefB rfl (hi rwB itemC hrwB xThird_rep_B_P0)
    · obtain ⟨rwC, hrwC⟩ := exists_quantileRep (hw.rowDist agentC) prefC (le_of_lt third_pos) third_lt_one
      have hrwCa := eq_itemA_of_prefC_prefers_c (hi rwC itemC hrwC xThird_rep_C_P0)
      subst hrwCa
      have hC_w : 1 - invOfNat 3 ≤ w agentC itemA := by
        have := (quantileRep_weakPref_iff (hw.rowDist agentC) prefC hrwC itemA).mp (prefC.weakPrefers_refl itemA)
        rwa [sumWB_prefC_a] at this
      exact not_lt_of_le (LinearOrderedField.le_trans (add_le_add hC_w hD_w) (col_a_pair_bound hw))
        two_thirds_add_two_thirds_gt_one
    · obtain ⟨rwD', hrwD'⟩ := exists_quantileRep (hw.rowDist agentD) prefD (le_of_lt third_pos) third_lt_one
      exact not_prefers_top prefD rfl (hi rwD' itemA hrwD' xThird_rep_D)
  have hxEff_PB : IsEfficient x profilePB h3 := by
    refine ⟨hx, fun ⟨w, hw, hwDom, i, hi⟩ => ?_⟩
    obtain ⟨rwD, hrwD⟩ := exists_quantileRep (hw.rowDist agentD) prefD (le_of_lt third_pos) third_lt_one
    have hD_w : 1 - invOfNat 3 ≤ w agentD itemA := by
      have hle := hwDom agentD rwD itemA hrwD xThird_rep_D
      have := (quantileRep_weakPref_iff (hw.rowDist agentD) prefD hrwD itemA).mp hle
      rwa [sumWB_prefD_a] at this
    rcases fin4_eq_or i with rfl | rfl | rfl | rfl
    · obtain ⟨rwA, hrwA⟩ := exists_quantileRep (hw.rowDist agentA) prefA (le_of_lt third_pos) third_lt_one
      exact not_prefers_top prefA rfl (hi rwA itemB hrwA xThird_rep_A)
    · obtain ⟨rwB, hrwB⟩ := exists_quantileRep (hw.rowDist agentB) prefB' (le_of_lt third_pos) third_lt_one
      exact not_prefers_top prefB' rfl (hi rwB itemC hrwB xThird_rep_B_PB)
    · obtain ⟨rwC, hrwC⟩ := exists_quantileRep (hw.rowDist agentC) prefC (le_of_lt third_pos) third_lt_one
      have hrwCa := eq_itemA_of_prefC_prefers_c (hi rwC itemC hrwC xThird_rep_C_P0)
      subst hrwCa
      have hC_w : 1 - invOfNat 3 ≤ w agentC itemA := by
        have := (quantileRep_weakPref_iff (hw.rowDist agentC) prefC hrwC itemA).mp (prefC.weakPrefers_refl itemA)
        rwa [sumWB_prefC_a] at this
      exact not_lt_of_le (LinearOrderedField.le_trans (add_le_add hC_w hD_w) (col_a_pair_bound hw))
        two_thirds_add_two_thirds_gt_one
    · obtain ⟨rwD', hrwD'⟩ := exists_quantileRep (hw.rowDist agentD) prefD (le_of_lt third_pos) third_lt_one
      exact not_prefers_top prefD rfl (hi rwD' itemA hrwD' xThird_rep_D)
  have hzEff_PC : IsEfficient z profilePC h3 := by
    refine ⟨hz, fun ⟨w, hw, hwDom, i, hi⟩ => ?_⟩
    obtain ⟨rwC, hrwC⟩ := exists_quantileRep (hw.rowDist agentC) prefC' (le_of_lt third_pos) third_lt_one
    have hC_w : 1 - invOfNat 3 ≤ w agentC itemC := by
      have hle := hwDom agentC rwC itemC hrwC (detDist_quantileRep itemC prefC' (le_of_lt third_pos) third_lt_one)
      have := (quantileRep_weakPref_iff (hw.rowDist agentC) prefC' hrwC itemC).mp hle
      rwa [sumWB_prefC'_c] at this
    rcases fin4_eq_or i with rfl | rfl | rfl | rfl
    · obtain ⟨rwA, hrwA⟩ := exists_quantileRep (hw.rowDist agentA) prefA (le_of_lt third_pos) third_lt_one
      exact not_prefers_top prefA rfl (hi rwA itemB hrwA (detDist_quantileRep itemB prefA (le_of_lt third_pos) third_lt_one))
    · obtain ⟨rwB, hrwB⟩ := exists_quantileRep (hw.rowDist agentB) prefB (le_of_lt third_pos) third_lt_one
      have hrwBc := eq_itemC_of_prefB_prefers_d (hi rwB itemD hrwB (detDist_quantileRep itemD prefB (le_of_lt third_pos) third_lt_one))
      subst hrwBc
      have hB_w : 1 - invOfNat 3 ≤ w agentB itemC := by
        have := (quantileRep_weakPref_iff (hw.rowDist agentB) prefB hrwB itemC).mp (prefB.weakPrefers_refl itemC)
        rwa [sumWB_prefB_c] at this
      exact not_lt_of_le (LinearOrderedField.le_trans (add_le_add hB_w hC_w) (col_c_pair_bound hw))
        two_thirds_add_two_thirds_gt_one
    · obtain ⟨rwC', hrwC'⟩ := exists_quantileRep (hw.rowDist agentC) prefC' (le_of_lt third_pos) third_lt_one
      exact not_prefers_top prefC' rfl (hi rwC' itemC hrwC' (detDist_quantileRep itemC prefC' (le_of_lt third_pos) third_lt_one))
    · obtain ⟨rwD, hrwD⟩ := exists_quantileRep (hw.rowDist agentD) prefD (le_of_lt third_pos) third_lt_one
      exact not_prefers_top prefD rfl (hi rwD itemA hrwD (detDist_quantileRep itemA prefD (le_of_lt third_pos) third_lt_one))
  have hxIR_P0 : WeaklyDominates x e3 profileP0 h3 := by
    intro i rx re hrx hre
    rcases fin4_eq_or i with rfl | rfl | rfl | rfl
    · have := quantileRep_unique (hx.rowDist agentA) prefA (invOfNat 3) hrx xThird_rep_A
      subst this; change prefA.WeakPrefers itemB re; rcases fin4_eq_or re with rfl | rfl | rfl | rfl <;> decide
    · have := quantileRep_unique (hx.rowDist agentB) prefB (invOfNat 3) hrx xThird_rep_B_P0
      subst this; change prefB.WeakPrefers itemC re; rcases fin4_eq_or re with rfl | rfl | rfl | rfl <;> decide
    · have := quantileRep_unique (hx.rowDist agentC) prefC (invOfNat 3) hrx xThird_rep_C_P0
      subst this
      have hneA : re ≠ itemA := by
        intro heq; subst heq
        have := (quantileRep_weakPref_iff (he3.rowDist agentC) prefC hre itemA).mp (prefC.weakPrefers_refl itemA)
        rw [sumWB_prefC_a] at this
        change 1 - invOfNat 3 ≤ (0 : K) at this
        rw [one_sub_third] at this
        exact not_lt_of_le this (add_pos third_pos third_pos)
      exact prefC_weak_c_of_ne_a hneA
    · have := quantileRep_unique (hx.rowDist agentD) prefD (invOfNat 3) hrx xThird_rep_D
      subst this; change prefD.WeakPrefers itemA re; rcases fin4_eq_or re with rfl | rfl | rfl | rfl <;> decide
  have hxIR_PB : WeaklyDominates x e3 profilePB h3 := by
    intro i rx re hrx hre
    rcases fin4_eq_or i with rfl | rfl | rfl | rfl
    · have := quantileRep_unique (hx.rowDist agentA) prefA (invOfNat 3) hrx xThird_rep_A
      subst this; change prefA.WeakPrefers itemB re; rcases fin4_eq_or re with rfl | rfl | rfl | rfl <;> decide
    · have := quantileRep_unique (hx.rowDist agentB) prefB' (invOfNat 3) hrx xThird_rep_B_PB
      subst this; change prefB'.WeakPrefers itemC re; rcases fin4_eq_or re with rfl | rfl | rfl | rfl <;> decide
    · exact hxIR_P0 agentC rx re hrx hre
    · have := quantileRep_unique (hx.rowDist agentD) prefD (invOfNat 3) hrx xThird_rep_D
      subst this; change prefD.WeakPrefers itemA re; rcases fin4_eq_or re with rfl | rfl | rfl | rfl <;> decide
  have hzIR_PC : WeaklyDominates z e3 profilePC h3 := by
    intro i rz re hrz hre
    rcases fin4_eq_or i with rfl | rfl | rfl | rfl
    · have := quantileRep_unique (hz.rowDist agentA) prefA (invOfNat 3) hrz
        (detDist_quantileRep itemB prefA (le_of_lt third_pos) third_lt_one)
      subst this; change prefA.WeakPrefers itemB re; rcases fin4_eq_or re with rfl | rfl | rfl | rfl <;> decide
    · have := quantileRep_unique (hz.rowDist agentB) prefB (invOfNat 3) hrz
        (detDist_quantileRep itemD prefB (le_of_lt third_pos) third_lt_one)
      subst this
      have hneC : re ≠ itemC := by
        intro heq; subst heq
        have := (quantileRep_weakPref_iff (he3.rowDist agentB) prefB hre itemC).mp (prefB.weakPrefers_refl itemC)
        rw [sumWB_prefB_c] at this
        change 1 - invOfNat 3 ≤ invOfNat 2 at this
        have hlt : (invOfNat 2 : K) < 1 - invOfNat 3 := by
          rw [← one_sub_half]; exact sub_lt_sub_left third_lt_half 1
        exact not_lt_of_le this hlt
      exact prefB_weak_d_of_ne_c hneC
    · have := quantileRep_unique (hz.rowDist agentC) prefC' (invOfNat 3) hrz
        (detDist_quantileRep itemC prefC' (le_of_lt third_pos) third_lt_one)
      subst this; change prefC'.WeakPrefers itemC re; rcases fin4_eq_or re with rfl | rfl | rfl | rfl <;> decide
    · have := quantileRep_unique (hz.rowDist agentD) prefD (invOfNat 3) hrz
        (detDist_quantileRep itemA prefD (le_of_lt third_pos) third_lt_one)
      subst this; change prefD.WeakPrefers itemA re; rcases fin4_eq_or re with rfl | rfl | rfl | rfl <;> decide
  refine ⟨he3, hxEff_P0, hxIR_P0, hxEff_PB, hxIR_PB, hzEff_PC, hzIR_PC, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨xThird_rep_A, xThird_rep_B_P0, xThird_rep_C_P0, xThird_rep_D, rfl, rfl, rfl, rfl⟩
  · exact ⟨xThird_rep_A, xThird_rep_B_PB, xThird_rep_C_P0, xThird_rep_D, rfl, rfl, rfl, rfl⟩
  · exact ⟨detDist_quantileRep itemB prefA (le_of_lt third_pos) third_lt_one,
           detDist_quantileRep itemD prefB (le_of_lt third_pos) third_lt_one,
           detDist_quantileRep itemC prefC' (le_of_lt third_pos) third_lt_one,
           detDist_quantileRep itemA prefD (le_of_lt third_pos) third_lt_one,
           rfl, rfl, rfl, rfl⟩
  · intro rx ry hrx hry
    have := quantileRep_unique (hx.rowDist agentB) prefB (invOfNat 3) hrx hry
    subst this; exact prefB.weakPrefers_refl _
  · intro ry rx hry hrx
    have := quantileRep_unique (hx.rowDist agentB) prefB' (invOfNat 3) hry hrx
    subst this; exact prefB'.weakPrefers_refl _
  · intro rx rz hrx hrz
    have hxC := quantileRep_unique (hx.rowDist agentC) prefC (invOfNat 3) hrx xThird_rep_C_P0
    have hzC := quantileRep_unique (hz.rowDist agentC) prefC (invOfNat 3) hrz
      (detDist_quantileRep itemC prefC (le_of_lt third_pos) third_lt_one)
    subst hxC; subst hzC; exact prefC.weakPrefers_refl _
  · intro rz rx hrz hrx
    have hzC := quantileRep_unique (hz.rowDist agentC) prefC' (invOfNat 3) hrz
      (detDist_quantileRep itemC prefC' (le_of_lt third_pos) third_lt_one)
    have hxC := quantileRep_unique (hx.rowDist agentC) prefC' (invOfNat 3) hrx xThird_rep_C_PC
    subst hzC; subst hxC; change prefC'.WeakPrefers itemC itemD; decide

/-! ### 2. Minimality / Single-Deviation Ablation Theorems -/

/-- **Ablation 1 (Only `B` deviates — dropping `PC`)**:
    For every `h ∈ [1/4, 1/3)` with `identicalEndowment h`, returning the deterministic matching
    `matchM1 = (b, c, d, a)` on BOTH `P0` and `PB` is feasible, Pareto-efficient at both profiles,
    endowment-dominating at both profiles, and trivially strategyproof between `P0` and `PB`. -/
theorem ablation_only_B_deviation_feasible {h : K}
    (hlo : invOfNat 4 ≤ h) (hhi : h < invOfNat 3) :
    let hv : QuantileVec K := fun _ => h
    let e := identicalEndowment h
    let m1 := detLottery (K := K) matchM1
    IsEfficient m1 profileP0 hv ∧ WeaklyDominates m1 e profileP0 hv ∧
    IsEfficient m1 profilePB hv ∧ WeaklyDominates m1 e profilePB hv ∧
    (∀ rx ry, IsQuantileRep (m1 agentB) (profileP0 agentB) (hv agentB) rx →
              IsQuantileRep (m1 agentB) (profileP0 agentB) (hv agentB) ry →
              (profileP0 agentB).WeakPrefers rx ry) ∧
    (∀ ry rx, IsQuantileRep (m1 agentB) (profilePB agentB) (hv agentB) ry →
              IsQuantileRep (m1 agentB) (profilePB agentB) (hv agentB) rx →
              (profilePB agentB).WeakPrefers ry rx) := by
  intro hv e m1
  have hh0 : (0 : K) ≤ h := LinearOrderedField.le_trans (le_of_lt quarter_pos) hlo
  have hh2 : h ≤ invOfNat 2 := LinearOrderedField.le_trans (le_of_lt hhi) (le_of_lt third_lt_half)
  have hh1 : h < 1 := lt_trans hhi third_lt_one
  have he : IsLottery e := identicalEndowment_isLottery hh0 hh2
  have hm1 : IsLottery m1 := detLottery_isLottery matchM1_bijective
  have h3h : h + h + h < 1 := by
    rw [← third_add_third_add_third]; exact add_lt_add (add_lt_add hhi hhi) hhi
  have hlt2 : ofNat 2 < (1 - h) + (1 - h) + (1 - h) := two_lt_sum_one_sub h3h
  have hhalf_lt_q : (invOfNat 2 : K) < 1 - h := by
    rw [← one_sub_half]; exact sub_lt_sub_left (lt_trans hhi third_lt_half) 1
  have eff_of_Bpref : ∀ pB : StrictPref, pB.rank itemC = ⟨0, by decide⟩ →
      IsEfficient m1 (updateProfile profileP0 agentB pB) hv := by
    intro pB hpBc
    refine ⟨hm1, fun ⟨w, hw, hwDom, i, hi⟩ => ?_⟩
    obtain ⟨rwD, hrwD⟩ := exists_quantileRep (hw.rowDist agentD) prefD hh0 hh1
    have hD_w : 1 - h ≤ w agentD itemA := by
      have hle := hwDom agentD rwD itemA hrwD (detDist_quantileRep itemA prefD hh0 hh1)
      have := (quantileRep_weakPref_iff (hw.rowDist agentD) prefD hrwD itemA).mp hle
      rwa [sumWB_prefD_a] at this
    obtain ⟨rwB, hrwB⟩ := exists_quantileRep (hw.rowDist agentB) pB hh0 hh1
    have hB_w : 1 - h ≤ w agentB itemC := by
      have hle := hwDom agentB rwB itemC hrwB (detDist_quantileRep itemC pB hh0 hh1)
      have := (quantileRep_weakPref_iff (hw.rowDist agentB) pB hrwB itemC).mp hle
      have hsumB : sumWeaklyBetter (w agentB) pB itemC = w agentB itemC := by
        unfold sumWeaklyBetter
        have honly : ∀ g : Item, (if pB.WeakPrefers g itemC then w agentB g else 0) =
            (if g = itemC then w agentB itemC else 0) := by
          intro g
          by_cases hg : g = itemC
          · subst hg; simp [pB.weakPrefers_refl]
          · have hnw : ¬ pB.WeakPrefers g itemC := by
              intro hwg
              have hval : (pB.rank g).val ≤ 0 := by simpa [StrictPref.WeakPrefers, hpBc] using hwg
              have h0 : pB.rank g = pB.rank itemC := Fin.ext (by rw [hpBc]; exact Nat.eq_zero_of_le_zero hval)
              exact hg (pB.rank_inj g itemC h0)
            simp [hg, hnw]
        rw [sumItems_congr honly]
        unfold sumItems; simp [itemA, itemB, itemC, itemD, LinearOrderedField.zero_add, add_zero]
      rwa [hsumB] at this
    rcases fin4_eq_or i with rfl | rfl | rfl | rfl
    · obtain ⟨rwA, hrwA⟩ := exists_quantileRep (hw.rowDist agentA) prefA hh0 hh1
      exact not_prefers_top prefA rfl (hi rwA itemB hrwA (detDist_quantileRep itemB prefA hh0 hh1))
    · obtain ⟨rwB', hrwB'⟩ := exists_quantileRep (hw.rowDist agentB) pB hh0 hh1
      exact not_prefers_top pB hpBc (hi rwB' itemC hrwB' (detDist_quantileRep itemC pB hh0 hh1))
    · obtain ⟨rwC, hrwC⟩ := exists_quantileRep (hw.rowDist agentC) prefC hh0 hh1
      have hCc := prefC_weak_c_of_prefers_d (hi rwC itemD hrwC (detDist_quantileRep itemD prefC hh0 hh1))
      have hC_w : 1 - h ≤ w agentC itemA + w agentC itemC := by
        have := (quantileRep_weakPref_iff (hw.rowDist agentC) prefC hrwC itemC).mp hCc
        rwa [sumWB_prefC_c] at this
      exact not_lt_of_le (LinearOrderedField.le_trans (add_le_add (add_le_add hD_w hB_w) hC_w) (cap_ac_tight_bound hw)) hlt2
    · obtain ⟨rwD', hrwD'⟩ := exists_quantileRep (hw.rowDist agentD) prefD hh0 hh1
      exact not_prefers_top prefD rfl (hi rwD' itemA hrwD' (detDist_quantileRep itemA prefD hh0 hh1))
  have hp0_eq : updateProfile profileP0 agentB prefB = profileP0 := by
    funext i; rcases fin4_eq_or i with rfl | rfl | rfl | rfl <;> rfl
  have hm1Eff_P0 : IsEfficient m1 profileP0 hv := by
    rw [← hp0_eq]; exact eff_of_Bpref prefB rfl
  have hm1Eff_PB : IsEfficient m1 profilePB hv := eff_of_Bpref prefB' rfl
  have ir_C : ∀ rx re, IsQuantileRep (m1 agentC) prefC h rx →
      IsQuantileRep (e agentC) prefC h re → prefC.WeakPrefers rx re := by
    intro rx re hrx hre
    have hrxD := quantileRep_unique (hm1.rowDist agentC) prefC h hrx (detDist_quantileRep itemD prefC hh0 hh1)
    subst hrxD
    have hne : ¬ prefC.WeakPrefers re itemC := by
      intro hwc
      have := (quantileRep_weakPref_iff (he.rowDist agentC) prefC hre itemC).mp hwc
      rw [sumWB_prefC_c] at this
      change 1 - h ≤ (0 : K) + invOfNat 2 at this
      rw [LinearOrderedField.zero_add] at this
      exact not_lt_of_le this hhalf_lt_q
    exact prefC_weak_d_of_not_weak_c hne
  refine ⟨hm1Eff_P0, ?_, hm1Eff_PB, ?_, ?_, ?_⟩
  · intro i rx re hrx hre
    rcases fin4_eq_or i with rfl | rfl | rfl | rfl
    · have := quantileRep_unique (hm1.rowDist agentA) prefA h hrx (detDist_quantileRep itemB prefA hh0 hh1)
      subst this; change prefA.WeakPrefers itemB re; rcases fin4_eq_or re with rfl | rfl | rfl | rfl <;> decide
    · have := quantileRep_unique (hm1.rowDist agentB) prefB h hrx (detDist_quantileRep itemC prefB hh0 hh1)
      subst this; change prefB.WeakPrefers itemC re; rcases fin4_eq_or re with rfl | rfl | rfl | rfl <;> decide
    · exact ir_C rx re hrx hre
    · have := quantileRep_unique (hm1.rowDist agentD) prefD h hrx (detDist_quantileRep itemA prefD hh0 hh1)
      subst this; change prefD.WeakPrefers itemA re; rcases fin4_eq_or re with rfl | rfl | rfl | rfl <;> decide
  · intro i rx re hrx hre
    rcases fin4_eq_or i with rfl | rfl | rfl | rfl
    · have := quantileRep_unique (hm1.rowDist agentA) prefA h hrx (detDist_quantileRep itemB prefA hh0 hh1)
      subst this; change prefA.WeakPrefers itemB re; rcases fin4_eq_or re with rfl | rfl | rfl | rfl <;> decide
    · have := quantileRep_unique (hm1.rowDist agentB) prefB' h hrx (detDist_quantileRep itemC prefB' hh0 hh1)
      subst this; change prefB'.WeakPrefers itemC re; rcases fin4_eq_or re with rfl | rfl | rfl | rfl <;> decide
    · exact ir_C rx re hrx hre
    · have := quantileRep_unique (hm1.rowDist agentD) prefD h hrx (detDist_quantileRep itemA prefD hh0 hh1)
      subst this; change prefD.WeakPrefers itemA re; rcases fin4_eq_or re with rfl | rfl | rfl | rfl <;> decide
  · intro rx ry hrx hry
    have := quantileRep_unique (hm1.rowDist agentB) prefB h hrx hry
    subst this; exact prefB.weakPrefers_refl _
  · intro ry rx hry hrx
    have := quantileRep_unique (hm1.rowDist agentB) prefB' h hry hrx
    subst this; exact prefB'.weakPrefers_refl _

/-- **Ablation 2 (Only `C` deviates — dropping `PB`)**:
    For every `h ∈ [1/4, 1/3)` with `identicalEndowment h`, returning the deterministic matching
    `matchM2 = (b, d, c, a)` on BOTH `P0` and `PC` is feasible, Pareto-efficient at both profiles,
    endowment-dominating at both profiles, and trivially strategyproof between `P0` and `PC`. -/
theorem ablation_only_C_deviation_feasible {h : K}
    (hlo : invOfNat 4 ≤ h) (hhi : h < invOfNat 3) :
    let hv : QuantileVec K := fun _ => h
    let e := identicalEndowment h
    let m2 := detLottery (K := K) matchM2
    IsEfficient m2 profileP0 hv ∧ WeaklyDominates m2 e profileP0 hv ∧
    IsEfficient m2 profilePC hv ∧ WeaklyDominates m2 e profilePC hv ∧
    (∀ rx rz, IsQuantileRep (m2 agentC) (profileP0 agentC) (hv agentC) rx →
              IsQuantileRep (m2 agentC) (profileP0 agentC) (hv agentC) rz →
              (profileP0 agentC).WeakPrefers rx rz) ∧
    (∀ rz rx, IsQuantileRep (m2 agentC) (profilePC agentC) (hv agentC) rz →
              IsQuantileRep (m2 agentC) (profilePC agentC) (hv agentC) rx →
              (profilePC agentC).WeakPrefers rz rx) := by
  intro hv e m2
  have hh0 : (0 : K) ≤ h := LinearOrderedField.le_trans (le_of_lt quarter_pos) hlo
  have hh2 : h ≤ invOfNat 2 := LinearOrderedField.le_trans (le_of_lt hhi) (le_of_lt third_lt_half)
  have hh1 : h < 1 := lt_trans hhi third_lt_one
  have he : IsLottery e := identicalEndowment_isLottery hh0 hh2
  have hm2 : IsLottery m2 := detLottery_isLottery matchM2_bijective
  have h3h : h + h + h < 1 := by
    rw [← third_add_third_add_third]; exact add_lt_add (add_lt_add hhi hhi) hhi
  have hlt2 : ofNat 2 < (1 - h) + (1 - h) + (1 - h) := two_lt_sum_one_sub h3h
  have hlt1 : (1 : K) < (1 - h) + (1 - h) := by
    have h2 : (1 : K) < (1 - invOfNat 3) + (1 - invOfNat 3) := two_thirds_add_two_thirds_gt_one
    have hsub : (1 : K) - invOfNat 3 < 1 - h := sub_lt_sub_left hhi 1
    exact lt_trans h2 (add_lt_add hsub hsub)
  have hhalf_lt_q : (invOfNat 2 : K) < 1 - h := by
    rw [← one_sub_half]; exact sub_lt_sub_left (lt_trans hhi third_lt_half) 1
  have hm2Eff_P0 : IsEfficient m2 profileP0 hv := by
    refine ⟨hm2, fun ⟨w, hw, hwDom, i, hi⟩ => ?_⟩
    obtain ⟨rwD, hrwD⟩ := exists_quantileRep (hw.rowDist agentD) prefD hh0 hh1
    have hD_w : 1 - h ≤ w agentD itemA := by
      have hle := hwDom agentD rwD itemA hrwD (detDist_quantileRep itemA prefD hh0 hh1)
      have := (quantileRep_weakPref_iff (hw.rowDist agentD) prefD hrwD itemA).mp hle
      rwa [sumWB_prefD_a] at this
    obtain ⟨rwC, hrwC⟩ := exists_quantileRep (hw.rowDist agentC) prefC hh0 hh1
    have hC_w : 1 - h ≤ w agentC itemA + w agentC itemC := by
      have hle := hwDom agentC rwC itemC hrwC (detDist_quantileRep itemC prefC hh0 hh1)
      have := (quantileRep_weakPref_iff (hw.rowDist agentC) prefC hrwC itemC).mp hle
      rwa [sumWB_prefC_c] at this
    rcases fin4_eq_or i with rfl | rfl | rfl | rfl
    · obtain ⟨rwA, hrwA⟩ := exists_quantileRep (hw.rowDist agentA) prefA hh0 hh1
      exact not_prefers_top prefA rfl (hi rwA itemB hrwA (detDist_quantileRep itemB prefA hh0 hh1))
    · obtain ⟨rwB, hrwB⟩ := exists_quantileRep (hw.rowDist agentB) prefB hh0 hh1
      have hrwBc := eq_itemC_of_prefB_prefers_d (hi rwB itemD hrwB (detDist_quantileRep itemD prefB hh0 hh1))
      subst hrwBc
      have hB_w : 1 - h ≤ w agentB itemC := by
        have := (quantileRep_weakPref_iff (hw.rowDist agentB) prefB hrwB itemC).mp (prefB.weakPrefers_refl itemC)
        rwa [sumWB_prefB_c] at this
      exact not_lt_of_le (LinearOrderedField.le_trans (add_le_add (add_le_add hD_w hB_w) hC_w) (cap_ac_tight_bound hw)) hlt2
    · obtain ⟨rwC', hrwC'⟩ := exists_quantileRep (hw.rowDist agentC) prefC hh0 hh1
      have hrwCa := eq_itemA_of_prefC_prefers_c (hi rwC' itemC hrwC' (detDist_quantileRep itemC prefC hh0 hh1))
      subst hrwCa
      have hCa_w : 1 - h ≤ w agentC itemA := by
        have := (quantileRep_weakPref_iff (hw.rowDist agentC) prefC hrwC' itemA).mp (prefC.weakPrefers_refl itemA)
        rwa [sumWB_prefC_a] at this
      exact not_lt_of_le (LinearOrderedField.le_trans (add_le_add hCa_w hD_w) (col_a_pair_bound hw)) hlt1
    · obtain ⟨rwD', hrwD'⟩ := exists_quantileRep (hw.rowDist agentD) prefD hh0 hh1
      exact not_prefers_top prefD rfl (hi rwD' itemA hrwD' (detDist_quantileRep itemA prefD hh0 hh1))
  have hm2Eff_PC : IsEfficient m2 profilePC hv := by
    refine ⟨hm2, fun ⟨w, hw, hwDom, i, hi⟩ => ?_⟩
    obtain ⟨rwC, hrwC⟩ := exists_quantileRep (hw.rowDist agentC) prefC' hh0 hh1
    have hC_w : 1 - h ≤ w agentC itemC := by
      have hle := hwDom agentC rwC itemC hrwC (detDist_quantileRep itemC prefC' hh0 hh1)
      have := (quantileRep_weakPref_iff (hw.rowDist agentC) prefC' hrwC itemC).mp hle
      rwa [sumWB_prefC'_c] at this
    rcases fin4_eq_or i with rfl | rfl | rfl | rfl
    · obtain ⟨rwA, hrwA⟩ := exists_quantileRep (hw.rowDist agentA) prefA hh0 hh1
      exact not_prefers_top prefA rfl (hi rwA itemB hrwA (detDist_quantileRep itemB prefA hh0 hh1))
    · obtain ⟨rwB, hrwB⟩ := exists_quantileRep (hw.rowDist agentB) prefB hh0 hh1
      have hrwBc := eq_itemC_of_prefB_prefers_d (hi rwB itemD hrwB (detDist_quantileRep itemD prefB hh0 hh1))
      subst hrwBc
      have hB_w : 1 - h ≤ w agentB itemC := by
        have := (quantileRep_weakPref_iff (hw.rowDist agentB) prefB hrwB itemC).mp (prefB.weakPrefers_refl itemC)
        rwa [sumWB_prefB_c] at this
      exact not_lt_of_le (LinearOrderedField.le_trans (add_le_add hB_w hC_w) (col_c_pair_bound hw)) hlt1
    · obtain ⟨rwC', hrwC'⟩ := exists_quantileRep (hw.rowDist agentC) prefC' hh0 hh1
      exact not_prefers_top prefC' rfl (hi rwC' itemC hrwC' (detDist_quantileRep itemC prefC' hh0 hh1))
    · obtain ⟨rwD, hrwD⟩ := exists_quantileRep (hw.rowDist agentD) prefD hh0 hh1
      exact not_prefers_top prefD rfl (hi rwD itemA hrwD (detDist_quantileRep itemA prefD hh0 hh1))
  have ir_B : ∀ rx re, IsQuantileRep (m2 agentB) prefB h rx →
      IsQuantileRep (e agentB) prefB h re → prefB.WeakPrefers rx re := by
    intro rx re hrx hre
    have hrxD := quantileRep_unique (hm2.rowDist agentB) prefB h hrx (detDist_quantileRep itemD prefB hh0 hh1)
    subst hrxD
    have hneC : re ≠ itemC := by
      intro heq; subst heq
      have := (quantileRep_weakPref_iff (he.rowDist agentB) prefB hre itemC).mp (prefB.weakPrefers_refl itemC)
      rw [sumWB_prefB_c] at this
      change 1 - h ≤ invOfNat 2 at this
      exact not_lt_of_le this hhalf_lt_q
    exact prefB_weak_d_of_ne_c hneC
  refine ⟨hm2Eff_P0, ?_, hm2Eff_PC, ?_, ?_, ?_⟩
  · intro i rx re hrx hre
    rcases fin4_eq_or i with rfl | rfl | rfl | rfl
    · have := quantileRep_unique (hm2.rowDist agentA) prefA h hrx (detDist_quantileRep itemB prefA hh0 hh1)
      subst this; change prefA.WeakPrefers itemB re; rcases fin4_eq_or re with rfl | rfl | rfl | rfl <;> decide
    · exact ir_B rx re hrx hre
    · have := quantileRep_unique (hm2.rowDist agentC) prefC h hrx (detDist_quantileRep itemC prefC hh0 hh1)
      subst this
      have hneA : re ≠ itemA := by
        intro heq; subst heq
        have := (quantileRep_weakPref_iff (he.rowDist agentC) prefC hre itemA).mp (prefC.weakPrefers_refl itemA)
        rw [sumWB_prefC_a] at this
        change 1 - h ≤ (0 : K) at this
        exact not_lt_of_le this (sub_pos_of_lt hh1)
      exact prefC_weak_c_of_ne_a hneA
    · have := quantileRep_unique (hm2.rowDist agentD) prefD h hrx (detDist_quantileRep itemA prefD hh0 hh1)
      subst this; change prefD.WeakPrefers itemA re; rcases fin4_eq_or re with rfl | rfl | rfl | rfl <;> decide
  · intro i rx re hrx hre
    rcases fin4_eq_or i with rfl | rfl | rfl | rfl
    · have := quantileRep_unique (hm2.rowDist agentA) prefA h hrx (detDist_quantileRep itemB prefA hh0 hh1)
      subst this; change prefA.WeakPrefers itemB re; rcases fin4_eq_or re with rfl | rfl | rfl | rfl <;> decide
    · exact ir_B rx re hrx hre
    · have := quantileRep_unique (hm2.rowDist agentC) prefC' h hrx (detDist_quantileRep itemC prefC' hh0 hh1)
      subst this; change prefC'.WeakPrefers itemC re; rcases fin4_eq_or re with rfl | rfl | rfl | rfl <;> decide
    · have := quantileRep_unique (hm2.rowDist agentD) prefD h hrx (detDist_quantileRep itemA prefD hh0 hh1)
      subst this; change prefD.WeakPrefers itemA re; rcases fin4_eq_or re with rfl | rfl | rfl | rfl <;> decide
  · intro rx rz hrx hrz
    have := quantileRep_unique (hm2.rowDist agentC) prefC h hrx hrz
    subst this; exact prefC.weakPrefers_refl _
  · intro rz rx hrz hrx
    have := quantileRep_unique (hm2.rowDist agentC) prefC' h hrz hrx
    subst this; exact prefC'.weakPrefers_refl _

end Boundaries
end QuantileMatching
