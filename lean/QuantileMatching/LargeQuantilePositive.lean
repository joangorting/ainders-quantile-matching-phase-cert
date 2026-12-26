/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.

Large-Quantile Positive Compatibility (`h ∈ [1/2, 1)`) in Pure Zero-Mathlib Lean 4.36.0:
  1. Trivial Uniform-Lottery Positive Theorem (`h ∈ [3/4, 1)`):
     For every `h ∈ [3/4, 1)` and every doubly stochastic endowment `e`, the constant
     uniform lottery `u_{i,g} = 1/4` gives every agent her top choice (`rank = 0`), and
     is therefore lottery Pareto-efficient, weakly dominates `e`, and is strategyproof.
  2. Priority-Capped Top-Choice Mechanism (`h ∈ [1/2, 3/4)`):
     With `q = 1 - h ∈ (1/4, 1/2]` and capacity cap `k ∈ {2, 3}` satisfying
     `k * q ≤ 1 < (k + 1) * q`, each item prioritizes endowment-favored agents (`e_{ig} ≥ q`)
     ahead of non-favored agents (breaking ties by agent index) and selects up to `k`
     top-choice claimants. Selected agents target their top choice `top₁(i)`; unselected
     agents target their second choice `top₂(i)`. The explicit closed-form doubly stochastic
     lottery
       `x_{ig} = (if g = t(i) then q else 0) + (1 - c_g * q) / 4`
     is proved to be valid, lottery Pareto-efficient, endowment-dominating, and strategyproof
     over ANY linearly ordered field `K`.
  3. Unified Large-Quantile Positive Theorem (`positive_large_quantile_mechanism`):
     Compatibility holds for ALL `h ∈ [1/2, 1)` and ALL `4 × 4` doubly stochastic endowments `e`.
-/
import QuantileMatching.ZeroQuantileTTC

namespace QuantileMatching

open LOF

section LargeQuantile

variable {K : Type} [LinearOrderedField K]

/-! ### Part 1: Rank-0 and Rank-1 Quantile Representative Lemmas -/

/-- Convenience: top choice (rank 0) of strict preference `p`. -/
def topItem (p : StrictPref) : Item := p.itemAt ⟨0, by decide⟩

/-- Convenience: second choice (rank 1) of strict preference `p`. -/
def secondItem (p : StrictPref) : Item := p.itemAt ⟨1, by decide⟩

theorem topItem_ne_secondItem (p : StrictPref) : topItem p ≠ secondItem p := by
  intro heq
  have h := congrArg p.rank heq
  unfold topItem secondItem at h
  rw [StrictPref.rank_itemAt, StrictPref.rank_itemAt] at h
  exact absurd h (by decide)

theorem topItem_weakPrefers_all (p : StrictPref) (o : Item) : p.WeakPrefers (topItem p) o := by
  change (p.rank (p.itemAt ⟨0, by decide⟩)).val ≤ (p.rank o).val
  rw [StrictPref.rank_itemAt]
  exact Nat.zero_le _

theorem eq_topItem_of_weakPrefers (p : StrictPref) {o : Item} (h : p.WeakPrefers o (topItem p)) :
    o = topItem p := by
  have hval : (p.rank o).val ≤ 0 := by
    have hr := StrictPref.rank_itemAt p ⟨0, by decide⟩
    change (p.rank o).val ≤ (p.rank (p.itemAt ⟨0, by decide⟩)).val at h
    rw [hr] at h
    exact h
  have h0 : p.rank o = ⟨0, by decide⟩ := Fin.ext (Nat.eq_zero_of_le_zero hval)
  exact p.rank_inj o (topItem p) (by rw [h0]; exact (StrictPref.rank_itemAt p ⟨0, by decide⟩).symm)

theorem eq_topItem_of_prefers_second (p : StrictPref) {o : Item} (h : p.Prefers o (secondItem p)) :
    o = topItem p := by
  have hval : (p.rank o).val < 1 := by
    have hr := StrictPref.rank_itemAt p ⟨1, by decide⟩
    change (p.rank o).val < (p.rank (p.itemAt ⟨1, by decide⟩)).val at h
    rw [hr] at h
    exact h
  have h0 : p.rank o = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp hval)
  exact p.rank_inj o (topItem p) (by rw [h0]; exact (StrictPref.rank_itemAt p ⟨0, by decide⟩).symm)

theorem secondItem_weakPrefers_of_ne_top (p : StrictPref) {o : Item} (hne : o ≠ topItem p) :
    p.WeakPrefers (secondItem p) o := by
  have hne0 : (p.rank o).val ≠ 0 := by
    intro h0
    apply hne
    have hr0 : p.rank o = ⟨0, by decide⟩ := Fin.ext h0
    exact p.rank_inj o (topItem p) (by rw [hr0]; exact (StrictPref.rank_itemAt p ⟨0, by decide⟩).symm)
  change (p.rank (p.itemAt ⟨1, by decide⟩)).val ≤ (p.rank o).val
  rw [StrictPref.rank_itemAt]
  change 1 ≤ (p.rank o).val
  omega

theorem sumWeaklyBetter_topItem (d : Item → K) (p : StrictPref) :
    sumWeaklyBetter d p (topItem p) = d (topItem p) := by
  unfold sumWeaklyBetter
  have hcongr : sumItems (fun o' => if p.WeakPrefers o' (topItem p) then d o' else 0) =
                sumItems (fun o' => if o' = topItem p then d (topItem p) else 0) := by
    apply sumItems_congr
    intro o'
    by_cases heq : o' = topItem p
    · subst heq; simp [p.weakPrefers_refl]
    · have hnw : ¬ p.WeakPrefers o' (topItem p) := fun hw => heq (eq_topItem_of_weakPrefers p hw)
      simp [heq, hnw]
  rw [hcongr]
  unfold sumItems
  rcases fin4_eq_or (topItem p) with h | h | h | h <;>
    rw [h] <;> simp [itemA, itemB, itemC, itemD, add_zero, LinearOrderedField.zero_add]

theorem sumWeaklyBetter_secondItem (d : Item → K) (p : StrictPref) :
    sumWeaklyBetter d p (secondItem p) = d (topItem p) + d (secondItem p) := by
  unfold sumWeaklyBetter
  have hcongr : sumItems (fun o' => if p.WeakPrefers o' (secondItem p) then d o' else 0) =
      sumItems (fun o' => (if o' = topItem p then d (topItem p) else 0) +
                          (if o' = secondItem p then d (secondItem p) else 0)) := by
    apply sumItems_congr
    intro o'
    by_cases h1 : o' = topItem p
    · subst h1
      have hne : topItem p ≠ secondItem p := topItem_ne_secondItem p
      simp [hne, topItem_weakPrefers_all, add_zero]
    · by_cases h2 : o' = secondItem p
      · subst h2
        simp [h1, p.weakPrefers_refl, LinearOrderedField.zero_add]
      · have hnw : ¬ p.WeakPrefers o' (secondItem p) := by
          intro hw
          cases p.weak_or_prefers (secondItem p) o' with
          | inl hw2 =>
            have heqR : p.rank o' = p.rank (secondItem p) := Fin.ext (Nat.le_antisymm hw hw2)
            exact h2 (p.rank_inj o' (secondItem p) heqR)
          | inr hp =>
            exact h1 (eq_topItem_of_prefers_second p hp)
        simp [h1, h2, hnw, add_zero]
  rw [hcongr, sumItems_add]
  have hs1 : sumItems (fun o' => if o' = topItem p then d (topItem p) else 0) = d (topItem p) := by
    unfold sumItems
    rcases fin4_eq_or (topItem p) with h | h | h | h <;>
      rw [h] <;> simp [itemA, itemB, itemC, itemD, add_zero, LinearOrderedField.zero_add]
  have hs2 : sumItems (fun o' => if o' = secondItem p then d (secondItem p) else 0) = d (secondItem p) := by
    unfold sumItems
    rcases fin4_eq_or (secondItem p) with h | h | h | h <;>
      rw [h] <;> simp [itemA, itemB, itemC, itemD, add_zero, LinearOrderedField.zero_add]
  rw [hs1, hs2]

theorem isQuantileRep_topItem_of_ge {d : Item → K} (hd : IsProbDist d) (p : StrictPref)
    {h : K} (h1 : h < 1) (hge : 1 - h ≤ d (topItem p)) :
    IsQuantileRep d p h (topItem p) := by
  constructor
  · have hsum := sumWeaklyBetter_add_sumStrictlyWorse d p (topItem p)
    rw [sumWeaklyBetter_topItem, hd.2] at hsum
    have hsw : sumStrictlyWorse d p (topItem p) = 1 - d (topItem p) := by
      apply add_left_cancel (c := d (topItem p))
      rw [hsum, LinearOrderedField.add_comm (d (topItem p)), sub_add_cancel]
    rw [hsw]
    have hle := sub_le_sub_left hge (1 : K)
    have h1sub : (1 : K) - (1 - h) = h := by
      apply add_right_cancel (c := (1 : K) - h)
      rw [sub_add_cancel, LinearOrderedField.add_comm h, sub_add_cancel]
    rwa [h1sub] at hle
  · have hww : sumWeaklyWorse d p (topItem p) = 1 := by
      unfold sumWeaklyWorse
      have hc : sumItems (fun o' => if p.WeakPrefers (topItem p) o' then d o' else 0) = sumItems d :=
        sumItems_congr (fun o' => by simp [topItem_weakPrefers_all])
      rw [hc, hd.2]
    rw [hww]; exact h1

theorem ge_of_isQuantileRep_topItem {d : Item → K} (hd : IsProbDist d) (p : StrictPref)
    {h : K} (hrep : IsQuantileRep d p h (topItem p)) :
    1 - h ≤ d (topItem p) := by
  have hsum := sumWeaklyBetter_add_sumStrictlyWorse d p (topItem p)
  rw [sumWeaklyBetter_topItem, hd.2] at hsum
  have hsw : sumStrictlyWorse d p (topItem p) = 1 - d (topItem p) := by
    apply add_left_cancel (c := d (topItem p))
    rw [hsum, LinearOrderedField.add_comm (d (topItem p)), sub_add_cancel]
  have h1le : 1 - d (topItem p) ≤ h := by rw [← hsw]; exact hrep.1
  have hle := sub_le_sub_left h1le (1 : K)
  have h1sub : (1 : K) - (1 - d (topItem p)) = d (topItem p) := by
    apply add_right_cancel (c := (1 : K) - d (topItem p))
    rw [sub_add_cancel, LinearOrderedField.add_comm (d (topItem p)), sub_add_cancel]
  rwa [h1sub] at hle

theorem isQuantileRep_secondItem_of {d : Item → K} (hd : IsProbDist d) (p : StrictPref)
    {h : K} (hlt : d (topItem p) < 1 - h) (hge : 1 - h ≤ d (topItem p) + d (secondItem p)) :
    IsQuantileRep d p h (secondItem p) := by
  constructor
  · have hsum := sumWeaklyBetter_add_sumStrictlyWorse d p (secondItem p)
    rw [sumWeaklyBetter_secondItem, hd.2] at hsum
    have hsw : sumStrictlyWorse d p (secondItem p) = 1 - (d (topItem p) + d (secondItem p)) := by
      apply add_left_cancel (c := d (topItem p) + d (secondItem p))
      rw [hsum, LinearOrderedField.add_comm (d (topItem p) + d (secondItem p)), sub_add_cancel]
    rw [hsw]
    have hle := sub_le_sub_left hge (1 : K)
    have h1sub : (1 : K) - (1 - h) = h := by
      apply add_right_cancel (c := (1 : K) - h)
      rw [sub_add_cancel, LinearOrderedField.add_comm h, sub_add_cancel]
    rwa [h1sub] at hle
  · have hww : sumWeaklyWorse d p (secondItem p) = sumStrictlyWorse d p (topItem p) := by
      unfold sumWeaklyWorse sumStrictlyWorse
      apply sumItems_congr
      intro o'
      by_cases h1 : o' = topItem p
      · subst h1
        have hnp : ¬ p.Prefers (topItem p) (topItem p) := Nat.lt_irrefl _
        have hnw : ¬ p.WeakPrefers (secondItem p) (topItem p) := by
          intro hw
          exact topItem_ne_secondItem p (eq_topItem_of_weakPrefers p hw).symm
        simp [hnp, hnw]
      · have hp : p.Prefers (topItem p) o' :=
          p.prefers_of_weak_ne (topItem_weakPrefers_all p o') (fun e => h1 e.symm)
        have hw : p.WeakPrefers (secondItem p) o' := secondItem_weakPrefers_of_ne_top p h1
        simp [hp, hw]
    rw [hww]
    have hsum := sumWeaklyBetter_add_sumStrictlyWorse d p (topItem p)
    rw [sumWeaklyBetter_topItem, hd.2] at hsum
    have hsw : sumStrictlyWorse d p (topItem p) = 1 - d (topItem p) := by
      apply add_left_cancel (c := d (topItem p))
      rw [hsum, LinearOrderedField.add_comm (d (topItem p)), sub_add_cancel]
    rw [hsw]
    have hlt' := sub_lt_sub_left hlt (1 : K)
    have h1sub : (1 : K) - (1 - h) = h := by
      apply add_right_cancel (c := (1 : K) - h)
      rw [sub_add_cancel, LinearOrderedField.add_comm h, sub_add_cancel]
    rwa [h1sub] at hlt'

/-! ### Part 2: Constant Uniform Lottery on `h ∈ [3/4, 1)` -/

/-- The `4 × 4` uniform doubly stochastic lottery `u_{i,g} = 1/4`. -/
def uniformLottery : Agent → Item → K := fun _ _ => invOfNat 4

theorem quarter_sum_four : (invOfNat 4 : K) + invOfNat 4 + invOfNat 4 + invOfNat 4 = 1 := by
  have h : (1 + 1 + 1 + 1 : K) * invOfNat 4 =
      invOfNat 4 + invOfNat 4 + invOfNat 4 + invOfNat 4 := by
    rw [right_distrib, right_distrib, right_distrib, LinearOrderedField.one_mul]
  rw [← h, ← ofNat_4, mul_inv_ofNat_4]

theorem uniformLottery_isLottery : IsLottery (uniformLottery (K := K)) := by
  refine ⟨fun _ _ => le_of_lt quarter_pos, fun _ => ?_, fun _ => ?_⟩
  · unfold sumItems uniformLottery; exact quarter_sum_four
  · unfold sumAgents uniformLottery; exact quarter_sum_four

theorem one_sub_three_quarters : (1 : K) - ofNat 3 * invOfNat 4 = invOfNat 4 := by
  apply add_right_cancel (c := (ofNat 3 : K) * invOfNat 4)
  rw [sub_add_cancel]
  have h : (invOfNat 4 : K) + ofNat 3 * invOfNat 4 = (ofNat 4 : K) * invOfNat 4 := by
    have hr : ((ofNat 3 : K) + 1) * invOfNat 4 = ofNat 3 * invOfNat 4 + invOfNat 4 := by
      rw [right_distrib, LinearOrderedField.one_mul]
    change (invOfNat 4 : K) + ofNat 3 * invOfNat 4 = ((ofNat 3 : K) + 1) * invOfNat 4
    rw [hr, LinearOrderedField.add_comm (invOfNat 4 : K)]
  rw [h, mul_inv_ofNat_4]

/-- **Trivial Uniform-Lottery Positive Theorem (`3/4 ≤ h < 1`)**:
    Over ANY linearly ordered field `K`, for EVERY `h ∈ [3/4, 1)` and EVERY doubly
    stochastic endowment `e`, the constant uniform lottery `u_{i,g} = 1/4` gives every
    agent her top choice and is therefore valid, lottery Pareto-efficient, weakly
    dominates `e`, and is strategyproof. -/
theorem positive_uniform_three_quarters_mechanism {h : K}
    (h34 : ofNat 3 * invOfNat 4 ≤ h) (h1 : h < 1)
    {e : Agent → Item → K} (_he : IsLottery e) :
    MechanismValid (fun _ => uniformLottery (K := K)) e (fun _ => h) := by
  have hq : 1 - h ≤ invOfNat 4 := by
    rw [← one_sub_three_quarters]
    exact sub_le_sub_left h34 1
  have hrep_top : ∀ (P : Profile) (i : Agent),
      IsQuantileRep (uniformLottery (K := K) i) (P i) h (topItem (P i)) :=
    fun P i => isQuantileRep_topItem_of_ge (uniformLottery_isLottery.rowDist i) (P i) h1 hq
  refine ⟨fun _ => uniformLottery_isLottery, ?_, ?_, ?_⟩
  · intro P
    refine ⟨uniformLottery_isLottery, fun ⟨y, hy_lot, _, i₀, histar⟩ => ?_⟩
    have h0 : (0 : K) ≤ h := by
      have h34_pos : (0 : K) < ofNat 3 * invOfNat 4 := mul_pos zero_lt_three quarter_pos
      exact LinearOrderedField.le_trans (le_of_lt h34_pos) h34
    obtain ⟨ry₀, hry₀⟩ := exists_quantileRep (hy_lot.rowDist i₀) (P i₀) h0 h1
    have hstrict := histar ry₀ (topItem (P i₀)) hry₀ (hrep_top P i₀)
    exact (P i₀).not_prefers_of_weak (topItem_weakPrefers_all (P i₀) ry₀) hstrict
  · intro P i rx re hrx _
    have hrx_eq : rx = topItem (P i) :=
      quantileRep_unique (uniformLottery_isLottery.rowDist i) (P i) h hrx (hrep_top P i)
    subst hrx_eq
    exact topItem_weakPrefers_all (P i) re
  · intro P i _ rx ry hrx _
    have hrx_eq : rx = topItem (P i) :=
      quantileRep_unique (uniformLottery_isLottery.rowDist i) (P i) h hrx (hrep_top P i)
    subst hrx_eq
    exact topItem_weakPrefers_all (P i) ry

/-! ### Part 3: Priority-Capped Top-Choice Mechanism (`1/2 ≤ h < 3/4`) -/

section CappedTopChoice

/-- Priority order on `Fin 4` placing favored agents (`fav j = true`) ahead of non-favored
    agents, breaking ties by agent index `j.val < i.val`. -/
def priLt (fav : Agent → Bool) (j i : Agent) : Bool :=
  (fav j && !(fav i)) || ((fav j == fav i) && decide (j.val < i.val))

theorem priLt_irrefl (fav : Agent → Bool) (i : Agent) : priLt fav i i = false := by
  unfold priLt
  cases fav i <;> simp

theorem priLt_asymm (fav : Agent → Bool) {j i : Agent} (h : priLt fav j i = true) :
    priLt fav i j = false := by
  unfold priLt at h ⊢
  cases hj : fav j <;> cases hi : fav i <;> simp_all <;> omega

theorem priLt_trans (fav : Agent → Bool) {a b c : Agent}
    (hab : priLt fav a b = true) (hbc : priLt fav b c = true) :
    priLt fav a c = true := by
  unfold priLt at hab hbc ⊢
  cases ha : fav a <;> cases hb : fav b <;> cases hc : fav c <;>
    simp [ha, hb, hc] at hab hbc ⊢ <;> omega

theorem priLt_total (fav : Agent → Bool) {i j : Agent} (hne : i ≠ j) :
    priLt fav i j = true ∨ priLt fav j i = true := by
  have hval : i.val ≠ j.val := fun h => hne (Fin.ext h)
  unfold priLt
  cases hi : fav i <;> cases hj : fav j <;> simp <;> omega

theorem priLt_of_fav (fav : Agent → Bool) {j i : Agent}
    (hi : fav i = true) (hji : priLt fav j i = true) : fav j = true := by
  unfold priLt at hji
  cases hj : fav j
  · simp [hj, hi] at hji
  · rfl

/-- Helper: count of elements in `C` strictly before `i` under `priLt fav`. -/
def priPos (fav : Agent → Bool) (C : Fin 4 → Bool) (i : Agent) : Nat :=
  count4 (fun j => C j && priLt fav j i)

theorem priPos_lt_count4 (fav : Agent → Bool) (C : Fin 4 → Bool) {i : Agent} (hi : C i = true) :
    priPos fav C i < count4 C := by
  unfold priPos
  have hsub : sub4 (fun j => C j && priLt fav j i) (remove4 C i) := by
    intro j hj
    simp only [Bool.and_eq_true] at hj
    have hne : j ≠ i := fun e => by rw [e, priLt_irrefl] at hj; exact absurd hj.2 (by decide)
    simp [remove4, hne, hj.1]
  have hle := count4_le_of_sub hsub
  have hrem := count4_remove hi
  omega

theorem priPos_lt_of_priLt (fav : Agent → Bool) (C : Fin 4 → Bool) {j i : Agent}
    (hj : C j = true) (hji : priLt fav j i = true) :
    priPos fav C j < priPos fav C i := by
  unfold priPos
  have hsub : sub4 (fun u => C u && priLt fav u j) (remove4 (fun u => C u && priLt fav u i) j) := by
    intro u hu
    simp only [Bool.and_eq_true] at hu
    have hne : u ≠ j := fun e => by rw [e, priLt_irrefl] at hu; exact absurd hu.2 (by decide)
    simp [remove4, hne, hu.1, priLt_trans fav hu.2 hji]
  have hmem : (fun u => C u && priLt fav u i) j = true := by simp [hj, hji]
  have hle := count4_le_of_sub hsub
  have hrem := count4_remove (S := fun u => C u && priLt fav u i) hmem
  omega

theorem priPos_inj (fav : Agent → Bool) (C : Fin 4 → Bool) {i j : Agent}
    (hi : C i = true) (hj : C j = true) (heq : priPos fav C i = priPos fav C j) : i = j := by
  by_cases h : i = j
  · exact h
  · exfalso
    cases priLt_total fav h with
    | inl hij => have hlt := priPos_lt_of_priLt fav C hi hij; omega
    | inr hji => have hlt := priPos_lt_of_priLt fav C hj hji; omega

/-- Every rank `r < count4 C` is attained by a unique element of `C` under `priPos`. -/
theorem priPos_surj (fav : Agent → Bool) (C : Fin 4 → Bool) {r : Nat} (hr : r < count4 C) :
    ∃ i : Agent, C i = true ∧ priPos fav C i = r := by
  apply Classical.byContradiction
  intro hno
  have hne : ∀ i : Agent, C i = true → priPos fav C i ≠ r := fun i hi heq => hno ⟨i, hi, heq⟩
  have hlt0 : C 0 = true → priPos fav C 0 < count4 C ∧ priPos fav C 0 ≠ r :=
    fun h => ⟨priPos_lt_count4 fav C h, hne 0 h⟩
  have hlt1 : C 1 = true → priPos fav C 1 < count4 C ∧ priPos fav C 1 ≠ r :=
    fun h => ⟨priPos_lt_count4 fav C h, hne 1 h⟩
  have hlt2 : C 2 = true → priPos fav C 2 < count4 C ∧ priPos fav C 2 ≠ r :=
    fun h => ⟨priPos_lt_count4 fav C h, hne 2 h⟩
  have hlt3 : C 3 = true → priPos fav C 3 < count4 C ∧ priPos fav C 3 ≠ r :=
    fun h => ⟨priPos_lt_count4 fav C h, hne 3 h⟩
  have h01 : C 0 = true → C 1 = true → priPos fav C 0 ≠ priPos fav C 1 :=
    fun h0 h1 e => absurd (priPos_inj fav C h0 h1 e) (by decide)
  have h02 : C 0 = true → C 2 = true → priPos fav C 0 ≠ priPos fav C 2 :=
    fun h0 h2 e => absurd (priPos_inj fav C h0 h2 e) (by decide)
  have h03 : C 0 = true → C 3 = true → priPos fav C 0 ≠ priPos fav C 3 :=
    fun h0 h3 e => absurd (priPos_inj fav C h0 h3 e) (by decide)
  have h12 : C 1 = true → C 2 = true → priPos fav C 1 ≠ priPos fav C 2 :=
    fun h1 h2 e => absurd (priPos_inj fav C h1 h2 e) (by decide)
  have h13 : C 1 = true → C 3 = true → priPos fav C 1 ≠ priPos fav C 3 :=
    fun h1 h3 e => absurd (priPos_inj fav C h1 h3 e) (by decide)
  have h23 : C 2 = true → C 3 = true → priPos fav C 2 ≠ priPos fav C 3 :=
    fun h2 h3 e => absurd (priPos_inj fav C h2 h3 e) (by decide)
  cases hc0 : C 0 <;> cases hc1 : C 1 <;> cases hc2 : C 2 <;> cases hc3 : C 3
  all_goals
    unfold count4 at hr hlt0 hlt1 hlt2 hlt3
    simp only [hc0, hc1, hc2, hc3, ↓reduceIte, Bool.false_eq_true, false_implies, true_implies] at hr hlt0 hlt1 hlt2 hlt3 h01 h02 h03 h12 h13 h23
    omega

/-- For every `r ≤ count4 C`, exactly `r` elements of `C` have `priPos fav C i < r`. -/
theorem count4_priPos_lt (fav : Agent → Bool) (C : Fin 4 → Bool) {r : Nat} (hr : r ≤ count4 C) :
    count4 (fun i => C i && decide (priPos fav C i < r)) = r := by
  induction r with
  | zero =>
    unfold count4; simp
  | succ m ih =>
    obtain ⟨i₀, hi₀C, hi₀pos⟩ := priPos_surj fav C hr
    have hmem : (fun i => C i && decide (priPos fav C i < m + 1)) i₀ = true := by
      simp [hi₀C, hi₀pos]
    have hrem := count4_remove (S := fun i => C i && decide (priPos fav C i < m + 1)) hmem
    have heq_set : remove4 (fun i => C i && decide (priPos fav C i < m + 1)) i₀ =
        (fun i => C i && decide (priPos fav C i < m)) := by
      funext i
      by_cases hi : i = i₀
      · subst hi; simp [remove4, hi₀pos]
      · simp only [remove4, hi, ↓reduceIte]
        by_cases hCi : C i = true
        · have hne : priPos fav C i ≠ m := by
            intro heq
            exact hi (priPos_inj fav C hCi hi₀C (by rw [heq, hi₀pos]))
          simp only [hCi, Bool.true_and]
          by_cases hlt : priPos fav C i < m
          · have hlt1 : priPos fav C i < m + 1 := by omega
            simp [hlt, hlt1]
          · have hlt1 : ¬ (priPos fav C i < m + 1) := by omega
            simp [hlt, hlt1]
        · have hCf : C i = false := Bool.eq_false_iff.mpr hCi
          simp [hCf]
    rw [heq_set, ih (by omega)] at hrem
    exact hrem.symm

/-- For ANY `r`, at most `r` elements of `C` have `priPos fav C i < r`. -/
theorem count4_priPos_lt_le (fav : Agent → Bool) (C : Fin 4 → Bool) (r : Nat) :
    count4 (fun i => C i && decide (priPos fav C i < r)) ≤ r := by
  by_cases h : r ≤ count4 C
  · rw [count4_priPos_lt fav C h]; exact Nat.le_refl r
  · have hsub : sub4 (fun i => C i && decide (priPos fav C i < r)) C := by
      intro i hi; simp only [Bool.and_eq_true] at hi; exact hi.1
    have hle := count4_le_of_sub hsub
    omega

/-- Double-counting lemma: for any `t : Agent → Item`, the column counts sum to 4. -/
theorem sumItems_colCount (t : Agent → Item) :
    sumItems (fun g => (ofNat (count4 (fun i => decide (t i = g))) : K)) = ofNat 4 := by
  have h1 : ∀ g : Item, (ofNat (count4 (fun i => decide (t i = g))) : K) =
      sumAgents (fun i => if decide (t i = g) then (1 : K) else 0) :=
    fun g => (sum_bool_eq_ofNat (K := K) (fun i => decide (t i = g))).symm
  rw [sumItems_congr h1]
  have hswap : sumItems (fun g => sumAgents (fun i => if decide (t i = g) then (1 : K) else 0)) =
      sumAgents (fun i => sumItems (fun g => if decide (t i = g) then (1 : K) else 0)) := by
    let f : Agent → Item → K := fun i g => if decide (t i = g) then (1 : K) else 0
    have s1 := sumItems_add (f agentA) (f agentB)
    have s2 := sumItems_add (fun g => f agentA g + f agentB g) (f agentC)
    have s3 := sumItems_add (fun g => f agentA g + f agentB g + f agentC g) (f agentD)
    change sumItems (fun g => f agentA g + f agentB g + f agentC g + f agentD g) =
           sumItems (f agentA) + sumItems (f agentB) + sumItems (f agentC) + sumItems (f agentD)
    rw [← s1, ← s2, ← s3]
  rw [hswap]
  have hrow : ∀ i : Agent, sumItems (fun g => if decide (t i = g) then (1 : K) else 0) = 1 := by
    intro i
    unfold sumItems
    rcases fin4_eq_or (t i) with h | h | h | h <;>
      rw [h] <;> simp [itemA, itemB, itemC, itemD, add_zero, LinearOrderedField.zero_add]
  unfold sumAgents; dsimp only
  rw [hrow agentA, hrow agentB, hrow agentC, hrow agentD, ofNat_4]

/-- Column-capacity bound: if `1 < ofNat (k + 1) * q`, then in ANY doubly stochastic
    lottery `y` and for ANY item `g`, at most `k` agents receive probability `≥ q` on `g`. -/
theorem column_ge_q_count_le_k {k : Nat} {q : K} (hq0 : (0 : K) ≤ q)
    (hk_gt : (1 : K) < ofNat (k + 1) * q)
    {y : Agent → Item → K} (hy : IsLottery y) (g : Item) :
    count4 (fun i => @decide (q ≤ y i g) (Classical.propDecidable _)) ≤ k := by
  classical
  apply Classical.byContradiction
  intro hnotle
  let S : Fin 4 → Bool := fun i => @decide (q ≤ y i g) (Classical.propDecidable _)
  have hm : k + 1 ≤ count4 S := by change ¬ count4 S ≤ k at hnotle; omega
  have hsum_le : (ofNat (count4 S) : K) * q ≤ sumAgents (fun i => y i g) := by
    rw [← sum_bool_eq_ofNat (K := K) S]
    have hfac : ((if S (0 : Fin 4) then (1 : K) else 0) +
                 (if S (1 : Fin 4) then (1 : K) else 0) +
                 (if S (2 : Fin 4) then (1 : K) else 0) +
                 (if S (3 : Fin 4) then (1 : K) else 0)) * q =
        sumAgents (fun i => (if S i then (1 : K) else 0) * q) := by
      unfold sumAgents
      rw [right_distrib, right_distrib, right_distrib]
      rfl
    rw [hfac]
    apply sumAgents_le_sumAgents
    intro i
    by_cases hSi : S i = true
    · simp only [hSi, ↓reduceIte, LinearOrderedField.one_mul]
      exact of_decide_eq_true hSi
    · have hSf : S i = false := Bool.eq_false_iff.mpr hSi
      simp only [hSf, Bool.false_eq_true, ↓reduceIte, zero_mul]
      exact hy.1 i g
  rw [hy.2.2 g] at hsum_le
  have hstep : (ofNat (k + 1) : K) * q ≤ ofNat (count4 S) * q :=
    mul_le_mul_of_nonneg_right (ofNat_le_ofNat hm) hq0
  exact not_lt_of_le (LinearOrderedField.le_trans hstep hsum_le) hk_gt

/-- **Priority-Capped Top-Choice Theorem (for `k ∈ {2, 3}` with `k * q ≤ 1 < (k + 1) * q`)**:
    Over ANY linearly ordered field `K`, for EVERY `h ∈ [0, 1)` with `q = 1 - h` satisfying
    `k * q ≤ 1 < (k + 1) * q` (`k = 2` or `k = 3`), and EVERY doubly stochastic endowment `e`,
    the explicit closed-form Priority-Capped Top-Choice mechanism is valid, lottery
    Pareto-efficient, weakly dominates `e`, and is strategyproof at `(h, h, h, h)`. -/
theorem positive_capped_top_choice_mechanism {k : Nat} (hk23 : k = 2 ∨ k = 3)
    {h : K} (h0 : (0 : K) ≤ h) (h1 : h < 1)
    (hk_le : ofNat k * (1 - h) ≤ 1)
    (hk_gt : (1 : K) < ofNat (k + 1) * (1 - h))
    {e : Agent → Item → K} (he : IsLottery e) :
    ∃ M : Mechanism K, MechanismValid M e (fun _ => h) := by
  classical
  let q : K := 1 - h
  have hq_pos : (0 : K) < q := sub_pos_of_lt h1
  have hq_nonneg : (0 : K) ≤ q := le_of_lt hq_pos
  let fav : Item → Agent → Bool := fun g i => decide (q ≤ e i g)
  let claimants : Profile → Item → Fin 4 → Bool := fun P g i => decide (topItem (P i) = g)
  let selected : Profile → Agent → Bool := fun P i =>
    decide (priPos (fav (topItem (P i))) (claimants P (topItem (P i))) i < k)
  let target : Profile → Agent → Item := fun P i =>
    if selected P i then topItem (P i) else secondItem (P i)
  let colCount : Profile → Item → Nat := fun P g =>
    count4 (fun i => decide (target P i = g))
  let M : Mechanism K := fun P i g =>
    (if g = target P i then q else 0) +
    (1 - ofNat (colCount P g) * q) * invOfNat 4

  -- Helper 1: At most `k` selected agents share any top item `g`.
  have hsel_le : ∀ (P : Profile) (g : Item),
      count4 (fun i => selected P i && claimants P g i) ≤ k := by
    intro P g
    have heq : (fun i => selected P i && claimants P g i) =
        (fun i => claimants P g i && decide (priPos (fav g) (claimants P g) i < k)) := by
      funext i
      by_cases hc : claimants P g i = true
      · have htop : topItem (P i) = g := of_decide_eq_true hc
        simp [selected, hc, htop]
      · have hcf : claimants P g i = false := Bool.eq_false_iff.mpr hc
        simp [hcf]
    rw [heq]
    exact count4_priPos_lt_le (fav g) (claimants P g) k

  -- Helper 2: Consequences of having an unselected agent `u` on `g* = topItem (P u)`.
  have hunsel_props : ∀ (P : Profile) (u : Agent), selected P u = false →
      let gstar := topItem (P u)
      k + 1 ≤ count4 (claimants P gstar) ∧
      count4 (fun j => selected P j && claimants P gstar j) = k ∧
      (∀ v : Agent, selected P v = false → topItem (P v) = gstar) ∧
      colCount P gstar = k := by
    intro P u hu
    dsimp only
    let gstar := topItem (P u)
    have hpos_ge : k ≤ priPos (fav gstar) (claimants P gstar) u := by
      have hnotlt : ¬ (priPos (fav gstar) (claimants P gstar) u < k) := by
        intro hlt
        have htr : selected P u = true := decide_eq_true hlt
        rw [htr] at hu; exact absurd hu (by decide)
      omega
    have huC : claimants P gstar u = true := decide_eq_true rfl
    have hpos_lt : priPos (fav gstar) (claimants P gstar) u < count4 (claimants P gstar) :=
      priPos_lt_count4 (fav gstar) (claimants P gstar) huC
    have hC_ge : k + 1 ≤ count4 (claimants P gstar) := by omega
    have hsel_eq_k : count4 (fun j => selected P j && claimants P gstar j) = k := by
      have heq : (fun j => selected P j && claimants P gstar j) =
          (fun j => claimants P gstar j && decide (priPos (fav gstar) (claimants P gstar) j < k)) := by
        funext j
        by_cases hc : claimants P gstar j = true
        · have htop : topItem (P j) = gstar := of_decide_eq_true hc
          simp [selected, hc, htop]
        · have hcf : claimants P gstar j = false := Bool.eq_false_iff.mpr hc
          simp [hcf]
      rw [heq]
      exact count4_priPos_lt (fav gstar) (claimants P gstar) (by omega)
    have hall_unsel_gstar : ∀ v : Agent, selected P v = false → topItem (P v) = gstar := by
      intro v hv
      by_cases heq : topItem (P v) = gstar
      · exact heq
      · exfalso
        let g2 := topItem (P v)
        have hvC : claimants P g2 v = true := decide_eq_true rfl
        have hv_ge : k ≤ priPos (fav g2) (claimants P g2) v := by
          have hnotlt : ¬ (priPos (fav g2) (claimants P g2) v < k) := by
            intro hlt
            have htr : selected P v = true := decide_eq_true hlt
            rw [htr] at hv; exact absurd hv (by decide)
          omega
        have hv_lt := priPos_lt_count4 (fav g2) (claimants P g2) hvC
        have hC2_ge : k + 1 ≤ count4 (claimants P g2) := by omega
        have hdisj : count4 (claimants P gstar) + count4 (claimants P g2) ≤ 4 := by
          unfold count4 claimants
          have step : ∀ i : Agent,
              (if decide (topItem (P i) = gstar) = true then 1 else 0) +
              (if decide (topItem (P i) = g2) = true then 1 else 0) ≤ 1 := by
            intro i
            by_cases h1i : topItem (P i) = gstar
            · have hne_g : gstar ≠ g2 := fun e => heq e.symm
              simp [h1i, hne_g]
            · by_cases h2i : topItem (P i) = g2
              · have hg2 : g2 ≠ gstar := heq
                simp [h2i, hg2]
              · simp [h1i, h2i]
          have s0 := step 0; have s1 := step 1; have s2 := step 2; have s3 := step 3
          omega
        rcases hk23 with rfl | rfl <;> omega
    have hcol_gstar : colCount P gstar = k := by
      have heq_t : (fun i => decide (target P i = gstar)) =
          (fun i => selected P i && claimants P gstar i) := by
        funext i
        by_cases hsi : selected P i = true
        · simp [target, hsi, claimants]
        · have hsf : selected P i = false := Bool.eq_false_iff.mpr hsi
          have htop_i : topItem (P i) = gstar := hall_unsel_gstar i hsf
          have hne_sec : secondItem (P i) ≠ gstar := by
            rw [← htop_i]; exact (topItem_ne_secondItem (P i)).symm
          simp [target, hsf, hne_sec]
      unfold colCount
      rw [heq_t]
      exact hsel_eq_k
    exact ⟨hC_ge, hsel_eq_k, hall_unsel_gstar, hcol_gstar⟩

  -- Helper 3: EVERY column count is `≤ k`.
  have hcol_le_k : ∀ (P : Profile) (g : Item), colCount P g ≤ k := by
    intro P g
    by_cases hex : ∃ u : Agent, selected P u = false
    · obtain ⟨u, hu⟩ := hex
      obtain ⟨_, hsel_k, _, hcol_gstar⟩ := hunsel_props P u hu
      by_cases hg : g = topItem (P u)
      · rw [hg, hcol_gstar]; exact Nat.le_refl k
      · have hdisj : colCount P g + count4 (fun j => selected P j && claimants P (topItem (P u)) j) ≤ 4 := by
          unfold colCount count4 claimants
          have step : ∀ i : Agent,
              (if decide (target P i = g) = true then 1 else 0) +
              (if (selected P i && decide (topItem (P i) = topItem (P u))) = true then 1 else 0) ≤ 1 := by
            intro i
            by_cases hs : selected P i = true
            · by_cases ht : topItem (P i) = topItem (P u)
              · have htg : target P i ≠ g := by
                  simp only [target, hs, ↓reduceIte, ht]
                  exact fun e => hg e.symm
                simp [hs, ht, htg]
              · by_cases htg : target P i = g <;> simp [hs, ht, htg]
            · have hsf : selected P i = false := Bool.eq_false_iff.mpr hs
              by_cases htg : target P i = g <;> simp [hsf, htg]
          have s0 := step 0; have s1 := step 1; have s2 := step 2; have s3 := step 3
          dsimp only; omega
        rw [hsel_k] at hdisj
        rcases hk23 with rfl | rfl <;> omega
    · have hall_sel : ∀ i : Agent, selected P i = true := by
        intro i
        cases hs : selected P i
        · exact absurd ⟨i, hs⟩ hex
        · rfl
      have heq_t : (fun i => decide (target P i = g)) = (fun i => selected P i && claimants P g i) := by
        funext i
        simp [target, hall_sel i, claimants]
      unfold colCount
      rw [heq_t]
      exact hsel_le P g

  -- Helper 4: `M P` is ALWAYS a valid doubly stochastic lottery.
  have hM_lot : ∀ P : Profile, IsLottery (M P) := by
    intro P
    refine ⟨?_, ?_, ?_⟩
    · intro i g
      dsimp only [M]
      have h1_nonneg : (0 : K) ≤ (if g = target P i then q else 0) := by
        by_cases hgt : g = target P i
        · simp [hgt, hq_nonneg]
        · simp [hgt, LinearOrderedField.le_refl]
      have hc_le : (ofNat (colCount P g) : K) * q ≤ 1 :=
        LinearOrderedField.le_trans (mul_le_mul_of_nonneg_right (ofNat_le_ofNat (hcol_le_k P g)) hq_nonneg) hk_le
      have h2_nonneg : (0 : K) ≤ (1 - ofNat (colCount P g) * q) * invOfNat 4 :=
        LinearOrderedField.le_trans
          (by rw [zero_mul]; exact LinearOrderedField.le_refl 0)
          (mul_le_mul_of_nonneg_right (sub_nonneg_of_le hc_le) (le_of_lt quarter_pos))
      exact add_nonneg h1_nonneg h2_nonneg
    · intro i
      dsimp only [M]
      rw [sumItems_add]
      have hs1 : sumItems (fun g => if g = target P i then q else 0) = q := by
        unfold sumItems
        rcases fin4_eq_or (target P i) with h | h | h | h <;>
          rw [h] <;> simp [itemA, itemB, itemC, itemD, add_zero, LinearOrderedField.zero_add]
      have hs2 : sumItems (fun g => (1 - ofNat (colCount P g) * q) * invOfNat 4) = 1 - q := by
        have hfac : sumItems (fun g => (1 - ofNat (colCount P g) * q) * invOfNat 4) =
            sumItems (fun g => (1 : K) - ofNat (colCount P g) * q) * invOfNat 4 := by
          unfold sumItems
          rw [right_distrib, right_distrib, right_distrib]
        rw [hfac]
        have hsplit : sumItems (fun g => (1 : K) - ofNat (colCount P g) * q) =
            ofNat 4 - ofNat 4 * q := by
          have hsub : sumItems (fun g => (1 : K) + -(ofNat (colCount P g) * q)) =
              sumItems (fun _ => (1 : K)) + sumItems (fun g => -(ofNat (colCount P g) * q)) :=
            sumItems_add _ _
          change sumItems (fun g => (1 : K) + -(ofNat (colCount P g) * q)) = ofNat 4 - ofNat 4 * q
          rw [hsub]
          have hones : sumItems (fun _ => (1 : K)) = ofNat 4 := by
            unfold sumItems; rw [ofNat_4]
          have hnegs : sumItems (fun g => -(ofNat (colCount P g) * q)) = -(ofNat 4 * q) := by
            have hcol4 := sumItems_colCount (K := K) (target P)
            have hmulq : sumItems (fun g => ofNat (colCount P g) * q) = ofNat 4 * q := by
              have hdist : sumItems (fun g => ofNat (colCount P g) * q) =
                  sumItems (fun g => (ofNat (colCount P g) : K)) * q := by
                unfold sumItems
                rw [right_distrib, right_distrib, right_distrib]
              rw [hdist, hcol4]
            rw [← hmulq]
            unfold sumItems
            rw [neg_add, neg_add, neg_add]
          rw [hones, hnegs]; rfl
        rw [hsplit]
        change (ofNat 4 + -(ofNat 4 * q)) * invOfNat 4 = 1 + -q
        rw [right_distrib, mul_inv_ofNat_4, neg_mul,
            LinearOrderedField.mul_comm (ofNat 4) q, LinearOrderedField.mul_assoc,
            mul_inv_ofNat_4, mul_one]
      rw [hs1, hs2, LinearOrderedField.add_comm q, sub_add_cancel]
    · intro g
      dsimp only [M]
      have hadd : sumAgents (fun i => (if g = target P i then q else 0) +
          (1 - ofNat (colCount P g) * q) * invOfNat 4) =
          sumAgents (fun i => if g = target P i then q else 0) +
          sumAgents (fun _ => (1 - ofNat (colCount P g) * q) * invOfNat 4) := by
        unfold sumAgents
        simp only [LinearOrderedField.add_assoc]
        rw [LinearOrderedField.add_comm ((1 - ofNat (colCount P g) * q) * invOfNat 4)
              ((if g = target P agentB then q else 0) + ((1 - ofNat (colCount P g) * q) * invOfNat 4 +
               ((if g = target P agentC then q else 0) + ((1 - ofNat (colCount P g) * q) * invOfNat 4 +
                ((if g = target P agentD then q else 0) + (1 - ofNat (colCount P g) * q) * invOfNat 4)))))]
        simp only [LinearOrderedField.add_assoc]
        rw [LinearOrderedField.add_comm ((1 - ofNat (colCount P g) * q) * invOfNat 4)
              ((if g = target P agentC then q else 0) + ((1 - ofNat (colCount P g) * q) * invOfNat 4 +
               ((if g = target P agentD then q else 0) + ((1 - ofNat (colCount P g) * q) * invOfNat 4 +
                (1 - ofNat (colCount P g) * q) * invOfNat 4))))]
        simp only [LinearOrderedField.add_assoc]
        rw [LinearOrderedField.add_comm ((1 - ofNat (colCount P g) * q) * invOfNat 4)
              ((if g = target P agentD then q else 0) + ((1 - ofNat (colCount P g) * q) * invOfNat 4 +
               ((1 - ofNat (colCount P g) * q) * invOfNat 4 + (1 - ofNat (colCount P g) * q) * invOfNat 4)))]
        simp only [LinearOrderedField.add_assoc]
      rw [hadd]
      have ha1 : sumAgents (fun i => if g = target P i then q else 0) = ofNat (colCount P g) * q := by
        unfold colCount
        rw [← sum_bool_eq_ofNat (K := K) (fun i => decide (target P i = g))]
        have hdist : ((if decide (target P (0 : Fin 4) = g) then (1 : K) else 0) +
                      (if decide (target P (1 : Fin 4) = g) then (1 : K) else 0) +
                      (if decide (target P (2 : Fin 4) = g) then (1 : K) else 0) +
                      (if decide (target P (3 : Fin 4) = g) then (1 : K) else 0)) * q =
            sumAgents (fun i => (if decide (target P i = g) then (1 : K) else 0) * q) := by
          unfold sumAgents
          rw [right_distrib, right_distrib, right_distrib]; rfl
        rw [hdist]
        unfold sumAgents
        have hc : ∀ i : Agent, (if g = target P i then q else 0) =
            (if decide (target P i = g) then (1 : K) else 0) * q := by
          intro i
          by_cases htg : target P i = g
          · simp [htg, LinearOrderedField.one_mul]
          · have hgt : g ≠ target P i := fun e => htg e.symm
            simp [htg, hgt, zero_mul]
        dsimp only; rw [hc agentA, hc agentB, hc agentC, hc agentD]
      have ha2 : sumAgents (fun _ => (1 - ofNat (colCount P g) * q) * invOfNat 4) =
          1 - ofNat (colCount P g) * q := by
        unfold sumAgents
        have hfac : (1 - ofNat (colCount P g) * q) * invOfNat 4 +
            (1 - ofNat (colCount P g) * q) * invOfNat 4 +
            (1 - ofNat (colCount P g) * q) * invOfNat 4 +
            (1 - ofNat (colCount P g) * q) * invOfNat 4 =
            (1 - ofNat (colCount P g) * q) * (invOfNat 4 + invOfNat 4 + invOfNat 4 + invOfNat 4) := by
          rw [LinearOrderedField.left_distrib, LinearOrderedField.left_distrib,
              LinearOrderedField.left_distrib]
        rw [hfac, quarter_sum_four, mul_one]
      rw [ha1, ha2, LinearOrderedField.add_comm (ofNat (colCount P g) * q), sub_add_cancel]

  -- Helper 5: Exact `h`-quantile representative of `M P i` is `target P i`.
  have hM_ge_target : ∀ (P : Profile) (i : Agent), q ≤ M P i (target P i) := by
    intro P i
    dsimp only [M]
    simp only [↓reduceIte]
    have hc_le : (ofNat (colCount P (target P i)) : K) * q ≤ 1 :=
      LinearOrderedField.le_trans
        (mul_le_mul_of_nonneg_right (ofNat_le_ofNat (hcol_le_k P (target P i))) hq_nonneg) hk_le
    have hrem_nn : (0 : K) ≤ (1 - ofNat (colCount P (target P i)) * q) * invOfNat 4 :=
      LinearOrderedField.le_trans
        (by rw [zero_mul]; exact LinearOrderedField.le_refl 0)
        (mul_le_mul_of_nonneg_right (sub_nonneg_of_le hc_le) (le_of_lt quarter_pos))
    exact le_add_of_nonneg_right hrem_nn

  have hM_rep : ∀ (P : Profile) (i : Agent), IsQuantileRep (M P i) (P i) h (target P i) := by
    intro P i
    by_cases hsi : selected P i = true
    · have ht : target P i = topItem (P i) := by simp [target, hsi]
      rw [ht]
      apply isQuantileRep_topItem_of_ge ((hM_lot P).rowDist i) (P i) h1
      rw [← ht]
      exact hM_ge_target P i
    · have hsf : selected P i = false := Bool.eq_false_iff.mpr hsi
      have ht : target P i = secondItem (P i) := by simp [target, hsf]
      rw [ht]
      obtain ⟨_, _, _, hcol_gstar⟩ := hunsel_props P i hsf
      have htop_lt : M P i (topItem (P i)) < q := by
        dsimp only [M]
        have hne : topItem (P i) ≠ target P i := by rw [ht]; exact topItem_ne_secondItem (P i)
        simp only [hne, ↓reduceIte, LinearOrderedField.zero_add]
        rw [hcol_gstar]
        have hrem_lt_q : 1 - ofNat k * q < q := by
          have hk1 : (ofNat (k + 1) : K) * q = ofNat k * q + q := by
            change (ofNat k + 1) * q = ofNat k * q + q
            rw [right_distrib, LinearOrderedField.one_mul]
          rw [hk1] at hk_gt
          have h := sub_lt_sub_right hk_gt (ofNat k * q)
          rwa [LinearOrderedField.add_comm (ofNat k * q) q, add_sub_cancel] at h
        have hrem_nn : (0 : K) ≤ 1 - ofNat k * q := sub_nonneg_of_le hk_le
        have hq4 : (invOfNat 4 : K) ≤ 1 := le_of_lt (lt_trans quarter_lt_half half_lt_one)
        have hmul_le : (1 - ofNat k * q) * invOfNat 4 ≤ 1 - ofNat k * q := by
          have h := mul_le_mul_of_nonneg_left hq4 hrem_nn
          rwa [mul_one] at h
        exact lt_of_le_of_lt hmul_le hrem_lt_q
      have hsum_ge : q ≤ M P i (topItem (P i)) + M P i (secondItem (P i)) := by
        have hge2 : q ≤ M P i (secondItem (P i)) := by rw [← ht]; exact hM_ge_target P i
        exact LinearOrderedField.le_trans hge2 (le_add_of_nonneg_left ((hM_lot P).1 i (topItem (P i))))
      exact isQuantileRep_secondItem_of ((hM_lot P).rowDist i) (P i) htop_lt hsum_ge

  refine ⟨M, hM_lot, ?_, ?_, ?_⟩
  · -- (1) Lottery Pareto Efficiency
    intro P
    refine ⟨hM_lot P, fun ⟨y, hy_lot, hweak, i₀, histar⟩ => ?_⟩
    obtain ⟨ry₀, hry₀⟩ := exists_quantileRep (hy_lot.rowDist i₀) (P i₀) h0 h1
    have hstrict := histar ry₀ (target P i₀) hry₀ (hM_rep P i₀)
    have hi₀_unsel : selected P i₀ = false := by
      cases hs : selected P i₀
      · rfl
      · exfalso
        have ht : target P i₀ = topItem (P i₀) := by simp [target, hs]
        rw [ht] at hstrict
        exact (P i₀).not_prefers_of_weak (topItem_weakPrefers_all (P i₀) ry₀) hstrict
    have ht₀ : target P i₀ = secondItem (P i₀) := by simp [target, hi₀_unsel]
    rw [ht₀] at hstrict
    have hry₀_eq : ry₀ = topItem (P i₀) := eq_topItem_of_prefers_second (P i₀) hstrict
    subst hry₀_eq
    let gstar := topItem (P i₀)
    have hy_i₀ : q ≤ y i₀ gstar := ge_of_isQuantileRep_topItem (hy_lot.rowDist i₀) (P i₀) hry₀
    obtain ⟨_, hsel_k, _, _⟩ := hunsel_props P i₀ hi₀_unsel
    have hsub_ge : sub4 (fun j => (selected P j && claimants P gstar j) || decide (j = i₀))
        (fun j => decide (q ≤ y j gstar)) := by
      intro j hj
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hj
      rcases hj with ⟨hsj, hcj⟩ | heq
      · have htop_j : topItem (P j) = gstar := of_decide_eq_true hcj
        have htj : target P j = gstar := by simp [target, hsj, htop_j]
        obtain ⟨ryj, hryj⟩ := exists_quantileRep (hy_lot.rowDist j) (P j) h0 h1
        exact decide_eq_true (by
          have hw := hweak j ryj (target P j) hryj (hM_rep P j)
          rw [htj, ← htop_j] at hw
          have hryj_eq : ryj = topItem (P j) := eq_topItem_of_weakPrefers (P j) hw
          rw [hryj_eq] at hryj
          rw [← htop_j]
          exact ge_of_isQuantileRep_topItem (hy_lot.rowDist j) (P j) hryj)
      · have hji : j = i₀ := of_decide_eq_true heq
        subst hji; exact decide_eq_true hy_i₀
    have hcnt_union : count4 (fun j => (selected P j && claimants P gstar j) || decide (j = i₀)) = k + 1 := by
      have hmem : (fun j => (selected P j && claimants P gstar j) || decide (j = i₀)) i₀ = true := by simp
      have hrem := count4_remove (S := fun j => (selected P j && claimants P gstar j) || decide (j = i₀)) hmem
      have hreq : remove4 (fun j => (selected P j && claimants P gstar j) || decide (j = i₀)) i₀ =
          (fun j => selected P j && claimants P gstar j) := by
        funext j
        by_cases hji : j = i₀
        · subst hji; simp [remove4, hi₀_unsel]
        · simp [remove4, hji]
      rw [hreq, hsel_k] at hrem
      exact hrem.symm
    have hle_y := count4_le_of_sub hsub_ge
    rw [hcnt_union] at hle_y
    have hcap := column_ge_q_count_le_k hq_nonneg hk_gt hy_lot gstar
    omega
  · -- (2) Endowment Dominance (IR)
    intro P i rx re hrx hre
    have hrx_eq : rx = target P i :=
      quantileRep_unique ((hM_lot P).rowDist i) (P i) h hrx (hM_rep P i)
    subst hrx_eq
    by_cases hsi : selected P i = true
    · have ht : target P i = topItem (P i) := by simp [target, hsi]
      rw [ht]; exact topItem_weakPrefers_all (P i) re
    · have hsf : selected P i = false := Bool.eq_false_iff.mpr hsi
      have ht : target P i = secondItem (P i) := by simp [target, hsf]
      rw [ht]
      by_cases hre_top : re = topItem (P i)
      · exfalso
        subst hre_top
        let gstar := topItem (P i)
        have he_i : q ≤ e i gstar := ge_of_isQuantileRep_topItem (he.rowDist i) (P i) hre
        have hfav_i : fav gstar i = true := decide_eq_true he_i
        have hpos_ge : k ≤ priPos (fav gstar) (claimants P gstar) i := by
          have hnotlt : ¬ (priPos (fav gstar) (claimants P gstar) i < k) := by
            intro hlt
            have htr : selected P i = true := decide_eq_true hlt
            rw [htr] at hsf; exact absurd hsf (by decide)
          omega
        let S := fun j => (claimants P gstar j && priLt (fav gstar) j i) || decide (j = i)
        have hsub : sub4 S (fun j => decide (q ≤ e j gstar)) := by
          intro j hj
          simp only [S, Bool.or_eq_true, Bool.and_eq_true] at hj
          rcases hj with ⟨_, hji⟩ | heq
          · exact priLt_of_fav (fav gstar) hfav_i hji
          · have hji : j = i := of_decide_eq_true heq
            subst hji; exact hfav_i
        have hrem := count4_remove (S := S) (x₀ := i) (by simp [S])
        have hreq : remove4 S i = (fun j => claimants P gstar j && priLt (fav gstar) j i) := by
          funext j
          by_cases hji : j = i
          · subst hji; simp [remove4, priLt_irrefl]
          · simp [remove4, S, hji]
        rw [hreq] at hrem
        have hS_ge : k + 1 ≤ count4 S := by unfold priPos at hpos_ge; omega
        have hle_e := count4_le_of_sub hsub
        have hcap := column_ge_q_count_le_k hq_nonneg hk_gt he gstar
        omega
      · exact secondItem_weakPrefers_of_ne_top (P i) hre_top
  · -- (3) Strategyproofness
    intro P i p' rx ry hrx hry
    have hrx_eq : rx = target P i :=
      quantileRep_unique ((hM_lot P).rowDist i) (P i) h hrx (hM_rep P i)
    subst hrx_eq
    by_cases hsi : selected P i = true
    · have ht : target P i = topItem (P i) := by simp [target, hsi]
      rw [ht]; exact topItem_weakPrefers_all (P i) ry
    · have hsf : selected P i = false := Bool.eq_false_iff.mpr hsi
      have ht : target P i = secondItem (P i) := by simp [target, hsf]
      rw [ht]
      by_cases hry_top : ry = topItem (P i)
      · exfalso
        subst hry_top
        let gstar := topItem (P i)
        let P' := updateProfile P i p'
        have hy_i : q ≤ M P' i gstar := ge_of_isQuantileRep_topItem ((hM_lot P').rowDist i) (P i) hry
        obtain ⟨_, hsel_k, _, _⟩ := hunsel_props P i hsf
        have hstill_sel : ∀ j : Agent, (selected P j && claimants P gstar j) = true →
            q ≤ M P' j gstar := by
          intro j hj
          simp only [Bool.and_eq_true] at hj
          obtain ⟨hsj, hcj⟩ := hj
          have hji : j ≠ i := fun e => by rw [e, hsf] at hsj; exact absurd hsj (by decide)
          have htop_j : topItem (P j) = gstar := of_decide_eq_true hcj
          have hP'j : P' j = P j := by simp [P', updateProfile, hji]
          have htop'_j : topItem (P' j) = gstar := by rw [hP'j, htop_j]
          have hpos_j_lt_k : priPos (fav gstar) (claimants P gstar) j < k := by
            have := of_decide_eq_true hsj
            rwa [htop_j] at this
          have hpos_i_ge_k : k ≤ priPos (fav gstar) (claimants P gstar) i := by
            have hnotlt : ¬ (priPos (fav gstar) (claimants P gstar) i < k) := by
              intro hlt
              have htr : selected P i = true := decide_eq_true hlt
              rw [htr] at hsf; exact absurd hsf (by decide)
            omega
          have hpri_ji : priLt (fav gstar) j i = true := by
            cases priLt_total (fav gstar) hji with
            | inl hlt => exact hlt
            | inr hgt =>
              have hpi_lt := priPos_lt_of_priLt (fav gstar) (claimants P gstar) (decide_eq_true rfl) hgt
              omega
          have hsub_ahead : sub4 (fun u => claimants P' gstar u && priLt (fav gstar) u j)
              (fun u => claimants P gstar u && priLt (fav gstar) u j) := by
            intro u hu
            simp only [Bool.and_eq_true] at hu ⊢
            by_cases hui : u = i
            · subst hui
              have hfalse := priLt_asymm (fav gstar) hpri_ji
              rw [hfalse] at hu; exact absurd hu.2 (by decide)
            · have hP'u : P' u = P u := by simp [P', updateProfile, hui]
              exact ⟨by simpa [claimants, hP'u] using hu.1, hu.2⟩
          have hpos'_lt : priPos (fav gstar) (claimants P' gstar) j < k :=
            Nat.lt_of_le_of_lt (count4_le_of_sub hsub_ahead) hpos_j_lt_k
          have hsel'_j : selected P' j = true := by
            dsimp only [selected]; rw [htop'_j]; exact decide_eq_true hpos'_lt
          have ht'_j : target P' j = gstar := by simp [target, hsel'_j, htop'_j]
          rw [← ht'_j]; exact hM_ge_target P' j
        have hsub_ge : sub4 (fun j => (selected P j && claimants P gstar j) || decide (j = i))
            (fun j => decide (q ≤ M P' j gstar)) := by
          intro j hj
          simp only [Bool.or_eq_true] at hj
          rcases hj with hsel_j | heq
          · exact decide_eq_true (hstill_sel j hsel_j)
          · have hji : j = i := of_decide_eq_true heq
            subst hji; exact decide_eq_true hy_i
        have hcnt_union : count4 (fun j => (selected P j && claimants P gstar j) || decide (j = i)) = k + 1 := by
          have hmem : (fun j => (selected P j && claimants P gstar j) || decide (j = i)) i = true := by simp
          have hrem := count4_remove (S := fun j => (selected P j && claimants P gstar j) || decide (j = i)) hmem
          have hreq : remove4 (fun j => (selected P j && claimants P gstar j) || decide (j = i)) i =
              (fun j => selected P j && claimants P gstar j) := by
            funext j
            by_cases hji : j = i
            · subst hji; simp [remove4, hsf]
            · simp [remove4, hji]
          rw [hreq, hsel_k] at hrem
          exact hrem.symm
        have hle_y := count4_le_of_sub hsub_ge
        rw [hcnt_union] at hle_y
        have hcap := column_ge_q_count_le_k hq_nonneg hk_gt (hM_lot P') gstar
        omega
      · exact secondItem_weakPrefers_of_ne_top (P i) hry_top

end CappedTopChoice

/-! ### Part 4: Unified Large-Quantile Positive Theorem (`1/2 ≤ h < 1`) -/

theorem one_sub_two_thirds : (1 : K) - ofNat 2 * invOfNat 3 = invOfNat 3 := by
  apply add_right_cancel (c := (ofNat 2 : K) * invOfNat 3)
  rw [sub_add_cancel]
  have h : (invOfNat 3 : K) + ofNat 2 * invOfNat 3 = (ofNat 3 : K) * invOfNat 3 := by
    have hr : ((ofNat 2 : K) + 1) * invOfNat 3 = ofNat 2 * invOfNat 3 + invOfNat 3 := by
      rw [right_distrib, LinearOrderedField.one_mul]
    change (invOfNat 3 : K) + ofNat 2 * invOfNat 3 = ((ofNat 2 : K) + 1) * invOfNat 3
    rw [hr, LinearOrderedField.add_comm (invOfNat 3 : K)]
  rw [h, mul_inv_ofNat_3]

/-- **Large-Quantile Positive Compatibility Theorem (`1/2 ≤ h < 1`)**:
    Over ANY linearly ordered field `K` (including `ℚ` and `ℝ`), for EVERY common
    quantile `h ∈ [1/2, 1)` and EVERY doubly stochastic endowment lottery `e`,
    there exists a matching mechanism `M` that is valid, **lottery Pareto-efficient**,
    **weakly dominates `e`**, and is **strategyproof** at `(h, h, h, h)`.
    (Implemented by the constant uniform lottery on `[3/4, 1)` and the Priority-Capped
    Top-Choice mechanism with `k = 3` on `[2/3, 3/4)` and `k = 2` on `[1/2, 2/3)`.) -/
theorem positive_large_quantile_mechanism {h : K} (hlo : invOfNat 2 ≤ h) (h1 : h < 1)
    {e : Agent → Item → K} (he : IsLottery e) :
    ∃ M : Mechanism K, MechanismValid M e (fun _ => h) := by
  have h0 : (0 : K) ≤ h := LinearOrderedField.le_trans (le_of_lt half_pos) hlo
  cases lt_or_ge h (ofNat 3 * invOfNat 4) with
  | inr h34 =>
    exact ⟨fun _ => uniformLottery (K := K),
           positive_uniform_three_quarters_mechanism h34 h1 he⟩
  | inl hlt34 =>
    cases lt_or_ge h (ofNat 2 * invOfNat 3) with
    | inr h23 =>
      have hq_le : 1 - h ≤ invOfNat 3 := by
        rw [← one_sub_two_thirds]
        exact sub_le_sub_left h23 1
      have hq_gt : invOfNat 4 < 1 - h := by
        rw [← one_sub_three_quarters]
        exact sub_lt_sub_left hlt34 1
      have hk_le : (ofNat 3 : K) * (1 - h) ≤ 1 := by
        have hmul := mul_le_mul_of_nonneg_left hq_le (le_of_lt (zero_lt_three (K := K)))
        rwa [mul_inv_ofNat_3] at hmul
      have hk_gt : (1 : K) < ofNat 4 * (1 - h) := by
        have hmul := mul_lt_mul_of_pos_left hq_gt (zero_lt_four (K := K))
        rwa [mul_inv_ofNat_4] at hmul
      exact positive_capped_top_choice_mechanism (k := 3) (Or.inr rfl) h0 h1 hk_le hk_gt he
    | inl hlt23 =>
      have hq_le : 1 - h ≤ invOfNat 2 := by
        rw [← one_sub_half]
        exact sub_le_sub_left hlo 1
      have hq_gt : invOfNat 3 < 1 - h := by
        rw [← one_sub_two_thirds]
        exact sub_lt_sub_left hlt23 1
      have hk_le : (ofNat 2 : K) * (1 - h) ≤ 1 := by
        have hmul := mul_le_mul_of_nonneg_left hq_le (le_of_lt (zero_lt_two (K := K)))
        rwa [mul_inv_ofNat_2] at hmul
      have hk_gt : (1 : K) < ofNat 3 * (1 - h) := by
        have hmul := mul_lt_mul_of_pos_left hq_gt (zero_lt_three (K := K))
        rwa [mul_inv_ofNat_3] at hmul
      exact positive_capped_top_choice_mechanism (k := 2) (Or.inl rfl) h0 h1 hk_le hk_gt he

end LargeQuantile

end QuantileMatching
