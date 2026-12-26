/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.

Verbatim formalization of the quantile agent utility model and one-sided matching
mechanisms from Caragiannis, Frank & Roy (arXiv:2502.13772v2, Sections 2 & 4),
over an arbitrary linearly ordered field `K`.
-/
import QuantileMatching.OrderedField

namespace QuantileMatching

open LOF

/-- Pure Lean 4 definition of bijectivity (zero Mathlib). -/
def IsBijective {α β : Type} (f : α → β) : Prop :=
  (∀ x y : α, f x = f y → x = y) ∧ (∀ y : β, ∃ x : α, f x = y)

/-- Four agents: `A = 0, B = 1, C = 2, D = 3`. -/
abbrev Agent := Fin 4

/-- Four items: `a = 0, b = 1, c = 2, d = 3`. -/
abbrev Item := Fin 4

def agentA : Agent := ⟨0, by decide⟩
def agentB : Agent := ⟨1, by decide⟩
def agentC : Agent := ⟨2, by decide⟩
def agentD : Agent := ⟨3, by decide⟩

def itemA : Item := ⟨0, by decide⟩
def itemB : Item := ⟨1, by decide⟩
def itemC : Item := ⟨2, by decide⟩
def itemD : Item := ⟨3, by decide⟩

theorem fin4_cases {P : Fin 4 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩)
    (h2 : P ⟨2, by decide⟩) (h3 : P ⟨3, by decide⟩) : ∀ x : Fin 4, P x
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

theorem fin4_eq_or (x : Fin 4) :
    x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ ∨ x = ⟨2, by decide⟩ ∨ x = ⟨3, by decide⟩ := by
  cases x with
  | mk v hv =>
    match v, hv with
    | 0, _ => exact Or.inl rfl
    | 1, _ => exact Or.inr (Or.inl rfl)
    | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
    | 3, _ => exact Or.inr (Or.inr (Or.inr rfl))

/-- A strict linear preference order over the 4 items, given by an injective rank map
    `rank : Item → Fin 4` (`0` = top choice, `3` = bottom choice). -/
structure StrictPref where
  rank : Item → Fin 4
  rank_inj : ∀ x y : Item, rank x = rank y → x = y

namespace StrictPref

/-- Strict preference `o₁ ≻ o₂` iff `rank o₁ < rank o₂`. -/
def Prefers (p : StrictPref) (o₁ o₂ : Item) : Prop := p.rank o₁ < p.rank o₂

/-- Weak preference `o₁ ⪰ o₂` iff `rank o₁ ≤ rank o₂`. -/
def WeakPrefers (p : StrictPref) (o₁ o₂ : Item) : Prop := p.rank o₁ ≤ p.rank o₂

instance (p : StrictPref) (o₁ o₂ : Item) : Decidable (p.Prefers o₁ o₂) :=
  inferInstanceAs (Decidable (p.rank o₁ < p.rank o₂))

instance (p : StrictPref) (o₁ o₂ : Item) : Decidable (p.WeakPrefers o₁ o₂) :=
  inferInstanceAs (Decidable (p.rank o₁ ≤ p.rank o₂))

theorem weakPrefers_refl (p : StrictPref) (o : Item) : p.WeakPrefers o o :=
  Nat.le_refl _

theorem weakPrefers_trans (p : StrictPref) {o₁ o₂ o₃ : Item}
    (h12 : p.WeakPrefers o₁ o₂) (h23 : p.WeakPrefers o₂ o₃) : p.WeakPrefers o₁ o₃ :=
  Nat.le_trans h12 h23

theorem prefers_of_weak_ne (p : StrictPref) {o₁ o₂ : Item}
    (hw : p.WeakPrefers o₁ o₂) (hne : o₁ ≠ o₂) : p.Prefers o₁ o₂ := by
  have hneR : p.rank o₁ ≠ p.rank o₂ := fun heq => hne (p.rank_inj o₁ o₂ heq)
  exact Nat.lt_of_le_of_ne hw (fun hval => hneR (Fin.ext hval))

theorem weak_of_prefers (p : StrictPref) {o₁ o₂ : Item} (h : p.Prefers o₁ o₂) :
    p.WeakPrefers o₁ o₂ :=
  Nat.le_of_lt h

theorem not_prefers_of_weak (p : StrictPref) {o₁ o₂ : Item} (h : p.WeakPrefers o₁ o₂) :
    ¬ p.Prefers o₂ o₁ :=
  Nat.not_lt.mpr h

theorem weak_or_prefers (p : StrictPref) (o₁ o₂ : Item) :
    p.WeakPrefers o₁ o₂ ∨ p.Prefers o₂ o₁ := by
  by_cases h : (p.rank o₁).val ≤ (p.rank o₂).val
  · exact Or.inl h
  · exact Or.inr (Nat.gt_of_not_le h)

/-- Every rank `r : Fin 4` is attained by a unique item under `p`. -/
theorem rank_surj (p : StrictPref) : ∀ r : Fin 4, ∃ o : Item, p.rank o = r := by
  intro r
  apply Classical.byContradiction
  intro hno
  have hne : ∀ o : Item, (p.rank o).val ≠ r.val := fun o ho => hno ⟨o, Fin.ext ho⟩
  have h01 : (p.rank itemA).val ≠ (p.rank itemB).val := fun h =>
    absurd (p.rank_inj itemA itemB (Fin.ext h)) (by decide)
  have h02 : (p.rank itemA).val ≠ (p.rank itemC).val := fun h =>
    absurd (p.rank_inj itemA itemC (Fin.ext h)) (by decide)
  have h03 : (p.rank itemA).val ≠ (p.rank itemD).val := fun h =>
    absurd (p.rank_inj itemA itemD (Fin.ext h)) (by decide)
  have h12 : (p.rank itemB).val ≠ (p.rank itemC).val := fun h =>
    absurd (p.rank_inj itemB itemC (Fin.ext h)) (by decide)
  have h13 : (p.rank itemB).val ≠ (p.rank itemD).val := fun h =>
    absurd (p.rank_inj itemB itemD (Fin.ext h)) (by decide)
  have h23 : (p.rank itemC).val ≠ (p.rank itemD).val := fun h =>
    absurd (p.rank_inj itemC itemD (Fin.ext h)) (by decide)
  have hr0 := hne itemA; have hr1 := hne itemB; have hr2 := hne itemC; have hr3 := hne itemD
  have hb0 := (p.rank itemA).isLt; have hb1 := (p.rank itemB).isLt
  have hb2 := (p.rank itemC).isLt; have hb3 := (p.rank itemD).isLt
  have hbr := r.isLt
  omega

/-- The unique item at rank `r` under `p`. -/
def itemAt (p : StrictPref) (r : Fin 4) : Item :=
  if p.rank itemA = r then itemA
  else if p.rank itemB = r then itemB
  else if p.rank itemC = r then itemC
  else itemD

theorem rank_itemAt (p : StrictPref) (r : Fin 4) : p.rank (p.itemAt r) = r := by
  unfold itemAt
  split
  · assumption
  · split
    · assumption
    · split
      · assumption
      · obtain ⟨o, ho⟩ := p.rank_surj r
        rcases fin4_eq_or o with rfl | rfl | rfl | rfl
        · exact absurd ho (by assumption)
        · exact absurd ho (by assumption)
        · exact absurd ho (by assumption)
        · exact ho

theorem itemAt_rank (p : StrictPref) (o : Item) : p.itemAt (p.rank o) = o :=
  p.rank_inj _ _ (p.rank_itemAt (p.rank o))

end StrictPref

section LotteryModel

variable {K : Type} [LinearOrderedField K]

/-- Sum over all 4 items. -/
def sumItems (f : Item → K) : K :=
  f itemA + f itemB + f itemC + f itemD

/-- Sum over all 4 agents. -/
def sumAgents (f : Agent → K) : K :=
  f agentA + f agentB + f agentC + f agentD

theorem sumItems_add (f g : Item → K) :
    sumItems (fun o => f o + g o) = sumItems f + sumItems g := by
  unfold sumItems
  simp only [LinearOrderedField.add_assoc]
  rw [LinearOrderedField.add_comm (g itemA) (f itemB + (g itemB + (f itemC + (g itemC + (f itemD + g itemD)))))]
  simp only [LinearOrderedField.add_assoc]
  rw [LinearOrderedField.add_comm (g itemB) (f itemC + (g itemC + (f itemD + (g itemD + g itemA))))]
  simp only [LinearOrderedField.add_assoc]
  rw [LinearOrderedField.add_comm (g itemC) (f itemD + (g itemD + (g itemA + g itemB)))]
  simp only [LinearOrderedField.add_assoc]
  rw [LinearOrderedField.add_comm (g itemD) (g itemA + (g itemB + g itemC))]
  simp only [LinearOrderedField.add_assoc]

theorem sumItems_congr {f g : Item → K} (h : ∀ o, f o = g o) :
    sumItems f = sumItems g := by
  unfold sumItems
  rw [h itemA, h itemB, h itemC, h itemD]

theorem sumItems_le_sumItems {f g : Item → K} (h : ∀ o, f o ≤ g o) :
    sumItems f ≤ sumItems g := by
  unfold sumItems
  exact add_le_add (add_le_add (add_le_add (h itemA) (h itemB)) (h itemC)) (h itemD)

theorem sumAgents_le_sumAgents {f g : Agent → K} (h : ∀ i, f i ≤ g i) :
    sumAgents f ≤ sumAgents g := by
  unfold sumAgents
  exact add_le_add (add_le_add (add_le_add (h agentA) (h agentB)) (h agentC)) (h agentD)

/-- A probability distribution over the 4 items. -/
def IsProbDist (d : Item → K) : Prop :=
  (∀ g : Item, (0 : K) ≤ d g) ∧ sumItems d = 1

/-- A doubly stochastic lottery over matchings between 4 agents and 4 items
    (Section 4 of Caragiannis, Frank & Roy, arXiv:2502.13772v2). -/
def IsLottery (x : Agent → Item → K) : Prop :=
  (∀ i : Agent, ∀ g : Item, (0 : K) ≤ x i g) ∧
  (∀ i : Agent, sumItems (x i) = 1) ∧
  (∀ g : Item, sumAgents (fun i => x i g) = 1)

theorem IsLottery.rowDist {x : Agent → Item → K} (hx : IsLottery x) (i : Agent) :
    IsProbDist (x i) :=
  ⟨hx.1 i, hx.2.1 i⟩

/-- Sum of probabilities of items strictly worse than `o` under `p`: `∑_{o ≻ o'} d(o')`. -/
def sumStrictlyWorse (d : Item → K) (p : StrictPref) (o : Item) : K :=
  sumItems (fun o' => if p.Prefers o o' then d o' else 0)

/-- Sum of probabilities of items weakly worse than `o` under `p`: `∑_{o ⪰ o'} d(o')`. -/
def sumWeaklyWorse (d : Item → K) (p : StrictPref) (o : Item) : K :=
  sumItems (fun o' => if p.WeakPrefers o o' then d o' else 0)

/-- Sum of probabilities of items weakly better than `o` under `p`: `∑_{o' ⪰ o} d(o')`. -/
def sumWeaklyBetter (d : Item → K) (p : StrictPref) (o : Item) : K :=
  sumItems (fun o' => if p.WeakPrefers o' o then d o' else 0)

/-- Verbatim definition of the `h`-quantile representative `rep(d, ≻, h) = o`
    (Section 2 of Caragiannis, Frank & Roy, arXiv:2502.13772v2):
    `∑_{o ≻ o'} d(o') ≤ h < ∑_{o ⪰ o'} d(o')`. -/
def IsQuantileRep (d : Item → K) (p : StrictPref) (h : K) (o : Item) : Prop :=
  sumStrictlyWorse d p o ≤ h ∧ h < sumWeaklyWorse d p o

theorem sumWeaklyBetter_add_sumStrictlyWorse (d : Item → K) (p : StrictPref) (o : Item) :
    sumWeaklyBetter d p o + sumStrictlyWorse d p o = sumItems d := by
  unfold sumWeaklyBetter sumStrictlyWorse
  rw [← sumItems_add]
  apply sumItems_congr
  intro o'
  by_cases h : p.WeakPrefers o' o
  · have hnp : ¬ p.Prefers o o' := p.not_prefers_of_weak h
    simp [h, hnp, add_zero]
  · have hp : p.Prefers o o' := by
      cases p.weak_or_prefers o' o with
      | inl hw => exact absurd hw h
      | inr hp => exact hp
    simp [h, hp, LinearOrderedField.zero_add]

theorem sumWeaklyWorse_le_sumStrictlyWorse_of_prefers {d : Item → K} (hd : ∀ g, (0 : K) ≤ d g)
    (p : StrictPref) {o₁ o₂ : Item} (h : p.Prefers o₁ o₂) :
    sumWeaklyWorse d p o₂ ≤ sumStrictlyWorse d p o₁ := by
  apply sumItems_le_sumItems
  intro o'
  by_cases h2 : p.WeakPrefers o₂ o'
  · have h1 : p.Prefers o₁ o' := Nat.lt_of_lt_of_le h h2
    simp [h2, h1, LinearOrderedField.le_refl]
  · by_cases h1 : p.Prefers o₁ o'
    · simp [h2, h1, hd o']
    · simp [h2, h1, LinearOrderedField.le_refl]

theorem sumStrictlyWorse_le_sumStrictlyWorse_of_weak {d : Item → K} (hd : ∀ g, (0 : K) ≤ d g)
    (p : StrictPref) {o₁ o₂ : Item} (h : p.WeakPrefers o₁ o₂) :
    sumStrictlyWorse d p o₂ ≤ sumStrictlyWorse d p o₁ := by
  apply sumItems_le_sumItems
  intro o'
  by_cases h2 : p.Prefers o₂ o'
  · have h1 : p.Prefers o₁ o' := Nat.lt_of_le_of_lt h h2
    simp [h2, h1, LinearOrderedField.le_refl]
  · by_cases h1 : p.Prefers o₁ o'
    · simp [h2, h1, hd o']
    · simp [h2, h1, LinearOrderedField.le_refl]

/-- Uniqueness of the `h`-quantile representative. -/
theorem quantileRep_unique {d : Item → K} (hd : IsProbDist d) (p : StrictPref) (h : K)
    {o₁ o₂ : Item} (h1 : IsQuantileRep d p h o₁) (h2 : IsQuantileRep d p h o₂) :
    o₁ = o₂ := by
  apply Classical.byContradiction
  intro hne
  cases p.weak_or_prefers o₁ o₂ with
  | inl hw =>
    have hp : p.Prefers o₁ o₂ := p.prefers_of_weak_ne hw hne
    have hle := sumWeaklyWorse_le_sumStrictlyWorse_of_prefers hd.1 p hp
    exact not_lt_of_le (LinearOrderedField.le_trans hle h1.1) h2.2
  | inr hp =>
    have hle := sumWeaklyWorse_le_sumStrictlyWorse_of_prefers hd.1 p hp
    exact not_lt_of_le (LinearOrderedField.le_trans hle h2.1) h1.2

private theorem sumStrictlyWorse_itemAt_3 (d : Item → K) (p : StrictPref) :
    sumStrictlyWorse d p (p.itemAt ⟨3, by decide⟩) = 0 := by
  unfold sumStrictlyWorse
  have h0 : ∀ o' : Item, (if p.Prefers (p.itemAt ⟨3, by decide⟩) o' then d o' else (0 : K)) = 0 := by
    intro o'
    have hnp : ¬ p.Prefers (p.itemAt ⟨3, by decide⟩) o' := by
      unfold StrictPref.Prefers; rw [p.rank_itemAt]; change ¬ (3 < (p.rank o').val); have := (p.rank o').isLt; omega
    split
    · exact absurd ‹_› hnp
    · rfl
  rw [sumItems_congr h0]
  unfold sumItems
  simp only [LinearOrderedField.zero_add]

private theorem sumWeaklyWorse_itemAt_0 (d : Item → K) (p : StrictPref) :
    sumWeaklyWorse d p (p.itemAt ⟨0, by decide⟩) = sumItems d := by
  unfold sumWeaklyWorse
  apply sumItems_congr
  intro o'
  have h : p.WeakPrefers (p.itemAt ⟨0, by decide⟩) o' := by
    unfold StrictPref.WeakPrefers; rw [p.rank_itemAt]; exact Nat.zero_le _
  split
  · rfl
  · exact absurd h ‹_›

private theorem sumWeaklyWorse_itemAt_step (d : Item → K) (p : StrictPref)
    (r1 r2 : Fin 4) (hstep : r2.val = r1.val + 1) :
    sumWeaklyWorse d p (p.itemAt r2) = sumStrictlyWorse d p (p.itemAt r1) := by
  unfold sumWeaklyWorse sumStrictlyWorse
  apply sumItems_congr
  intro o'
  have hiff : p.WeakPrefers (p.itemAt r2) o' ↔ p.Prefers (p.itemAt r1) o' := by
    unfold StrictPref.WeakPrefers StrictPref.Prefers
    rw [p.rank_itemAt, p.rank_itemAt]
    change r2.val ≤ (p.rank o').val ↔ r1.val < (p.rank o').val
    omega
  by_cases hc : p.Prefers (p.itemAt r1) o'
  · have hw : p.WeakPrefers (p.itemAt r2) o' := hiff.mpr hc
    simp [hc, hw]
  · have hnw : ¬ p.WeakPrefers (p.itemAt r2) o' := fun hw => hc (hiff.mp hw)
    simp [hc, hnw]

/-- Existence of the `h`-quantile representative for every probability distribution `d`
    and every quantile parameter `h ∈ [0, 1)`. -/
theorem exists_quantileRep {d : Item → K} (hd : IsProbDist d) (p : StrictPref)
    {h : K} (hh0 : (0 : K) ≤ h) (hh1 : h < 1) :
    ∃ o : Item, IsQuantileRep d p h o := by
  have hs3 : sumStrictlyWorse d p (p.itemAt ⟨3, by decide⟩) ≤ h := by
    rw [sumStrictlyWorse_itemAt_3]; exact hh0
  cases lt_or_ge h (sumWeaklyWorse d p (p.itemAt ⟨3, by decide⟩)) with
  | inl hlt3 => exact ⟨p.itemAt ⟨3, by decide⟩, hs3, hlt3⟩
  | inr hge3 =>
    have hs2 : sumStrictlyWorse d p (p.itemAt ⟨2, by decide⟩) ≤ h := by
      rwa [← sumWeaklyWorse_itemAt_step d p ⟨2, by decide⟩ ⟨3, by decide⟩ rfl]
    cases lt_or_ge h (sumWeaklyWorse d p (p.itemAt ⟨2, by decide⟩)) with
    | inl hlt2 => exact ⟨p.itemAt ⟨2, by decide⟩, hs2, hlt2⟩
    | inr hge2 =>
      have hs1 : sumStrictlyWorse d p (p.itemAt ⟨1, by decide⟩) ≤ h := by
        rwa [← sumWeaklyWorse_itemAt_step d p ⟨1, by decide⟩ ⟨2, by decide⟩ rfl]
      cases lt_or_ge h (sumWeaklyWorse d p (p.itemAt ⟨1, by decide⟩)) with
      | inl hlt1 => exact ⟨p.itemAt ⟨1, by decide⟩, hs1, hlt1⟩
      | inr hge1 =>
        have hs0 : sumStrictlyWorse d p (p.itemAt ⟨0, by decide⟩) ≤ h := by
          rwa [← sumWeaklyWorse_itemAt_step d p ⟨0, by decide⟩ ⟨1, by decide⟩ rfl]
        have hw0 : h < sumWeaklyWorse d p (p.itemAt ⟨0, by decide⟩) := by
          rw [sumWeaklyWorse_itemAt_0, hd.2]; exact hh1
        exact ⟨p.itemAt ⟨0, by decide⟩, hs0, hw0⟩

/-- Existence and uniqueness of the `h`-quantile representative. -/
theorem exists_unique_quantileRep {d : Item → K} (hd : IsProbDist d) (p : StrictPref)
    {h : K} (hh0 : (0 : K) ≤ h) (hh1 : h < 1) :
    ∃ o : Item, IsQuantileRep d p h o ∧ ∀ o' : Item, IsQuantileRep d p h o' → o' = o := by
  obtain ⟨o, ho⟩ := exists_quantileRep hd p hh0 hh1
  exact ⟨o, ho, fun o' ho' => quantileRep_unique hd p h ho' ho⟩

/-- Fundamental equivalence between quantile representative rank and upper-prefix probability:
    `rep(d, ≻, h) ⪰ o  ↔  1 - h ≤ ∑_{o' ⪰ o} d(o')`. -/
theorem quantileRep_weakPref_iff {d : Item → K} (hd : IsProbDist d) (p : StrictPref)
    {h : K} {r : Item} (hr : IsQuantileRep d p h r) (o : Item) :
    p.WeakPrefers r o ↔ 1 - h ≤ sumWeaklyBetter d p o := by
  have hsum : sumWeaklyBetter d p o + sumStrictlyWorse d p o = 1 := by
    rw [sumWeaklyBetter_add_sumStrictlyWorse, hd.2]
  have hiff_sw : (1 : K) - h ≤ sumWeaklyBetter d p o ↔ sumStrictlyWorse d p o ≤ h := by
    constructor
    · intro hle
      have h1 := add_le_add_right hle (sumStrictlyWorse d p o)
      rw [hsum] at h1
      have h2 := add_le_add_right h1 h
      have hl : (1 - h) + sumStrictlyWorse d p o + h = 1 + sumStrictlyWorse d p o := by
        rw [LinearOrderedField.add_comm (1 - h) (sumStrictlyWorse d p o),
            LinearOrderedField.add_assoc, sub_add_cancel, LinearOrderedField.add_comm]
      rw [hl] at h2
      exact le_of_add_le_add_left h2
    · intro hle
      have h1 := LinearOrderedField.add_le_add_left hle (sumWeaklyBetter d p o)
      rw [hsum] at h1
      have h2 := add_le_add_right h1 (-h)
      rw [LinearOrderedField.add_assoc, LinearOrderedField.add_neg_cancel, add_zero] at h2
      exact h2
  rw [hiff_sw]
  constructor
  · intro hro
    exact LinearOrderedField.le_trans (sumStrictlyWorse_le_sumStrictlyWorse_of_weak hd.1 p hro) hr.1
  · intro hle
    cases p.weak_or_prefers r o with
    | inl hw => exact hw
    | inr hp =>
      have hbad := sumWeaklyWorse_le_sumStrictlyWorse_of_prefers hd.1 p hp
      exact absurd (LinearOrderedField.le_trans hbad hle) (not_le_of_lt hr.2)

/-- Deterministic probability distribution putting mass `1` on `o`. -/
def detDist (o : Item) : Item → K :=
  fun g => if g = o then 1 else 0

theorem detDist_isProbDist (o : Item) : IsProbDist (detDist (K := K) o) := by
  refine ⟨fun g => ?_, ?_⟩
  · unfold detDist
    by_cases h : g = o
    · simp [h, le_of_lt (LinearOrderedField.zero_lt_one (K := K))]
    · simp [h, LinearOrderedField.le_refl]
  · unfold sumItems detDist
    rcases fin4_eq_or o with rfl | rfl | rfl | rfl <;>
      simp [itemA, itemB, itemC, itemD, LinearOrderedField.zero_add, add_zero]

theorem detDist_quantileRep (o : Item) (p : StrictPref) {h : K}
    (hh0 : (0 : K) ≤ h) (hh1 : h < 1) :
    IsQuantileRep (detDist (K := K) o) p h o := by
  constructor
  · have hsw : sumStrictlyWorse (detDist (K := K) o) p o = 0 := by
      unfold sumStrictlyWorse detDist
      have h0 : ∀ g : Item, (if p.Prefers o g then (if g = o then (1 : K) else 0) else 0) = 0 := by
        intro g
        by_cases hg : g = o
        · subst hg
          have hnp : ¬ p.Prefers g g := Nat.lt_irrefl _
          simp [hnp]
        · simp [hg]
      rw [sumItems_congr h0]
      unfold sumItems
      simp only [LinearOrderedField.zero_add]
    rw [hsw]; exact hh0
  · have hww : sumWeaklyWorse (detDist (K := K) o) p o = 1 := by
      unfold sumWeaklyWorse detDist
      have h1 : ∀ g : Item, (if p.WeakPrefers o g then (if g = o then (1 : K) else 0) else 0) =
                             (if g = o then (1 : K) else 0) := by
        intro g
        by_cases hg : g = o
        · subst hg; simp [p.weakPrefers_refl]
        · simp [hg]
      rw [sumItems_congr h1]
      exact (detDist_isProbDist (K := K) o).2
    rw [hww]; exact hh1

/-- Deterministic matching lottery associated with a bijection `π : Agent → Item`. -/
def detLottery (π : Agent → Item) : Agent → Item → K :=
  fun i g => if g = π i then 1 else 0

theorem detLottery_isLottery {π : Agent → Item} (hbij : IsBijective π) :
    IsLottery (detLottery (K := K) π) := by
  refine ⟨fun i g => (detDist_isProbDist (K := K) (π i)).1 g,
          fun i => (detDist_isProbDist (K := K) (π i)).2,
          fun g => ?_⟩
  obtain ⟨i₀, hi₀⟩ := hbij.2 g
  have huniq : ∀ i : Agent, (detLottery (K := K) π i g) = (if i = i₀ then 1 else 0) := by
    intro i
    unfold detLottery
    by_cases hi : i = i₀
    · subst hi; simp [hi₀]
    · have hne : g ≠ π i := fun heq => hi (hbij.1 _ _ (heq.symm.trans hi₀.symm))
      simp [hi, hne]
  unfold sumAgents; dsimp only
  rw [huniq agentA, huniq agentB, huniq agentC, huniq agentD]
  rcases fin4_eq_or i₀ with rfl | rfl | rfl | rfl <;>
    simp [agentA, agentB, agentC, agentD, LinearOrderedField.zero_add, add_zero]

/-- A preference profile assigning a strict preference to each of the 4 agents. -/
abbrev Profile := Agent → StrictPref

/-- A quantile parameter vector `h : Agent → K`. -/
abbrev QuantileVec (K : Type) := Agent → K

/-- Valid quantile parameters satisfy `h_i ∈ [0, 1)` for every agent `i`. -/
def ValidQuantiles (h : QuantileVec K) : Prop :=
  ∀ i : Agent, (0 : K) ≤ h i ∧ h i < 1

/-- Update a preference profile at a single agent `i`. -/
def updateProfile (P : Profile) (i : Agent) (p' : StrictPref) : Profile :=
  fun j => if j = i then p' else P j

/-- Verbatim weak dominance of lottery `x` over lottery `e` under profile `P` and quantiles `h`:
    `rep(x_i, ≻_i, h_i) ⪰_i rep(e_i, ≻_i, h_i)` for every agent `i`. -/
def WeaklyDominates (x e : Agent → Item → K) (P : Profile) (h : QuantileVec K) : Prop :=
  ∀ i : Agent, ∀ rx re : Item,
    IsQuantileRep (x i) (P i) (h i) rx →
    IsQuantileRep (e i) (P i) (h i) re →
    (P i).WeakPrefers rx re

/-- Lottery `y` Pareto-dominates lottery `x` under `(P, h)`:
    every agent weakly prefers `y` to `x`, and at least one agent strictly prefers `y` to `x`. -/
def ParetoDominates (y x : Agent → Item → K) (P : Profile) (h : QuantileVec K) : Prop :=
  WeaklyDominates y x P h ∧
  ∃ i : Agent, ∀ ry rx : Item,
    IsQuantileRep (y i) (P i) (h i) ry →
    IsQuantileRep (x i) (P i) (h i) rx →
    (P i).Prefers ry rx

/-- Verbatim efficiency for lotteries over matchings (Section 4 of arXiv:2502.13772v2). -/
def IsEfficient (x : Agent → Item → K) (P : Profile) (h : QuantileVec K) : Prop :=
  IsLottery x ∧ ¬ ∃ y : Agent → Item → K, IsLottery y ∧ ParetoDominates y x P h

/-- A matching mechanism for fixed `(h, e)` maps preference profiles to lotteries. -/
abbrev Mechanism (K : Type) := Profile → Agent → Item → K

/-- Verbatim strategyproofness of a matching mechanism `M` for fixed quantile vector `h`
    (Section 4 of arXiv:2502.13772v2). -/
def IsStrategyproof (M : Mechanism K) (h : QuantileVec K) : Prop :=
  ∀ P : Profile, ∀ i : Agent, ∀ p' : StrictPref,
    ∀ rx ry : Item,
      IsQuantileRep (M P i) (P i) (h i) rx →
      IsQuantileRep (M (updateProfile P i p') i) (P i) (h i) ry →
      (P i).WeakPrefers rx ry

/-- A mechanism is valid for `(e, h)` if on every profile it outputs an efficient lottery
    weakly dominating `e`, and is strategyproof. -/
def MechanismValid (M : Mechanism K) (e : Agent → Item → K) (h : QuantileVec K) : Prop :=
  (∀ P : Profile, IsLottery (M P)) ∧
  (∀ P : Profile, IsEfficient (M P) P h) ∧
  (∀ P : Profile, WeaklyDominates (M P) e P h) ∧
  IsStrategyproof M h

/-- A universal endowment-aware matching mechanism (as asked in Open Problem 2 of
    arXiv:2502.13772v2): takes `(e, h, P)` and returns a lottery. -/
abbrev UniversalMechanism (K : Type) :=
  (Agent → Item → K) → QuantileVec K → Mechanism K

/-- Open Problem 2 requirement on all valid endowments and identical quantiles. -/
def UniversalMechanismValidIdentical (U : UniversalMechanism K) : Prop :=
  ∀ (e : Agent → Item → K), IsLottery e →
  ∀ (h : K), (0 : K) ≤ h → h < 1 →
    MechanismValid (U e (fun _ => h)) e (fun _ => h)

end LotteryModel
end QuantileMatching
