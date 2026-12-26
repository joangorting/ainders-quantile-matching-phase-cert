/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.

Small-Quantile Positive Compatibility (`h ∈ [0, 1/6)`) & `h = 0` Corollary in Pure Zero-Mathlib Lean 4.36.0:
  1. Threshold support dominance: for any `h`, any item with `d(o) > h` weakly dominates `rep(d, ≻, h)`.
  2. Hall's Marriage Theorem on `Fin 4` (Halmos–Vaughan induction) and existence of a
     threshold permutation `π` (`e(i, π(i)) > h`) for every `4 × 4` doubly stochastic matrix
     and every `h ∈ [0, 1/6)` over any linearly ordered field `K` (strictly generalizing `h = 0`).
  3. Deterministic-to-lottery Pareto-efficiency lift for all `h ∈ [0, 1/6)`.
  4. Simultaneous-cycle Top Trading Cycles (TTC) on `Fin 4`: full formal proofs of
     bijectivity, individual rationality, deterministic Pareto efficiency, and
     strategyproofness (Roth 1982).
  5. Headline Small-Quantile Positive Theorem (`positive_small_quantile_mechanism`) and
     `h = 0` corollary (`positive_zero_quantile_mechanism`): for EVERY linearly ordered field `K`,
     EVERY `h ∈ [0, 1/6)`, and EVERY doubly stochastic endowment `e`, there exists an efficient,
     strategyproof matching mechanism weakly dominating `e` at `(h, h, h, h)`.
-/
import QuantileMatching.Model

namespace QuantileMatching

open LOF

/-! ### Part 1: Counting Subsets of `Fin 4` & Hall's Marriage Theorem on `Fin 4` -/

private theorem bool_true_of_ne_false {b : Bool} (h : b ≠ false) : b = true := by
  cases b
  · exact absurd rfl h
  · rfl

def count4 (S : Fin 4 → Bool) : Nat :=
  (if S (0 : Fin 4) then 1 else 0) +
  (if S (1 : Fin 4) then 1 else 0) +
  (if S (2 : Fin 4) then 1 else 0) +
  (if S (3 : Fin 4) then 1 else 0)

def sub4 (S T : Fin 4 → Bool) : Prop :=
  ∀ x : Fin 4, S x = true → T x = true

def remove4 (S : Fin 4 → Bool) (x₀ : Fin 4) : Fin 4 → Bool :=
  fun x => if x = x₀ then false else S x

def diff4 (S T : Fin 4 → Bool) : Fin 4 → Bool :=
  fun x => S x && !(T x)

def union4 (S T : Fin 4 → Bool) : Fin 4 → Bool :=
  fun x => S x || T x

def nbhd4 (G : Fin 4 → Fin 4 → Bool) (S : Fin 4 → Bool) (V : Fin 4 → Bool) : Fin 4 → Bool :=
  fun y => V y && (
    (S ⟨0, by decide⟩ && G ⟨0, by decide⟩ y) ||
    (S ⟨1, by decide⟩ && G ⟨1, by decide⟩ y) ||
    (S ⟨2, by decide⟩ && G ⟨2, by decide⟩ y) ||
    (S ⟨3, by decide⟩ && G ⟨3, by decide⟩ y))

theorem nbhd4_true_iff (G : Fin 4 → Fin 4 → Bool) (S V : Fin 4 → Bool) (y : Fin 4) :
    nbhd4 G S V y = true ↔ V y = true ∧ ∃ x : Fin 4, S x = true ∧ G x y = true := by
  unfold nbhd4
  constructor
  · intro h
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    refine ⟨h.1, ?_⟩
    rcases h.2 with ((h0 | h1) | h2) | h3
    · exact ⟨⟨0, by decide⟩, h0.1, h0.2⟩
    · exact ⟨⟨1, by decide⟩, h1.1, h1.2⟩
    · exact ⟨⟨2, by decide⟩, h2.1, h2.2⟩
    · exact ⟨⟨3, by decide⟩, h3.1, h3.2⟩
  · rintro ⟨hV, x, hSx, hGxy⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨hV, ?_⟩
    rcases fin4_eq_or x with rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inl ⟨hSx, hGxy⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hSx, hGxy⟩))
    · exact Or.inl (Or.inr ⟨hSx, hGxy⟩)
    · exact Or.inr ⟨hSx, hGxy⟩

theorem count4_le_of_sub {S T : Fin 4 → Bool} (h : sub4 S T) : count4 S ≤ count4 T := by
  unfold count4
  have step : ∀ x : Fin 4, (if S x = true then 1 else 0) ≤ (if T x = true then 1 else 0) := by
    intro x
    cases hs : S x
    · exact Nat.zero_le _
    · rw [h x hs]; exact Nat.le_refl 1
  have h0 := step 0; have h1 := step 1; have h2 := step 2; have h3 := step 3
  omega

theorem count4_remove {S : Fin 4 → Bool} {x₀ : Fin 4} (hx : S x₀ = true) :
    count4 (remove4 S x₀) + 1 = count4 S := by
  unfold count4 remove4
  rcases fin4_eq_or x₀ with rfl | rfl | rfl | rfl
  · have h0 : S 0 = true := hx; simp [h0]; omega
  · have h1 : S 1 = true := hx; simp [h1]; omega
  · have h2 : S 2 = true := hx; simp [h2]; omega
  · have h3 : S 3 = true := hx; simp [h3]

theorem count4_remove_le (S : Fin 4 → Bool) (x₀ : Fin 4) :
    count4 S ≤ count4 (remove4 S x₀) + 1 := by
  by_cases hx : S x₀ = true
  · have := count4_remove hx; omega
  · have hsf : S x₀ = false := Bool.eq_false_iff.mpr hx
    have heq : remove4 S x₀ = S := by
      funext x; unfold remove4
      by_cases h : x = x₀
      · subst h; simp [hsf]
      · simp [h]
    rw [heq]; omega

theorem count4_diff_add {S T : Fin 4 → Bool} (h : sub4 T S) :
    count4 (diff4 S T) + count4 T = count4 S := by
  unfold count4 diff4
  have c : ∀ x : Fin 4, (if (S x && !T x) = true then 1 else 0) + (if T x = true then 1 else 0) =
                         (if S x = true then 1 else 0) := by
    intro x
    cases ht : T x
    · cases hs : S x <;> rfl
    · have hs : S x = true := h x ht
      simp [hs]
  have c0 := c 0; have c1 := c 1; have c2 := c 2; have c3 := c 3
  omega

theorem count4_union_disjoint {S T : Fin 4 → Bool} (hdisj : ∀ x, S x = true → T x = false) :
    count4 (union4 S T) = count4 S + count4 T := by
  unfold count4 union4
  have c : ∀ x : Fin 4, (if (S x || T x) = true then 1 else 0) =
                         (if S x = true then 1 else 0) + (if T x = true then 1 else 0) := by
    intro x
    cases hs : S x
    · cases ht : T x <;> rfl
    · have ht := hdisj x hs; simp [ht]
  have c0 := c 0; have c1 := c 1; have c2 := c 2; have c3 := c 3
  omega

theorem exists_mem_of_count4_pos {S : Fin 4 → Bool} (h : 0 < count4 S) : ∃ x : Fin 4, S x = true := by
  cases h0 : S (0 : Fin 4)
  · cases h1 : S (1 : Fin 4)
    · cases h2 : S (2 : Fin 4)
      · cases h3 : S (3 : Fin 4)
        · unfold count4 at h; rw [h0, h1, h2, h3] at h; exact absurd h (by decide)
        · exact ⟨3, h3⟩
      · exact ⟨2, h2⟩
    · exact ⟨1, h1⟩
  · exact ⟨0, h0⟩

theorem count4_pos_of_mem {S : Fin 4 → Bool} {x : Fin 4} (hx : S x = true) : 0 < count4 S := by
  unfold count4
  rcases fin4_eq_or x with rfl | rfl | rfl | rfl
  · have h0 : S 0 = true := hx; simp [h0]; omega
  · have h1 : S 1 = true := hx; simp [h1]; omega
  · have h2 : S 2 = true := hx; simp [h2]; omega
  · have h3 : S 3 = true := hx; simp [h3]

/-- Halmos–Vaughan inductive proof of Hall's Marriage Theorem on subsets of `Fin 4`. -/
theorem hall_fin4_aux (G : Fin 4 → Fin 4 → Bool) :
    ∀ k : Nat, ∀ U V : Fin 4 → Bool,
      count4 U = k →
      (∀ S : Fin 4 → Bool, sub4 S U → count4 S ≤ count4 (nbhd4 G S V)) →
      ∃ f : Fin 4 → Fin 4,
        (∀ x : Fin 4, U x = true → V (f x) = true ∧ G x (f x) = true) ∧
        (∀ x y : Fin 4, U x = true → U y = true → f x = f y → x = y) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro U V hk hHall
    by_cases hk0 : k = 0
    · refine ⟨fun x => x, fun x hx => ?_, fun x _ hx => ?_⟩
      · have := count4_pos_of_mem hx; omega
      · have := count4_pos_of_mem hx; omega
    · -- Check if there exists a proper nonempty tight subset `S ⊂ U` with `|N(S)| = |S|`.
      by_cases hTight : ∃ S : Fin 4 → Bool, sub4 S U ∧ 0 < count4 S ∧ count4 S < k ∧
                          count4 (nbhd4 G S V) = count4 S
      · obtain ⟨S, hSU, hSpos, hSlt, hStight⟩ := hTight
        let NS := nbhd4 G S V
        let U2 := diff4 U S
        let V2 := diff4 V NS
        -- Apply IH to `(S, NS)`
        have hHall1 : ∀ R : Fin 4 → Bool, sub4 R S → count4 R ≤ count4 (nbhd4 G R NS) := by
          intro R hRS
          have hsub : sub4 (nbhd4 G R V) (nbhd4 G R NS) := by
            intro y hy
            rw [nbhd4_true_iff] at hy ⊢
            obtain ⟨hVy, x, hRx, hGxy⟩ := hy
            refine ⟨?_, x, hRx, hGxy⟩
            exact (nbhd4_true_iff G S V y).mpr ⟨hVy, x, hRS x hRx, hGxy⟩
          exact Nat.le_trans (hHall R (fun x hx => hSU x (hRS x hx))) (count4_le_of_sub hsub)
        obtain ⟨f1, hf1_mem, hf1_inj⟩ := ih (count4 S) hSlt S NS rfl hHall1
        -- Apply IH to `(U2, V2)`
        have hU2_lt : count4 U2 < k := by
          have hda : count4 U2 + count4 S = count4 U := count4_diff_add hSU; omega
        have hHall2 : ∀ R : Fin 4 → Bool, sub4 R U2 → count4 R ≤ count4 (nbhd4 G R V2) := by
          intro R hRU2
          have hdisjRS : ∀ x, S x = true → R x = false := by
            intro x hSx
            cases hRx : R x
            · rfl
            · have hu2 := hRU2 x hRx
              simp [U2, diff4, hSx] at hu2
          have hRS_U : sub4 (union4 S R) U := by
            intro x hx
            simp only [union4, Bool.or_eq_true] at hx
            rcases hx with hSx | hRx
            · exact hSU x hSx
            · have := hRU2 x hRx; simp only [U2, diff4, Bool.and_eq_true] at this; exact this.1
          have hHallSR := hHall (union4 S R) hRS_U
          rw [count4_union_disjoint hdisjRS] at hHallSR
          have hNsub : sub4 (nbhd4 G (union4 S R) V) (union4 NS (nbhd4 G R V2)) := by
            intro y hy
            rw [nbhd4_true_iff] at hy
            obtain ⟨hVy, x, hSRx, hGxy⟩ := hy
            simp only [union4, Bool.or_eq_true] at hSRx ⊢
            by_cases hNSy : NS y = true
            · exact Or.inl hNSy
            · apply Or.inr
              rw [nbhd4_true_iff]
              have hV2y : V2 y = true := by
                simp only [V2, diff4, Bool.and_eq_true, Bool.not_eq_true']
                exact ⟨hVy, Bool.eq_false_iff.mpr hNSy⟩
              rcases hSRx with hSx | hRx
              · exact absurd ((nbhd4_true_iff G S V y).mpr ⟨hVy, x, hSx, hGxy⟩) hNSy
              · exact ⟨hV2y, x, hRx, hGxy⟩
          have hdisjN : ∀ y, NS y = true → nbhd4 G R V2 y = false := by
            intro y hNSy
            cases hn : nbhd4 G R V2 y
            · rfl
            · have hV2y := ((nbhd4_true_iff G R V2 y).mp hn).1
              simp [V2, diff4, hNSy] at hV2y
          have hleN := count4_le_of_sub hNsub
          rw [count4_union_disjoint hdisjN, hStight] at hleN
          omega
        obtain ⟨f2, hf2_mem, hf2_inj⟩ := ih (count4 U2) hU2_lt U2 V2 rfl hHall2
        -- Combine `f1` on `S` and `f2` on `U \ S`
        refine ⟨fun x => if S x then f1 x else f2 x, ?_, ?_⟩
        · intro x hx
          by_cases hSx : S x = true
          · simp only [hSx, ↓reduceIte]
            have h1 := hf1_mem x hSx
            exact ⟨((nbhd4_true_iff G S V (f1 x)).mp h1.1).1, h1.2⟩
          · have hSf : S x = false := Bool.eq_false_iff.mpr hSx
            have hU2x : U2 x = true := by simp [U2, diff4, hx, hSf]
            simp only [hSf]
            have h2 := hf2_mem x hU2x
            have hV2 : V (f2 x) = true := by
              have := h2.1; simp only [V2, diff4, Bool.and_eq_true] at this; exact this.1
            exact ⟨hV2, h2.2⟩
        · intro x y hx hy heq
          by_cases hSx : S x = true <;> by_cases hSy : S y = true
          · simp only [hSx, hSy, ↓reduceIte] at heq
            exact hf1_inj x y hSx hSy heq
          · have hSyf : S y = false := Bool.eq_false_iff.mpr hSy
            have hU2y : U2 y = true := by simp [U2, diff4, hy, hSyf]
            simp only [hSx, hSyf] at heq
            have h1 : NS (f1 x) = true := (hf1_mem x hSx).1
            have h2 : V2 (f2 y) = true := (hf2_mem y hU2y).1
            have h3 : f1 x = f2 y := heq
            rw [← h3] at h2
            simp [V2, diff4, h1] at h2
          · have hSxf : S x = false := Bool.eq_false_iff.mpr hSx
            have hU2x : U2 x = true := by simp [U2, diff4, hx, hSxf]
            simp only [hSxf, hSy] at heq
            have h1 : NS (f1 y) = true := (hf1_mem y hSy).1
            have h2 : V2 (f2 x) = true := (hf2_mem x hU2x).1
            have h3 : f2 x = f1 y := heq
            rw [h3] at h2
            simp [V2, diff4, h1] at h2
          · have hSxf : S x = false := Bool.eq_false_iff.mpr hSx
            have hSyf : S y = false := Bool.eq_false_iff.mpr hSy
            have hU2x : U2 x = true := by simp [U2, diff4, hx, hSxf]
            have hU2y : U2 y = true := by simp [U2, diff4, hy, hSyf]
            simp only [hSxf, hSyf] at heq
            exact hf2_inj x y hU2x hU2y heq
      · -- Case B: No proper nonempty tight subset exists. Pick any `u ∈ U` and `v ∈ N({u})`.
        have hkpos : 0 < count4 U := by omega
        obtain ⟨u, hu⟩ := exists_mem_of_count4_pos hkpos
        let singU : Fin 4 → Bool := fun x => decide (x = u)
        have hSingSub : sub4 singU U := by
          intro x hx; simp only [singU, decide_eq_true_eq] at hx; subst hx; exact hu
        have hSingCount : 0 < count4 singU := count4_pos_of_mem (x := u) (by simp [singU])
        have hNpos : 0 < count4 (nbhd4 G singU V) := Nat.lt_of_lt_of_le hSingCount (hHall singU hSingSub)
        obtain ⟨v, hv⟩ := exists_mem_of_count4_pos hNpos
        rw [nbhd4_true_iff] at hv
        obtain ⟨hVv, u', hu', hGuv⟩ := hv
        simp only [singU, decide_eq_true_eq] at hu'
        rw [hu'] at hGuv
        let U' := remove4 U u
        let V' := remove4 V v
        have hU'lt : count4 U' < k := by have hr : count4 U' + 1 = count4 U := count4_remove hu; omega
        have hHall' : ∀ R : Fin 4 → Bool, sub4 R U' → count4 R ≤ count4 (nbhd4 G R V') := by
          intro R hRU'
          by_cases hR0 : count4 R = 0
          · omega
          · have hRU : sub4 R U := by
              intro x hx
              have := hRU' x hx
              unfold U' remove4 at this
              split at this
              · contradiction
              · exact this
            have hRlt : count4 R < k := Nat.lt_of_le_of_lt (count4_le_of_sub hRU') hU'lt
            have hStrict : count4 R < count4 (nbhd4 G R V) := by
              have hle := hHall R hRU
              have hne : count4 (nbhd4 G R V) ≠ count4 R := fun heq =>
                hTight ⟨R, hRU, by omega, hRlt, heq⟩
              omega
            have hEq : nbhd4 G R V' = remove4 (nbhd4 G R V) v := by
              funext y
              by_cases hyv : y = v
              · subst hyv; simp [nbhd4, V', remove4]
              · simp [nbhd4, V', remove4, hyv]
            rw [hEq]
            have hrem := count4_remove_le (nbhd4 G R V) v
            omega
        obtain ⟨f', hf'_mem, hf'_inj⟩ := ih (count4 U') hU'lt U' V' rfl hHall'
        refine ⟨fun x => if x = u then v else f' x, ?_, ?_⟩
        · intro x hx
          by_cases hxu : x = u
          · subst hxu; simp [hVv, hGuv]
          · simp only [hxu, ↓reduceIte]
            have hU'x : U' x = true := by simp [U', remove4, hxu, hx]
            have h := hf'_mem x hU'x
            have hVx : V (f' x) = true := by
              have hv' := h.1; unfold V' remove4 at hv'
              split at hv'
              · contradiction
              · exact hv'
            exact ⟨hVx, h.2⟩
        · intro x y hx hy heq
          by_cases hxu : x = u <;> by_cases hyu : y = u
          · rw [hxu, hyu]
          · subst hxu; simp only [↓reduceIte, hyu] at heq
            have hU'y : U' y = true := by simp [U', remove4, hyu, hy]
            have hv' : V' (f' y) = true := (hf'_mem y hU'y).1
            have heq' : v = f' y := heq
            rw [← heq'] at hv'; simp [V', remove4] at hv'
          · subst hyu; simp only [↓reduceIte, hxu] at heq
            have hU'x : U' x = true := by simp [U', remove4, hxu, hx]
            have hv' : V' (f' x) = true := (hf'_mem x hU'x).1
            have heq' : f' x = v := heq
            rw [heq'] at hv'; simp [V', remove4] at hv'
          · simp only [hxu, hyu, ↓reduceIte] at heq
            have hU'x : U' x = true := by simp [U', remove4, hxu, hx]
            have hU'y : U' y = true := by simp [U', remove4, hyu, hy]
            exact hf'_inj x y hU'x hU'y heq

/-- Every injective function `Fin 4 → Fin 4` is bijective. -/
theorem bijective_of_injective_fin4 {f : Fin 4 → Fin 4} (hinj : ∀ x y, f x = f y → x = y) :
    IsBijective f := by
  refine ⟨hinj, fun y => ?_⟩
  apply Classical.byContradiction
  intro hno
  have hne : ∀ x : Fin 4, (f x).val ≠ y.val := fun x hx => hno ⟨x, Fin.ext hx⟩
  have h01 : (f ⟨0, by decide⟩).val ≠ (f ⟨1, by decide⟩).val := fun h => absurd (hinj _ _ (Fin.ext h)) (by decide)
  have h02 : (f ⟨0, by decide⟩).val ≠ (f ⟨2, by decide⟩).val := fun h => absurd (hinj _ _ (Fin.ext h)) (by decide)
  have h03 : (f ⟨0, by decide⟩).val ≠ (f ⟨3, by decide⟩).val := fun h => absurd (hinj _ _ (Fin.ext h)) (by decide)
  have h12 : (f ⟨1, by decide⟩).val ≠ (f ⟨2, by decide⟩).val := fun h => absurd (hinj _ _ (Fin.ext h)) (by decide)
  have h13 : (f ⟨1, by decide⟩).val ≠ (f ⟨3, by decide⟩).val := fun h => absurd (hinj _ _ (Fin.ext h)) (by decide)
  have h23 : (f ⟨2, by decide⟩).val ≠ (f ⟨3, by decide⟩).val := fun h => absurd (hinj _ _ (Fin.ext h)) (by decide)
  have hr0 := hne ⟨0, by decide⟩; have hr1 := hne ⟨1, by decide⟩
  have hr2 := hne ⟨2, by decide⟩; have hr3 := hne ⟨3, by decide⟩
  have hb0 := (f ⟨0, by decide⟩).isLt; have hb1 := (f ⟨1, by decide⟩).isLt
  have hb2 := (f ⟨2, by decide⟩).isLt; have hb3 := (f ⟨3, by decide⟩).isLt
  have hby := y.isLt
  omega

/-! ### Part 2: Support Permutation for Every `4 × 4` Doubly Stochastic Matrix -/

section ZeroQuantile

variable {K : Type} [LinearOrderedField K]

theorem ofNat_add (a b : Nat) : (ofNat (a + b) : K) = ofNat a + ofNat b := by
  induction b with
  | zero => simp only [Nat.add_zero]; change ofNat a = ofNat a + 0; rw [add_zero]
  | succ k ih =>
    change ofNat (a + k) + 1 = ofNat a + (ofNat k + 1)
    rw [ih, LinearOrderedField.add_assoc]

theorem ofNat_lt_ofNat {a b : Nat} (h : a < b) : (ofNat a : K) < ofNat b := by
  induction b with
  | zero => omega
  | succ k ih =>
    change (ofNat a : K) < ofNat k + 1
    by_cases hak : a = k
    · subst hak
      have h1 := add_lt_add_left (LinearOrderedField.zero_lt_one (K := K)) (ofNat a)
      rwa [add_zero] at h1
    · have hlt : (ofNat a : K) < ofNat k := ih (by omega)
      have h1 := add_lt_add_left (LinearOrderedField.zero_lt_one (K := K)) (ofNat k)
      rw [add_zero] at h1
      exact lt_trans hlt h1

theorem le_of_ofNat_le {a b : Nat} (h : (ofNat a : K) ≤ ofNat b) : a ≤ b := by
  apply Classical.byContradiction
  intro hlt
  have hba : b < a := Nat.gt_of_not_le hlt
  exact not_lt_of_le h (ofNat_lt_ofNat hba)

theorem sum_bool_eq_ofNat (S : Fin 4 → Bool) :
    ((if S (0 : Fin 4) then (1 : K) else 0) +
     (if S (1 : Fin 4) then (1 : K) else 0) +
     (if S (2 : Fin 4) then (1 : K) else 0) +
     (if S (3 : Fin 4) then (1 : K) else 0)) = ofNat (count4 S) := by
  unfold count4
  rw [ofNat_add, ofNat_add, ofNat_add]
  have c : ∀ b : Bool, (if b = true then (1 : K) else 0) = ofNat (if b = true then 1 else 0) := by
    intro b
    cases b
    · rfl
    · exact (ofNat_1 (K := K)).symm
  rw [c (S 0), c (S 1), c (S 2), c (S 3)]

/-- Every `4 × 4` doubly stochastic matrix over any linearly ordered field `K`
    contains a positive-support permutation `π : Agent → Item`. -/
theorem doubly_stochastic_has_support_perm {e : Agent → Item → K} (he : IsLottery e) :
    ∃ π : Agent → Item, IsBijective π ∧ ∀ i : Agent, (0 : K) < e i (π i) := by
  classical
  let G : Fin 4 → Fin 4 → Bool := fun i g => decide ((0 : K) < e i g)
  let all4 : Fin 4 → Bool := fun _ => true
  have hHall : ∀ S : Fin 4 → Bool, sub4 S all4 → count4 S ≤ count4 (nbhd4 G S all4) := by
    intro S _
    let T := nbhd4 G S all4
    apply le_of_ofNat_le (K := K)
    rw [← sum_bool_eq_ofNat (K := K) S, ← sum_bool_eq_ofNat (K := K) T]
    -- Show `∑_{i ∈ S} 1 ≤ ∑_{g ∈ T} 1` by summing `e i g` over `S × T`.
    have hrow : ∀ i : Agent, (if S i then (1 : K) else 0) =
        sumItems (fun g => if S i then (if T g then e i g else 0) else 0) := by
      intro i
      by_cases hSi : S i = true
      · simp only [hSi, ↓reduceIte]
        rw [← he.2.1 i]
        apply sumItems_congr
        intro g
        by_cases hTg : T g = true
        · simp [hTg]
        · simp only [hTg]
          have hnotpos : ¬ ((0 : K) < e i g) := fun hpos => by
            have hG : G i g = true := decide_eq_true hpos
            have hmem : T g = true := (nbhd4_true_iff G S all4 g).mpr ⟨rfl, i, hSi, hG⟩
            exact hTg hmem
          exact LinearOrderedField.le_antisymm (le_of_not_lt hnotpos) (he.1 i g)
      · have hSf : S i = false := Bool.eq_false_iff.mpr hSi
        unfold sumItems
        simp [hSf, LinearOrderedField.zero_add]
    have hcol : ∀ g : Item,
        sumAgents (fun i => if S i then (if T g then e i g else 0) else 0) ≤
        (if T g then (1 : K) else 0) := by
      intro g
      by_cases hTg : T g = true
      · simp only [hTg, ↓reduceIte]
        rw [← he.2.2 g]
        apply sumAgents_le_sumAgents
        intro i
        by_cases hSi : S i = true
        · simp [hSi, LinearOrderedField.le_refl]
        · have hSf : S i = false := Bool.eq_false_iff.mpr hSi
          simp [hSf, he.1 i g]
      · have hTf : T g = false := Bool.eq_false_iff.mpr hTg
        have h0 : sumAgents (fun i => if S i then (if T g then e i g else 0) else 0) = 0 := by
          unfold sumAgents
          simp [hTf, LinearOrderedField.zero_add]
        rw [h0]; simp [hTf, LinearOrderedField.le_refl]
    -- Swap the 4×4 finite double sum.
    let f : Agent → Item → K := fun i g => if S i then (if T g then e i g else 0) else 0
    have hswap : sumAgents (fun i => sumItems (f i)) = sumItems (fun g => sumAgents (fun i => f i g)) := by
      have h1 := sumItems_add (f agentA) (f agentB)
      have h2 := sumItems_add (fun g => f agentA g + f agentB g) (f agentC)
      have h3 := sumItems_add (fun g => f agentA g + f agentB g + f agentC g) (f agentD)
      change sumItems (f agentA) + sumItems (f agentB) + sumItems (f agentC) + sumItems (f agentD) =
             sumItems (fun g => f agentA g + f agentB g + f agentC g + f agentD g)
      rw [← h1, ← h2, ← h3]
    have hlhs : (if S (0 : Fin 4) then (1 : K) else 0) +
                (if S (1 : Fin 4) then (1 : K) else 0) +
                (if S (2 : Fin 4) then (1 : K) else 0) +
                (if S (3 : Fin 4) then (1 : K) else 0) =
                sumAgents (fun i => sumItems (f i)) := by
      unfold sumAgents; dsimp only [f]
      rw [hrow (0 : Agent), hrow (1 : Agent), hrow (2 : Agent), hrow (3 : Agent)]; rfl
    have hrhs : sumItems (fun g => sumAgents (fun i => f i g)) ≤
                (if T (0 : Fin 4) then (1 : K) else 0) +
                (if T (1 : Fin 4) then (1 : K) else 0) +
                (if T (2 : Fin 4) then (1 : K) else 0) +
                (if T (3 : Fin 4) then (1 : K) else 0) := by
      exact sumItems_le_sumItems hcol
    have h1 : (if S (0 : Fin 4) then (1 : K) else 0) +
              (if S (1 : Fin 4) then (1 : K) else 0) +
              (if S (2 : Fin 4) then (1 : K) else 0) +
              (if S (3 : Fin 4) then (1 : K) else 0) ≤
              (if T (0 : Fin 4) then (1 : K) else 0) +
              (if T (1 : Fin 4) then (1 : K) else 0) +
              (if T (2 : Fin 4) then (1 : K) else 0) +
              (if T (3 : Fin 4) then (1 : K) else 0) := by
      rw [hlhs, hswap]; exact hrhs
    exact h1
  obtain ⟨π, hπ_mem, hπ_inj⟩ := hall_fin4_aux G 4 all4 all4 rfl hHall
  refine ⟨π, bijective_of_injective_fin4 (fun x y hxy => hπ_inj x y rfl rfl hxy), fun i => ?_⟩
  have hG : G i (π i) = true := (hπ_mem i rfl).2
  exact of_decide_eq_true hG

/-- At `h = 0`, any item with strictly positive probability in `d` is weakly preferred
    to the `0`-quantile representative of `d`. -/
theorem zero_quantile_support_dom {d : Item → K} (hd : IsProbDist d) (p : StrictPref)
    {o r : Item} (hpos : (0 : K) < d o) (hr : IsQuantileRep d p 0 r) :
    p.WeakPrefers o r := by
  cases p.weak_or_prefers o r with
  | inl hw => exact hw
  | inr hp =>
    exfalso
    have hle : d o ≤ sumStrictlyWorse d p r := by
      unfold sumStrictlyWorse
      have hterm : ∀ g : Item, (if g = o then d o else (0 : K)) ≤
                               (if p.Prefers r g then d g else 0) := by
        intro g
        by_cases hg : g = o
        · subst hg; simp [hp, LinearOrderedField.le_refl]
        · simp only [hg, ↓reduceIte]
          split
          · exact hd.1 g
          · exact LinearOrderedField.le_refl 0
      have hsum := sumItems_le_sumItems hterm
      have hdo : sumItems (fun g => if g = o then d o else (0 : K)) = d o := by
        unfold sumItems
        rcases fin4_eq_or o with rfl | rfl | rfl | rfl <;>
          simp [itemA, itemB, itemC, itemD, LinearOrderedField.zero_add, add_zero]
      rwa [hdo] at hsum
    exact not_lt_of_le (LinearOrderedField.le_trans hle hr.1) hpos

/-- Deterministic Pareto efficiency implies **lottery Pareto efficiency** at `h = (0, 0, 0, 0)`
    against ALL doubly stochastic lotteries over `K`! -/
theorem det_efficient_implies_lottery_efficient_zero
    {σ : Agent → Item} (hσ : IsBijective σ) (P : Profile)
    (hDetEff : ¬ ∃ τ : Agent → Item, IsBijective τ ∧
      (∀ i : Agent, (P i).WeakPrefers (τ i) (σ i)) ∧
      (∃ i : Agent, (P i).Prefers (τ i) (σ i))) :
    IsEfficient (detLottery (K := K) σ) P (fun _ => 0) := by
  refine ⟨detLottery_isLottery hσ, fun ⟨y, hy, hyDom, istar, histar⟩ => ?_⟩
  obtain ⟨τ, hτ_bij, hτ_pos⟩ := doubly_stochastic_has_support_perm hy
  apply hDetEff
  refine ⟨τ, hτ_bij, ?_, ?_⟩
  · intro i
    obtain ⟨ry, hry⟩ := exists_quantileRep (hy.rowDist i) (P i) (LinearOrderedField.le_refl 0)
      (LinearOrderedField.zero_lt_one (K := K))
    have h1 := zero_quantile_support_dom (hy.rowDist i) (P i) (hτ_pos i) hry
    have h2 := hyDom i ry (σ i) hry (detDist_quantileRep (σ i) (P i) (LinearOrderedField.le_refl 0)
      (LinearOrderedField.zero_lt_one (K := K)))
    exact (P i).weakPrefers_trans h1 h2
  · refine ⟨istar, ?_⟩
    obtain ⟨ry, hry⟩ := exists_quantileRep (hy.rowDist istar) (P istar) (LinearOrderedField.le_refl 0)
      (LinearOrderedField.zero_lt_one (K := K))
    have h1 := zero_quantile_support_dom (hy.rowDist istar) (P istar) (hτ_pos istar) hry
    have h2 := histar ry (σ istar) hry (detDist_quantileRep (σ istar) (P istar) (LinearOrderedField.le_refl 0)
      (LinearOrderedField.zero_lt_one (K := K)))
    exact Nat.lt_of_le_of_lt h1 h2

end ZeroQuantile

/-! ### Part 3: Simultaneous-Cycle Top Trading Cycles (TTC) on `Fin 4` -/

/-- Pick the alive agent `j` whose endowed item `π j` is most preferred by `p`. -/
def topAliveAgent (p : StrictPref) (π : Agent → Item) (alive : Agent → Bool) : Agent :=
  let better (a b : Agent) : Agent :=
    if alive a then
      if alive b then
        if p.WeakPrefers (π a) (π b) then a else b
      else a
    else b
  better (better ⟨0, by decide⟩ ⟨1, by decide⟩) (better ⟨2, by decide⟩ ⟨3, by decide⟩)

theorem topAliveAgent_mem (p : StrictPref) (π : Agent → Item) (alive : Agent → Bool)
    {j₀ : Agent} (hj₀ : alive j₀ = true) :
    alive (topAliveAgent p π alive) = true := by
  unfold topAliveAgent
  dsimp only
  have hbetter : ∀ a b : Agent, (alive a = true ∨ alive b = true) →
      alive (if alive a then (if alive b then (if p.WeakPrefers (π a) (π b) then a else b) else a) else b) = true := by
    intro a b hab
    by_cases ha : alive a = true
    · by_cases hb : alive b = true
      · simp only [ha, hb, ↓reduceIte]
        split <;> assumption
      · simp [ha, hb]
    · rcases hab with ha' | hb'
      · exact absurd ha' ha
      · simp [ha, hb']
  apply hbetter
  rcases fin4_eq_or j₀ with rfl | rfl | rfl | rfl
  · exact Or.inl (hbetter _ _ (Or.inl hj₀))
  · exact Or.inl (hbetter _ _ (Or.inr hj₀))
  · exact Or.inr (hbetter _ _ (Or.inl hj₀))
  · exact Or.inr (hbetter _ _ (Or.inr hj₀))

theorem topAliveAgent_best (p : StrictPref) (π : Agent → Item) (alive : Agent → Bool)
    {j : Agent} (hj : alive j = true) :
    p.WeakPrefers (π (topAliveAgent p π alive)) (π j) := by
  unfold topAliveAgent
  dsimp only
  have hbest : ∀ a b : Agent,
      (alive a = true → p.WeakPrefers (π (if alive a then (if alive b then (if p.WeakPrefers (π a) (π b) then a else b) else a) else b)) (π a)) ∧
      (alive b = true → p.WeakPrefers (π (if alive a then (if alive b then (if p.WeakPrefers (π a) (π b) then a else b) else a) else b)) (π b)) := by
    intro a b
    constructor
    · intro ha
      by_cases hb : alive b = true
      · simp only [ha, hb, ↓reduceIte]
        split
        · exact p.weakPrefers_refl _
        · case isFalse hnw =>
          cases p.weak_or_prefers (π a) (π b) with
          | inl hw => exact absurd hw hnw
          | inr hp => exact p.weak_of_prefers hp
      · simp only [ha, hb, ↓reduceIte]; exact p.weakPrefers_refl _
    · intro hb
      by_cases ha : alive a = true
      · simp only [ha, hb, ↓reduceIte]
        split
        · assumption
        · exact p.weakPrefers_refl _
      · simp only [ha, hb, ↓reduceIte]; exact p.weakPrefers_refl _
  let b01 : Agent := if alive (0 : Agent) then (if alive (1 : Agent) then (if p.WeakPrefers (π (0 : Agent)) (π (1 : Agent)) then (0 : Agent) else (1 : Agent)) else (0 : Agent)) else (1 : Agent)
  let b23 : Agent := if alive (2 : Agent) then (if alive (3 : Agent) then (if p.WeakPrefers (π (2 : Agent)) (π (3 : Agent)) then (2 : Agent) else (3 : Agent)) else (2 : Agent)) else (3 : Agent)
  have ha01 : (alive (0 : Agent) = true ∨ alive (1 : Agent) = true) → alive b01 = true := by
    intro h; dsimp only [b01]
    by_cases h0 : alive (0 : Agent) = true
    · by_cases h1 : alive (1 : Agent) = true
      · simp only [h0, h1, ↓reduceIte]; split <;> assumption
      · simp [h0, h1]
    · rcases h with h0' | h1'
      · exact absurd h0' h0
      · simp [h0, h1']
  have ha23 : (alive (2 : Agent) = true ∨ alive (3 : Agent) = true) → alive b23 = true := by
    intro h; dsimp only [b23]
    by_cases h2 : alive (2 : Agent) = true
    · by_cases h3 : alive (3 : Agent) = true
      · simp only [h2, h3, ↓reduceIte]; split <;> assumption
      · simp [h2, h3]
    · rcases h with h2' | h3'
      · exact absurd h2' h2
      · simp [h2, h3']
  rcases fin4_eq_or j with rfl | rfl | rfl | rfl
  · exact p.weakPrefers_trans ((hbest b01 b23).1 (ha01 (Or.inl hj))) ((hbest _ _).1 hj)
  · exact p.weakPrefers_trans ((hbest b01 b23).1 (ha01 (Or.inr hj))) ((hbest _ _).2 hj)
  · exact p.weakPrefers_trans ((hbest b01 b23).2 (ha23 (Or.inl hj))) ((hbest _ _).1 hj)
  · exact p.weakPrefers_trans ((hbest b01 b23).2 (ha23 (Or.inr hj))) ((hbest _ _).2 hj)

/-- Characterization: `topAliveAgent` is uniquely determined as the alive agent whose item
    is weakly preferred to every alive agent's item (assuming `π` is injective). -/
theorem topAliveAgent_eq_of_best {p : StrictPref} {π : Agent → Item}
    (hπ_inj : ∀ x y, π x = π y → x = y) {alive : Agent → Bool}
    {j₀ : Agent} (hj₀ : alive j₀ = true)
    (hbest : ∀ j : Agent, alive j = true → p.WeakPrefers (π j₀) (π j)) :
    topAliveAgent p π alive = j₀ := by
  have h1 := topAliveAgent_best p π alive hj₀
  have h2 := hbest (topAliveAgent p π alive) (topAliveAgent_mem p π alive hj₀)
  have hr : p.rank (π (topAliveAgent p π alive)) = p.rank (π j₀) := Fin.ext (Nat.le_antisymm h1 h2)
  exact hπ_inj _ _ (p.rank_inj _ _ hr)

/-- Pointer function in a TTC round for active set `alive`. -/
def ttcPtr (P : Profile) (π : Agent → Item) (alive : Agent → Bool) (i : Agent) : Agent :=
  topAliveAgent (P i) π alive

/-- Iterate a function `n` times. -/
def iter4 (f : Agent → Agent) : Nat → Agent → Agent
  | 0, x => x
  | n + 1, x => f (iter4 f n x)

theorem iter4_add (f : Agent → Agent) (a b : Nat) (x : Agent) :
    iter4 f (a + b) x = iter4 f a (iter4 f b x) := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih => rw [Nat.succ_add]; exact congrArg f ih

/-- On `Fin 4`, an element `i` lies on a directed cycle of `f` iff `f^k(i) = i` for some `k ∈ {1,2,3,4}`. -/
def inCycle4 (f : Agent → Agent) (i : Agent) : Bool :=
  decide (iter4 f 1 i = i ∨ iter4 f 2 i = i ∨ iter4 f 3 i = i ∨ iter4 f 4 i = i)

theorem inCycle4_step (f : Agent → Agent) {i : Agent} (h : inCycle4 f i = true) :
    inCycle4 f (f i) = true := by
  unfold inCycle4 at h ⊢
  rw [decide_eq_true_eq] at h ⊢
  have hcomm : ∀ n x, iter4 f n (f x) = f (iter4 f n x) := by
    intro n x
    induction n with
    | zero => rfl
    | succ k ih => unfold iter4; rw [ih]
  rcases h with h1 | h2 | h3 | h4
  · exact Or.inl (by rw [hcomm, h1])
  · exact Or.inr (Or.inl (by rw [hcomm, h2]))
  · exact Or.inr (Or.inr (Or.inl (by rw [hcomm, h3])))
  · exact Or.inr (Or.inr (Or.inr (by rw [hcomm, h4])))

theorem inCycle4_inj (f : Agent → Agent) {i j : Agent}
    (hi : inCycle4 f i = true) (hj : inCycle4 f j = true) (heq : f i = f j) : i = j := by
  unfold inCycle4 at hi hj
  rw [decide_eq_true_eq] at hi hj
  have hiter_eq : ∀ n, iter4 f (n + 1) i = iter4 f (n + 1) j := by
    intro n
    induction n with
    | zero => exact heq
    | succ k ih => unfold iter4; rw [ih]
  -- Both `i` and `j` are fixed by `f^12` since `1, 2, 3, 4 | 12`!
  have hfix12 : ∀ x, (iter4 f 1 x = x ∨ iter4 f 2 x = x ∨ iter4 f 3 x = x ∨ iter4 f 4 x = x) →
      iter4 f 12 x = x := by
    intro x hx
    have hadd := iter4_add f
    rcases hx with h1 | h2 | h3 | h4
    · have hp : ∀ n, iter4 f n x = x := by
        intro n; induction n with
        | zero => rfl
        | succ m ih => change f (iter4 f m x) = x; rw [ih]; exact h1
      exact hp 12
    · change iter4 f (2 + (2 + (2 + (2 + (2 + 2))))) x = x
      simp only [hadd, h2]
    · change iter4 f (3 + (3 + (3 + 3))) x = x
      simp only [hadd, h3]
    · change iter4 f (4 + (4 + 4)) x = x
      simp only [hadd, h4]
  have h12i := hfix12 i hi
  have h12j := hfix12 j hj
  rw [← h12i, ← h12j]
  exact hiter_eq 11

/-- Every function `f : Fin 4 → Fin 4` mapping a nonempty `alive` set into itself
    has at least one alive element in a cycle. -/
theorem exists_inCycle4_alive {f : Agent → Agent} {alive : Agent → Bool}
    (hclosed : ∀ x, alive x = true → alive (f x) = true)
    {x₀ : Agent} (hx₀ : alive x₀ = true) :
    ∃ x : Agent, alive x = true ∧ inCycle4 f x = true := by
  have ha : ∀ n, alive (iter4 f n x₀) = true := by
    intro n; induction n with
    | zero => exact hx₀
    | succ k ih => exact hclosed _ ih
  let a0 := iter4 f 0 x₀
  let a1 := iter4 f 1 x₀
  let a2 := iter4 f 2 x₀
  let a3 := iter4 f 3 x₀
  let a4 := iter4 f 4 x₀
  -- By pigeonhole on 5 values in `Fin 4`, two of `a0, a1, a2, a3, a4` must coincide!
  have hpig : a0 = a1 ∨ a0 = a2 ∨ a0 = a3 ∨ a0 = a4 ∨
              a1 = a2 ∨ a1 = a3 ∨ a1 = a4 ∨
              a2 = a3 ∨ a2 = a4 ∨ a3 = a4 := by
    apply Classical.byContradiction
    intro h
    have h01 : a0.val ≠ a1.val := fun e => h (Or.inl (Fin.ext e))
    have h02 : a0.val ≠ a2.val := fun e => h (Or.inr (Or.inl (Fin.ext e)))
    have h03 : a0.val ≠ a3.val := fun e => h (Or.inr (Or.inr (Or.inl (Fin.ext e))))
    have h04 : a0.val ≠ a4.val := fun e => h (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext e)))))
    have h12 : a1.val ≠ a2.val := fun e => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext e))))))
    have h13 : a1.val ≠ a3.val := fun e => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext e)))))))
    have h14 : a1.val ≠ a4.val := fun e => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext e))))))))
    have h23 : a2.val ≠ a3.val := fun e => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext e)))))))))
    have h24 : a2.val ≠ a4.val := fun e => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext e))))))))))
    have h34 : a3.val ≠ a4.val := fun e => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext e))))))))))
    have b0 := a0.isLt; have b1 := a1.isLt; have b2 := a2.isLt; have b3 := a3.isLt; have b4 := a4.isLt
    omega
  have mkCyc : ∀ m d : Nat, d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 →
      iter4 f m x₀ = iter4 f (d + m) x₀ →
      ∃ x : Agent, alive x = true ∧ inCycle4 f x = true := by
    intro m d hd heq
    have hadd := iter4_add f d m x₀
    rw [hadd] at heq
    refine ⟨iter4 f m x₀, ha m, ?_⟩
    unfold inCycle4; rw [decide_eq_true_eq]
    rcases hd with rfl | rfl | rfl | rfl
    · exact Or.inl heq.symm
    · exact Or.inr (Or.inl heq.symm)
    · exact Or.inr (Or.inr (Or.inl heq.symm))
    · exact Or.inr (Or.inr (Or.inr heq.symm))
  rcases hpig with e | e | e | e | e | e | e | e | e | e
  · exact mkCyc 0 1 (Or.inl rfl) e
  · exact mkCyc 0 2 (Or.inr (Or.inl rfl)) e
  · exact mkCyc 0 3 (Or.inr (Or.inr (Or.inl rfl))) e
  · exact mkCyc 0 4 (Or.inr (Or.inr (Or.inr rfl))) e
  · exact mkCyc 1 1 (Or.inl rfl) e
  · exact mkCyc 1 2 (Or.inr (Or.inl rfl)) e
  · exact mkCyc 1 3 (Or.inr (Or.inr (Or.inl rfl))) e
  · exact mkCyc 2 1 (Or.inl rfl) e
  · exact mkCyc 2 2 (Or.inr (Or.inl rfl)) e
  · exact mkCyc 3 1 (Or.inl rfl) e

/-- State of simultaneous-cycle TTC after `r` rounds:
    - `alive`: agents not yet cleared
    - `partner`: assigned owner-agent whose endowed item `i` receives (valid once `alive i = false`). -/
structure TTCState where
  alive : Agent → Bool
  partner : Agent → Agent

def ttcStep (P : Profile) (π : Agent → Item) (st : TTCState) : TTCState :=
  let f := ttcPtr P π st.alive
  let exit (i : Agent) : Bool := st.alive i && inCycle4 f i
  { alive := fun i => st.alive i && !(exit i)
    partner := fun i => if exit i then f i else st.partner i }

def ttcState (P : Profile) (π : Agent → Item) : Nat → TTCState
  | 0 => { alive := fun _ => true, partner := fun i => i }
  | r + 1 => ttcStep P π (ttcState P π r)

/-- Final TTC matching after 4 rounds: agent `i` receives item `π (partner_4 i)`. -/
def ttcMatch (P : Profile) (π : Agent → Item) (i : Agent) : Item :=
  π ((ttcState P π 4).partner i)

/-- Every agent exits within 4 rounds (`(ttcState P π 4).alive i = false`). -/
theorem ttcState_alive_count_le (P : Profile) (π : Agent → Item) :
    ∀ r : Nat, count4 (ttcState P π r).alive ≤ 4 - r := by
  intro r
  induction r with
  | zero =>
    change count4 (fun _ => true) ≤ 4
    decide
  | succ k ih =>
    let st := ttcState P π k
    by_cases h0 : count4 st.alive = 0
    · have hsub : sub4 (ttcStep P π st).alive st.alive := by
        intro i hi; simp only [ttcStep, Bool.and_eq_true] at hi; exact hi.1
      have hle : count4 (ttcStep P π st).alive ≤ count4 st.alive := count4_le_of_sub hsub
      change count4 (ttcStep P π st).alive ≤ 4 - (k + 1)
      omega
    · have hpos : 0 < count4 st.alive := by omega
      obtain ⟨x₀, hx₀⟩ := exists_mem_of_count4_pos hpos
      have hclosed : ∀ x, st.alive x = true → st.alive (ttcPtr P π st.alive x) = true :=
        fun x hx => topAliveAgent_mem (P x) π st.alive hx
      obtain ⟨c, hc_alive, hc_cyc⟩ := exists_inCycle4_alive hclosed hx₀
      have hsub : sub4 (ttcStep P π st).alive (remove4 st.alive c) := by
        intro i hi
        simp only [ttcStep, Bool.and_eq_true, Bool.not_eq_true'] at hi
        by_cases hic : i = c
        · subst hic; simp [hc_alive, hc_cyc] at hi
        · simp [remove4, hic, hi.1]
      have hle : count4 (ttcStep P π st).alive ≤ count4 (remove4 st.alive c) := count4_le_of_sub hsub
      have hrem : count4 (remove4 st.alive c) + 1 = count4 st.alive := count4_remove hc_alive
      have hih : count4 st.alive ≤ 4 - k := ih
      change count4 (ttcStep P π st).alive ≤ 4 - (k + 1)
      omega

theorem ttcState4_all_cleared (P : Profile) (π : Agent → Item) (i : Agent) :
    (ttcState P π 4).alive i = false := by
  have hle : count4 (ttcState P π 4).alive ≤ 4 - 4 := ttcState_alive_count_le P π 4
  cases ha : (ttcState P π 4).alive i
  · rfl
  · have hpos := count4_pos_of_mem ha; omega

/-- Core invariants maintained across every round `r` of TTC:
    1. `partner` is injective on cleared agents and maps cleared agents into cleared agents.
    2. For every cleared agent `i`, `π (partner i) ⪰_i π i` (IR). -/
theorem ttcState_invariants (P : Profile) (π : Agent → Item) :
    ∀ r : Nat,
      (∀ i : Agent, (ttcState P π r).alive i = false →
        (ttcState P π r).alive ((ttcState P π r).partner i) = false) ∧
      (∀ i j : Agent, (ttcState P π r).alive i = false → (ttcState P π r).alive j = false →
        (ttcState P π r).partner i = (ttcState P π r).partner j → i = j) ∧
      (∀ i : Agent, (ttcState P π r).alive i = false →
        (P i).WeakPrefers (π ((ttcState P π r).partner i)) (π i)) := by
  intro r
  induction r with
  | zero =>
    refine ⟨fun i hi => by simp [ttcState] at hi,
            fun i _ hi => by simp [ttcState] at hi,
            fun i hi => by simp [ttcState] at hi⟩
  | succ k ih =>
    obtain ⟨ih_cl, ih_inj, ih_ir⟩ := ih
    let st := ttcState P π k
    let f := ttcPtr P π st.alive
    let exit (i : Agent) : Bool := st.alive i && inCycle4 f i
    have hexit_closed : ∀ i, exit i = true → exit (f i) = true := by
      intro i hi
      simp only [exit, Bool.and_eq_true] at hi ⊢
      exact ⟨topAliveAgent_mem (P i) π st.alive hi.1, inCycle4_step f hi.2⟩
    have hcleared_iff : ∀ i, (ttcState P π (k + 1)).alive i = false ↔ st.alive i = false ∨ exit i = true := by
      intro i; change (st.alive i && !(exit i)) = false ↔ st.alive i = false ∨ exit i = true
      cases ha : st.alive i <;> cases he : exit i <;> simp
    have hpart_prev : ∀ i, st.alive i = false → (ttcState P π (k + 1)).partner i = st.partner i := by
      intro i hprev
      change (if (st.alive i && inCycle4 f i) = true then f i else st.partner i) = st.partner i
      simp [hprev]
    have hpart_exit : ∀ i, exit i = true → (ttcState P π (k + 1)).partner i = f i := by
      intro i hex
      change (if exit i = true then f i else st.partner i) = f i
      simp [hex]
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      rw [hcleared_iff] at hi ⊢
      rcases hi with hprev | hex
      · rw [hpart_prev i hprev]; exact Or.inl (ih_cl i hprev)
      · rw [hpart_exit i hex]; exact Or.inr (hexit_closed i hex)
    · intro i j hi hj heq
      rw [hcleared_iff] at hi hj
      rcases hi with hip | hix <;> rcases hj with hjp | hjx
      · rw [hpart_prev i hip, hpart_prev j hjp] at heq; exact ih_inj i j hip hjp heq
      · rw [hpart_prev i hip, hpart_exit j hjx] at heq
        have h1 := ih_cl i hip
        have h2 := hexit_closed j hjx
        simp only [exit, Bool.and_eq_true] at h2
        rw [heq] at h1; rw [h1] at h2; exact absurd h2.1 (by decide)
      · rw [hpart_exit i hix, hpart_prev j hjp] at heq
        have h1 := ih_cl j hjp
        have h2 := hexit_closed i hix
        simp only [exit, Bool.and_eq_true] at h2
        rw [← heq] at h1; rw [h1] at h2; exact absurd h2.1 (by decide)
      · rw [hpart_exit i hix, hpart_exit j hjx] at heq
        simp only [exit, Bool.and_eq_true] at hix hjx
        exact inCycle4_inj f hix.2 hjx.2 heq
    · intro i hi
      rw [hcleared_iff] at hi
      rcases hi with hprev | hex
      · rw [hpart_prev i hprev]; exact ih_ir i hprev
      · rw [hpart_exit i hex]
        simp only [exit, Bool.and_eq_true] at hex
        exact topAliveAgent_best (P i) π st.alive hex.1

theorem ttcMatch_bijective (P : Profile) {π : Agent → Item} (hπ : IsBijective π) :
    IsBijective (ttcMatch P π) := by
  have hinv := (ttcState_invariants P π 4).2.1
  apply bijective_of_injective_fin4
  intro i j heq
  have hpeq := hπ.1 _ _ heq
  exact hinv i j (ttcState4_all_cleared P π i) (ttcState4_all_cleared P π j) hpeq

theorem ttcMatch_ir (P : Profile) (π : Agent → Item) (i : Agent) :
    (P i).WeakPrefers (ttcMatch P π i) (π i) :=
  (ttcState_invariants P π 4).2.2 i (ttcState4_all_cleared P π i)

/-- Helper: once cleared at round `r`, `alive` stays `false` and `partner` stays frozen forever. -/
theorem ttcState_cleared_mono (P : Profile) (π : Agent → Item) {r : Nat} {i : Agent}
    (hcl : (ttcState P π r).alive i = false) :
    ∀ s : Nat, r ≤ s →
      (ttcState P π s).alive i = false ∧
      (ttcState P π s).partner i = (ttcState P π r).partner i := by
  intro s hrs
  induction s with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0; exact ⟨hcl, rfl⟩
  | succ k ih =>
    by_cases hle : r ≤ k
    · obtain ⟨ha, hp⟩ := ih hle
      exact ⟨by simp [ttcState, ttcStep, ha], by simp [ttcState, ttcStep, ha, hp]⟩
    · have heq : r = k + 1 := by omega
      subst heq; exact ⟨hcl, rfl⟩

/-- Every agent `i` is cleared at a unique round `r < 4` (alive at `r`, cleared at `r + 1`),
    and receives their favorite item among all agents alive at round `r`. -/
theorem ttcMatch_exit_round (P : Profile) (π : Agent → Item) (i : Agent) :
    ∃ r : Nat, r < 4 ∧
      (ttcState P π r).alive i = true ∧
      (ttcState P π (r + 1)).alive i = false ∧
      ttcMatch P π i = π (ttcPtr P π (ttcState P π r).alive i) := by
  -- Find the first round in `{0, 1, 2, 3}` where `alive i` transitions from `true` to `false`.
  have h0 : (ttcState P π 0).alive i = true := rfl
  have h4 : (ttcState P π 4).alive i = false := ttcState4_all_cleared P π i
  have step_eq : ∀ r, r < 4 → (ttcState P π r).alive i = true → (ttcState P π (r + 1)).alive i = false →
      ttcMatch P π i = π (ttcPtr P π (ttcState P π r).alive i) := by
    intro r hr ha hna
    have hfrz := (ttcState_cleared_mono P π hna 4 (by omega)).2
    have hex : ((ttcState P π r).alive i && inCycle4 (ttcPtr P π (ttcState P π r).alive) i) = true := by
      change ((ttcState P π r).alive i && !((ttcState P π r).alive i && inCycle4 (ttcPtr P π (ttcState P π r).alive) i)) = false at hna
      rw [ha] at hna
      cases hc : inCycle4 (ttcPtr P π (ttcState P π r).alive) i
      · simp [hc] at hna
      · simp [ha]
    have hp1 : (ttcState P π (r + 1)).partner i = ttcPtr P π (ttcState P π r).alive i := by
      change (if ((ttcState P π r).alive i && inCycle4 (ttcPtr P π (ttcState P π r).alive) i)
              then ttcPtr P π (ttcState P π r).alive i else (ttcState P π r).partner i) = _
      rw [hex]; rfl
    unfold ttcMatch; rw [hfrz, hp1]
  cases h1 : (ttcState P π 1).alive i
  · exact ⟨0, by decide, h0, h1, step_eq 0 (by decide) h0 h1⟩
  · cases h2 : (ttcState P π 2).alive i
    · exact ⟨1, by decide, h1, h2, step_eq 1 (by decide) h1 h2⟩
    · cases h3 : (ttcState P π 3).alive i
      · exact ⟨2, by decide, h2, h3, step_eq 2 (by decide) h2 h3⟩
      · exact ⟨3, by decide, h3, h4, step_eq 3 (by decide) h3 h4⟩

/-- Deterministic Pareto efficiency of TTC on `Fin 4`. -/
theorem ttcMatch_det_efficient (P : Profile) {π : Agent → Item} (hπ : IsBijective π) :
    ¬ ∃ τ : Agent → Item, IsBijective τ ∧
      (∀ i : Agent, (P i).WeakPrefers (τ i) (ttcMatch P π i)) ∧
      (∃ i : Agent, (P i).Prefers (τ i) (ttcMatch P π i)) := by
  rintro ⟨τ, hτ, hweak, i₀, hstrict⟩
  -- Prove by induction on `r` that every agent cleared by round `r` gets the EXACT same item in `τ`!
  have hagree : ∀ r : Nat, r ≤ 4 → ∀ i : Agent, (ttcState P π r).alive i = false →
      τ i = ttcMatch P π i := by
    intro r
    induction r with
    | zero => intro _ i hi; simp [ttcState] at hi
    | succ k ih =>
      intro hk i hi
      by_cases hprev : (ttcState P π k).alive i = false
      · exact ih (by omega) i hprev
      · have halive : (ttcState P π k).alive i = true := bool_true_of_ne_false hprev
        -- Find `j` with `τ i = π j`.
        obtain ⟨j, hj⟩ := hπ.2 (τ i)
        -- Show `j` MUST be alive at round `k`!
        have hj_alive : (ttcState P π k).alive j = true := by
          cases hja : (ttcState P π k).alive j
          · exfalso
            -- Since `j` is already cleared at round `k`, and `partner` is a bijection on cleared agents,
            -- some cleared agent `u` already has `partner u = j`, hence `ttcMatch P π u = π j = τ i`!
            have hcl := (ttcState_invariants P π k).1
            have hinj := (ttcState_invariants P π k).2.1
            -- Show `partner` restricted to cleared agents is surjective onto cleared agents via `Fin 4` pigeonhole.
            let S : Fin 4 → Bool := fun x => !((ttcState P π k).alive x)
            have hmemS : S j = true := by simp [S, hja]
            have hsurj : ∃ u : Agent, (ttcState P π k).alive u = false ∧ (ttcState P π k).partner u = j := by
              -- Count image of `partner` on `S`: injective map `S → S` on `Fin 4` is surjective!
              apply Classical.byContradiction
              intro hno
              let T : Fin 4 → Bool := fun x => decide (∃ u : Agent, S u = true ∧ (ttcState P π k).partner u = x)
              have hTS : sub4 T (remove4 S j) := by
                intro x hx
                simp only [T, decide_eq_true_eq] at hx
                obtain ⟨u, hSu, hpu⟩ := hx
                have hu_cl : (ttcState P π k).alive u = false := by simp [S] at hSu; exact hSu
                have hx_cl : (ttcState P π k).alive x = false := by rw [← hpu]; exact hcl u hu_cl
                have hxj : x ≠ j := fun heq => hno ⟨u, hu_cl, by rw [hpu, heq]⟩
                simp [remove4, hxj, S, hx_cl]
              -- Since `partner` is injective on `S`, `count4 S ≤ count4 T`!
              have hST : count4 S ≤ count4 T := by
                -- Build a bijection/injection count via `hall_fin4_aux`? Even simpler: direct 4-case arithmetic!
                have hpt : ∀ u : Agent, S u = true → T ((ttcState P π k).partner u) = true := by
                  intro u hSu; simp only [T, decide_eq_true_eq]; exact ⟨u, hSu, rfl⟩
                -- Any injective function from `S` into `T` implies `count4 S ≤ count4 T`.
                have hcard : ∀ (A B : Fin 4 → Bool) (g : Fin 4 → Fin 4),
                    (∀ x, A x = true → B (g x) = true) →
                    (∀ x y, A x = true → A y = true → g x = g y → x = y) →
                    count4 A ≤ count4 B := by
                  intro A B g hg1 hg2
                  have hrec : ∀ n : Nat, ∀ A' B' : Fin 4 → Bool, count4 A' = n →
                      (∀ x, A' x = true → B' (g x) = true) →
                      (∀ x y, A' x = true → A' y = true → g x = g y → x = y) →
                      count4 A' ≤ count4 B' := by
                    intro n
                    induction n with
                    | zero => intro A' B' h0 _ _; omega
                    | succ m ihm =>
                      intro A' B' hA' h1 h2
                      obtain ⟨x₀, hx₀⟩ := exists_mem_of_count4_pos (by omega : 0 < count4 A')
                      have hgx₀ := h1 x₀ hx₀
                      have hA'rem := count4_remove hx₀
                      have hB'rem := count4_remove hgx₀
                      have hsub' := ihm (remove4 A' x₀) (remove4 B' (g x₀)) (by omega)
                        (fun x hx => by
                          have hxne : x ≠ x₀ := by intro e; subst e; simp [remove4] at hx
                          have hxA : A' x = true := by unfold remove4 at hx; simp [hxne] at hx; exact hx
                          have hgxne : g x ≠ g x₀ := fun e => hxne (h2 x x₀ hxA hx₀ e)
                          simp [remove4, hgxne, h1 x hxA])
                        (fun x y hx hy heq => by
                          have hxne : x ≠ x₀ := by intro e; subst e; simp [remove4] at hx
                          have hyne : y ≠ x₀ := by intro e; subst e; simp [remove4] at hy
                          have hxA : A' x = true := by unfold remove4 at hx; simp [hxne] at hx; exact hx
                          have hyA : A' y = true := by unfold remove4 at hy; simp [hyne] at hy; exact hy
                          exact h2 x y hxA hyA heq)
                      omega
                  exact hrec (count4 A) A B rfl hg1 hg2
                exact hcard S T (ttcState P π k).partner hpt (fun x y hx hy heq => by
                  simp [S] at hx hy; exact hinj x y hx hy heq)
              have hrem := count4_remove hmemS
              have hle := count4_le_of_sub hTS
              omega
            obtain ⟨u, hu_cl, hpu⟩ := hsurj
            have hfrz := (ttcState_cleared_mono P π hu_cl 4 (by omega)).2
            have hu_eq : τ u = ttcMatch P π u := ih (by omega) u hu_cl
            have hτeq : τ u = τ i := by
              rw [hu_eq]; unfold ttcMatch; rw [hfrz, hpu, hj]
            have hui : u = i := hτ.1 u i hτeq
            subst hui; rw [hu_cl] at halive; exact absurd halive (by decide)
          · rfl
        -- Since `j` is alive at round `k`, `i`'s TTC item (top alive at round `k`) weakly beats `π j = τ i`!
        have hex : ttcMatch P π i = π (ttcPtr P π (ttcState P π k).alive i) := by
          have hfrz := (ttcState_cleared_mono P π hi 4 (by omega)).2
          have hexit : ((ttcState P π k).alive i && inCycle4 (ttcPtr P π (ttcState P π k).alive) i) = true := by
            change ((ttcState P π k).alive i && !((ttcState P π k).alive i && inCycle4 (ttcPtr P π (ttcState P π k).alive) i)) = false at hi
            rw [halive] at hi
            cases hc : inCycle4 (ttcPtr P π (ttcState P π k).alive) i
            · simp [hc] at hi
            · simp [halive]
          have hp1 : (ttcState P π (k + 1)).partner i = ttcPtr P π (ttcState P π k).alive i := by
            change (if ((ttcState P π k).alive i && inCycle4 (ttcPtr P π (ttcState P π k).alive) i)
                    then ttcPtr P π (ttcState P π k).alive i else (ttcState P π k).partner i) = _
            rw [hexit]; rfl
          unfold ttcMatch; rw [hfrz, hp1]
        have h1 : (P i).WeakPrefers (ttcMatch P π i) (τ i) := by
          rw [hex, ← hj]
          exact topAliveAgent_best (P i) π (ttcState P π k).alive hj_alive
        have h2 : (P i).WeakPrefers (τ i) (ttcMatch P π i) := hweak i
        exact (P i).rank_inj _ _ (Fin.ext (Nat.le_antisymm h2 h1))
  have heq0 := hagree 4 (Nat.le_refl 4) i₀ (ttcState4_all_cleared P π i₀)
  rw [heq0] at hstrict
  exact Nat.lt_irrefl _ hstrict

/-- Strategyproofness of TTC on `Fin 4` (Roth 1982):
    unilateral misreporting by agent `i` cannot strictly improve `ttcMatch P π i`. -/
theorem ttcMatch_strategyproof (P : Profile) {π : Agent → Item} (hπ : IsBijective π)
    (i : Agent) (p' : StrictPref) :
    (P i).WeakPrefers (ttcMatch P π i) (ttcMatch (updateProfile P i p') π i) := by
  let P' := updateProfile P i p'
  obtain ⟨r, hr_lt, hi_alive_r, hi_cl_r1, hi_match⟩ := ttcMatch_exit_round P π i
  -- Key invariant (Roth 1982): for every round `t ≤ r`:
  --   (A) Every agent cleared by round `t` under `P` is ALSO cleared by round `t` under `P'`,
  --       with the EXACT same partner (`S_t(P) ⊆ S_t(P')`).
  --   (B) Every agent cleared in rounds `t, ..., r-1` under `P` is STILL alive at round `t` under `P'`!
  -- Combining (A) and (B), for every `t ≤ r`, `u ∈ S_{r-1}(P)` satisfies `alive_t(P') u = alive_t(P) u`.
  have hinv : ∀ t : Nat, t ≤ r →
      (∀ u : Agent, (ttcState P π t).alive u = false →
        (ttcState P' π t).alive u = false) ∧
      (∀ u : Agent, (ttcState P π r).alive u = false → (ttcState P π t).alive u = true →
        (ttcState P' π t).alive u = true) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨fun u hu => by simp [ttcState] at hu, fun _ _ _ => rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨ih_cl, ih_al⟩ := ih (by omega)
      let stP := ttcState P π k
      let stP' := ttcState P' π k
      let fP := ttcPtr P π stP.alive
      let fP' := ttcPtr P' π stP'.alive
      -- Helper 1: For any `u` with `u ∈ S_{r-1}(P)` and `stP.alive u = true`, we have `u ≠ i`
      -- (because `i` is alive at round `r`!) and `fP' u` is in `S_{r-1}(P)` and equals `fP u`!
      have hptr_eq : ∀ u : Agent, (ttcState P π r).alive u = false → stP.alive u = true →
          fP' u = fP u := by
        intro u hu_r hu_k
        have hui : u ≠ i := by
          intro heq; subst heq; rw [hi_alive_r] at hu_r; exact absurd hu_r (by decide)
        have hPu : P' u = P u := by simp [P', updateProfile, hui]
        -- Show `fP u` is ALSO cleared by round `r` under `P`!
        -- Since `u` exits at round `m < r` under `P`, `u`'s round-`m` partner `w` is cleared at `m < r`,
        -- and `u` weakly prefers `fP u` to `w` (since `w` is alive at `k ≤ m`), so `fP u` is either `w`
        -- or already cleared before `m`, hence ALWAYS cleared by round `r`!
        have hfP_r : (ttcState P π r).alive (fP u) = false := by
          obtain ⟨m, hm_lt, hu_m, hu_m1, hu_match⟩ := ttcMatch_exit_round P π u
          have hmr : m < r := by
            apply Classical.byContradiction
            intro hge
            have h1 := (ttcState_cleared_mono P π hu_r m (by omega)).1
            rw [h1] at hu_m; exact absurd hu_m (by decide)
          have hkm : k ≤ m := by
            apply Classical.byContradiction
            intro hgt
            have h1 := (ttcState_cleared_mono P π hu_m1 k (by omega)).1
            rw [h1] at hu_k; exact absurd hu_k (by decide)
          -- Suppose for contradiction `fP u` is still alive at round `r` (hence alive at round `m`!).
          cases hfPr : (ttcState P π r).alive (fP u)
          · rfl
          · exfalso
            have hfP_m : (ttcState P π m).alive (fP u) = true := by
              cases h : (ttcState P π m).alive (fP u)
              · have := (ttcState_cleared_mono P π h r (by omega)).1
                rw [this] at hfPr; exact absurd hfPr (by decide)
              · rfl
            -- Since `u` exits at round `m`, `u`'s partner `w = ttcPtr P π (ttcState P π m).alive u`
            -- is alive at round `m`, hence alive at round `k`!
            let w := ttcPtr P π (ttcState P π m).alive u
            have hw_m : (ttcState P π m).alive w = true := topAliveAgent_mem (P u) π _ hu_m
            have hw_k : stP.alive w = true := by
              cases h : stP.alive w
              · have := (ttcState_cleared_mono P π h m hkm).1
                rw [this] at hw_m; exact absurd hw_m (by decide)
              · rfl
            -- Under `P u`, `fP u` is best alive at `k` so `π (fP u) ⪰_u π w`;
            -- and `w` is best alive at `m` so `π w ⪰_u π (fP u)` (since `fP u` is alive at `m`)!
            have h1 : (P u).WeakPrefers (π (fP u)) (π w) := topAliveAgent_best (P u) π stP.alive hw_k
            have h2 : (P u).WeakPrefers (π w) (π (fP u)) := topAliveAgent_best (P u) π (ttcState P π m).alive hfP_m
            have heq : fP u = w := hπ.1 _ _ ((P u).rank_inj _ _ (Fin.ext (Nat.le_antisymm h1 h2)))
            -- But `w = (ttcState P π (m+1)).partner u` is cleared at round `m + 1 ≤ r`!
            have hw_cl : (ttcState P π (m + 1)).alive w = false := by
              have hinv_m1 := (ttcState_invariants P π (m + 1)).1 u hu_m1
              have hex_u : ((ttcState P π m).alive u && inCycle4 (ttcPtr P π (ttcState P π m).alive) u) = true := by
                change ((ttcState P π m).alive u && !((ttcState P π m).alive u && inCycle4 (ttcPtr P π (ttcState P π m).alive) u)) = false at hu_m1
                rw [hu_m] at hu_m1
                cases hc : inCycle4 (ttcPtr P π (ttcState P π m).alive) u
                · simp [hc] at hu_m1
                · simp [hu_m]
              have hpu : (ttcState P π (m + 1)).partner u = w := by
                change (if ((ttcState P π m).alive u && inCycle4 (ttcPtr P π (ttcState P π m).alive) u)
                        then w else (ttcState P π m).partner u) = w
                rw [hex_u]; rfl
              rwa [hpu] at hinv_m1
            have hw_r := (ttcState_cleared_mono P π hw_cl r (by omega)).1
            rw [← heq, hfPr] at hw_r; exact absurd hw_r (by decide)
        -- Now `fP u` is alive at `k` under `P` and cleared by `r`, so by `ih_al`, `stP'.alive (fP u) = true`!
        have hfP_k : stP.alive (fP u) = true := topAliveAgent_mem (P u) π stP.alive hu_k
        have hfP_k' : stP'.alive (fP u) = true := ih_al (fP u) hfP_r hfP_k
        -- Moreover, EVERY agent alive at `k` under `P'` is ALSO alive at `k` under `P` (by contrapositive of `ih_cl`)!
        have hsub_alive : ∀ j, stP'.alive j = true → stP.alive j = true := by
          intro j hj
          cases h : stP.alive j
          · have := ih_cl j h; rw [this] at hj; exact absurd hj (by decide)
          · rfl
        unfold fP' ttcPtr
        rw [hPu]
        exact topAliveAgent_eq_of_best hπ.1 hfP_k'
          (fun j hj => topAliveAgent_best (P u) π stP.alive (hsub_alive j hj))
      -- Helper 2: `fP` maps `{u ∈ S_{r-1}(P) | stP.alive u = true}` into itself, AND agrees with `fP'` there!
      have hiter_eq : ∀ n u, (ttcState P π r).alive u = false → stP.alive u = true →
          iter4 fP' n u = iter4 fP n u ∧
          (ttcState P π r).alive (iter4 fP n u) = false ∧ stP.alive (iter4 fP n u) = true := by
        intro n
        induction n with
        | zero => intro u hr ha; exact ⟨rfl, hr, ha⟩
        | succ m ihm =>
          intro u hr ha
          obtain ⟨heqm, hrm, ham⟩ := ihm u hr ha
          have hf_eq := hptr_eq (iter4 fP m u) hrm ham
          -- Also show `fP (iter4 fP m u)` is in `S_{r-1}(P)` and alive at `k`:
          have hfk : stP.alive (fP (iter4 fP m u)) = true :=
            topAliveAgent_mem (P (iter4 fP m u)) π stP.alive ham
          have hfr : (ttcState P π r).alive (fP (iter4 fP m u)) = false := by
            -- Reuse same argument via `hptr_eq`? Actually let's check:
            -- we just proved `hfP_r` inside `hptr_eq`; let's factor it directly!
            obtain ⟨m0, hm0_lt, hu0_m, hu0_m1, _⟩ := ttcMatch_exit_round P π (iter4 fP m u)
            have hm0r : m0 < r := by
              apply Classical.byContradiction; intro hge
              have h1 := (ttcState_cleared_mono P π hrm m0 (by omega)).1
              rw [h1] at hu0_m; exact absurd hu0_m (by decide)
            have hkm0 : k ≤ m0 := by
              apply Classical.byContradiction; intro hgt
              have h1 := (ttcState_cleared_mono P π hu0_m1 k (by omega)).1
              rw [h1] at ham; exact absurd ham (by decide)
            cases hf0r : (ttcState P π r).alive (fP (iter4 fP m u))
            · rfl
            · exfalso
              have hf0m : (ttcState P π m0).alive (fP (iter4 fP m u)) = true := by
                cases h : (ttcState P π m0).alive (fP (iter4 fP m u))
                · have := (ttcState_cleared_mono P π h r (by omega)).1
                  rw [this] at hf0r; exact absurd hf0r (by decide)
                · rfl
              let w := ttcPtr P π (ttcState P π m0).alive (iter4 fP m u)
              have hw_m : (ttcState P π m0).alive w = true := topAliveAgent_mem _ π _ hu0_m
              have hw_k : stP.alive w = true := by
                cases h : stP.alive w
                · have := (ttcState_cleared_mono P π h m0 hkm0).1
                  rw [this] at hw_m; exact absurd hw_m (by decide)
                · rfl
              have h1 := topAliveAgent_best (P (iter4 fP m u)) π stP.alive hw_k
              have h2 := topAliveAgent_best (P (iter4 fP m u)) π (ttcState P π m0).alive hf0m
              have heq := hπ.1 _ _ ((P (iter4 fP m u)).rank_inj _ _ (Fin.ext (Nat.le_antisymm h1 h2)))
              have hw_cl : (ttcState P π (m0 + 1)).alive w = false := by
                have hinv_m1 := (ttcState_invariants P π (m0 + 1)).1 (iter4 fP m u) hu0_m1
                have hex_u : ((ttcState P π m0).alive (iter4 fP m u) &&
                              inCycle4 (ttcPtr P π (ttcState P π m0).alive) (iter4 fP m u)) = true := by
                  change ((ttcState P π m0).alive (iter4 fP m u) &&
                          !((ttcState P π m0).alive (iter4 fP m u) &&
                            inCycle4 (ttcPtr P π (ttcState P π m0).alive) (iter4 fP m u))) = false at hu0_m1
                  rw [hu0_m] at hu0_m1
                  cases hc : inCycle4 (ttcPtr P π (ttcState P π m0).alive) (iter4 fP m u)
                  · simp [hc] at hu0_m1
                  · simp [hu0_m]
                have hpu : (ttcState P π (m0 + 1)).partner (iter4 fP m u) = w := by
                  change (if ((ttcState P π m0).alive (iter4 fP m u) &&
                              inCycle4 (ttcPtr P π (ttcState P π m0).alive) (iter4 fP m u))
                          then w else (ttcState P π m0).partner (iter4 fP m u)) = w
                  rw [hex_u]; rfl
                have : (ttcState P π (m0 + 1)).alive w = false := by rw [← hpu]; exact hinv_m1
                exact this
              have hw_r := (ttcState_cleared_mono P π hw_cl r (by omega)).1
              have hf0r' : (ttcState P π r).alive (topAliveAgent (P (iter4 fP m u)) π stP.alive) = true := hf0r
              rw [← heq, hf0r'] at hw_r; exact absurd hw_r (by decide)
          refine ⟨?_, hfr, hfk⟩
          change fP' (iter4 fP' m u) = fP (iter4 fP m u)
          rw [heqm, hf_eq]
      -- Therefore, for any `u ∈ S_{r-1}(P)` alive at `k`, `inCycle4 fP' u = inCycle4 fP u`!
      have hcyc_iff : ∀ u, (ttcState P π r).alive u = false → stP.alive u = true →
          inCycle4 fP' u = inCycle4 fP u := by
        intro u hr ha
        unfold inCycle4
        rw [(hiter_eq 1 u hr ha).1, (hiter_eq 2 u hr ha).1,
            (hiter_eq 3 u hr ha).1, (hiter_eq 4 u hr ha).1]
      refine ⟨?_, ?_⟩
      · intro u hu_k1
        by_cases hu_k : stP.alive u = false
        · have hu_k' : stP'.alive u = false := ih_cl u hu_k
          change (stP'.alive u && !(stP'.alive u && inCycle4 fP' u)) = false
          rw [hu_k']; rfl
        · have hu_ka : stP.alive u = true := bool_true_of_ne_false hu_k
          have hu_r : (ttcState P π r).alive u = false := (ttcState_cleared_mono P π hu_k1 r hk).1
          have hu_ka' : stP'.alive u = true := ih_al u hu_r hu_ka
          have hcyc : inCycle4 fP u = true := by
            change (stP.alive u && !(stP.alive u && inCycle4 fP u)) = false at hu_k1
            rw [hu_ka] at hu_k1
            cases hc : inCycle4 fP u
            · simp [hc] at hu_k1
            · rfl
          have hcyc' : inCycle4 fP' u = true := by rw [hcyc_iff u hu_r hu_ka]; exact hcyc
          change (stP'.alive u && !(stP'.alive u && inCycle4 fP' u)) = false
          simp [hu_ka', hcyc']
      · intro u hu_r hu_k1
        have hu_k : stP.alive u = true := by
          cases h : stP.alive u
          · have := (ttcState_cleared_mono P π h (k + 1) (by omega)).1
            rw [this] at hu_k1; exact absurd hu_k1 (by decide)
          · rfl
        have hu_k' : stP'.alive u = true := ih_al u hu_r hu_k
        have hncyc : inCycle4 fP u = false := by
          change (stP.alive u && !(stP.alive u && inCycle4 fP u)) = true at hu_k1
          rw [hu_k] at hu_k1
          cases hc : inCycle4 fP u
          · rfl
          · simp [hc] at hu_k1
        have hncyc' : inCycle4 fP' u = false := by rw [hcyc_iff u hu_r hu_k]; exact hncyc
        change (stP'.alive u && !(stP'.alive u && inCycle4 fP' u)) = true
        simp [hu_k', hncyc']
  -- Conclude: let `j' = (ttcState P' π 4).partner i`, so `ttcMatch P' π i = π j'`.
  -- Show `(ttcState P π r).alive j' = true`!
  let j' := (ttcState P' π 4).partner i
  have hj'_alive_r : (ttcState P π r).alive j' = true := by
    -- Suppose for contradiction `(ttcState P π r).alive j' = false`, so `j'` exited at some `m < r` under `P`.
    cases hjr : (ttcState P π r).alive j'
    · exfalso
      -- Find `m < r` where `j'` is alive at `m` and cleared at `m + 1` under `P`.
      obtain ⟨m, hm_lt, hj_m, hj_m1, _⟩ := ttcMatch_exit_round P π j'
      have hmr : m < r := by
        apply Classical.byContradiction; intro hge
        have := (ttcState_cleared_mono P π hjr m (by omega)).1
        rw [this] at hj_m; exact absurd hj_m (by decide)
      -- At round `m`, since `j'` is cleared at `m + 1` under `P`, `j'` is in a cycle of `fP`,
      -- so SOME agent `u` in that same cycle has `fP u = j'`, `alive_m(P) u = true`, `alive_{m+1}(P) u = false`,
      -- and hence `u` exits at round `m` under `P'` too with `fP' u = fP u = j'`!
      -- Specifically, `j'` is fixed by `fP^12`, so `u = iter4 fP 11 j'` satisfies `fP u = j'`!
      let stPm := ttcState P π m
      let fPm := ttcPtr P π stPm.alive
      have hj_cyc : inCycle4 fPm j' = true := by
        change (stPm.alive j' && !(stPm.alive j' && inCycle4 fPm j')) = false at hj_m1
        rw [hj_m] at hj_m1
        cases hc : inCycle4 fPm j'
        · simp [hc] at hj_m1
        · rfl
      let u := iter4 fPm 11 j'
      have hf_cl : ∀ x, stPm.alive x = true → inCycle4 fPm x = true →
          stPm.alive (fPm x) = true ∧ inCycle4 fPm (fPm x) = true :=
        fun x ha hc => ⟨topAliveAgent_mem (P x) π stPm.alive ha, inCycle4_step fPm hc⟩
      have hit : ∀ n, stPm.alive (iter4 fPm n j') = true ∧ inCycle4 fPm (iter4 fPm n j') = true := by
        intro n; induction n with
        | zero => exact ⟨hj_m, hj_cyc⟩
        | succ q ihq => exact hf_cl _ ihq.1 ihq.2
      have hu_m : stPm.alive u = true := (hit 11).1
      have hu_cyc : inCycle4 fPm u = true := (hit 11).2
      have hfu_j' : fPm u = j' := by
        change iter4 fPm 12 j' = j'
        unfold inCycle4 at hj_cyc; rw [decide_eq_true_eq] at hj_cyc
        have hadd := iter4_add fPm
        rcases hj_cyc with h1 | h2 | h3 | h4
        · have hp : ∀ n, iter4 fPm n j' = j' := by
            intro n; induction n with
            | zero => rfl
            | succ s ihs => change fPm (iter4 fPm s j') = j'; rw [ihs]; exact h1
          exact hp 12
        · change iter4 fPm (2 + (2 + (2 + (2 + (2 + 2))))) j' = j'; simp only [hadd, h2]
        · change iter4 fPm (3 + (3 + (3 + 3))) j' = j'; simp only [hadd, h3]
        · change iter4 fPm (4 + (4 + 4)) j' = j'; simp only [hadd, h4]
      have hu_m1 : (ttcState P π (m + 1)).alive u = false := by
        change (stPm.alive u && !(stPm.alive u && inCycle4 fPm u)) = false
        simp [hu_m, hu_cyc]
      have hu_r : (ttcState P π r).alive u = false := (ttcState_cleared_mono P π hu_m1 r (by omega)).1
      have hui : u ≠ i := fun e => by rw [e] at hu_r; rw [hi_alive_r] at hu_r; exact absurd hu_r (by decide)
      -- By `hinv m` and `hinv (m + 1)`, under `P'`, `u` is alive at `m` and cleared at `m + 1`!
      have hu_m' : (ttcState P' π m).alive u = true := (hinv m (by omega)).2 u hu_r hu_m
      have hu_m1' : (ttcState P' π (m + 1)).alive u = false := (hinv (m + 1) (by omega)).1 u hu_m1
      -- And `u`'s partner under `P'` at round `m + 1` is `fP' u = fPm u = j'`!
      have hj'_m' : (ttcState P' π m).alive j' = true := (hinv m (by omega)).2 j' hjr hj_m
      have hsub_m : ∀ x, (ttcState P' π m).alive x = true → stPm.alive x = true := by
        intro x hx
        cases h : stPm.alive x
        · have := (hinv m (by omega)).1 x h; rw [this] at hx; exact absurd hx (by decide)
        · rfl
      have hPu : P' u = P u := by simp [P', updateProfile, hui]
      have hfP'_u : ttcPtr P' π (ttcState P' π m).alive u = j' := by
        unfold ttcPtr; rw [hPu]
        exact topAliveAgent_eq_of_best hπ.1 hj'_m' (fun x hx => by
          rw [← hfu_j']; exact topAliveAgent_best (P u) π stPm.alive (hsub_m x hx))
      have hpu_m1' : (ttcState P' π (m + 1)).partner u = j' := by
        have hex' : ((ttcState P' π m).alive u && inCycle4 (ttcPtr P' π (ttcState P' π m).alive) u) = true := by
          change ((ttcState P' π m).alive u && !((ttcState P' π m).alive u &&
                  inCycle4 (ttcPtr P' π (ttcState P' π m).alive) u)) = false at hu_m1'
          rw [hu_m'] at hu_m1'
          cases hc : inCycle4 (ttcPtr P' π (ttcState P' π m).alive) u
          · simp [hc] at hu_m1'
          · simp [hu_m']
        change (if ((ttcState P' π m).alive u && inCycle4 (ttcPtr P' π (ttcState P' π m).alive) u)
                then ttcPtr P' π (ttcState P' π m).alive u else (ttcState P' π m).partner u) = j'
        rw [hex', hfP'_u]; rfl
      have hpu_4' : (ttcState P' π 4).partner u = j' := by
        rw [(ttcState_cleared_mono P' π hu_m1' 4 (by omega)).2, hpu_m1']
      -- Contradiction: both `u` and `i` have `partner = j'` under `P'`, violating injectivity of `partner`!
      have heq_ui : u = i :=
        (ttcState_invariants P' π 4).2.1 u i
          (ttcState4_all_cleared P' π u) (ttcState4_all_cleared P' π i) hpu_4'
      exact hui heq_ui
    · rfl
  -- Now `j'` is alive at round `r` under `P`, and `ttcMatch P π i` is `i`'s best item alive at round `r`!
  rw [hi_match]
  exact topAliveAgent_best (P i) π (ttcState P π r).alive hj'_alive_r

/-! ### Part 4: Headline Lower Boundary Positive Theorem (`h = 0`) -/

/-- **Positive Lower Boundary Theorem (`h = 0`)**:
    Over ANY linearly ordered field `K` (including `ℚ` and `ℝ`) and for EVERY doubly stochastic
    endowment lottery `e`, picking a fixed support permutation `π` of `e` and running Top Trading
    Cycles yields a matching mechanism `M` that is valid, **lottery Pareto-efficient**,
    **weakly dominates `e`**, and is **strategyproof** at `h = (0, 0, 0, 0)`. -/
theorem positive_zero_quantile_mechanism {K : Type} [LinearOrderedField K]
    {e : Agent → Item → K} (he : IsLottery e) :
    ∃ M : Mechanism K, MechanismValid M e (fun _ => 0) := by
  obtain ⟨π, hπ_bij, hπ_pos⟩ := doubly_stochastic_has_support_perm he
  let M : Mechanism K := fun P => detLottery (K := K) (ttcMatch P π)
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · intro P; exact detLottery_isLottery (ttcMatch_bijective P hπ_bij)
  · intro P
    exact det_efficient_implies_lottery_efficient_zero (ttcMatch_bijective P hπ_bij) P
      (ttcMatch_det_efficient P hπ_bij)
  · intro P i rx re hrx hre
    have hrx_eq : rx = ttcMatch P π i :=
      quantileRep_unique (detDist_isProbDist (ttcMatch P π i)) (P i) 0 hrx
        (detDist_quantileRep (ttcMatch P π i) (P i) (LinearOrderedField.le_refl 0)
          (LinearOrderedField.zero_lt_one (K := K)))
    subst hrx_eq
    have h1 : (P i).WeakPrefers (ttcMatch P π i) (π i) := ttcMatch_ir P π i
    have h2 : (P i).WeakPrefers (π i) re := zero_quantile_support_dom (he.rowDist i) (P i) (hπ_pos i) hre
    exact (P i).weakPrefers_trans h1 h2
  · intro P i p' rx ry hrx hry
    have hrx_eq : rx = ttcMatch P π i :=
      quantileRep_unique (detDist_isProbDist (ttcMatch P π i)) (P i) 0 hrx
        (detDist_quantileRep (ttcMatch P π i) (P i) (LinearOrderedField.le_refl 0)
          (LinearOrderedField.zero_lt_one (K := K)))
    have hry_eq : ry = ttcMatch (updateProfile P i p') π i :=
      quantileRep_unique (detDist_isProbDist (ttcMatch (updateProfile P i p') π i)) (P i) 0 hry
        (detDist_quantileRep (ttcMatch (updateProfile P i p') π i) (P i) (LinearOrderedField.le_refl 0)
          (LinearOrderedField.zero_lt_one (K := K)))
    subst hrx_eq; subst hry_eq
    exact ttcMatch_strategyproof P hπ_bij i p'

/-! ### Part 5: Generalization to the Full Small-Quantile Regime `h ∈ [0, 1/6)` -/

section SmallQuantile

variable {K : Type} [LinearOrderedField K]

theorem ofNat_mul (a b : Nat) : (ofNat (a * b) : K) = ofNat a * ofNat b := by
  induction b with
  | zero =>
    simp only [Nat.mul_zero]
    change (0 : K) = ofNat a * 0
    rw [mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, ofNat_add, ih]
    change ofNat a * ofNat k + ofNat a = ofNat a * (ofNat k + 1)
    rw [LinearOrderedField.left_distrib, mul_one]

theorem ofNat_le_ofNat {a b : Nat} (h : a ≤ b) : (ofNat a : K) ≤ ofNat b := by
  by_cases heq : a = b
  · subst heq; exact LinearOrderedField.le_refl _
  · exact le_of_lt (ofNat_lt_ofNat (Nat.lt_of_le_of_ne h heq))

theorem count4_le_four (S : Fin 4 → Bool) : count4 S ≤ 4 := by
  unfold count4
  cases S (0 : Fin 4) <;> cases S (1 : Fin 4) <;> cases S (2 : Fin 4) <;> cases S (3 : Fin 4) <;> decide

theorem count4_not (S : Fin 4 → Bool) : count4 (fun x => !(S x)) + count4 S = 4 := by
  unfold count4
  have step : ∀ b : Bool, (if (!b) = true then 1 else 0) + (if b = true then 1 else 0) = 1 := by
    intro b; cases b <;> decide
  have s0 := step (S 0); have s1 := step (S 1); have s2 := step (S 2); have s3 := step (S 3)
  dsimp only; omega

private theorem hall_threshold_nat_bound {k t : Nat} (hk : k ≤ 4) (htk : t < k) :
    k * (4 - t) ≤ 6 * (k - t) := by
  match k, t with
  | 0, _ => omega
  | 1, 0 => decide
  | 1, _ + 1 => omega
  | 2, 0 => decide
  | 2, 1 => decide
  | 2, _ + 2 => omega
  | 3, 0 => decide
  | 3, 1 => decide
  | 3, 2 => decide
  | 3, _ + 3 => omega
  | 4, 0 => decide
  | 4, 1 => decide
  | 4, 2 => decide
  | 4, 3 => decide
  | 4, _ + 4 => omega
  | _ + 5, _ => omega

/-- **Threshold-Hall Theorem (`0 ≤ h < 1/6`)**:
    For every `4 × 4` doubly stochastic matrix `e` over any linearly ordered field `K`
    and every `h ∈ [0, 1/6)`, there exists a bijective permutation `π : Agent → Item`
    such that `e i (π i) > h` for every agent `i`. -/
theorem doubly_stochastic_has_threshold_perm {h : K} (h0 : (0 : K) ≤ h) (h6 : h < invOfNat 6)
    {e : Agent → Item → K} (he : IsLottery e) :
    ∃ π : Agent → Item, IsBijective π ∧ ∀ i : Agent, h < e i (π i) := by
  classical
  let G : Fin 4 → Fin 4 → Bool := fun i g => decide (h < e i g)
  let all4 : Fin 4 → Bool := fun _ => true
  have hHall : ∀ S : Fin 4 → Bool, sub4 S all4 → count4 S ≤ count4 (nbhd4 G S all4) := by
    intro S _
    let T := nbhd4 G S all4
    apply Classical.byContradiction
    intro hnotle
    have htk : count4 T < count4 S := Nat.gt_of_not_le hnotle
    have hk4 : count4 S ≤ 4 := count4_le_four S
    have h_notT : count4 (fun g => !(T g)) = 4 - count4 T := by
      have hsum := count4_not T; omega
    let fIn : Agent → Item → K := fun i g => if S i then (if T g then e i g else 0) else 0
    let fOut : Agent → Item → K := fun i g => if S i then (if T g then 0 else e i g) else 0
    have hrow : ∀ i : Agent, (if S i then (1 : K) else 0) =
        sumItems (fIn i) + sumItems (fOut i) := by
      intro i
      rw [← sumItems_add]
      by_cases hSi : S i = true
      · simp only [hSi, ↓reduceIte]
        rw [← he.2.1 i]
        apply sumItems_congr
        intro g
        dsimp only [fIn, fOut]
        by_cases hTg : T g = true
        · simp [hSi, hTg, add_zero]
        · have hTf : T g = false := Bool.eq_false_iff.mpr hTg
          simp [hSi, hTf, LinearOrderedField.zero_add]
      · have hSf : S i = false := Bool.eq_false_iff.mpr hSi
        unfold sumItems; dsimp only [fIn, fOut]
        simp [hSf, LinearOrderedField.zero_add]
    have hsum_split : (ofNat (count4 S) : K) =
        sumAgents (fun i => sumItems (fIn i)) + sumAgents (fun i => sumItems (fOut i)) := by
      rw [← sum_bool_eq_ofNat (K := K) S]
      have hadd : sumAgents (fun i => sumItems (fIn i) + sumItems (fOut i)) =
          sumAgents (fun i => sumItems (fIn i)) + sumAgents (fun i => sumItems (fOut i)) := by
        unfold sumAgents
        simp only [LinearOrderedField.add_assoc]
        rw [LinearOrderedField.add_comm (sumItems (fOut agentA))
              (sumItems (fIn agentB) + (sumItems (fOut agentB) + (sumItems (fIn agentC) +
                (sumItems (fOut agentC) + (sumItems (fIn agentD) + sumItems (fOut agentD))))))]
        simp only [LinearOrderedField.add_assoc]
        rw [LinearOrderedField.add_comm (sumItems (fOut agentB))
              (sumItems (fIn agentC) + (sumItems (fOut agentC) + (sumItems (fIn agentD) +
                (sumItems (fOut agentD) + sumItems (fOut agentA)))))]
        simp only [LinearOrderedField.add_assoc]
        rw [LinearOrderedField.add_comm (sumItems (fOut agentC))
              (sumItems (fIn agentD) + (sumItems (fOut agentD) +
                (sumItems (fOut agentA) + sumItems (fOut agentB))))]
        simp only [LinearOrderedField.add_assoc]
        rw [LinearOrderedField.add_comm (sumItems (fOut agentD))
              (sumItems (fOut agentA) + (sumItems (fOut agentB) + sumItems (fOut agentC)))]
        simp only [LinearOrderedField.add_assoc]
      rw [← hadd]
      unfold sumAgents
      change (if S agentA then (1 : K) else 0) + (if S agentB then (1 : K) else 0) +
             (if S agentC then (1 : K) else 0) + (if S agentD then (1 : K) else 0) = _
      rw [hrow agentA, hrow agentB, hrow agentC, hrow agentD]
    have hpart1 : sumAgents (fun i => sumItems (fIn i)) ≤ ofNat (count4 T) := by
      have hswap : sumAgents (fun i => sumItems (fIn i)) =
          sumItems (fun g => sumAgents (fun i => fIn i g)) := by
        have h1 := sumItems_add (fIn agentA) (fIn agentB)
        have h2 := sumItems_add (fun g => fIn agentA g + fIn agentB g) (fIn agentC)
        have h3 := sumItems_add (fun g => fIn agentA g + fIn agentB g + fIn agentC g) (fIn agentD)
        change sumItems (fIn agentA) + sumItems (fIn agentB) + sumItems (fIn agentC) + sumItems (fIn agentD) =
               sumItems (fun g => fIn agentA g + fIn agentB g + fIn agentC g + fIn agentD g)
        rw [← h1, ← h2, ← h3]
      rw [hswap, ← sum_bool_eq_ofNat (K := K) T]
      change sumItems (fun g => sumAgents (fun i => fIn i g)) ≤
             sumItems (fun g => if T g then (1 : K) else 0)
      apply sumItems_le_sumItems
      intro g
      by_cases hTg : T g = true
      · simp only [hTg, ↓reduceIte]
        rw [← he.2.2 g]
        apply sumAgents_le_sumAgents
        intro i
        dsimp only [fIn]
        by_cases hSi : S i = true
        · simp [hSi, hTg, LinearOrderedField.le_refl]
        · have hSf : S i = false := Bool.eq_false_iff.mpr hSi
          simp [hSf, he.1 i g]
      · have hTf : T g = false := Bool.eq_false_iff.mpr hTg
        have h0sum : sumAgents (fun i => fIn i g) = 0 := by
          unfold sumAgents; dsimp only [fIn]; simp [hTf, LinearOrderedField.zero_add]
        rw [h0sum]; simp [hTf, LinearOrderedField.le_refl]
    have hpart2 : sumAgents (fun i => sumItems (fOut i)) ≤
        ofNat (count4 S * (4 - count4 T)) * h := by
      have hrow_out : ∀ i : Agent, sumItems (fOut i) ≤
          (if S i then (1 : K) else 0) * (ofNat (4 - count4 T) * h) := by
        intro i
        by_cases hSi : S i = true
        · simp only [hSi, ↓reduceIte, LinearOrderedField.one_mul]
          have hle_each : sumItems (fOut i) ≤
              sumItems (fun g => (if !(T g) then (1 : K) else 0) * h) := by
            apply sumItems_le_sumItems
            intro g
            dsimp only [fOut]
            by_cases hTg : T g = true
            · simp [hSi, hTg, zero_mul, LinearOrderedField.le_refl]
            · have hTf : T g = false := Bool.eq_false_iff.mpr hTg
              simp only [hSi, hTf, Bool.not_false, ↓reduceIte, LinearOrderedField.one_mul]
              have hnotgt : ¬ (h < e i g) := fun hgt => by
                have hG : G i g = true := decide_eq_true hgt
                have hmem : T g = true := (nbhd4_true_iff G S all4 g).mpr ⟨rfl, i, hSi, hG⟩
                exact hTg hmem
              exact le_of_not_lt hnotgt
          have hfac : sumItems (fun g => (if !(T g) then (1 : K) else 0) * h) =
              ofNat (4 - count4 T) * h := by
            rw [← h_notT, ← sum_bool_eq_ofNat (K := K) (fun g => !(T g))]
            unfold sumItems
            rw [right_distrib, right_distrib, right_distrib]
            rfl
          rw [← hfac]; exact hle_each
        · have hSf : S i = false := Bool.eq_false_iff.mpr hSi
          have h0sum : sumItems (fOut i) = 0 := by
            unfold sumItems; dsimp only [fOut]; simp [hSf, LinearOrderedField.zero_add]
          rw [h0sum]; simp [hSf, zero_mul, LinearOrderedField.le_refl]
      have hsum_le := sumAgents_le_sumAgents hrow_out
      have hfac2 : sumAgents (fun i => (if S i then (1 : K) else 0) * (ofNat (4 - count4 T) * h)) =
          ofNat (count4 S * (4 - count4 T)) * h := by
        rw [ofNat_mul, LinearOrderedField.mul_assoc, ← sum_bool_eq_ofNat (K := K) S]
        unfold sumAgents
        rw [right_distrib, right_distrib, right_distrib]
        rfl
      rw [← hfac2]; exact hsum_le
    have hcomb : (ofNat (count4 S) : K) ≤ ofNat (count4 T) + ofNat (count4 S * (4 - count4 T)) * h := by
      rw [hsum_split]; exact add_le_add hpart1 hpart2
    have hsplit_k : (ofNat (count4 S) : K) = ofNat (count4 T) + ofNat (count4 S - count4 T) := by
      have hk_eq : count4 S = count4 T + (count4 S - count4 T) := by omega
      conv => lhs; rw [hk_eq]
      exact ofNat_add (count4 T) (count4 S - count4 T)
    have hcomb' : (ofNat (count4 T) : K) + ofNat (count4 S - count4 T) ≤
        ofNat (count4 T) + ofNat (count4 S * (4 - count4 T)) * h := by
      rw [← hsplit_k]; exact hcomb
    have hdiff : (ofNat (count4 S - count4 T) : K) ≤ ofNat (count4 S * (4 - count4 T)) * h :=
      le_of_add_le_add_left hcomb'
    have hnat : count4 S * (4 - count4 T) ≤ 6 * (count4 S - count4 T) :=
      hall_threshold_nat_bound hk4 htk
    have hstep1 : (ofNat (count4 S * (4 - count4 T)) : K) * h ≤
        ofNat (6 * (count4 S - count4 T)) * h :=
      mul_le_mul_of_nonneg_right (ofNat_le_ofNat hnat) h0
    have h6h : (ofNat 6 : K) * h < 1 := by
      have h1 := mul_lt_mul_of_pos_left h6 (zero_lt_six (K := K))
      rwa [mul_inv_ofNat_6] at h1
    have hpos_d : (0 : K) < ofNat (count4 S - count4 T) := by
      have hgt0 : 0 < count4 S - count4 T := by omega
      exact ofNat_lt_ofNat hgt0
    have hstep2 : (ofNat (6 * (count4 S - count4 T)) : K) * h < ofNat (count4 S - count4 T) := by
      rw [ofNat_mul, LinearOrderedField.mul_comm (ofNat 6) (ofNat (count4 S - count4 T)),
          LinearOrderedField.mul_assoc]
      have h := mul_lt_mul_of_pos_left h6h hpos_d
      rwa [mul_one] at h
    have hlt_self : (ofNat (count4 S - count4 T) : K) < ofNat (count4 S - count4 T) :=
      lt_of_le_of_lt (LinearOrderedField.le_trans hdiff hstep1) hstep2
    exact lt_irrefl _ hlt_self
  obtain ⟨π, hπ_mem, hπ_inj⟩ := hall_fin4_aux G 4 all4 all4 rfl hHall
  refine ⟨π, bijective_of_injective_fin4 (fun x y hxy => hπ_inj x y rfl rfl hxy), fun i => ?_⟩
  have hG : G i (π i) = true := (hπ_mem i rfl).2
  exact of_decide_eq_true hG

/-- For any quantile `h`, any item with probability strictly greater than `h` in `d`
    is weakly preferred to the `h`-quantile representative of `d`. -/
theorem threshold_quantile_support_dom {d : Item → K} (hd : IsProbDist d) (p : StrictPref)
    {h : K} {o r : Item} (hgt : h < d o) (hr : IsQuantileRep d p h r) :
    p.WeakPrefers o r := by
  cases p.weak_or_prefers o r with
  | inl hw => exact hw
  | inr hp =>
    exfalso
    have hle : d o ≤ sumStrictlyWorse d p r := by
      unfold sumStrictlyWorse
      have hterm : ∀ g : Item, (if g = o then d o else (0 : K)) ≤
                               (if p.Prefers r g then d g else 0) := by
        intro g
        by_cases hg : g = o
        · subst hg; simp [hp, LinearOrderedField.le_refl]
        · simp only [hg, ↓reduceIte]
          split
          · exact hd.1 g
          · exact LinearOrderedField.le_refl 0
      have hsum := sumItems_le_sumItems hterm
      have hsingle : sumItems (fun g => if g = o then d o else (0 : K)) = d o := by
        unfold sumItems
        rcases fin4_eq_or o with rfl | rfl | rfl | rfl <;>
          simp [itemA, itemB, itemC, itemD, add_zero, LinearOrderedField.zero_add]
      rw [hsingle] at hsum
      exact hsum
    exact not_le_of_lt hgt (LinearOrderedField.le_trans hle hr.1)

/-- **Deterministic-to-Lottery Pareto-Efficiency Lift (`0 ≤ h < 1/6`)**:
    For every `h ∈ [0, 1/6)`, any deterministically Pareto-efficient matching `μ`
    is lottery Pareto-efficient against ALL doubly stochastic lotteries over `K`. -/
theorem det_efficient_implies_lottery_efficient_small {h : K} (h0 : (0 : K) ≤ h) (h6 : h < invOfNat 6)
    {μ : Agent → Item} (hμ : IsBijective μ) (P : Profile)
    (heff : ¬ ∃ τ : Agent → Item, IsBijective τ ∧
      (∀ i : Agent, (P i).WeakPrefers (τ i) (μ i)) ∧
      (∃ i : Agent, (P i).Prefers (τ i) (μ i))) :
    IsEfficient (detLottery (K := K) μ) P (fun _ => h) := by
  have h1 : h < 1 := lt_trans h6 sixth_lt_one
  refine ⟨detLottery_isLottery hμ, fun ⟨y, hy_lot, hweak, i₀, histar⟩ => ?_⟩
  obtain ⟨τ, hτ_bij, hτ_gt⟩ := doubly_stochastic_has_threshold_perm h0 h6 hy_lot
  apply heff
  refine ⟨τ, hτ_bij, ?_, ?_⟩
  · intro i
    obtain ⟨ry, hry⟩ := exists_quantileRep (hy_lot.rowDist i) (P i) h0 h1
    have hrx : IsQuantileRep (detLottery (K := K) μ i) (P i) h (μ i) :=
      detDist_quantileRep (μ i) (P i) h0 h1
    have h1_dom : (P i).WeakPrefers (τ i) ry :=
      threshold_quantile_support_dom (hy_lot.rowDist i) (P i) (hτ_gt i) hry
    have h2_dom : (P i).WeakPrefers ry (μ i) := hweak i ry (μ i) hry hrx
    exact (P i).weakPrefers_trans h1_dom h2_dom
  · refine ⟨i₀, ?_⟩
    obtain ⟨ry, hry⟩ := exists_quantileRep (hy_lot.rowDist i₀) (P i₀) h0 h1
    have h1_dom : (P i₀).WeakPrefers (τ i₀) ry :=
      threshold_quantile_support_dom (hy_lot.rowDist i₀) (P i₀) (hτ_gt i₀) hry
    have h2_dom : (P i₀).Prefers ry (μ i₀) :=
      histar ry (μ i₀) hry (detDist_quantileRep (μ i₀) (P i₀) h0 h1)
    exact Nat.lt_of_le_of_lt h1_dom h2_dom

/-- **Small-Quantile Positive Compatibility Theorem (`0 ≤ h < 1/6`)**:
    Over ANY linearly ordered field `K` (including `ℚ` and `ℝ`), for EVERY common
    quantile `h ∈ [0, 1/6)` and EVERY doubly stochastic endowment lottery `e`,
    picking a fixed threshold permutation `π` (`e i (π i) > h`) via Threshold-Hall and
    running simultaneous-cycle Top Trading Cycles yields a matching mechanism `M` that
    is valid, **lottery Pareto-efficient**, **weakly dominates `e`**, and is
    **strategyproof** at `(h, h, h, h)`. -/
theorem positive_small_quantile_mechanism {h : K} (h0 : (0 : K) ≤ h) (h6 : h < invOfNat 6)
    {e : Agent → Item → K} (he : IsLottery e) :
    ∃ M : Mechanism K, MechanismValid M e (fun _ => h) := by
  have h1 : h < 1 := lt_trans h6 sixth_lt_one
  obtain ⟨π, hπ_bij, hπ_gt⟩ := doubly_stochastic_has_threshold_perm h0 h6 he
  let M : Mechanism K := fun P => detLottery (K := K) (ttcMatch P π)
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · intro P; exact detLottery_isLottery (ttcMatch_bijective P hπ_bij)
  · intro P
    exact det_efficient_implies_lottery_efficient_small h0 h6 (ttcMatch_bijective P hπ_bij) P
      (ttcMatch_det_efficient P hπ_bij)
  · intro P i rx re hrx hre
    have hrx_eq : rx = ttcMatch P π i :=
      quantileRep_unique (detDist_isProbDist (ttcMatch P π i)) (P i) h hrx
        (detDist_quantileRep (ttcMatch P π i) (P i) h0 h1)
    subst hrx_eq
    have h1_dom : (P i).WeakPrefers (ttcMatch P π i) (π i) := ttcMatch_ir P π i
    have h2_dom : (P i).WeakPrefers (π i) re :=
      threshold_quantile_support_dom (he.rowDist i) (P i) (hπ_gt i) hre
    exact (P i).weakPrefers_trans h1_dom h2_dom
  · intro P i p' rx ry hrx hry
    have hrx_eq : rx = ttcMatch P π i :=
      quantileRep_unique (detDist_isProbDist (ttcMatch P π i)) (P i) h hrx
        (detDist_quantileRep (ttcMatch P π i) (P i) h0 h1)
    have hry_eq : ry = ttcMatch (updateProfile P i p') π i :=
      quantileRep_unique (detDist_isProbDist (ttcMatch (updateProfile P i p') π i)) (P i) h hry
        (detDist_quantileRep (ttcMatch (updateProfile P i p') π i) (P i) h0 h1)
    subst hrx_eq; subst hry_eq
    exact ttcMatch_strategyproof P hπ_bij i p'

end SmallQuantile

end QuantileMatching
