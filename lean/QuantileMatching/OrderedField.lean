/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.

Axiom-free linearly ordered field interface and elementary arithmetic lemmas
in Pure Zero-Mathlib Lean 4.36.0.
-/

namespace QuantileMatching

/-- A linearly ordered field `K` (satisfied by `ℚ`, `ℝ`, and any ordered field). -/
class LinearOrderedField (K : Type) extends Zero K, One K, Add K, Neg K, Mul K, LE K, LT K where
  inv : K → K
  add_assoc : ∀ a b c : K, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : K, a + b = b + a
  zero_add : ∀ a : K, 0 + a = a
  add_neg_cancel : ∀ a : K, a + (-a) = 0
  mul_assoc : ∀ a b c : K, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : K, a * b = b * a
  one_mul : ∀ a : K, 1 * a = a
  mul_inv_cancel : ∀ a : K, a ≠ 0 → a * inv a = 1
  left_distrib : ∀ a b c : K, a * (b + c) = a * b + a * c
  zero_lt_one : (0 : K) < 1
  le_refl : ∀ a : K, a ≤ a
  le_trans : ∀ {a b c : K}, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ {a b : K}, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : K, a ≤ b ∨ b ≤ a
  lt_iff_le_not_le : ∀ a b : K, a < b ↔ a ≤ b ∧ ¬ (b ≤ a)
  add_le_add_left : ∀ {a b : K}, a ≤ b → ∀ c : K, c + a ≤ c + b
  mul_nonneg : ∀ {a b : K}, (0 : K) ≤ a → (0 : K) ≤ b → (0 : K) ≤ a * b

instance {K : Type} [LinearOrderedField K] : Sub K := ⟨fun a b => a + (-b)⟩
instance {K : Type} [LinearOrderedField K] : Div K := ⟨fun a b => a * LinearOrderedField.inv b⟩

namespace LOF

variable {K : Type} [LinearOrderedField K]

def ofNat : Nat → K
  | 0 => 0
  | n + 1 => ofNat n + 1

def invOfNat (n : Nat) : K := LinearOrderedField.inv (ofNat n)

theorem add_zero (a : K) : a + 0 = a := by
  rw [LinearOrderedField.add_comm, LinearOrderedField.zero_add]

theorem neg_add_cancel (a : K) : -a + a = 0 := by
  rw [LinearOrderedField.add_comm, LinearOrderedField.add_neg_cancel]

theorem sub_eq_add_neg (a b : K) : a - b = a + (-b) := rfl

theorem mul_one (a : K) : a * 1 = a := by
  rw [LinearOrderedField.mul_comm, LinearOrderedField.one_mul]

theorem right_distrib (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [LinearOrderedField.mul_comm, LinearOrderedField.left_distrib,
      LinearOrderedField.mul_comm c a, LinearOrderedField.mul_comm c b]

theorem add_left_cancel {a b c : K} (h : c + a = c + b) : a = b := by
  have h1 : -c + (c + a) = -c + (c + b) := congrArg (fun x => -c + x) h
  rw [← LinearOrderedField.add_assoc, ← LinearOrderedField.add_assoc,
      neg_add_cancel, LinearOrderedField.zero_add, LinearOrderedField.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : a + c = b + c) : a = b := by
  apply add_left_cancel (c := c)
  rw [LinearOrderedField.add_comm c a, LinearOrderedField.add_comm c b]
  exact h

theorem mul_zero (a : K) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    calc a * 0 + a * 0 = a * (0 + 0) := (LinearOrderedField.left_distrib a 0 0).symm
    _ = a * 0 := by rw [LinearOrderedField.zero_add]
    _ = a * 0 + 0 := (add_zero _).symm
  exact add_left_cancel h

theorem zero_mul (a : K) : 0 * a = 0 := by
  rw [LinearOrderedField.mul_comm]; exact mul_zero a

theorem neg_neg (a : K) : -(-a) = a := by
  apply add_left_cancel (c := -a)
  rw [LinearOrderedField.add_neg_cancel, neg_add_cancel]

theorem neg_zero : -(0 : K) = 0 := by
  apply add_left_cancel (c := (0 : K))
  rw [LinearOrderedField.add_neg_cancel, LinearOrderedField.zero_add]

theorem neg_add (a b : K) : -(a + b) = -a + -b := by
  apply add_left_cancel (c := a + b)
  rw [LinearOrderedField.add_neg_cancel]
  symm
  calc (a + b) + (-a + -b) = a + (b + (-b + -a)) := by
        rw [LinearOrderedField.add_assoc, LinearOrderedField.add_comm (-a) (-b)]
    _ = a + ((b + -b) + -a) := by rw [← LinearOrderedField.add_assoc b (-b) (-a)]
    _ = a + (0 + -a) := by rw [LinearOrderedField.add_neg_cancel]
    _ = a + -a := by rw [LinearOrderedField.zero_add]
    _ = 0 := LinearOrderedField.add_neg_cancel a

theorem neg_mul (a b : K) : (-a) * b = -(a * b) := by
  apply add_left_cancel (c := a * b)
  rw [LinearOrderedField.add_neg_cancel, ← right_distrib, LinearOrderedField.add_neg_cancel, zero_mul]

theorem mul_neg (a b : K) : a * (-b) = -(a * b) := by
  rw [LinearOrderedField.mul_comm, neg_mul, LinearOrderedField.mul_comm]

theorem sub_self (a : K) : a - a = 0 := LinearOrderedField.add_neg_cancel a

theorem sub_zero (a : K) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

theorem add_sub_cancel (a b : K) : (a + b) - b = a := by
  rw [sub_eq_add_neg, LinearOrderedField.add_assoc, LinearOrderedField.add_neg_cancel, add_zero]

theorem sub_add_cancel (a b : K) : (a - b) + b = a := by
  rw [sub_eq_add_neg, LinearOrderedField.add_assoc, neg_add_cancel, add_zero]

theorem le_of_lt {a b : K} (h : a < b) : a ≤ b :=
  ((LinearOrderedField.lt_iff_le_not_le a b).mp h).1

theorem not_le_of_lt {a b : K} (h : a < b) : ¬ (b ≤ a) :=
  ((LinearOrderedField.lt_iff_le_not_le a b).mp h).2

theorem lt_irrefl (a : K) : ¬ (a < a) :=
  fun h => not_le_of_lt h (LinearOrderedField.le_refl a)

theorem ne_of_lt {a b : K} (h : a < b) : a ≠ b :=
  fun heq => lt_irrefl a (heq ▸ h)

theorem ne_of_gt {a b : K} (h : b < a) : a ≠ b :=
  fun heq => lt_irrefl b (heq ▸ h)

theorem lt_of_le_of_lt {a b c : K} (hab : a ≤ b) (hbc : b < c) : a < c := by
  rw [LinearOrderedField.lt_iff_le_not_le]
  refine ⟨LinearOrderedField.le_trans hab (le_of_lt hbc), fun hca => ?_⟩
  exact not_le_of_lt hbc (LinearOrderedField.le_trans hca hab)

theorem lt_of_lt_of_le {a b c : K} (hab : a < b) (hbc : b ≤ c) : a < c := by
  rw [LinearOrderedField.lt_iff_le_not_le]
  refine ⟨LinearOrderedField.le_trans (le_of_lt hab) hbc, fun hca => ?_⟩
  exact not_le_of_lt hab (LinearOrderedField.le_trans hbc hca)

theorem lt_trans {a b c : K} (hab : a < b) (hbc : b < c) : a < c :=
  lt_of_le_of_lt (le_of_lt hab) hbc

theorem not_lt_of_le {a b : K} (h : a ≤ b) : ¬ (b < a) :=
  fun hlt => not_le_of_lt hlt h

theorem lt_or_ge (a b : K) : a < b ∨ b ≤ a := by
  by_cases h : b ≤ a
  · exact Or.inr h
  · cases LinearOrderedField.le_total a b with
    | inl hab => exact Or.inl ((LinearOrderedField.lt_iff_le_not_le a b).mpr ⟨hab, h⟩)
    | inr hba => exact absurd hba h

theorem le_of_not_lt {a b : K} (h : ¬ (b < a)) : a ≤ b := by
  cases lt_or_ge b a with
  | inl hlt => exact absurd hlt h
  | inr hle => exact hle

theorem add_le_add_right {a b : K} (h : a ≤ b) (c : K) : a + c ≤ b + c := by
  rw [LinearOrderedField.add_comm a c, LinearOrderedField.add_comm b c]
  exact LinearOrderedField.add_le_add_left h c

theorem add_le_add {a b c d : K} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d :=
  LinearOrderedField.le_trans (add_le_add_right hab c) (LinearOrderedField.add_le_add_left hcd b)

theorem add_lt_add_left {a b : K} (h : a < b) (c : K) : c + a < c + b := by
  rw [LinearOrderedField.lt_iff_le_not_le]
  refine ⟨LinearOrderedField.add_le_add_left (le_of_lt h) c, fun hle => ?_⟩
  have h1 := LinearOrderedField.add_le_add_left hle (-c)
  rw [← LinearOrderedField.add_assoc, ← LinearOrderedField.add_assoc,
      neg_add_cancel, LinearOrderedField.zero_add, LinearOrderedField.zero_add] at h1
  exact not_le_of_lt h h1

theorem add_lt_add_right {a b : K} (h : a < b) (c : K) : a + c < b + c := by
  rw [LinearOrderedField.add_comm a c, LinearOrderedField.add_comm b c]
  exact add_lt_add_left h c

theorem add_lt_add {a b c d : K} (hab : a < b) (hcd : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right hab c) (add_lt_add_left hcd b)

theorem le_of_add_le_add_left {a b c : K} (h : c + a ≤ c + b) : a ≤ b := by
  have h1 := LinearOrderedField.add_le_add_left h (-c)
  rw [← LinearOrderedField.add_assoc, ← LinearOrderedField.add_assoc,
      neg_add_cancel, LinearOrderedField.zero_add, LinearOrderedField.zero_add] at h1
  exact h1

theorem le_of_add_le_add_right {a b c : K} (h : a + c ≤ b + c) : a ≤ b := by
  rw [LinearOrderedField.add_comm a c, LinearOrderedField.add_comm b c] at h
  exact le_of_add_le_add_left h

theorem neg_le_neg {a b : K} (h : a ≤ b) : -b ≤ -a := by
  have h1 := LinearOrderedField.add_le_add_left h (-a + -b)
  have hl : (-a + -b) + a = -b := by
    rw [LinearOrderedField.add_comm (-a) (-b), LinearOrderedField.add_assoc,
        neg_add_cancel, add_zero]
  have hr : (-a + -b) + b = -a := by
    rw [LinearOrderedField.add_assoc, neg_add_cancel, add_zero]
  rw [hl, hr] at h1
  exact h1

theorem neg_lt_neg {a b : K} (h : a < b) : -b < -a := by
  rw [LinearOrderedField.lt_iff_le_not_le]
  refine ⟨neg_le_neg (le_of_lt h), fun hle => ?_⟩
  have h1 := neg_le_neg hle
  rw [neg_neg, neg_neg] at h1
  exact not_le_of_lt h h1

theorem sub_nonneg_of_le {a b : K} (h : b ≤ a) : (0 : K) ≤ a - b := by
  have h1 := add_le_add_right h (-b)
  rw [LinearOrderedField.add_neg_cancel] at h1
  exact h1

theorem le_of_sub_nonneg {a b : K} (h : (0 : K) ≤ a - b) : b ≤ a := by
  have h1 := add_le_add_right h b
  rw [LinearOrderedField.zero_add, sub_add_cancel] at h1
  exact h1

theorem sub_pos_of_lt {a b : K} (h : b < a) : (0 : K) < a - b := by
  have h1 := add_lt_add_right h (-b)
  rw [LinearOrderedField.add_neg_cancel] at h1
  exact h1

theorem lt_of_sub_pos {a b : K} (h : (0 : K) < a - b) : b < a := by
  have h1 := add_lt_add_right h b
  rw [LinearOrderedField.zero_add, sub_add_cancel] at h1
  exact h1

theorem sub_le_sub_left {a b : K} (h : a ≤ b) (c : K) : c - b ≤ c - a :=
  LinearOrderedField.add_le_add_left (neg_le_neg h) c

theorem sub_le_sub_right {a b : K} (h : a ≤ b) (c : K) : a - c ≤ b - c :=
  add_le_add_right h (-c)

theorem sub_lt_sub_left {a b : K} (h : a < b) (c : K) : c - b < c - a :=
  add_lt_add_left (neg_lt_neg h) c

theorem sub_lt_sub_right {a b : K} (h : a < b) (c : K) : a - c < b - c :=
  add_lt_add_right h (-c)

theorem le_add_of_nonneg_right {a b : K} (hb : (0 : K) ≤ b) : a ≤ a + b := by
  have h := LinearOrderedField.add_le_add_left hb a
  rwa [add_zero] at h

theorem le_add_of_nonneg_left {a b : K} (ha : (0 : K) ≤ a) : b ≤ a + b := by
  rw [LinearOrderedField.add_comm]; exact le_add_of_nonneg_right ha

theorem add_nonneg {a b : K} (ha : (0 : K) ≤ a) (hb : (0 : K) ≤ b) : (0 : K) ≤ a + b := by
  have h := add_le_add ha hb
  rwa [LinearOrderedField.zero_add] at h

theorem add_pos_of_pos_of_nonneg {a b : K} (ha : (0 : K) < a) (hb : (0 : K) ≤ b) : (0 : K) < a + b := by
  have h := add_lt_add_right ha b
  rw [LinearOrderedField.zero_add] at h
  exact lt_of_le_of_lt hb h

theorem add_pos_of_nonneg_of_pos {a b : K} (ha : (0 : K) ≤ a) (hb : (0 : K) < b) : (0 : K) < a + b := by
  rw [LinearOrderedField.add_comm]; exact add_pos_of_pos_of_nonneg hb ha

theorem add_pos {a b : K} (ha : (0 : K) < a) (hb : (0 : K) < b) : (0 : K) < a + b :=
  add_pos_of_pos_of_nonneg ha (le_of_lt hb)

theorem mul_le_mul_of_nonneg_left {a b c : K} (hab : a ≤ b) (hc : (0 : K) ≤ c) : c * a ≤ c * b := by
  apply le_of_sub_nonneg
  have h : c * b - c * a = c * (b - a) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, LinearOrderedField.left_distrib, mul_neg]
  rw [h]
  exact LinearOrderedField.mul_nonneg hc (sub_nonneg_of_le hab)

theorem mul_le_mul_of_nonneg_right {a b c : K} (hab : a ≤ b) (hc : (0 : K) ≤ c) : a * c ≤ b * c := by
  rw [LinearOrderedField.mul_comm a c, LinearOrderedField.mul_comm b c]
  exact mul_le_mul_of_nonneg_left hab hc

theorem mul_pos {a b : K} (ha : (0 : K) < a) (hb : (0 : K) < b) : (0 : K) < a * b := by
  have hnn : (0 : K) ≤ a * b := LinearOrderedField.mul_nonneg (le_of_lt ha) (le_of_lt hb)
  rw [LinearOrderedField.lt_iff_le_not_le]
  refine ⟨hnn, fun hle => ?_⟩
  have heq : a * b = 0 := LinearOrderedField.le_antisymm hle hnn
  have hb0 : b = 0 := by
    have h1 : LinearOrderedField.inv a * (a * b) = LinearOrderedField.inv a * 0 := congrArg _ heq
    rw [← LinearOrderedField.mul_assoc, LinearOrderedField.mul_comm (LinearOrderedField.inv a) a,
        LinearOrderedField.mul_inv_cancel a (ne_of_gt ha), LinearOrderedField.one_mul, mul_zero] at h1
    exact h1
  exact ne_of_gt hb hb0

theorem inv_pos {a : K} (ha : (0 : K) < a) : (0 : K) < LinearOrderedField.inv a := by
  cases lt_or_ge (0 : K) (LinearOrderedField.inv a) with
  | inl h => exact h
  | inr hle =>
    have h1 : a * LinearOrderedField.inv a ≤ a * 0 := mul_le_mul_of_nonneg_left hle (le_of_lt ha)
    rw [LinearOrderedField.mul_inv_cancel a (ne_of_gt ha), mul_zero] at h1
    exact absurd LinearOrderedField.zero_lt_one (not_lt_of_le h1)

theorem mul_lt_mul_of_pos_left {a b c : K} (hab : a < b) (hc : (0 : K) < c) : c * a < c * b := by
  apply lt_of_sub_pos
  have h : c * b - c * a = c * (b - a) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, LinearOrderedField.left_distrib, mul_neg]
  rw [h]
  exact mul_pos hc (sub_pos_of_lt hab)

theorem mul_lt_mul_of_pos_right {a b c : K} (hab : a < b) (hc : (0 : K) < c) : a * c < b * c := by
  rw [LinearOrderedField.mul_comm a c, LinearOrderedField.mul_comm b c]
  exact mul_lt_mul_of_pos_left hab hc

theorem ofNat_1 : (ofNat 1 : K) = 1 := LinearOrderedField.zero_add 1
theorem ofNat_2 : (ofNat 2 : K) = 1 + 1 := by change ((0 : K) + 1) + 1 = 1 + 1; rw [LinearOrderedField.zero_add]
theorem ofNat_3 : (ofNat 3 : K) = 1 + 1 + 1 := by change ofNat 2 + 1 = 1 + 1 + 1; rw [ofNat_2]
theorem ofNat_4 : (ofNat 4 : K) = 1 + 1 + 1 + 1 := by change ofNat 3 + 1 = 1 + 1 + 1 + 1; rw [ofNat_3]

theorem zero_lt_two : (0 : K) < ofNat 2 := by
  rw [ofNat_2]
  exact add_pos LinearOrderedField.zero_lt_one LinearOrderedField.zero_lt_one

theorem zero_lt_three : (0 : K) < ofNat 3 := by
  change (0 : K) < ofNat 2 + 1
  exact add_pos zero_lt_two LinearOrderedField.zero_lt_one

theorem zero_lt_four : (0 : K) < ofNat 4 := by
  change (0 : K) < ofNat 3 + 1
  exact add_pos zero_lt_three LinearOrderedField.zero_lt_one

theorem zero_lt_seven : (0 : K) < ofNat 7 := by
  have h5 : (0 : K) < ofNat 5 := add_pos zero_lt_four LinearOrderedField.zero_lt_one
  have h6 : (0 : K) < ofNat 6 := add_pos h5 LinearOrderedField.zero_lt_one
  exact add_pos h6 LinearOrderedField.zero_lt_one

theorem mul_inv_ofNat_2 : (ofNat 2 : K) * invOfNat 2 = 1 :=
  LinearOrderedField.mul_inv_cancel (ofNat 2) (ne_of_gt zero_lt_two)

theorem mul_inv_ofNat_3 : (ofNat 3 : K) * invOfNat 3 = 1 :=
  LinearOrderedField.mul_inv_cancel (ofNat 3) (ne_of_gt zero_lt_three)

theorem mul_inv_ofNat_4 : (ofNat 4 : K) * invOfNat 4 = 1 :=
  LinearOrderedField.mul_inv_cancel (ofNat 4) (ne_of_gt zero_lt_four)

theorem mul_inv_ofNat_7 : (ofNat 7 : K) * invOfNat 7 = 1 :=
  LinearOrderedField.mul_inv_cancel (ofNat 7) (ne_of_gt zero_lt_seven)

theorem half_add_half : (invOfNat 2 : K) + invOfNat 2 = 1 := by
  have h : (1 + 1 : K) * invOfNat 2 = invOfNat 2 + invOfNat 2 := by
    rw [right_distrib, LinearOrderedField.one_mul]
  rw [← h, ← ofNat_2, mul_inv_ofNat_2]

theorem third_add_third_add_third : (invOfNat 3 : K) + invOfNat 3 + invOfNat 3 = 1 := by
  have h : (1 + 1 + 1 : K) * invOfNat 3 = invOfNat 3 + invOfNat 3 + invOfNat 3 := by
    rw [right_distrib, right_distrib, LinearOrderedField.one_mul]
  rw [← h, ← ofNat_3, mul_inv_ofNat_3]

theorem quarter_add_quarter : (invOfNat 4 : K) + invOfNat 4 = invOfNat 2 := by
  have h4 : (invOfNat 4 : K) + invOfNat 4 + (invOfNat 4 + invOfNat 4) = 1 := by
    have h : (1 + 1 + 1 + 1 : K) * invOfNat 4 =
        invOfNat 4 + invOfNat 4 + invOfNat 4 + invOfNat 4 := by
      rw [right_distrib, right_distrib, right_distrib, LinearOrderedField.one_mul]
    rw [← ofNat_4, mul_inv_ofNat_4] at h
    rw [← LinearOrderedField.add_assoc, ← h]
  have hmul : (ofNat 2 : K) * ((invOfNat 4 : K) + invOfNat 4) = (ofNat 2 : K) * invOfNat 2 := by
    rw [ofNat_2, right_distrib, LinearOrderedField.one_mul, h4, ← ofNat_2, mul_inv_ofNat_2]
  have hinv := congrArg (fun x => (invOfNat 2 : K) * x) hmul
  rw [← LinearOrderedField.mul_assoc, ← LinearOrderedField.mul_assoc,
      LinearOrderedField.mul_comm (invOfNat 2) (ofNat 2), mul_inv_ofNat_2,
      LinearOrderedField.one_mul, LinearOrderedField.one_mul] at hinv
  exact hinv

theorem one_sub_half : (1 : K) - invOfNat 2 = invOfNat 2 := by
  apply add_right_cancel (c := (invOfNat 2 : K))
  rw [sub_add_cancel, half_add_half]

theorem half_pos : (0 : K) < invOfNat 2 := inv_pos zero_lt_two
theorem third_pos : (0 : K) < invOfNat 3 := inv_pos zero_lt_three
theorem quarter_pos : (0 : K) < invOfNat 4 := inv_pos zero_lt_four
theorem seventh_pos : (0 : K) < invOfNat 7 := inv_pos zero_lt_seven

theorem third_lt_half : (invOfNat 3 : K) < invOfNat 2 := by
  have h23 : (ofNat 2 : K) < ofNat 3 := by
    change (ofNat 2 : K) < ofNat 2 + 1
    have h := add_lt_add_left (LinearOrderedField.zero_lt_one (K := K)) (ofNat 2)
    rwa [add_zero] at h
  have h1 := mul_lt_mul_of_pos_right h23 (mul_pos (@half_pos K _) (@third_pos K _))
  have hl : (ofNat 2 : K) * (invOfNat 2 * invOfNat 3) = invOfNat 3 := by
    rw [← LinearOrderedField.mul_assoc, mul_inv_ofNat_2, LinearOrderedField.one_mul]
  have hr : (ofNat 3 : K) * (invOfNat 2 * invOfNat 3) = invOfNat 2 := by
    rw [LinearOrderedField.mul_comm (invOfNat 2) (invOfNat 3),
        ← LinearOrderedField.mul_assoc, mul_inv_ofNat_3, LinearOrderedField.one_mul]
  rw [hl, hr] at h1
  exact h1

theorem quarter_lt_third : (invOfNat 4 : K) < invOfNat 3 := by
  have h34 : (ofNat 3 : K) < ofNat 4 := by
    change (ofNat 3 : K) < ofNat 3 + 1
    have h := add_lt_add_left (LinearOrderedField.zero_lt_one (K := K)) (ofNat 3)
    rwa [add_zero] at h
  have h1 := mul_lt_mul_of_pos_right h34 (mul_pos (@third_pos K _) (@quarter_pos K _))
  have hl : (ofNat 3 : K) * (invOfNat 3 * invOfNat 4) = invOfNat 4 := by
    rw [← LinearOrderedField.mul_assoc, mul_inv_ofNat_3, LinearOrderedField.one_mul]
  have hr : (ofNat 4 : K) * (invOfNat 3 * invOfNat 4) = invOfNat 3 := by
    rw [LinearOrderedField.mul_comm (invOfNat 3) (invOfNat 4),
        ← LinearOrderedField.mul_assoc, mul_inv_ofNat_4, LinearOrderedField.one_mul]
  rw [hl, hr] at h1
  exact h1

theorem half_lt_one : (invOfNat 2 : K) < 1 := by
  rw [← half_add_half]
  have h := add_lt_add_left (@half_pos K _) (invOfNat 2)
  rwa [add_zero] at h

theorem third_lt_one : (invOfNat 3 : K) < 1 := lt_trans third_lt_half half_lt_one
theorem quarter_lt_half : (invOfNat 4 : K) < invOfNat 2 := lt_trans quarter_lt_third third_lt_half

theorem zero_lt_five : (0 : K) < ofNat 5 :=
  add_pos zero_lt_four LinearOrderedField.zero_lt_one

theorem zero_lt_six : (0 : K) < ofNat 6 :=
  add_pos zero_lt_five LinearOrderedField.zero_lt_one

theorem mul_inv_ofNat_6 : (ofNat 6 : K) * invOfNat 6 = 1 :=
  LinearOrderedField.mul_inv_cancel (ofNat 6) (ne_of_gt zero_lt_six)

theorem sixth_pos : (0 : K) < invOfNat 6 := inv_pos zero_lt_six

theorem sixth_lt_one : (invOfNat 6 : K) < 1 := by
  have h16 : (1 : K) < ofNat 6 := by
    have h12 : (1 : K) < ofNat 2 := by
      rw [ofNat_2]
      have h := add_lt_add_left (LinearOrderedField.zero_lt_one (K := K)) 1
      rwa [add_zero] at h
    have h23 : (ofNat 2 : K) < ofNat 3 := by
      change (ofNat 2 : K) < ofNat 2 + 1
      have h := add_lt_add_left (LinearOrderedField.zero_lt_one (K := K)) (ofNat 2)
      rwa [add_zero] at h
    have h34 : (ofNat 3 : K) < ofNat 4 := by
      change (ofNat 3 : K) < ofNat 3 + 1
      have h := add_lt_add_left (LinearOrderedField.zero_lt_one (K := K)) (ofNat 3)
      rwa [add_zero] at h
    have h45 : (ofNat 4 : K) < ofNat 5 := by
      change (ofNat 4 : K) < ofNat 4 + 1
      have h := add_lt_add_left (LinearOrderedField.zero_lt_one (K := K)) (ofNat 4)
      rwa [add_zero] at h
    have h56 : (ofNat 5 : K) < ofNat 6 := by
      change (ofNat 5 : K) < ofNat 5 + 1
      have h := add_lt_add_left (LinearOrderedField.zero_lt_one (K := K)) (ofNat 5)
      rwa [add_zero] at h
    exact lt_trans (lt_trans (lt_trans (lt_trans h12 h23) h34) h45) h56
  have h := mul_lt_mul_of_pos_right h16 (@sixth_pos K _)
  rw [LinearOrderedField.one_mul, mul_inv_ofNat_6] at h
  exact h

end LOF
end QuantileMatching
