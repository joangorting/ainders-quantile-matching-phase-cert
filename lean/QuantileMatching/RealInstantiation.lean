/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.

Concrete Pure Zero-Mathlib instantiations of `LinearOrderedField` on:
  1. `ExactRat`: exact rational numbers constructed as a quotient of integer-numerator /
     positive-natural-denominator pairs (zero `Nat.gcd` kernel overhead).
  2. `Real`: complete Archimedean ordered field constructed as Cauchy sequences of
     `ExactRat` modulo null sequences, with a full proof of Dedekind completeness
     (`real_dedekind_complete`).
  3. Concrete specializations of the five headline impossibility, boundary, and positive
     theorems to both `ExactRat` and `Real`.
-/
import QuantileMatching.OrderedField
import QuantileMatching.Impossibility
import QuantileMatching.Boundaries
import QuantileMatching.ZeroQuantileTTC
import QuantileMatching.LargeQuantilePositive

namespace QuantileMatching

open LOF

/-! ### Part 1: Exact Rationals (`ExactRat`, zero `Nat.gcd`) -/

structure RawRat where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace RawRat

def equiv (a b : RawRat) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem equiv_refl (a : RawRat) : equiv a a := rfl
theorem equiv_symm {a b : RawRat} (h : equiv a b) : equiv b a := h.symm
theorem equiv_trans {a b c : RawRat} (hab : equiv a b) (hbc : equiv b c) : equiv a c := by
  unfold equiv at *
  have hbp := b.den_pos; have hb : (b.den : Int) ≠ 0 := by omega
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by grind
  exact Int.eq_of_mul_eq_mul_right hb h1

def setoid : Setoid RawRat :=
  ⟨equiv, ⟨equiv_refl, equiv_symm, equiv_trans⟩⟩

def zero : RawRat := ⟨0, 1, by decide⟩
def one : RawRat := ⟨1, 1, by decide⟩
def ofInt (n : Int) : RawRat := ⟨n, 1, by decide⟩

def add (a b : RawRat) : RawRat :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : RawRat) : RawRat := ⟨-a.num, a.den, a.den_pos⟩

def mul (a b : RawRat) : RawRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def inv (a : RawRat) : RawRat :=
  if _ : a.num > 0 then ⟨(a.den : Int), a.num.natAbs, by omega⟩
  else if _ : a.num < 0 then ⟨-(a.den : Int), a.num.natAbs, by omega⟩
  else zero

def le (a b : RawRat) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

private theorem add_resp {a a' b b' : RawRat} (ha : equiv a a') (hb : equiv b b') :
    equiv (add a b) (add a' b') := by
  unfold equiv add at *; dsimp only
  rw [Int.natCast_mul, Int.natCast_mul]; grind

private theorem neg_resp {a a' : RawRat} (ha : equiv a a') : equiv (neg a) (neg a') := by
  unfold equiv neg at *; dsimp only; grind

private theorem mul_resp {a a' b b' : RawRat} (ha : equiv a a') (hb : equiv b b') :
    equiv (mul a b) (mul a' b') := by
  unfold equiv mul at *; dsimp only
  rw [Int.natCast_mul, Int.natCast_mul]; grind

private theorem inv_resp {a a' : RawRat} (ha : equiv a a') : equiv (inv a) (inv a') := by
  unfold equiv at ha
  have h1 := a.den_pos; have h2 := a'.den_pos
  have had : (0 : Int) < a.den := by omega
  have ha'd : (0 : Int) < a'.den := by omega
  have hsign_pos : a.num > 0 ↔ a'.num > 0 := by
    constructor <;> intro h
    · have h1 : 0 < a.num * (a'.den : Int) := Int.mul_pos h ha'd
      rw [ha] at h1
      by_cases h' : a'.num > 0
      · exact h'
      · have := Int.mul_nonpos_of_nonpos_of_nonneg (a := a'.num) (b := (a.den : Int)) (by omega) (by omega)
        omega
    · have h1 : 0 < a'.num * (a.den : Int) := Int.mul_pos h had
      rw [← ha] at h1
      by_cases h' : a.num > 0
      · exact h'
      · have := Int.mul_nonpos_of_nonpos_of_nonneg (a := a.num) (b := (a'.den : Int)) (by omega) (by omega)
        omega
  have hsign_neg : a.num < 0 ↔ a'.num < 0 := by
    constructor <;> intro h
    · have h1 : a.num * (a'.den : Int) < 0 := Int.mul_neg_of_neg_of_pos h ha'd
      rw [ha] at h1
      by_cases h' : a'.num < 0
      · exact h'
      · have := Int.mul_nonneg (a := a'.num) (b := (a.den : Int)) (by omega) (by omega)
        omega
    · have h1 : a'.num * (a.den : Int) < 0 := Int.mul_neg_of_neg_of_pos h had
      rw [← ha] at h1
      by_cases h' : a.num < 0
      · exact h'
      · have := Int.mul_nonneg (a := a.num) (b := (a'.den : Int)) (by omega) (by omega)
        omega
  unfold inv equiv
  by_cases hp : a.num > 0
  · have hp' := hsign_pos.mp hp
    simp only [hp, hp', ↓reduceDIte]
    have hn : (a.num.natAbs : Int) = a.num := Int.natAbs_of_nonneg (by omega)
    have hn' : (a'.num.natAbs : Int) = a'.num := Int.natAbs_of_nonneg (by omega)
    rw [hn, hn']; grind
  · have hp' : ¬ (a'.num > 0) := fun h => hp (hsign_pos.mpr h)
    by_cases hng : a.num < 0
    · have hng' := hsign_neg.mp hng
      simp only [hp, hp', hng, hng', ↓reduceDIte]
      have hn : (a.num.natAbs : Int) = -a.num := by omega
      have hn' : (a'.num.natAbs : Int) = -a'.num := by omega
      rw [hn, hn']; grind
    · have hng' : ¬ (a'.num < 0) := fun h => hng (hsign_neg.mpr h)
      simp only [hp, hp', hng, hng', ↓reduceDIte]

private theorem le_resp {a a' b b' : RawRat} (ha : equiv a a') (hb : equiv b b') :
    le a b = le a' b' := by
  apply propext
  unfold le equiv at *
  have h1 := a.den_pos; have h2 := b.den_pos; have h3 := a'.den_pos; have h4 := b'.den_pos
  have hpos1 : (0 : Int) < (a'.den : Int) * (b'.den : Int) := Int.mul_pos (by omega) (by omega)
  have hpos2 : (0 : Int) < (a.den : Int) * (b.den : Int) := Int.mul_pos (by omega) (by omega)
  have hmul_eq : ∀ x y p : Int, 0 < p → (x ≤ y ↔ x * p ≤ y * p) := fun x y p hp => by
    constructor
    · intro h; exact Int.mul_le_mul_of_nonneg_right h (by omega)
    · intro h
      by_cases hxy : x ≤ y
      · exact hxy
      · have := Int.mul_lt_mul_of_pos_right (a := y) (b := x) (by omega) hp
        omega
  rw [hmul_eq _ _ ((a'.den : Int) * (b'.den : Int)) hpos1]
  rw [hmul_eq (a'.num * (b'.den : Int)) (b'.num * (a'.den : Int)) ((a.den : Int) * (b.den : Int)) hpos2]
  have hl : a.num * (b.den : Int) * ((a'.den : Int) * (b'.den : Int)) =
            a'.num * (b'.den : Int) * ((a.den : Int) * (b.den : Int)) := by grind
  have hr : b.num * (a.den : Int) * ((a'.den : Int) * (b'.den : Int)) =
            b'.num * (a'.den : Int) * ((a.den : Int) * (b.den : Int)) := by grind
  rw [hl, hr]

end RawRat

/-- Exact rational numbers (quotient of `RawRat`, zero `Nat.gcd`). -/
def ExactRat : Type := Quotient RawRat.setoid

namespace ExactRat

def mk (n : Int) (d : Nat) (hd : 0 < d) : ExactRat := Quotient.mk RawRat.setoid ⟨n, d, hd⟩
def ofInt (n : Int) : ExactRat := Quotient.mk RawRat.setoid (RawRat.ofInt n)

def zero : ExactRat := Quotient.mk RawRat.setoid RawRat.zero
def one : ExactRat := Quotient.mk RawRat.setoid RawRat.one
def add : ExactRat → ExactRat → ExactRat :=
  Quotient.lift₂ (fun a b => Quotient.mk RawRat.setoid (RawRat.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (RawRat.add_resp ha hb))
def neg : ExactRat → ExactRat :=
  Quotient.lift (fun a => Quotient.mk RawRat.setoid (RawRat.neg a))
    (fun _ _ ha => Quotient.sound (RawRat.neg_resp ha))
def mul : ExactRat → ExactRat → ExactRat :=
  Quotient.lift₂ (fun a b => Quotient.mk RawRat.setoid (RawRat.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (RawRat.mul_resp ha hb))
def inv : ExactRat → ExactRat :=
  Quotient.lift (fun a => Quotient.mk RawRat.setoid (RawRat.inv a))
    (fun _ _ ha => Quotient.sound (RawRat.inv_resp ha))
def le : ExactRat → ExactRat → Prop :=
  Quotient.lift₂ RawRat.le (fun _ _ _ _ ha hb => RawRat.le_resp ha hb)
def lt (a b : ExactRat) : Prop := le a b ∧ ¬ le b a

instance : LinearOrderedField ExactRat where
  zero := zero
  one := one
  add := add
  neg := neg
  mul := mul
  inv := inv
  le := le
  lt := lt
  add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun x y z => Quotient.sound <| by
    show RawRat.equiv _ _
    unfold RawRat.equiv RawRat.add; dsimp only
    rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]; grind
  add_comm := fun a b => Quotient.inductionOn₂ a b fun x y => Quotient.sound <| by
    show RawRat.equiv _ _
    unfold RawRat.equiv RawRat.add; dsimp only
    rw [Int.natCast_mul, Int.natCast_mul]; grind
  zero_add := fun a => Quotient.inductionOn a fun x => Quotient.sound <| by
    show RawRat.equiv _ _
    unfold RawRat.equiv RawRat.add RawRat.zero; dsimp only
    rw [Int.natCast_mul]; grind
  add_neg_cancel := fun a => Quotient.inductionOn a fun x => Quotient.sound <| by
    show RawRat.equiv _ _
    unfold RawRat.equiv RawRat.add RawRat.neg RawRat.zero; dsimp only; grind
  mul_assoc := fun a b c => Quotient.inductionOn₃ a b c fun x y z => Quotient.sound <| by
    show RawRat.equiv _ _
    unfold RawRat.equiv RawRat.mul; dsimp only
    rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]; grind
  mul_comm := fun a b => Quotient.inductionOn₂ a b fun x y => Quotient.sound <| by
    show RawRat.equiv _ _
    unfold RawRat.equiv RawRat.mul; dsimp only
    rw [Int.natCast_mul, Int.natCast_mul]; grind
  one_mul := fun a => Quotient.inductionOn a fun x => Quotient.sound <| by
    show RawRat.equiv _ _
    unfold RawRat.equiv RawRat.mul RawRat.one; dsimp only
    rw [Int.natCast_mul]; grind
  mul_inv_cancel := fun a hne => Quotient.inductionOn a (fun x hne => Quotient.sound <| by
    have hx0 : x.num ≠ 0 := by
      intro h0; apply hne; apply Quotient.sound; show RawRat.equiv _ _
      unfold RawRat.equiv RawRat.zero; dsimp only; rw [h0]; simp
    show RawRat.equiv _ _
    unfold RawRat.equiv RawRat.mul RawRat.inv RawRat.one
    by_cases hp : x.num > 0
    · simp only [hp, ↓reduceDIte]
      have hn : (x.num.natAbs : Int) = x.num := Int.natAbs_of_nonneg (by omega)
      rw [Int.natCast_mul, hn]; grind
    · have hng : x.num < 0 := by omega
      simp only [hp, hng, ↓reduceDIte]
      have hn : (x.num.natAbs : Int) = -x.num := by omega
      rw [Int.natCast_mul, hn]; grind) hne
  left_distrib := fun a b c => Quotient.inductionOn₃ a b c fun x y z => Quotient.sound <| by
    show RawRat.equiv _ _
    unfold RawRat.equiv RawRat.mul RawRat.add; dsimp only
    simp only [Int.natCast_mul]; grind
  zero_lt_one := by
    refine ⟨?_, ?_⟩
    · change RawRat.le RawRat.zero RawRat.one; unfold RawRat.le RawRat.zero RawRat.one; decide
    · change ¬ RawRat.le RawRat.one RawRat.zero; unfold RawRat.le RawRat.zero RawRat.one; decide
  le_refl := fun a => Quotient.inductionOn a fun x => by
    change RawRat.le x x; exact Int.le_refl _
  le_trans := fun {a b c} hab hbc => Quotient.inductionOn₃ a b c (fun x y z hxy hyz => by
    change RawRat.le x z
    change RawRat.le x y at hxy; change RawRat.le y z at hyz
    unfold RawRat.le at *
    have hxp := x.den_pos; have hyp := y.den_pos; have hzp := z.den_pos
    have hy : (0 : Int) < y.den := by omega
    have h1 : x.num * (y.den : Int) * (z.den : Int) ≤ y.num * (x.den : Int) * (z.den : Int) :=
      Int.mul_le_mul_of_nonneg_right hxy (by omega)
    have h2 : y.num * (z.den : Int) * (x.den : Int) ≤ z.num * (y.den : Int) * (x.den : Int) :=
      Int.mul_le_mul_of_nonneg_right hyz (by omega)
    have h12 : x.num * (z.den : Int) * (y.den : Int) ≤ z.num * (x.den : Int) * (y.den : Int) := by grind
    by_cases hxz : x.num * (z.den : Int) ≤ z.num * (x.den : Int)
    · exact hxz
    · have := Int.mul_lt_mul_of_pos_right (a := z.num * (x.den : Int)) (b := x.num * (z.den : Int)) (by omega) hy
      omega) hab hbc
  le_antisymm := fun {a b} hab hba => Quotient.inductionOn₂ a b (fun x y hxy hyx => Quotient.sound <| by
    change RawRat.le x y at hxy; change RawRat.le y x at hyx
    unfold RawRat.le at *; show RawRat.equiv x y; unfold RawRat.equiv; omega) hab hba
  le_total := fun a b => Quotient.inductionOn₂ a b fun x y => by
    change RawRat.le x y ∨ RawRat.le y x; unfold RawRat.le; omega
  lt_iff_le_not_le := fun _ _ => Iff.rfl
  add_le_add_left := fun {a b} hab c => Quotient.inductionOn₃ a b c (fun x y z hxy => by
    change RawRat.le (RawRat.add z x) (RawRat.add z y)
    change RawRat.le x y at hxy
    unfold RawRat.le RawRat.add at *; dsimp only
    rw [Int.natCast_mul, Int.natCast_mul]
    have hzd : (0 : Int) ≤ (z.den : Int) * (z.den : Int) := Int.mul_nonneg (by omega) (by omega)
    have h1 : x.num * (y.den : Int) * ((z.den : Int) * (z.den : Int)) ≤
              y.num * (x.den : Int) * ((z.den : Int) * (z.den : Int)) :=
      Int.mul_le_mul_of_nonneg_right hxy hzd
    grind) hab
  mul_nonneg := fun {a b} ha hb => Quotient.inductionOn₂ a b (fun x y hx hy => by
    change RawRat.le RawRat.zero (RawRat.mul x y)
    change RawRat.le RawRat.zero x at hx; change RawRat.le RawRat.zero y at hy
    unfold RawRat.le RawRat.zero RawRat.mul at *; dsimp only at *
    have hxn : 0 ≤ x.num := by omega
    have hyn : 0 ≤ y.num := by omega
    have := Int.mul_nonneg hxn hyn
    omega) ha hb

/-- Absolute value on `ExactRat`. -/
noncomputable def absQ (q : ExactRat) : ExactRat :=
  if Classical.propDecidable ((0 : ExactRat) ≤ q) |>.decide then q else -q

theorem absQ_nonneg (q : ExactRat) : (0 : ExactRat) ≤ absQ q := by
  unfold absQ
  by_cases h : (0 : ExactRat) ≤ q
  · simp [h]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hq : q ≤ 0 := le_of_not_lt (fun hlt => h (le_of_lt hlt))
    have h1 := neg_le_neg hq
    rwa [neg_zero] at h1

theorem le_absQ (q : ExactRat) : q ≤ absQ q := by
  unfold absQ
  by_cases h : (0 : ExactRat) ≤ q
  · simp [h, LinearOrderedField.le_refl]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hq : q ≤ 0 := le_of_not_lt (fun hlt => h (le_of_lt hlt))
    have h1 := neg_le_neg hq; rw [neg_zero] at h1
    exact LinearOrderedField.le_trans hq h1

theorem neg_le_absQ (q : ExactRat) : -q ≤ absQ q := by
  unfold absQ
  by_cases h : (0 : ExactRat) ≤ q
  · simp only [h, decide_true, ↓reduceIte]
    have h1 := neg_le_neg h; rw [neg_zero] at h1
    exact LinearOrderedField.le_trans h1 h
  · simp [h, LinearOrderedField.le_refl]

theorem absQ_neg (q : ExactRat) : absQ (-q) = absQ q := by
  unfold absQ
  by_cases h : (0 : ExactRat) ≤ q
  · by_cases hn : (0 : ExactRat) ≤ -q
    · have h0 : q = 0 := by
        have h1 := neg_le_neg hn; rw [neg_zero, neg_neg] at h1
        exact LinearOrderedField.le_antisymm h1 h
      subst h0; simp [neg_zero]
    · simp [h, hn, neg_neg]
  · have hq : q ≤ 0 := le_of_not_lt (fun hlt => h (le_of_lt hlt))
    have hn : (0 : ExactRat) ≤ -q := by have := neg_le_neg hq; rwa [neg_zero] at this
    simp [h, hn]

theorem absQ_lt_iff {q ε : ExactRat} : absQ q < ε ↔ -ε < q ∧ q < ε := by
  constructor
  · intro h
    refine ⟨?_, lt_of_le_of_lt (le_absQ q) h⟩
    have h1 := lt_of_le_of_lt (neg_le_absQ q) h
    have h2 := neg_lt_neg h1
    rwa [neg_neg] at h2
  · rintro ⟨h1, h2⟩
    unfold absQ
    by_cases h : (0 : ExactRat) ≤ q
    · simpa [h] using h2
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      have h3 := neg_lt_neg h1
      rwa [neg_neg] at h3

theorem absQ_add_le (a b : ExactRat) : absQ (a + b) ≤ absQ a + absQ b := by
  unfold absQ
  by_cases h : (0 : ExactRat) ≤ a + b
  · simp only [h, decide_true, ↓reduceIte]
    exact add_le_add (le_absQ a) (le_absQ b)
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [neg_add]
    exact add_le_add (neg_le_absQ a) (neg_le_absQ b)

theorem absQ_mul (a b : ExactRat) : absQ (a * b) = absQ a * absQ b := by
  unfold absQ
  by_cases ha : (0 : ExactRat) ≤ a <;> by_cases hb : (0 : ExactRat) ≤ b
  · have hab : (0 : ExactRat) ≤ a * b := LinearOrderedField.mul_nonneg ha hb
    simp [ha, hb, hab]
  · have hbn : (0 : ExactRat) ≤ -b := by
      have := neg_le_neg (le_of_not_lt (fun h => hb (le_of_lt h))); rwa [neg_zero] at this
    have hab : a * b ≤ 0 := by
      have h1 := LinearOrderedField.mul_nonneg ha hbn
      rw [mul_neg] at h1
      have h2 := neg_le_neg h1; rwa [neg_zero, neg_neg] at h2
    by_cases hab0 : (0 : ExactRat) ≤ a * b
    · have hz : a * b = 0 := LinearOrderedField.le_antisymm hab hab0
      simp only [ha, hb, hab0, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [mul_neg, hz, neg_zero]
    · simp only [ha, hb, hab0, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, mul_neg]
  · have han : (0 : ExactRat) ≤ -a := by
      have := neg_le_neg (le_of_not_lt (fun h => ha (le_of_lt h))); rwa [neg_zero] at this
    have hab : a * b ≤ 0 := by
      have h1 := LinearOrderedField.mul_nonneg han hb
      rw [neg_mul] at h1
      have h2 := neg_le_neg h1; rwa [neg_zero, neg_neg] at h2
    by_cases hab0 : (0 : ExactRat) ≤ a * b
    · have hz : a * b = 0 := LinearOrderedField.le_antisymm hab hab0
      simp only [ha, hb, hab0, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [neg_mul, hz, neg_zero]
    · simp only [ha, hb, hab0, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, neg_mul]
  · have han : (0 : ExactRat) ≤ -a := by
      have := neg_le_neg (le_of_not_lt (fun h => ha (le_of_lt h))); rwa [neg_zero] at this
    have hbn : (0 : ExactRat) ≤ -b := by
      have := neg_le_neg (le_of_not_lt (fun h => hb (le_of_lt h))); rwa [neg_zero] at this
    have hprod : (-a) * (-b) = a * b := by rw [neg_mul, mul_neg, neg_neg]
    have hab : (0 : ExactRat) ≤ a * b := by rw [← hprod]; exact LinearOrderedField.mul_nonneg han hbn
    simp only [ha, hb, hab, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, hprod]

theorem exists_nat_gt (q : ExactRat) : ∃ n : Nat, q < ofNat n := by
  refine Quotient.inductionOn q fun x => ?_
  refine ⟨x.num.natAbs + 1, ?_⟩
  have hofNat : ∀ m : Nat, (ofNat m : ExactRat) = Quotient.mk RawRat.setoid ⟨(m : Int), 1, by decide⟩ := by
    intro m; induction m with
    | zero => rfl
    | succ k ih =>
      change ofNat k + 1 = _
      rw [ih]; apply Quotient.sound; show RawRat.equiv _ _
      unfold RawRat.equiv RawRat.add RawRat.one; dsimp only; omega
  rw [hofNat]
  change RawRat.le x ⟨(x.num.natAbs + 1 : Nat), 1, by decide⟩ ∧
         ¬ RawRat.le ⟨(x.num.natAbs + 1 : Nat), 1, by decide⟩ x
  unfold RawRat.le; dsimp only
  have hxp := x.den_pos; have hden : (1 : Int) ≤ x.den := by omega
  have hle : x.num ≤ (x.num.natAbs : Int) := Int.le_natAbs
  have hmul : (x.num.natAbs : Int) + 1 ≤ ((x.num.natAbs : Int) + 1) * (x.den : Int) := by
    have hnn : (0 : Int) ≤ (x.num.natAbs : Int) + 1 := by omega
    have h1 := Int.mul_le_mul_of_nonneg_left hden hnn
    rw [Int.mul_one] at h1; exact h1
  have hlt1 : x.num * 1 < ((x.num.natAbs : Int) + 1) * (x.den : Int) := by omega
  have hcast : ((x.num.natAbs + 1 : Nat) : Int) = (x.num.natAbs : Int) + 1 := by omega
  rw [hcast]; constructor <;> omega

theorem pow2_pos (n : Nat) : (0 : ExactRat) < ofNat (2 ^ n) := by
  have h1 : 0 < 2 ^ n := Nat.pow_pos (by decide)
  have hof : (ofNat 0 : ExactRat) < ofNat (2 ^ n) := ofNat_lt_ofNat h1
  exact hof

theorem exists_inv_pow2_lt {ε : ExactRat} (hε : (0 : ExactRat) < ε) :
    ∃ n : Nat, LinearOrderedField.inv (ofNat (2 ^ n)) < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (LinearOrderedField.inv ε)
  have h2N : ∀ m : Nat, m < 2 ^ m := by
    intro m; induction m with
    | zero => decide
    | succ k ih =>
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
      omega
  have hlt : LinearOrderedField.inv ε < ofNat (2 ^ N) := lt_trans hN (ofNat_lt_ofNat (h2N N))
  refine ⟨N, ?_⟩
  have hpos := mul_pos hε (inv_pos (pow2_pos N))
  have h1 := mul_lt_mul_of_pos_right hlt hpos
  have hl : LinearOrderedField.inv ε * (ε * LinearOrderedField.inv (ofNat (2 ^ N))) =
            LinearOrderedField.inv (ofNat (2 ^ N)) := by
    rw [← LinearOrderedField.mul_assoc, LinearOrderedField.mul_comm (LinearOrderedField.inv ε) ε,
        LinearOrderedField.mul_inv_cancel ε (ne_of_gt hε), LinearOrderedField.one_mul]
  have hr : (ofNat (2 ^ N) : ExactRat) * (ε * LinearOrderedField.inv (ofNat (2 ^ N))) = ε := by
    rw [LinearOrderedField.mul_comm ε (LinearOrderedField.inv (ofNat (2 ^ N))),
        ← LinearOrderedField.mul_assoc,
        LinearOrderedField.mul_inv_cancel (ofNat (2 ^ N)) (ne_of_gt (pow2_pos N)),
        LinearOrderedField.one_mul]
  rwa [hl, hr] at h1

theorem half_mul_lt {ε : ExactRat} (hε : (0 : ExactRat) < ε) : (0 : ExactRat) < ε * invOfNat 2 :=
  mul_pos hε half_pos

theorem half_add_half_mul (a : ExactRat) : a * invOfNat 2 + a * invOfNat 2 = a := by
  rw [← LinearOrderedField.left_distrib, half_add_half, mul_one]

theorem ofNat_mul_eq (a b : Nat) : (ofNat (a * b) : ExactRat) = ofNat a * ofNat b := by
  induction b with
  | zero => simp only [Nat.mul_zero]; change (0 : ExactRat) = ofNat a * 0; rw [mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, ofNat_add, ih]
    change ofNat a * ofNat k + ofNat a = ofNat a * (ofNat k + 1)
    rw [LinearOrderedField.left_distrib, mul_one]

end ExactRat

/-! ### Part 2: Complete Archimedean Ordered Field `Real` (Cauchy Reals) -/

open ExactRat

/-- A Cauchy sequence of `ExactRat`. -/
structure CauchySeq where
  seq : Nat → ExactRat
  isCauchy : ∀ ε : ExactRat, (0 : ExactRat) < ε →
    ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → absQ (seq m - seq n) < ε

namespace CauchySeq

def equiv (a b : CauchySeq) : Prop :=
  ∀ ε : ExactRat, (0 : ExactRat) < ε →
    ∃ N : Nat, ∀ n : Nat, N ≤ n → absQ (a.seq n - b.seq n) < ε

theorem equiv_refl (a : CauchySeq) : equiv a a := fun ε hε =>
  ⟨0, fun n _ => by rw [sub_self]; unfold absQ; simp [LinearOrderedField.le_refl, hε]⟩

theorem equiv_symm {a b : CauchySeq} (h : equiv a b) : equiv b a := fun ε hε => by
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  have heq : b.seq n - a.seq n = -(a.seq n - b.seq n) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, LinearOrderedField.add_comm]
  rw [heq, absQ_neg]; exact hN n hn

theorem equiv_trans {a b c : CauchySeq} (hab : equiv a b) (hbc : equiv b c) : equiv a c :=
  fun ε hε => by
    obtain ⟨N1, hN1⟩ := hab (ε * invOfNat 2) (half_mul_lt hε)
    obtain ⟨N2, hN2⟩ := hbc (ε * invOfNat 2) (half_mul_lt hε)
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have hsplit : a.seq n - c.seq n = (a.seq n - b.seq n) + (b.seq n - c.seq n) := by
      simp only [sub_eq_add_neg, LinearOrderedField.add_assoc]
      rw [← LinearOrderedField.add_assoc (-b.seq n) (b.seq n) (-c.seq n), neg_add_cancel, LinearOrderedField.zero_add]
    rw [hsplit]
    have htri := absQ_add_le (a.seq n - b.seq n) (b.seq n - c.seq n)
    have hlt := add_lt_add (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
                           (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
    rw [half_add_half_mul] at hlt
    exact lt_of_le_of_lt htri hlt

def setoid : Setoid CauchySeq :=
  ⟨equiv, ⟨equiv_refl, equiv_symm, equiv_trans⟩⟩

def const (q : ExactRat) : CauchySeq :=
  ⟨fun _ => q, fun ε hε => ⟨0, fun _ _ _ _ => by rw [sub_self]; unfold absQ; simp [LinearOrderedField.le_refl, hε]⟩⟩

theorem bounded (a : CauchySeq) : ∃ B : ExactRat, (0 : ExactRat) < B ∧ ∀ n : Nat, absQ (a.seq n) ≤ B := by
  obtain ⟨N, hN⟩ := a.isCauchy 1 (LinearOrderedField.zero_lt_one (K := ExactRat))
  -- Bound the finite prefix `0..N` recursively.
  have hfin : ∀ k : Nat, ∃ M : ExactRat, (0 : ExactRat) < M ∧ ∀ i : Nat, i ≤ k → absQ (a.seq i) ≤ M := by
    intro k; induction k with
    | zero =>
      refine ⟨absQ (a.seq 0) + 1, add_pos_of_nonneg_of_pos (absQ_nonneg _) (LinearOrderedField.zero_lt_one (K := ExactRat)), fun i hi => ?_⟩
      have hi0 : i = 0 := by omega
      subst hi0; exact le_add_of_nonneg_right (le_of_lt (LinearOrderedField.zero_lt_one (K := ExactRat)))
    | succ m ihm =>
      obtain ⟨M, hMp, hM⟩ := ihm
      refine ⟨M + absQ (a.seq (m + 1)), add_pos_of_pos_of_nonneg hMp (absQ_nonneg _), fun i hi => ?_⟩
      by_cases him : i ≤ m
      · exact LinearOrderedField.le_trans (hM i him) (le_add_of_nonneg_right (absQ_nonneg _))
      · have heq : i = m + 1 := by omega
        subst heq; exact le_add_of_nonneg_left (le_of_lt hMp)
  obtain ⟨M, hMp, hM⟩ := hfin N
  refine ⟨M + 1, add_pos hMp (LinearOrderedField.zero_lt_one (K := ExactRat)), fun n => ?_⟩
  by_cases hn : n ≤ N
  · exact LinearOrderedField.le_trans (hM n hn) (le_add_of_nonneg_right (le_of_lt (LinearOrderedField.zero_lt_one (K := ExactRat))))
  · have hge : N ≤ n := by omega
    have hsplit : a.seq n = (a.seq n - a.seq N) + a.seq N := (sub_add_cancel _ _).symm
    rw [hsplit]
    have htri := absQ_add_le (a.seq n - a.seq N) (a.seq N)
    have h1 := le_of_lt (hN n N hge (Nat.le_refl N))
    have h2 := hM N (Nat.le_refl N)
    have hsum := add_le_add h1 h2
    rw [LinearOrderedField.add_comm (1 : ExactRat) M] at hsum
    exact LinearOrderedField.le_trans htri hsum

def add (a b : CauchySeq) : CauchySeq :=
  ⟨fun n => a.seq n + b.seq n, fun ε hε => by
    obtain ⟨N1, hN1⟩ := a.isCauchy (ε * invOfNat 2) (half_mul_lt hε)
    obtain ⟨N2, hN2⟩ := b.isCauchy (ε * invOfNat 2) (half_mul_lt hε)
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have hsplit : (a.seq m + b.seq m) - (a.seq n + b.seq n) =
                  (a.seq m - a.seq n) + (b.seq m - b.seq n) := by
      simp only [sub_eq_add_neg, neg_add, LinearOrderedField.add_assoc]
      rw [LinearOrderedField.add_comm (b.seq m) (-a.seq n + -b.seq n),
          LinearOrderedField.add_assoc (-a.seq n) (-b.seq n) (b.seq m),
          LinearOrderedField.add_comm (-b.seq n) (b.seq m)]
    rw [hsplit]
    have hlt := add_lt_add (hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn))
                           (hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn))
    rw [half_add_half_mul] at hlt
    exact lt_of_le_of_lt (absQ_add_le _ _) hlt⟩

def neg (a : CauchySeq) : CauchySeq :=
  ⟨fun n => -a.seq n, fun ε hε => by
    obtain ⟨N, hN⟩ := a.isCauchy ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have heq : -a.seq m - -a.seq n = -(a.seq m - a.seq n) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, neg_add]
    rw [heq, absQ_neg]; exact hN m n hm hn⟩

def mul (a b : CauchySeq) : CauchySeq :=
  ⟨fun n => a.seq n * b.seq n, fun ε hε => by
    obtain ⟨Ba, hBap, hBa⟩ := a.bounded
    obtain ⟨Bb, hBbp, hBb⟩ := b.bounded
    have hεa : (0 : ExactRat) < (ε * invOfNat 2) * LinearOrderedField.inv Bb :=
      mul_pos (half_mul_lt hε) (inv_pos hBbp)
    have hεb : (0 : ExactRat) < (ε * invOfNat 2) * LinearOrderedField.inv Ba :=
      mul_pos (half_mul_lt hε) (inv_pos hBap)
    obtain ⟨N1, hN1⟩ := a.isCauchy _ hεa
    obtain ⟨N2, hN2⟩ := b.isCauchy _ hεb
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have hsplit : a.seq m * b.seq m - a.seq n * b.seq n =
                  (a.seq m - a.seq n) * b.seq m + a.seq n * (b.seq m - b.seq n) := by
      simp only [sub_eq_add_neg, right_distrib, LinearOrderedField.left_distrib, neg_mul, mul_neg,
                 LinearOrderedField.add_assoc]
      rw [← LinearOrderedField.add_assoc (-(a.seq n * b.seq m)) (a.seq n * b.seq m) (-(a.seq n * b.seq n)),
          neg_add_cancel, LinearOrderedField.zero_add]
    rw [hsplit]
    have h1 : absQ ((a.seq m - a.seq n) * b.seq m) < ε * invOfNat 2 := by
      rw [absQ_mul]
      have hlt1 := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
      have hle1 := mul_le_mul_of_nonneg_left (hBb m) (absQ_nonneg (a.seq m - a.seq n))
      have hlt2 := mul_lt_mul_of_pos_right hlt1 hBbp
      rw [LinearOrderedField.mul_assoc,
          LinearOrderedField.mul_comm (LinearOrderedField.inv Bb) Bb,
          LinearOrderedField.mul_inv_cancel Bb (ne_of_gt hBbp), mul_one] at hlt2
      exact lt_of_le_of_lt hle1 hlt2
    have h2 : absQ (a.seq n * (b.seq m - b.seq n)) < ε * invOfNat 2 := by
      rw [absQ_mul]
      have hlt1 := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
      have hle1 := mul_le_mul_of_nonneg_right (hBa n) (absQ_nonneg (b.seq m - b.seq n))
      have hlt2 := mul_lt_mul_of_pos_left hlt1 hBap
      rw [LinearOrderedField.mul_comm Ba ((ε * invOfNat 2) * LinearOrderedField.inv Ba),
          LinearOrderedField.mul_assoc,
          LinearOrderedField.mul_comm (LinearOrderedField.inv Ba) Ba,
          LinearOrderedField.mul_inv_cancel Ba (ne_of_gt hBap), mul_one] at hlt2
      exact lt_of_le_of_lt hle1 hlt2
    have hsum := add_lt_add h1 h2
    rw [half_add_half_mul] at hsum
    exact lt_of_le_of_lt (absQ_add_le _ _) hsum⟩

def pos (a : CauchySeq) : Prop :=
  ∃ δ : ExactRat, (0 : ExactRat) < δ ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → δ ≤ a.seq n

def le (a b : CauchySeq) : Prop := ¬ pos (add a (neg b))

theorem not_equiv_zero_bounded_away {a : CauchySeq} (hne : ¬ equiv a (const 0)) :
    ∃ δ : ExactRat, (0 : ExactRat) < δ ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → δ ≤ absQ (a.seq n) := by
  have hex : ∃ ε : ExactRat, (0 : ExactRat) < ε ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ ε ≤ absQ (a.seq n) := by
    apply Classical.byContradiction
    intro hno
    apply hne
    intro ε hε
    apply Classical.byContradiction
    intro hnoN
    apply hno
    refine ⟨ε, hε, fun N => ?_⟩
    apply Classical.byContradiction
    intro hno2
    apply hnoN
    refine ⟨N, fun n hn => ?_⟩
    rw [const, sub_zero]
    cases lt_or_ge (absQ (a.seq n)) ε with
    | inl hlt => exact hlt
    | inr hge => exact absurd ⟨n, hn, hge⟩ hno2
  obtain ⟨ε, hε, hinf⟩ := hex
  obtain ⟨N1, hN1⟩ := a.isCauchy (ε * invOfNat 2) (half_mul_lt hε)
  obtain ⟨n₀, hn₀, hge⟩ := hinf N1
  refine ⟨ε * invOfNat 2, half_mul_lt hε, N1, fun n hn => ?_⟩
  have hsplit : a.seq n₀ = (a.seq n₀ - a.seq n) + a.seq n := (sub_add_cancel _ _).symm
  have htri : absQ (a.seq n₀) ≤ absQ (a.seq n₀ - a.seq n) + absQ (a.seq n) := by
    have := absQ_add_le (a.seq n₀ - a.seq n) (a.seq n); rwa [← hsplit] at this
  have h1 := LinearOrderedField.le_trans hge htri
  have h2 := le_of_lt (hN1 n₀ n hn₀ hn)
  have h3 := LinearOrderedField.le_trans h1 (add_le_add_right h2 (absQ (a.seq n)))
  have h3' : ε * invOfNat 2 + ε * invOfNat 2 ≤ ε * invOfNat 2 + absQ (a.seq n) := by
    rwa [half_add_half_mul]
  exact le_of_add_le_add_left h3'

noncomputable def inv (a : CauchySeq) : CauchySeq :=
  letI := Classical.propDecidable (¬ equiv a (const 0))
  if hne : ¬ equiv a (const 0) then
    ⟨fun n => LinearOrderedField.inv (a.seq n), fun ε hε => by
      obtain ⟨δ, hδ, N1, hN1⟩ := not_equiv_zero_bounded_away hne
      have hδ2 : (0 : ExactRat) < δ * δ := mul_pos hδ hδ
      obtain ⟨N2, hN2⟩ := a.isCauchy (ε * (δ * δ)) (mul_pos hε hδ2)
      refine ⟨max N1 N2, fun m n hm hn => ?_⟩
      have hm1 := hN1 m (Nat.le_trans (Nat.le_max_left _ _) hm)
      have hn1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
      have hmn := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
      have hm0 : a.seq m ≠ 0 := fun e => by
        rw [e] at hm1; unfold absQ at hm1; simp [LinearOrderedField.le_refl] at hm1
        exact not_lt_of_le hm1 hδ
      have hn0 : a.seq n ≠ 0 := fun e => by
        rw [e] at hn1; unfold absQ at hn1; simp [LinearOrderedField.le_refl] at hn1
        exact not_lt_of_le hn1 hδ
      have hid : LinearOrderedField.inv (a.seq m) - LinearOrderedField.inv (a.seq n) =
                 (a.seq n - a.seq m) * (LinearOrderedField.inv (a.seq m) * LinearOrderedField.inv (a.seq n)) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, right_distrib, neg_mul]
        have t1 : a.seq n * (LinearOrderedField.inv (a.seq m) * LinearOrderedField.inv (a.seq n)) =
                  LinearOrderedField.inv (a.seq m) := by
          rw [LinearOrderedField.mul_comm (LinearOrderedField.inv (a.seq m)),
              ← LinearOrderedField.mul_assoc, LinearOrderedField.mul_inv_cancel _ hn0, LinearOrderedField.one_mul]
        have t2 : a.seq m * (LinearOrderedField.inv (a.seq m) * LinearOrderedField.inv (a.seq n)) =
                  LinearOrderedField.inv (a.seq n) := by
          rw [← LinearOrderedField.mul_assoc, LinearOrderedField.mul_inv_cancel _ hm0, LinearOrderedField.one_mul]
        rw [t1, t2]
      rw [hid, absQ_mul]
      have habs_inv : ∀ q : ExactRat, q ≠ 0 → absQ (LinearOrderedField.inv q) = LinearOrderedField.inv (absQ q) := by
        intro q hq0
        have haq_pos : (0 : ExactRat) < absQ q := by
          cases lt_or_ge (0 : ExactRat) (absQ q) with
          | inl h => exact h
          | inr hle =>
            have h0 := LinearOrderedField.le_antisymm hle (absQ_nonneg q)
            unfold absQ at h0
            by_cases h : (0 : ExactRat) ≤ q
            · simp [h] at h0; exact absurd h0 hq0
            · simp [h] at h0; have := congrArg (fun x => -x) h0; rw [neg_neg, neg_zero] at this; exact absurd this hq0
        have hmul1 : absQ q * absQ (LinearOrderedField.inv q) = 1 := by
          rw [← absQ_mul, LinearOrderedField.mul_inv_cancel q hq0]
          unfold absQ; simp [le_of_lt (LinearOrderedField.zero_lt_one (K := ExactRat))]
        have h1 := congrArg (fun x => LinearOrderedField.inv (absQ q) * x) hmul1
        rw [← LinearOrderedField.mul_assoc, LinearOrderedField.mul_comm (LinearOrderedField.inv (absQ q)),
            LinearOrderedField.mul_inv_cancel (absQ q) (ne_of_gt haq_pos),
            LinearOrderedField.one_mul, mul_one] at h1
        exact h1
      rw [absQ_mul, habs_inv _ hm0, habs_inv _ hn0]
      have hinv_le : ∀ x : ExactRat, δ ≤ x → LinearOrderedField.inv x ≤ LinearOrderedField.inv δ := by
        intro x hx
        have hxp : (0 : ExactRat) < x := lt_of_lt_of_le hδ hx
        have h := mul_le_mul_of_nonneg_right hx (le_of_lt (mul_pos (inv_pos hxp) (inv_pos hδ)))
        have hl : δ * (LinearOrderedField.inv x * LinearOrderedField.inv δ) = LinearOrderedField.inv x := by
          rw [LinearOrderedField.mul_comm (LinearOrderedField.inv x), ← LinearOrderedField.mul_assoc,
              LinearOrderedField.mul_inv_cancel δ (ne_of_gt hδ), LinearOrderedField.one_mul]
        have hr : x * (LinearOrderedField.inv x * LinearOrderedField.inv δ) = LinearOrderedField.inv δ := by
          rw [← LinearOrderedField.mul_assoc, LinearOrderedField.mul_inv_cancel x (ne_of_gt hxp), LinearOrderedField.one_mul]
        rwa [hl, hr] at h
      have hle_prod : LinearOrderedField.inv (absQ (a.seq m)) * LinearOrderedField.inv (absQ (a.seq n)) ≤
                      LinearOrderedField.inv δ * LinearOrderedField.inv δ := by
        have h1 := hinv_le _ hm1
        have h2 := hinv_le _ hn1
        exact LinearOrderedField.le_trans
          (mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos (lt_of_lt_of_le hδ hn1))))
          (mul_le_mul_of_nonneg_left h2 (le_of_lt (inv_pos hδ)))
      have hdiff_eq : absQ (a.seq n - a.seq m) = absQ (a.seq m - a.seq n) := by
        have : a.seq n - a.seq m = -(a.seq m - a.seq n) := by
          rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, LinearOrderedField.add_comm]
        rw [this, absQ_neg]
      rw [hdiff_eq]
      have h1 := mul_le_mul_of_nonneg_left hle_prod (absQ_nonneg (a.seq m - a.seq n))
      have h2 := mul_lt_mul_of_pos_right hmn (mul_pos (inv_pos hδ) (inv_pos hδ))
      have hcancel : (ε * (δ * δ)) * (LinearOrderedField.inv δ * LinearOrderedField.inv δ) = ε := by
        rw [LinearOrderedField.mul_assoc ε (δ * δ)]
        have hdd : (δ * δ) * (LinearOrderedField.inv δ * LinearOrderedField.inv δ) = 1 := by
          rw [LinearOrderedField.mul_assoc δ δ, ← LinearOrderedField.mul_assoc δ (LinearOrderedField.inv δ),
              LinearOrderedField.mul_inv_cancel δ (ne_of_gt hδ), LinearOrderedField.one_mul,
              LinearOrderedField.mul_inv_cancel δ (ne_of_gt hδ)]
        rw [hdd, mul_one]
      rw [hcancel] at h2
      exact lt_of_le_of_lt h1 h2⟩
  else const 0

theorem add_resp {a a' b b' : CauchySeq} (ha : equiv a a') (hb : equiv b b') :
    equiv (add a b) (add a' b') := fun ε hε => by
  obtain ⟨N1, hN1⟩ := ha (ε * invOfNat 2) (half_mul_lt hε)
  obtain ⟨N2, hN2⟩ := hb (ε * invOfNat 2) (half_mul_lt hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hsplit : (a.seq n + b.seq n) - (a'.seq n + b'.seq n) =
                (a.seq n - a'.seq n) + (b.seq n - b'.seq n) := by
    simp only [sub_eq_add_neg, neg_add, LinearOrderedField.add_assoc]
    rw [LinearOrderedField.add_comm (b.seq n) (-a'.seq n + -b'.seq n),
        LinearOrderedField.add_assoc (-a'.seq n) (-b'.seq n) (b.seq n),
        LinearOrderedField.add_comm (-b'.seq n) (b.seq n)]
  change absQ ((a.seq n + b.seq n) - (a'.seq n + b'.seq n)) < ε
  rw [hsplit]
  have hlt := add_lt_add (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
                         (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
  rw [half_add_half_mul] at hlt
  exact lt_of_le_of_lt (absQ_add_le _ _) hlt

theorem neg_resp {a a' : CauchySeq} (ha : equiv a a') : equiv (neg a) (neg a') := fun ε hε => by
  obtain ⟨N, hN⟩ := ha ε hε
  refine ⟨N, fun n hn => ?_⟩
  change absQ (-a.seq n - -a'.seq n) < ε
  have heq : -a.seq n - -a'.seq n = -(a.seq n - a'.seq n) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add]
  rw [heq, absQ_neg]; exact hN n hn

theorem mul_resp {a a' b b' : CauchySeq} (ha : equiv a a') (hb : equiv b b') :
    equiv (mul a b) (mul a' b') := fun ε hε => by
  obtain ⟨Ba, hBap, hBa⟩ := a'.bounded
  obtain ⟨Bb, hBbp, hBb⟩ := b.bounded
  obtain ⟨N1, hN1⟩ := ha ((ε * invOfNat 2) * LinearOrderedField.inv Bb) (mul_pos (half_mul_lt hε) (inv_pos hBbp))
  obtain ⟨N2, hN2⟩ := hb ((ε * invOfNat 2) * LinearOrderedField.inv Ba) (mul_pos (half_mul_lt hε) (inv_pos hBap))
  refine ⟨max N1 N2, fun n hn => ?_⟩
  change absQ (a.seq n * b.seq n - a'.seq n * b'.seq n) < ε
  have hsplit : a.seq n * b.seq n - a'.seq n * b'.seq n =
                (a.seq n - a'.seq n) * b.seq n + a'.seq n * (b.seq n - b'.seq n) := by
    simp only [sub_eq_add_neg, right_distrib, LinearOrderedField.left_distrib, neg_mul, mul_neg,
               LinearOrderedField.add_assoc]
    rw [← LinearOrderedField.add_assoc (-(a'.seq n * b.seq n)) (a'.seq n * b.seq n) (-(a'.seq n * b'.seq n)),
        neg_add_cancel, LinearOrderedField.zero_add]
  rw [hsplit]
  have h1 : absQ ((a.seq n - a'.seq n) * b.seq n) < ε * invOfNat 2 := by
    rw [absQ_mul]
    have hlt1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have hle1 := mul_le_mul_of_nonneg_left (hBb n) (absQ_nonneg (a.seq n - a'.seq n))
    have hlt2 := mul_lt_mul_of_pos_right hlt1 hBbp
    rw [LinearOrderedField.mul_assoc, LinearOrderedField.mul_comm (LinearOrderedField.inv Bb) Bb,
        LinearOrderedField.mul_inv_cancel Bb (ne_of_gt hBbp), mul_one] at hlt2
    exact lt_of_le_of_lt hle1 hlt2
  have h2 : absQ (a'.seq n * (b.seq n - b'.seq n)) < ε * invOfNat 2 := by
    rw [absQ_mul]
    have hlt1 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hle1 := mul_le_mul_of_nonneg_right (hBa n) (absQ_nonneg (b.seq n - b'.seq n))
    have hlt2 := mul_lt_mul_of_pos_left hlt1 hBap
    rw [LinearOrderedField.mul_comm Ba ((ε * invOfNat 2) * LinearOrderedField.inv Ba),
        LinearOrderedField.mul_assoc, LinearOrderedField.mul_comm (LinearOrderedField.inv Ba) Ba,
        LinearOrderedField.mul_inv_cancel Ba (ne_of_gt hBap), mul_one] at hlt2
    exact lt_of_le_of_lt hle1 hlt2
  have hsum := add_lt_add h1 h2
  rw [half_add_half_mul] at hsum
  exact lt_of_le_of_lt (absQ_add_le _ _) hsum

theorem inv_resp {a a' : CauchySeq} (ha : equiv a a') : equiv (inv a) (inv a') := by
  by_cases hne : ¬ equiv a (const 0)
  · have hne' : ¬ equiv a' (const 0) := fun h0 => hne (equiv_trans ha h0)
    unfold inv
    simp [hne, hne']
    intro ε hε
    obtain ⟨δ1, hδ1, N1, hN1⟩ := not_equiv_zero_bounded_away hne
    obtain ⟨δ2, hδ2, N2, hN2⟩ := not_equiv_zero_bounded_away hne'
    obtain ⟨N3, hN3⟩ := ha (ε * (δ1 * δ2)) (mul_pos hε (mul_pos hδ1 hδ2))
    refine ⟨max (max N1 N2) N3, fun n hn => ?_⟩
    have hn1 := hN1 n (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hn)
    have hn2 := hN2 n (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hn)
    have hn3 := hN3 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    have ha0 : a.seq n ≠ 0 := fun e => by
      rw [e] at hn1; unfold absQ at hn1; simp [LinearOrderedField.le_refl] at hn1
      exact not_lt_of_le hn1 hδ1
    have ha'0 : a'.seq n ≠ 0 := fun e => by
      rw [e] at hn2; unfold absQ at hn2; simp [LinearOrderedField.le_refl] at hn2
      exact not_lt_of_le hn2 hδ2
    change absQ (LinearOrderedField.inv (a.seq n) - LinearOrderedField.inv (a'.seq n)) < ε
    have hid : LinearOrderedField.inv (a.seq n) - LinearOrderedField.inv (a'.seq n) =
               (a'.seq n - a.seq n) * (LinearOrderedField.inv (a.seq n) * LinearOrderedField.inv (a'.seq n)) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, right_distrib, neg_mul]
      have t1 : a'.seq n * (LinearOrderedField.inv (a.seq n) * LinearOrderedField.inv (a'.seq n)) =
                LinearOrderedField.inv (a.seq n) := by
        rw [LinearOrderedField.mul_comm (LinearOrderedField.inv (a.seq n)),
            ← LinearOrderedField.mul_assoc, LinearOrderedField.mul_inv_cancel _ ha'0, LinearOrderedField.one_mul]
      have t2 : a.seq n * (LinearOrderedField.inv (a.seq n) * LinearOrderedField.inv (a'.seq n)) =
                LinearOrderedField.inv (a'.seq n) := by
        rw [← LinearOrderedField.mul_assoc, LinearOrderedField.mul_inv_cancel _ ha0, LinearOrderedField.one_mul]
      rw [t1, t2]
    have habs_inv : ∀ q : ExactRat, q ≠ 0 → absQ (LinearOrderedField.inv q) = LinearOrderedField.inv (absQ q) := by
      intro q hq0
      have haq_pos : (0 : ExactRat) < absQ q := by
        cases lt_or_ge (0 : ExactRat) (absQ q) with
        | inl h => exact h
        | inr hle =>
          have h0 := LinearOrderedField.le_antisymm hle (absQ_nonneg q)
          unfold absQ at h0
          by_cases h : (0 : ExactRat) ≤ q
          · simp [h] at h0; exact absurd h0 hq0
          · simp [h] at h0; have := congrArg (fun x => -x) h0; rw [neg_neg, neg_zero] at this; exact absurd this hq0
      have hmul1 : absQ q * absQ (LinearOrderedField.inv q) = 1 := by
        rw [← absQ_mul, LinearOrderedField.mul_inv_cancel q hq0]
        unfold absQ; simp [le_of_lt (LinearOrderedField.zero_lt_one (K := ExactRat))]
      have h1 := congrArg (fun x => LinearOrderedField.inv (absQ q) * x) hmul1
      rw [← LinearOrderedField.mul_assoc, LinearOrderedField.mul_comm (LinearOrderedField.inv (absQ q)),
          LinearOrderedField.mul_inv_cancel (absQ q) (ne_of_gt haq_pos),
          LinearOrderedField.one_mul, mul_one] at h1
      exact h1
    have hinv_le : ∀ δ x : ExactRat, (0 : ExactRat) < δ → δ ≤ x →
        LinearOrderedField.inv x ≤ LinearOrderedField.inv δ := by
      intro δ x hδ hx
      have hxp : (0 : ExactRat) < x := lt_of_lt_of_le hδ hx
      have h := mul_le_mul_of_nonneg_right hx (le_of_lt (mul_pos (inv_pos hxp) (inv_pos hδ)))
      have hl : δ * (LinearOrderedField.inv x * LinearOrderedField.inv δ) = LinearOrderedField.inv x := by
        rw [LinearOrderedField.mul_comm (LinearOrderedField.inv x), ← LinearOrderedField.mul_assoc,
            LinearOrderedField.mul_inv_cancel δ (ne_of_gt hδ), LinearOrderedField.one_mul]
      have hr : x * (LinearOrderedField.inv x * LinearOrderedField.inv δ) = LinearOrderedField.inv δ := by
        rw [← LinearOrderedField.mul_assoc, LinearOrderedField.mul_inv_cancel x (ne_of_gt hxp), LinearOrderedField.one_mul]
      rwa [hl, hr] at h
    rw [hid, absQ_mul, absQ_mul, habs_inv _ ha0, habs_inv _ ha'0]
    have hle_prod : LinearOrderedField.inv (absQ (a.seq n)) * LinearOrderedField.inv (absQ (a'.seq n)) ≤
                    LinearOrderedField.inv δ1 * LinearOrderedField.inv δ2 :=
      LinearOrderedField.le_trans
        (mul_le_mul_of_nonneg_right (hinv_le δ1 _ hδ1 hn1) (le_of_lt (inv_pos (lt_of_lt_of_le hδ2 hn2))))
        (mul_le_mul_of_nonneg_left (hinv_le δ2 _ hδ2 hn2) (le_of_lt (inv_pos hδ1)))
    have hdiff_eq : absQ (a'.seq n - a.seq n) = absQ (a.seq n - a'.seq n) := by
      have : a'.seq n - a.seq n = -(a.seq n - a'.seq n) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, LinearOrderedField.add_comm]
      rw [this, absQ_neg]
    rw [hdiff_eq]
    have h1 := mul_le_mul_of_nonneg_left hle_prod (absQ_nonneg (a.seq n - a'.seq n))
    have h2 := mul_lt_mul_of_pos_right hn3 (mul_pos (inv_pos hδ1) (inv_pos hδ2))
    have hcancel : (ε * (δ1 * δ2)) * (LinearOrderedField.inv δ1 * LinearOrderedField.inv δ2) = ε := by
      rw [LinearOrderedField.mul_assoc ε (δ1 * δ2)]
      have hdd : (δ1 * δ2) * (LinearOrderedField.inv δ1 * LinearOrderedField.inv δ2) = 1 := by
        rw [LinearOrderedField.mul_assoc δ1 δ2,
            LinearOrderedField.mul_comm δ2 (LinearOrderedField.inv δ1 * LinearOrderedField.inv δ2),
            LinearOrderedField.mul_assoc (LinearOrderedField.inv δ1) (LinearOrderedField.inv δ2) δ2,
            LinearOrderedField.mul_comm (LinearOrderedField.inv δ2) δ2,
            LinearOrderedField.mul_inv_cancel δ2 (ne_of_gt hδ2), mul_one,
            LinearOrderedField.mul_inv_cancel δ1 (ne_of_gt hδ1)]
      rw [hdd, mul_one]
    rw [hcancel] at h2
    exact lt_of_le_of_lt h1 h2
  · have hne' : ¬ ¬ equiv a' (const 0) := fun h => hne (fun h0 => h (equiv_trans (equiv_symm ha) h0))
    have h0 : ¬ equiv a' (const 0) → False := hne'
    unfold inv
    have hc1 : ¬ (¬ equiv a (const 0)) := hne
    simp only [hc1, ↓reduceDIte]
    split
    · case isTrue h => exact absurd h h0
    · exact equiv_refl _

theorem pos_resp {a a' : CauchySeq} (ha : equiv a a') (hp : pos a) : pos a' := by
  obtain ⟨δ, hδ, N1, hN1⟩ := hp
  obtain ⟨N2, hN2⟩ := ha (δ * invOfNat 2) (half_mul_lt hδ)
  refine ⟨δ * invOfNat 2, half_mul_lt hδ, max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := (absQ_lt_iff.mp (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))).2
  -- `a.seq n - a'.seq n < δ/2` and `δ ≤ a.seq n` => `δ/2 ≤ a'.seq n`.
  have h3 := add_le_add_right (le_of_lt h2) (a'.seq n)
  rw [sub_add_cancel] at h3
  have h4 := LinearOrderedField.le_trans h1 h3
  have h4' : δ * invOfNat 2 + δ * invOfNat 2 ≤ δ * invOfNat 2 + a'.seq n := by rwa [half_add_half_mul]
  exact le_of_add_le_add_left h4'

theorem le_resp {a a' b b' : CauchySeq} (ha : equiv a a') (hb : equiv b b') :
    le a b = le a' b' := by
  apply propext; unfold le
  have heq := add_resp ha (neg_resp hb)
  constructor <;> intro h hp
  · exact h (pos_resp (equiv_symm heq) hp)
  · exact h (pos_resp heq hp)

theorem pos_trichotomy (a : CauchySeq) : pos a ∨ equiv a (const 0) ∨ pos (neg a) := by
  by_cases h0 : equiv a (const 0)
  · exact Or.inr (Or.inl h0)
  · obtain ⟨δ, hδ, N1, hN1⟩ := not_equiv_zero_bounded_away h0
    obtain ⟨N2, hN2⟩ := a.isCauchy (δ * invOfNat 2) (half_mul_lt hδ)
    let N := max N1 N2
    have hN : δ ≤ absQ (a.seq N) := hN1 N (Nat.le_max_left _ _)
    by_cases hsign : (0 : ExactRat) ≤ a.seq N
    · left
      have haN : δ ≤ a.seq N := by unfold absQ at hN; simpa [hsign] using hN
      refine ⟨δ * invOfNat 2, half_mul_lt hδ, N, fun n hn => ?_⟩
      have hdiff := (absQ_lt_iff.mp (hN2 N n (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hn))).2
      have h1 := add_le_add_right (le_of_lt hdiff) (a.seq n); rw [sub_add_cancel] at h1
      have h2 := LinearOrderedField.le_trans haN h1
      have h2' : δ * invOfNat 2 + δ * invOfNat 2 ≤ δ * invOfNat 2 + a.seq n := by rwa [half_add_half_mul]
      exact le_of_add_le_add_left h2'
    · right; right
      have haN : δ ≤ -a.seq N := by unfold absQ at hN; simpa [hsign] using hN
      refine ⟨δ * invOfNat 2, half_mul_lt hδ, N, fun n hn => ?_⟩
      have hdiff := (absQ_lt_iff.mp (hN2 n N (Nat.le_trans (Nat.le_max_right _ _) hn) (Nat.le_max_right _ _))).2
      change δ * invOfNat 2 ≤ -a.seq n
      have h1 := add_le_add_right (le_of_lt hdiff) (-a.seq n)
      have hsplit : a.seq n - a.seq N + -a.seq n = -a.seq N := by
        rw [sub_eq_add_neg, LinearOrderedField.add_comm (a.seq n) (-a.seq N),
            LinearOrderedField.add_assoc, LinearOrderedField.add_neg_cancel, add_zero]
      rw [hsplit] at h1
      have h2 := LinearOrderedField.le_trans haN h1
      have h2' : δ * invOfNat 2 + δ * invOfNat 2 ≤ δ * invOfNat 2 + -a.seq n := by rwa [half_add_half_mul]
      exact le_of_add_le_add_left h2'

theorem pos_add {a b : CauchySeq} (ha : pos a) (hb : pos b) : pos (add a b) := by
  obtain ⟨δ1, hδ1, N1, hN1⟩ := ha
  obtain ⟨δ2, hδ2, N2, hN2⟩ := hb
  exact ⟨δ1 + δ2, add_pos hδ1 hδ2, max N1 N2, fun n hn =>
    add_le_add (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
               (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))⟩

theorem not_pos_zero : ¬ pos (const 0) := by
  rintro ⟨δ, hδ, N, hN⟩
  exact not_lt_of_le (hN N (Nat.le_refl N)) hδ

theorem pos_not_pos_neg {a : CauchySeq} (ha : pos a) : ¬ pos (neg a) := by
  intro hna
  have hsum := pos_add ha hna
  have heq : equiv (add a (neg a)) (const 0) := fun ε hε => ⟨0, fun n _ => by
    change absQ ((a.seq n + -a.seq n) - 0) < ε
    rw [LinearOrderedField.add_neg_cancel, sub_zero]
    unfold absQ; simp [LinearOrderedField.le_refl, hε]⟩
  exact not_pos_zero (pos_resp heq hsum)

end CauchySeq

/-- Complete Archimedean ordered field `Real` (Cauchy sequences of `ExactRat` modulo null sequences). -/
def Real : Type := Quotient CauchySeq.setoid

namespace Real

def mkReal (c : CauchySeq) : Real := Quotient.mk CauchySeq.setoid c
def ofRat (q : ExactRat) : Real := mkReal (CauchySeq.const q)

def zero : Real := ofRat 0
def one : Real := ofRat 1
def add : Real → Real → Real :=
  Quotient.lift₂ (fun a b => Quotient.mk CauchySeq.setoid (CauchySeq.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (CauchySeq.add_resp ha hb))
def neg : Real → Real :=
  Quotient.lift (fun a => Quotient.mk CauchySeq.setoid (CauchySeq.neg a))
    (fun _ _ ha => Quotient.sound (CauchySeq.neg_resp ha))
def mul : Real → Real → Real :=
  Quotient.lift₂ (fun a b => Quotient.mk CauchySeq.setoid (CauchySeq.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (CauchySeq.mul_resp ha hb))
noncomputable def inv : Real → Real :=
  Quotient.lift (fun a => Quotient.mk CauchySeq.setoid (CauchySeq.inv a))
    (fun _ _ ha => Quotient.sound (CauchySeq.inv_resp ha))
def le : Real → Real → Prop :=
  Quotient.lift₂ CauchySeq.le (fun _ _ _ _ ha hb => CauchySeq.le_resp ha hb)
def lt (a b : Real) : Prop := le a b ∧ ¬ le b a

private theorem eq_of_pointwise {a b : CauchySeq} (h : ∀ n, a.seq n = b.seq n) :
    CauchySeq.equiv a b := fun ε hε => ⟨0, fun n _ => by
  rw [h n, sub_self]; unfold absQ; simp [LinearOrderedField.le_refl, hε]⟩

noncomputable instance : LinearOrderedField Real where
  zero := zero
  one := one
  add := add
  neg := neg
  mul := mul
  inv := inv
  le := le
  lt := lt
  add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun x y z => Quotient.sound <|
    eq_of_pointwise (fun n => LinearOrderedField.add_assoc (x.seq n) (y.seq n) (z.seq n))
  add_comm := fun a b => Quotient.inductionOn₂ a b fun x y => Quotient.sound <|
    eq_of_pointwise (fun n => LinearOrderedField.add_comm (x.seq n) (y.seq n))
  zero_add := fun a => Quotient.inductionOn a fun x => Quotient.sound <|
    eq_of_pointwise (fun n => LinearOrderedField.zero_add (x.seq n))
  add_neg_cancel := fun a => Quotient.inductionOn a fun x => Quotient.sound <|
    eq_of_pointwise (fun n => LinearOrderedField.add_neg_cancel (x.seq n))
  mul_assoc := fun a b c => Quotient.inductionOn₃ a b c fun x y z => Quotient.sound <|
    eq_of_pointwise (fun n => LinearOrderedField.mul_assoc (x.seq n) (y.seq n) (z.seq n))
  mul_comm := fun a b => Quotient.inductionOn₂ a b fun x y => Quotient.sound <|
    eq_of_pointwise (fun n => LinearOrderedField.mul_comm (x.seq n) (y.seq n))
  one_mul := fun a => Quotient.inductionOn a fun x => Quotient.sound <|
    eq_of_pointwise (fun n => LinearOrderedField.one_mul (x.seq n))
  mul_inv_cancel := fun a hne => Quotient.inductionOn a (fun x hne => Quotient.sound <| by
    have hx : ¬ CauchySeq.equiv x (CauchySeq.const 0) := fun h0 => hne (Quotient.sound h0)
    obtain ⟨δ, hδ, N, hN⟩ := CauchySeq.not_equiv_zero_bounded_away hx
    intro ε hε
    refine ⟨N, fun n hn => ?_⟩
    have hx0 : x.seq n ≠ 0 := fun e => by
      have h1 := hN n hn; rw [e] at h1; unfold absQ at h1; simp [LinearOrderedField.le_refl] at h1
      exact not_lt_of_le h1 hδ
    change absQ (x.seq n * (CauchySeq.inv x).seq n - 1) < ε
    have hinv_eq : (CauchySeq.inv x).seq n = LinearOrderedField.inv (x.seq n) := by
      unfold CauchySeq.inv; simp [hx]
    rw [hinv_eq, LinearOrderedField.mul_inv_cancel _ hx0, sub_self]
    unfold absQ; simp [LinearOrderedField.le_refl, hε]) hne
  left_distrib := fun a b c => Quotient.inductionOn₃ a b c fun x y z => Quotient.sound <|
    eq_of_pointwise (fun n => LinearOrderedField.left_distrib (x.seq n) (y.seq n) (z.seq n))
  zero_lt_one := by
    refine ⟨?_, ?_⟩
    · change ¬ CauchySeq.pos (CauchySeq.add (CauchySeq.const 0) (CauchySeq.neg (CauchySeq.const 1)))
      rintro ⟨δ, hδ, N, hN⟩
      have h1 := hN N (Nat.le_refl N)
      change δ ≤ (0 : ExactRat) + -1 at h1
      rw [LinearOrderedField.zero_add] at h1
      have hlt : (-1 : ExactRat) < 0 := by
        have := neg_lt_neg (LinearOrderedField.zero_lt_one (K := ExactRat)); rwa [neg_zero] at this
      exact not_lt_of_le h1 (lt_trans hlt hδ)
    · intro hle
      apply hle
      refine ⟨1, LinearOrderedField.zero_lt_one (K := ExactRat), 0, fun _ _ => ?_⟩
      change (1 : ExactRat) ≤ 1 + -0
      rw [neg_zero, add_zero]; exact LinearOrderedField.le_refl 1
  le_refl := fun a => Quotient.inductionOn a fun x => by
    change ¬ CauchySeq.pos (CauchySeq.add x (CauchySeq.neg x))
    intro hp
    have heq : CauchySeq.equiv (CauchySeq.add x (CauchySeq.neg x)) (CauchySeq.const 0) :=
      eq_of_pointwise (fun n => LinearOrderedField.add_neg_cancel (x.seq n))
    exact CauchySeq.not_pos_zero (CauchySeq.pos_resp heq hp)
  le_trans := fun {a b c} hab hbc => Quotient.inductionOn₃ a b c (fun x y z hxy hyz => by
    change ¬ CauchySeq.pos (CauchySeq.add x (CauchySeq.neg z))
    change ¬ CauchySeq.pos (CauchySeq.add x (CauchySeq.neg y)) at hxy
    change ¬ CauchySeq.pos (CauchySeq.add y (CauchySeq.neg z)) at hyz
    intro hxz
    -- `x - z = (x - y) + (y - z)`. If `x - z` is positive, at least one of `x - y` or `y - z` must be positive!
    have hsplit : CauchySeq.equiv (CauchySeq.add x (CauchySeq.neg z))
                    (CauchySeq.add (CauchySeq.add x (CauchySeq.neg y)) (CauchySeq.add y (CauchySeq.neg z))) :=
      eq_of_pointwise fun n => by
        change x.seq n + -z.seq n = (x.seq n + -y.seq n) + (y.seq n + -z.seq n)
        rw [LinearOrderedField.add_assoc, ← LinearOrderedField.add_assoc (-y.seq n) (y.seq n) (-z.seq n),
            neg_add_cancel, LinearOrderedField.zero_add]
    have hpos := CauchySeq.pos_resp hsplit hxz
    rcases CauchySeq.pos_trichotomy (CauchySeq.add x (CauchySeq.neg y)) with hp1 | he1 | hn1
    · exact hxy hp1
    · have h2 := CauchySeq.pos_resp (CauchySeq.equiv_trans (CauchySeq.add_resp he1 (CauchySeq.equiv_refl _))
        (eq_of_pointwise (fun n => LinearOrderedField.zero_add _))) hpos
      exact hyz h2
    · rcases CauchySeq.pos_trichotomy (CauchySeq.add y (CauchySeq.neg z)) with hp2 | he2 | hn2
      · exact hyz hp2
      · have h1 := CauchySeq.pos_resp (CauchySeq.equiv_trans (CauchySeq.add_resp (CauchySeq.equiv_refl _) he2)
          (eq_of_pointwise (fun n => add_zero _))) hpos
        exact hxy h1
      · have hneg := CauchySeq.pos_add hn1 hn2
        have heq_neg : CauchySeq.equiv (CauchySeq.add (CauchySeq.neg (CauchySeq.add x (CauchySeq.neg y)))
                                                      (CauchySeq.neg (CauchySeq.add y (CauchySeq.neg z))))
                       (CauchySeq.neg (CauchySeq.add (CauchySeq.add x (CauchySeq.neg y))
                                                     (CauchySeq.add y (CauchySeq.neg z)))) :=
          eq_of_pointwise (fun n => (neg_add _ _).symm)
        exact CauchySeq.pos_not_pos_neg hpos (CauchySeq.pos_resp heq_neg hneg)) hab hbc
  le_antisymm := fun {a b} hab hba => Quotient.inductionOn₂ a b (fun x y hxy hyx => Quotient.sound <| by
    change ¬ CauchySeq.pos (CauchySeq.add x (CauchySeq.neg y)) at hxy
    change ¬ CauchySeq.pos (CauchySeq.add y (CauchySeq.neg x)) at hyx
    rcases CauchySeq.pos_trichotomy (CauchySeq.add x (CauchySeq.neg y)) with hp | he0 | hnp
    · exact absurd hp hxy
    · intro ε hε
      obtain ⟨N, hN⟩ := he0 ε hε
      refine ⟨N, fun n hn => ?_⟩
      have h := hN n hn
      change absQ ((x.seq n + -y.seq n) - 0) < ε at h
      rwa [sub_zero] at h
    · have heq : CauchySeq.equiv (CauchySeq.neg (CauchySeq.add x (CauchySeq.neg y)))
                                 (CauchySeq.add y (CauchySeq.neg x)) :=
        eq_of_pointwise fun n => by
          change -(x.seq n + -y.seq n) = y.seq n + -x.seq n
          rw [neg_add, neg_neg, LinearOrderedField.add_comm]
      exact absurd (CauchySeq.pos_resp heq hnp) hyx) hab hba
  le_total := fun a b => Quotient.inductionOn₂ a b fun x y => by
    change ¬ CauchySeq.pos (CauchySeq.add x (CauchySeq.neg y)) ∨ ¬ CauchySeq.pos (CauchySeq.add y (CauchySeq.neg x))
    rcases CauchySeq.pos_trichotomy (CauchySeq.add x (CauchySeq.neg y)) with hp | he0 | hnp
    · right
      have heq : CauchySeq.equiv (CauchySeq.neg (CauchySeq.add x (CauchySeq.neg y)))
                                 (CauchySeq.add y (CauchySeq.neg x)) :=
        eq_of_pointwise fun n => by
          change -(x.seq n + -y.seq n) = y.seq n + -x.seq n
          rw [neg_add, neg_neg, LinearOrderedField.add_comm]
      intro hp2
      exact CauchySeq.pos_not_pos_neg hp (CauchySeq.pos_resp (CauchySeq.equiv_symm heq) hp2)
    · left; intro hp; exact CauchySeq.not_pos_zero (CauchySeq.pos_resp he0 hp)
    · left; exact fun hp => CauchySeq.pos_not_pos_neg hp hnp
  lt_iff_le_not_le := fun _ _ => Iff.rfl
  add_le_add_left := fun {a b} hab c => Quotient.inductionOn₃ a b c (fun x y z hxy => by
    change ¬ CauchySeq.pos (CauchySeq.add (CauchySeq.add z x) (CauchySeq.neg (CauchySeq.add z y)))
    change ¬ CauchySeq.pos (CauchySeq.add x (CauchySeq.neg y)) at hxy
    intro hp
    have heq : CauchySeq.equiv (CauchySeq.add (CauchySeq.add z x) (CauchySeq.neg (CauchySeq.add z y)))
                               (CauchySeq.add x (CauchySeq.neg y)) :=
      eq_of_pointwise fun n => by
        change (z.seq n + x.seq n) + -(z.seq n + y.seq n) = x.seq n + -y.seq n
        rw [neg_add, LinearOrderedField.add_comm (z.seq n) (x.seq n), LinearOrderedField.add_assoc,
            ← LinearOrderedField.add_assoc (z.seq n) (-z.seq n) (-y.seq n),
            LinearOrderedField.add_neg_cancel, LinearOrderedField.zero_add]
    exact hxy (CauchySeq.pos_resp heq hp)) hab
  mul_nonneg := fun {a b} ha hb => Quotient.inductionOn₂ a b (fun x y hx hy => by
    change ¬ CauchySeq.pos (CauchySeq.add (CauchySeq.const 0) (CauchySeq.neg (CauchySeq.mul x y)))
    change ¬ CauchySeq.pos (CauchySeq.add (CauchySeq.const 0) (CauchySeq.neg x)) at hx
    change ¬ CauchySeq.pos (CauchySeq.add (CauchySeq.const 0) (CauchySeq.neg y)) at hy
    have hx' : ¬ CauchySeq.pos (CauchySeq.neg x) := fun hp =>
      hx (CauchySeq.pos_resp (eq_of_pointwise (fun n => (LinearOrderedField.zero_add _).symm)) hp)
    have hy' : ¬ CauchySeq.pos (CauchySeq.neg y) := fun hp =>
      hy (CauchySeq.pos_resp (eq_of_pointwise (fun n => (LinearOrderedField.zero_add _).symm)) hp)
    intro hp
    have hp' : CauchySeq.pos (CauchySeq.neg (CauchySeq.mul x y)) :=
      CauchySeq.pos_resp (eq_of_pointwise (fun n => LinearOrderedField.zero_add _)) hp
    rcases CauchySeq.pos_trichotomy x with hxp | hx0 | hxn
    · rcases CauchySeq.pos_trichotomy y with hyp | hy0 | hyn
      · obtain ⟨δ1, hδ1, N1, hN1⟩ := hxp
        obtain ⟨δ2, hδ2, N2, hN2⟩ := hyp
        have hpos_xy : CauchySeq.pos (CauchySeq.mul x y) :=
          ⟨δ1 * δ2, mul_pos hδ1 hδ2, max N1 N2, fun n hn => by
            have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
            have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
            exact LinearOrderedField.le_trans
              (mul_le_mul_of_nonneg_right h1 (le_of_lt hδ2))
              (mul_le_mul_of_nonneg_left h2 (LinearOrderedField.le_trans (le_of_lt hδ1) h1))⟩
        exact CauchySeq.pos_not_pos_neg hpos_xy hp'
      · have h0 : CauchySeq.equiv (CauchySeq.neg (CauchySeq.mul x y)) (CauchySeq.const 0) :=
          CauchySeq.equiv_trans (CauchySeq.neg_resp (CauchySeq.mul_resp (CauchySeq.equiv_refl x) hy0))
            (eq_of_pointwise (fun n => by change -(x.seq n * 0) = 0; rw [mul_zero, neg_zero]))
        exact CauchySeq.not_pos_zero (CauchySeq.pos_resp h0 hp')
      · exact hy' hyn
    · have h0 : CauchySeq.equiv (CauchySeq.neg (CauchySeq.mul x y)) (CauchySeq.const 0) :=
        CauchySeq.equiv_trans (CauchySeq.neg_resp (CauchySeq.mul_resp hx0 (CauchySeq.equiv_refl y)))
          (eq_of_pointwise (fun n => by change -(0 * y.seq n) = 0; rw [zero_mul, neg_zero]))
      exact CauchySeq.not_pos_zero (CauchySeq.pos_resp h0 hp')
    · exact hx' hxn) ha hb

/-! ### Dedekind Completeness of `Real` (Bisection Proof) -/

theorem ofRat_le_ofRat_iff (p q : ExactRat) : ofRat p ≤ ofRat q ↔ p ≤ q := by
  constructor
  · intro h
    cases lt_or_ge q p with
    | inr hle => exact hle
    | inl hlt =>
      exfalso; apply h
      refine ⟨p - q, sub_pos_of_lt hlt, 0, fun _ _ => LinearOrderedField.le_refl _⟩
  · intro h hp
    obtain ⟨δ, hδ, N, hN⟩ := hp
    have h1 := hN N (Nat.le_refl N)
    change δ ≤ p - q at h1
    have h2 : p - q ≤ 0 := by
      have := sub_le_sub_right h q; rwa [sub_self] at this
    exact not_lt_of_le (LinearOrderedField.le_trans h1 h2) hδ

theorem ofRat_lt_ofRat_iff (p q : ExactRat) : ofRat p < ofRat q ↔ p < q := by
  rw [LinearOrderedField.lt_iff_le_not_le, LinearOrderedField.lt_iff_le_not_le,
      ofRat_le_ofRat_iff, ofRat_le_ofRat_iff]

theorem exists_ofRat_bounds (x : Real) : ∃ a b : ExactRat, ofRat a ≤ x ∧ x ≤ ofRat b := by
  refine Quotient.inductionOn x fun c => ?_
  obtain ⟨B, _, hB⟩ := c.bounded
  refine ⟨-B, B, ?_, ?_⟩
  · intro hp
    obtain ⟨δ, hδ, N, hN⟩ := hp
    have h1 := hN N (Nat.le_refl N)
    change δ ≤ -B - c.seq N at h1
    have h2 : -c.seq N ≤ B := LinearOrderedField.le_trans (neg_le_absQ (c.seq N)) (hB N)
    have h3 : -B - c.seq N ≤ 0 := by
      have := LinearOrderedField.add_le_add_left (c := -B) h2
      have hl : -B + -c.seq N = -B - c.seq N := rfl
      rw [hl, neg_add_cancel] at this; exact this
    exact not_lt_of_le (LinearOrderedField.le_trans h1 h3) hδ
  · intro hp
    obtain ⟨δ, hδ, N, hN⟩ := hp
    have h1 := hN N (Nat.le_refl N)
    change δ ≤ c.seq N - B at h1
    have h2 : c.seq N ≤ B := LinearOrderedField.le_trans (le_absQ (c.seq N)) (hB N)
    have h3 : c.seq N - B ≤ 0 := by have := sub_le_sub_right h2 B; rwa [sub_self] at this
    exact not_lt_of_le (LinearOrderedField.le_trans h1 h3) hδ

theorem real_lt_iff_pos (a b : CauchySeq) :
    mkReal a < mkReal b ↔
    CauchySeq.pos (CauchySeq.add b (CauchySeq.neg a)) := by
  change (¬ CauchySeq.pos (CauchySeq.add a (CauchySeq.neg b)) ∧
          ¬ ¬ CauchySeq.pos (CauchySeq.add b (CauchySeq.neg a))) ↔ _
  constructor
  · rintro ⟨_, hnn⟩
    apply Classical.byContradiction; exact hnn
  · intro hp
    refine ⟨?_, fun h => h hp⟩
    have heq : CauchySeq.equiv (CauchySeq.neg (CauchySeq.add b (CauchySeq.neg a)))
                               (CauchySeq.add a (CauchySeq.neg b)) :=
      eq_of_pointwise fun n => by
        change -(b.seq n + -a.seq n) = a.seq n + -b.seq n
        rw [neg_add, neg_neg, LinearOrderedField.add_comm]
    intro hp2
    exact CauchySeq.pos_not_pos_neg hp (CauchySeq.pos_resp (CauchySeq.equiv_symm heq) hp2)

/-- **Dedekind Completeness of `Real`**: Every nonempty subset `S : Real → Prop` that is
    bounded above has a least upper bound `s : Real`. -/
theorem real_dedekind_complete (S : Real → Prop)
    (hne : ∃ x : Real, S x) (hbdd : ∃ B : Real, ∀ x : Real, S x → x ≤ B) :
    ∃ s : Real, (∀ x : Real, S x → x ≤ s) ∧
                (∀ u : Real, (∀ x : Real, S x → x ≤ u) → s ≤ u) := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨a₀, _, ha₀, _⟩ := exists_ofRat_bounds x₀
  obtain ⟨_, b₀, _, hb₀⟩ := exists_ofRat_bounds B
  have hab₀ : a₀ ≤ b₀ := by
    rw [← ofRat_le_ofRat_iff]
    exact LinearOrderedField.le_trans ha₀ (LinearOrderedField.le_trans (hB x₀ hx₀) hb₀)
  -- Bisection sequence `(lo_n, hi_n)` on `ExactRat`.
  let step (p : ExactRat × ExactRat) : ExactRat × ExactRat :=
    let mid := (p.1 + p.2) * invOfNat 2
    if (Classical.propDecidable (∃ x : Real, S x ∧ ofRat mid ≤ x)).decide then
      (mid, p.2)
    else
      (p.1, mid)
  let bis : Nat → ExactRat × ExactRat := Nat.rec (a₀, b₀) (fun _ prev => step prev)
  have hinv : ∀ n : Nat,
      (bis n).1 ≤ (bis n).2 ∧
      (bis n).2 - (bis n).1 = (b₀ - a₀) * LinearOrderedField.inv (ofNat (2 ^ n)) ∧
      (∃ x : Real, S x ∧ ofRat (bis n).1 ≤ x) ∧
      (∀ x : Real, S x → x ≤ ofRat (bis n).2) := by
    intro n; induction n with
    | zero =>
      refine ⟨hab₀, ?_, ⟨x₀, hx₀, ha₀⟩, fun x hx => LinearOrderedField.le_trans (hB x hx) hb₀⟩
      change b₀ - a₀ = (b₀ - a₀) * LinearOrderedField.inv (ofNat 1)
      have hinv1 : LinearOrderedField.inv (ofNat 1 : ExactRat) = 1 := by
        rw [ofNat_1]
        have := LinearOrderedField.mul_inv_cancel (1 : ExactRat) (ne_of_gt (LinearOrderedField.zero_lt_one (K := ExactRat)))
        rwa [LinearOrderedField.one_mul] at this
      rw [hinv1, mul_one]
    | succ k ih =>
      obtain ⟨hle, hlen, hex, hub⟩ := ih
      change let p := bis k; let mid := (p.1 + p.2) * invOfNat 2; _
      dsimp only
      let lo := (bis k).1; let hi := (bis k).2
      let mid := (lo + hi) * invOfNat 2
      have hlo_mid : lo ≤ mid := by
        have h1 : lo + lo ≤ lo + hi := LinearOrderedField.add_le_add_left hle lo
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (half_pos (K := ExactRat)))
        rw [right_distrib, half_add_half_mul] at h2; exact h2
      have hmid_hi : mid ≤ hi := by
        have h1 : lo + hi ≤ hi + hi := add_le_add_right hle hi
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (half_pos (K := ExactRat)))
        have hr2 : (hi + hi) * invOfNat 2 = hi := by rw [right_distrib, half_add_half_mul]
        rwa [hr2] at h2
      have hhalf_len : hi - mid = (hi - lo) * invOfNat 2 ∧ mid - lo = (hi - lo) * invOfNat 2 := by
        have hdiff : ∀ x y : ExactRat, (x - y) * invOfNat 2 = x * invOfNat 2 - y * invOfNat 2 := fun x y => by
          rw [sub_eq_add_neg, sub_eq_add_neg, right_distrib, neg_mul]
        constructor
        · rw [hdiff]
          calc hi - mid = (hi * invOfNat 2 + hi * invOfNat 2) - (lo * invOfNat 2 + hi * invOfNat 2) := by
                rw [half_add_half_mul hi]; change hi - (lo + hi) * invOfNat 2 = _; rw [right_distrib]
            _ = hi * invOfNat 2 - lo * invOfNat 2 := by
                simp only [sub_eq_add_neg, neg_add, LinearOrderedField.add_assoc]
                rw [LinearOrderedField.add_comm (-(lo * invOfNat 2)) (-(hi * invOfNat 2)),
                    ← LinearOrderedField.add_assoc (hi * invOfNat 2) (-(hi * invOfNat 2)),
                    LinearOrderedField.add_neg_cancel, LinearOrderedField.zero_add]
        · rw [hdiff]
          calc mid - lo = (lo * invOfNat 2 + hi * invOfNat 2) - (lo * invOfNat 2 + lo * invOfNat 2) := by
                rw [half_add_half_mul lo]; change (lo + hi) * invOfNat 2 - lo = _; rw [right_distrib]
            _ = hi * invOfNat 2 - lo * invOfNat 2 := by
                simp only [sub_eq_add_neg, neg_add, LinearOrderedField.add_assoc]
                rw [LinearOrderedField.add_comm (hi * invOfNat 2) (-(lo * invOfNat 2) + -(lo * invOfNat 2)),
                    LinearOrderedField.add_assoc (-(lo * invOfNat 2)) (-(lo * invOfNat 2)) (hi * invOfNat 2),
                    ← LinearOrderedField.add_assoc (lo * invOfNat 2) (-(lo * invOfNat 2)),
                    LinearOrderedField.add_neg_cancel, LinearOrderedField.zero_add,
                    LinearOrderedField.add_comm (-(lo * invOfNat 2)) (hi * invOfNat 2)]
      have hpow_inv : LinearOrderedField.inv (ofNat (2 ^ k) : ExactRat) * invOfNat 2 =
                      LinearOrderedField.inv (ofNat (2 ^ (k + 1))) := by
        have hp1 : (ofNat (2 ^ (k + 1)) : ExactRat) = ofNat (2 ^ k) * ofNat 2 := by
          rw [Nat.pow_succ]; exact ofNat_mul_eq (2 ^ k) 2
        have hne : (ofNat (2 ^ (k + 1)) : ExactRat) ≠ 0 := ne_of_gt (pow2_pos (k + 1))
        have hmul1 : ofNat (2 ^ (k + 1)) * (LinearOrderedField.inv (ofNat (2 ^ k) : ExactRat) * invOfNat 2) = 1 := by
          rw [hp1, LinearOrderedField.mul_assoc,
              ← LinearOrderedField.mul_assoc (ofNat 2) (LinearOrderedField.inv (ofNat (2 ^ k))) (invOfNat 2),
              LinearOrderedField.mul_comm (ofNat 2) (LinearOrderedField.inv (ofNat (2 ^ k))),
              LinearOrderedField.mul_assoc (LinearOrderedField.inv (ofNat (2 ^ k))) (ofNat 2) (invOfNat 2),
              mul_inv_ofNat_2, mul_one,
              LinearOrderedField.mul_inv_cancel (ofNat (2 ^ k)) (ne_of_gt (pow2_pos k))]
        have h1 := congrArg (fun x => LinearOrderedField.inv (ofNat (2 ^ (k + 1)) : ExactRat) * x) hmul1
        rw [← LinearOrderedField.mul_assoc,
            LinearOrderedField.mul_comm (LinearOrderedField.inv (ofNat (2 ^ (k + 1)))) (ofNat (2 ^ (k + 1))),
            LinearOrderedField.mul_inv_cancel _ hne, LinearOrderedField.one_mul, mul_one] at h1
        exact h1
      by_cases hc : ∃ x : Real, S x ∧ ofRat mid ≤ x
      · have hst : bis (k + 1) = (mid, hi) := by change step (bis k) = (mid, hi); unfold step; dsimp only; simp [hc, mid, lo, hi]
        rw [hst]
        refine ⟨hmid_hi, ?_, hc, hub⟩
        rw [hhalf_len.1, hlen, LinearOrderedField.mul_assoc, hpow_inv]
      · have hst : bis (k + 1) = (lo, mid) := by change step (bis k) = (lo, mid); unfold step; dsimp only; simp [hc, mid, lo, hi]
        rw [hst]
        refine ⟨hlo_mid, ?_, hex, fun x hx => ?_⟩
        · rw [hhalf_len.2, hlen, LinearOrderedField.mul_assoc, hpow_inv]
        · cases lt_or_ge x (ofRat mid) with
          | inl hlt => exact le_of_lt hlt
          | inr hge => exact absurd ⟨x, hx, hge⟩ hc
  -- Monotonicity of `lo` and `hi`
  have hmono_lo : ∀ m n : Nat, m ≤ n → (bis m).1 ≤ (bis n).1 := by
    intro m n hmn
    induction n with
    | zero =>
      have hm0 : m = 0 := by omega
      subst hm0; exact LinearOrderedField.le_refl _
    | succ k ih =>
      by_cases hmk : m ≤ k
      · apply LinearOrderedField.le_trans (ih hmk)
        change (bis k).1 ≤ (step (bis k)).1
        unfold step; dsimp only
        by_cases hc : ∃ x : Real, S x ∧ ofRat (((bis k).1 + (bis k).2) * invOfNat 2) ≤ x
        · simp only [hc, decide_true, ↓reduceIte]
          have h1 := LinearOrderedField.add_le_add_left (hinv k).1 (bis k).1
          have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (half_pos (K := ExactRat)))
          rw [right_distrib, half_add_half_mul] at h2; exact h2
        · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]; exact LinearOrderedField.le_refl _
      · have heq : m = k + 1 := by omega
        subst heq; exact LinearOrderedField.le_refl _
  have hmono_hi : ∀ m n : Nat, m ≤ n → (bis n).2 ≤ (bis m).2 := by
    intro m n hmn
    induction n with
    | zero =>
      have hm0 : m = 0 := by omega
      subst hm0; exact LinearOrderedField.le_refl _
    | succ k ih =>
      by_cases hmk : m ≤ k
      · apply LinearOrderedField.le_trans _ (ih hmk)
        change (step (bis k)).2 ≤ (bis k).2
        unfold step; dsimp only
        by_cases hc : ∃ x : Real, S x ∧ ofRat (((bis k).1 + (bis k).2) * invOfNat 2) ≤ x
        · simp only [hc, decide_true, ↓reduceIte]; exact LinearOrderedField.le_refl _
        · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
          have h1 := add_le_add_right (hinv k).1 (bis k).2
          have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (half_pos (K := ExactRat)))
          have hr2 : ((bis k).2 + (bis k).2) * invOfNat 2 = (bis k).2 := by rw [right_distrib, half_add_half_mul]
          rwa [hr2] at h2
      · have heq : m = k + 1 := by omega
        subst heq; exact LinearOrderedField.le_refl _
  -- Show `lo` is a Cauchy sequence!
  have hlo_cauchy : ∀ ε : ExactRat, (0 : ExactRat) < ε →
      ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → absQ ((bis m).1 - (bis n).1) < ε := by
    intro ε hε
    have hD : (0 : ExactRat) < (b₀ - a₀) + 1 :=
      add_pos_of_nonneg_of_pos (sub_nonneg_of_le hab₀) (LinearOrderedField.zero_lt_one (K := ExactRat))
    obtain ⟨N, hN⟩ := exists_inv_pow2_lt (mul_pos hε (inv_pos hD))
    refine ⟨N, fun m n hm hn => ?_⟩
    have hlo_in : ∀ k, N ≤ k → (bis N).1 ≤ (bis k).1 ∧ (bis k).1 ≤ (bis N).2 := fun k hk =>
      ⟨hmono_lo N k hk, LinearOrderedField.le_trans (hinv k).1 (hmono_hi N k hk)⟩
    have hm_in := hlo_in m hm; have hn_in := hlo_in n hn
    have hbd : (bis N).2 - (bis N).1 < ε := by
      rw [(hinv N).2.1]
      have h1 : (b₀ - a₀) * LinearOrderedField.inv (ofNat (2 ^ N)) ≤
                ((b₀ - a₀) + 1) * LinearOrderedField.inv (ofNat (2 ^ N)) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (le_of_lt (LinearOrderedField.zero_lt_one (K := ExactRat))))
          (le_of_lt (inv_pos (pow2_pos N)))
      have h2 := mul_lt_mul_of_pos_left hN hD
      rw [LinearOrderedField.mul_comm ((b₀ - a₀) + 1) (ε * LinearOrderedField.inv ((b₀ - a₀) + 1)),
          LinearOrderedField.mul_assoc,
          LinearOrderedField.mul_comm (LinearOrderedField.inv ((b₀ - a₀) + 1)),
          LinearOrderedField.mul_inv_cancel _ (ne_of_gt hD), mul_one] at h2
      exact lt_of_le_of_lt h1 h2
    rw [absQ_lt_iff]
    constructor
    · have h1 : (bis N).1 - (bis N).2 ≤ (bis m).1 - (bis n).1 :=
        add_le_add hm_in.1 (neg_le_neg hn_in.2)
      have h2 : -ε < (bis N).1 - (bis N).2 := by
        have := neg_lt_neg hbd
        have heq : -((bis N).2 - (bis N).1) = (bis N).1 - (bis N).2 := by
          rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, LinearOrderedField.add_comm]
        rwa [heq] at this
      exact lt_of_lt_of_le h2 h1
    · have h1 : (bis m).1 - (bis n).1 ≤ (bis N).2 - (bis N).1 :=
        add_le_add hm_in.2 (neg_le_neg hn_in.1)
      exact lt_of_le_of_lt h1 hbd
  let cLo : CauchySeq := ⟨fun n => (bis n).1, hlo_cauchy⟩
  let s : Real := Quotient.mk CauchySeq.setoid cLo
  -- Show `ofRat (bis n).1 ≤ s ≤ ofRat (bis n).2` for all `n`.
  have hs_lo : ∀ n : Nat, ofRat (bis n).1 ≤ s := by
    intro n hp
    obtain ⟨δ, hδ, N, hN⟩ := hp
    have h1 := hN (max n N) (Nat.le_max_right _ _)
    change δ ≤ (bis n).1 - (bis (max n N)).1 at h1
    have h2 : (bis n).1 - (bis (max n N)).1 ≤ 0 := by
      have := sub_le_sub_right (hmono_lo n (max n N) (Nat.le_max_left _ _)) (bis (max n N)).1
      rwa [sub_self] at this
    exact not_lt_of_le (LinearOrderedField.le_trans h1 h2) hδ
  have hs_hi : ∀ n : Nat, s ≤ ofRat (bis n).2 := by
    intro n hp
    obtain ⟨δ, hδ, N, hN⟩ := hp
    have h1 := hN (max n N) (Nat.le_max_right _ _)
    change δ ≤ (bis (max n N)).1 - (bis n).2 at h1
    have h2 : (bis (max n N)).1 ≤ (bis n).2 :=
      LinearOrderedField.le_trans (hinv (max n N)).1 (hmono_hi n (max n N) (Nat.le_max_left _ _))
    have h3 : (bis (max n N)).1 - (bis n).2 ≤ 0 := by
      have := sub_le_sub_right h2 (bis n).2; rwa [sub_self] at this
    exact not_lt_of_le (LinearOrderedField.le_trans h1 h3) hδ
  refine ⟨s, ?_, ?_⟩
  · -- Upper bound: `∀ x, S x → x ≤ s`
    intro x hx
    cases lt_or_ge s x with
    | inr hle => exact hle
    | inl hlt =>
      exfalso
      -- Unpack `s < x` into a positive lower margin `δ` between `cx` and `cLo`.
      refine Quotient.inductionOn x (fun cx hx hlt => ?_) hx hlt
      have hpos := (real_lt_iff_pos cLo cx).mp hlt
      obtain ⟨δ, hδ, N1, hN1⟩ := hpos
      have hD : (0 : ExactRat) < (b₀ - a₀) + 1 :=
        add_pos_of_nonneg_of_pos (sub_nonneg_of_le hab₀) (LinearOrderedField.zero_lt_one (K := ExactRat))
      obtain ⟨N2, hN2⟩ := exists_inv_pow2_lt (mul_pos (half_mul_lt hδ) (inv_pos hD))
      let M := max N1 N2
      -- `ofRat (bis M).2 - ofRat (bis M).1 < δ/2`, and `x ≤ ofRat (bis M).2`, contradiction!
      have hxM : mkReal cx ≤ ofRat (bis M).2 := (hinv M).2.2.2 (mkReal cx) hx
      have hgap : (bis M).2 - (bis M).1 < δ * invOfNat 2 := by
        rw [(hinv M).2.1]
        have h1 : (b₀ - a₀) * LinearOrderedField.inv (ofNat (2 ^ M)) ≤
                  ((b₀ - a₀) + 1) * LinearOrderedField.inv (ofNat (2 ^ M)) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (le_of_lt (LinearOrderedField.zero_lt_one (K := ExactRat))))
            (le_of_lt (inv_pos (pow2_pos M)))
        have hmono2 : LinearOrderedField.inv (ofNat (2 ^ M) : ExactRat) ≤ LinearOrderedField.inv (ofNat (2 ^ N2)) := by
          have hpow : 2 ^ N2 ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
          have hle : (ofNat (2 ^ N2) : ExactRat) ≤ ofNat (2 ^ M) := by
            by_cases he : 2 ^ N2 = 2 ^ M
            · rw [he]; exact LinearOrderedField.le_refl _
            · exact le_of_lt (ofNat_lt_ofNat (by omega))
          have h := mul_le_mul_of_nonneg_right hle (le_of_lt (mul_pos (inv_pos (pow2_pos M)) (inv_pos (pow2_pos N2))))
          have hl : (ofNat (2 ^ N2) : ExactRat) * (LinearOrderedField.inv (ofNat (2 ^ M)) * LinearOrderedField.inv (ofNat (2 ^ N2))) =
                    LinearOrderedField.inv (ofNat (2 ^ M)) := by
            rw [LinearOrderedField.mul_comm (LinearOrderedField.inv (ofNat (2 ^ M))), ← LinearOrderedField.mul_assoc,
                LinearOrderedField.mul_inv_cancel _ (ne_of_gt (pow2_pos N2)), LinearOrderedField.one_mul]
          have hr : (ofNat (2 ^ M) : ExactRat) * (LinearOrderedField.inv (ofNat (2 ^ M)) * LinearOrderedField.inv (ofNat (2 ^ N2))) =
                    LinearOrderedField.inv (ofNat (2 ^ N2)) := by
            rw [← LinearOrderedField.mul_assoc,
                LinearOrderedField.mul_inv_cancel _ (ne_of_gt (pow2_pos M)), LinearOrderedField.one_mul]
          rwa [hl, hr] at h
        have h2 := LinearOrderedField.le_trans h1 (mul_le_mul_of_nonneg_left hmono2 (le_of_lt hD))
        have h3 := mul_lt_mul_of_pos_left hN2 hD
        have hr3 : ((b₀ - a₀) + 1) * (δ * invOfNat 2 * LinearOrderedField.inv ((b₀ - a₀) + 1)) = δ * invOfNat 2 := by
          rw [LinearOrderedField.mul_comm ((b₀ - a₀) + 1), LinearOrderedField.mul_assoc,
              LinearOrderedField.mul_comm (LinearOrderedField.inv ((b₀ - a₀) + 1)),
              LinearOrderedField.mul_inv_cancel _ (ne_of_gt hD), mul_one]
        rw [hr3] at h3
        exact lt_of_le_of_lt h2 h3
      apply hxM
      refine ⟨δ * invOfNat 2, half_mul_lt hδ, M, fun n hn => ?_⟩
      have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
      change δ ≤ cx.seq n + -(bis n).1 at h1
      have h2 := hmono_lo M n hn
      -- `cx.seq n - (bis M).2 = (cx.seq n - (bis n).1) + ((bis n).1 - (bis M).1) - ((bis M).2 - (bis M).1)`
      have h3 : δ ≤ cx.seq n - (bis M).1 := by
        have _ := LinearOrderedField.add_le_add_left (c := cx.seq n) (neg_le_neg (hmono_lo M n hn))
        -- Since `(bis M).1 ≤ (bis n).1`, we have `-(bis n).1 ≤ -(bis M).1`.
        exact LinearOrderedField.le_trans h1 (LinearOrderedField.add_le_add_left (neg_le_neg h2) (cx.seq n))
      have h4 : (bis M).2 - (bis M).1 ≤ δ * invOfNat 2 := le_of_lt hgap
      have h5 := add_le_add h3 (neg_le_neg h4)
      have hl : δ + -(δ * invOfNat 2) = δ * invOfNat 2 := by
        calc δ + -(δ * invOfNat 2) = (δ * invOfNat 2 + δ * invOfNat 2) + -(δ * invOfNat 2) := by rw [half_add_half_mul δ]
          _ = δ * invOfNat 2 := by rw [LinearOrderedField.add_assoc, LinearOrderedField.add_neg_cancel, add_zero]
      have hr : (cx.seq n - (bis M).1) + -((bis M).2 - (bis M).1) = cx.seq n + -(bis M).2 := by
        simp only [sub_eq_add_neg, neg_add, neg_neg, LinearOrderedField.add_assoc]
        rw [LinearOrderedField.add_comm (-(bis M).2) (bis M).1,
            ← LinearOrderedField.add_assoc (-(bis M).1) (bis M).1 (-(bis M).2),
            neg_add_cancel, LinearOrderedField.zero_add]
      rw [hl, hr] at h5
      exact h5
  · -- Least upper bound: `∀ u, (∀ x, S x → x ≤ u) → s ≤ u`
    intro u hu
    cases lt_or_ge u s with
    | inr hle => exact hle
    | inl hlt =>
      exfalso
      refine Quotient.inductionOn u (fun cu hu hlt => ?_) hu hlt
      have hpos := (real_lt_iff_pos cu cLo).mp hlt
      obtain ⟨δ, hδ, N, hN⟩ := hpos
      -- At index `N`, for all `n ≥ N`, `(bis n).1 - cu.seq n ≥ δ`, AND `cLo` is Cauchy!
      obtain ⟨N2, hN2⟩ := cLo.isCauchy (δ * invOfNat 2) (half_mul_lt hδ)
      let M := max N N2
      -- Show `u < ofRat (bis M).1`!
      have hu_lt : mkReal cu < ofRat (bis M).1 := by
        change mkReal cu < mkReal (CauchySeq.const (bis M).1)
        rw [real_lt_iff_pos]
        refine ⟨δ * invOfNat 2, half_mul_lt hδ, M, fun n hn => ?_⟩
        have h1 := hN n (Nat.le_trans (Nat.le_max_left _ _) hn)
        change δ ≤ (bis n).1 + -cu.seq n at h1
        have h2 := (absQ_lt_iff.mp (hN2 n M (Nat.le_trans (Nat.le_max_right _ _) hn) (Nat.le_max_right _ _))).2
        change (bis n).1 - (bis M).1 < δ * invOfNat 2 at h2
        have h3 := add_le_add h1 (neg_le_neg (le_of_lt h2))
        have hl : δ + -(δ * invOfNat 2) = δ * invOfNat 2 := by
          calc δ + -(δ * invOfNat 2) = (δ * invOfNat 2 + δ * invOfNat 2) + -(δ * invOfNat 2) := by rw [half_add_half_mul δ]
            _ = δ * invOfNat 2 := by rw [LinearOrderedField.add_assoc, LinearOrderedField.add_neg_cancel, add_zero]
        have hr : ((bis n).1 + -cu.seq n) + -((bis n).1 - (bis M).1) = (bis M).1 + -cu.seq n := by
          simp only [sub_eq_add_neg, neg_add, neg_neg, LinearOrderedField.add_assoc]
          rw [LinearOrderedField.add_comm (-cu.seq n) (-(bis n).1 + (bis M).1),
              LinearOrderedField.add_assoc (-(bis n).1) (bis M).1 (-cu.seq n),
              ← LinearOrderedField.add_assoc (bis n).1 (-(bis n).1) ((bis M).1 + -cu.seq n),
              LinearOrderedField.add_neg_cancel, LinearOrderedField.zero_add]
        rw [hl, hr] at h3
        exact h3
      obtain ⟨x, hxS, hxlo⟩ := (hinv M).2.2.1
      exact not_lt_of_le (hu x hxS) (lt_of_lt_of_le hu_lt hxlo)

end Real

/-! ### Part 3: Concrete Instantiations on `Real` and `ExactRat` -/

/-- **Concrete Real-Valued Headline Theorem 1**: For EVERY real common quantile `h ∈ [1/4, 1/3)`,
    no strategyproof and Pareto-efficient real-valued matching mechanism weakly dominates `e(h)`. -/
theorem impossibility_identical_quantiles_real {h : Real}
    (hlo : invOfNat 4 ≤ h) (hhi : h < invOfNat 3) :
    IsLottery (identicalEndowment h) ∧
    ¬ ∃ M : Mechanism Real, MechanismValid M (identicalEndowment h) (fun _ => h) :=
  impossibility_identical_quantiles hlo hhi

/-- **Concrete Real-Valued Headline Theorem 2**: Impossibility on the 4D real heterogeneous
    region for the equal-mixture endowment `e_half = 1/2 (b,a,c,d) + 1/2 (d,c,b,a)`. -/
theorem impossibility_heterogeneous_region_real {h : QuantileVec Real}
    (hh : ValidQuantiles h)
    (hA : invOfNat 2 ≤ h agentA)
    (hD : invOfNat 2 ≤ h agentD)
    (hABC : h agentA + h agentB + h agentC < 1)
    (hDBC : h agentD + h agentB + h agentC < 1) :
    ¬ ∃ M : Mechanism Real, MechanismValid M (equalMixtureEndowment (K := Real)) h :=
  impossibility_heterogeneous_region hh hA hD hABC hDBC

/-- **Concrete Real-Valued Refutation of Open Problem 2 (Caragiannis, Frank & Roy, arXiv:2502.13772v2)**. -/
theorem open_problem_2_negative_real :
    ¬ ∃ U : UniversalMechanism Real, UniversalMechanismValidIdentical U :=
  open_problem_2_negative

/-- **Concrete Real-Valued Upper Boundary Tightness (`h = 1/3`)**. -/
theorem upper_boundary_third_feasible_real :
    let h3 : QuantileVec Real := fun _ => invOfNat 3
    let e3 := identicalEndowment (K := Real) (invOfNat 3)
    let x := xThird (K := Real)
    let z := detLottery (K := Real) matchM2
    IsLottery e3 ∧
    IsEfficient x profileP0 h3 ∧ WeaklyDominates x e3 profileP0 h3 ∧
    IsEfficient x profilePB h3 ∧ WeaklyDominates x e3 profilePB h3 ∧
    IsEfficient z profilePC h3 ∧ WeaklyDominates z e3 profilePC h3 ∧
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
              (profilePC agentC).WeakPrefers rz rx) :=
  @upper_boundary_third_feasible Real _

/-- **Concrete Real-Valued Positive Result at `h = 0` (TTC)**. -/
theorem positive_zero_quantile_mechanism_real {e : Agent → Item → Real} (he : IsLottery e) :
    ∃ M : Mechanism Real, MechanismValid M e (fun _ => 0) :=
  positive_zero_quantile_mechanism he

/-- **Concrete Rational Headline Theorem 1 (`ExactRat`)**: Identical quantiles `h ∈ [1/4, 1/3)`. -/
theorem impossibility_identical_quantiles_rat {h : ExactRat}
    (hlo : invOfNat 4 ≤ h) (hhi : h < invOfNat 3) :
    IsLottery (identicalEndowment h) ∧
    ¬ ∃ M : Mechanism ExactRat, MechanismValid M (identicalEndowment h) (fun _ => h) :=
  impossibility_identical_quantiles hlo hhi

/-- **Concrete Rational Headline Theorem 2 (`ExactRat`)**: 4D heterogeneous region for `e_half`. -/
theorem impossibility_heterogeneous_region_rat {h : QuantileVec ExactRat}
    (hh : ValidQuantiles h)
    (hA : invOfNat 2 ≤ h agentA)
    (hD : invOfNat 2 ≤ h agentD)
    (hABC : h agentA + h agentB + h agentC < 1)
    (hDBC : h agentD + h agentB + h agentC < 1) :
    ¬ ∃ M : Mechanism ExactRat, MechanismValid M (equalMixtureEndowment (K := ExactRat)) h :=
  impossibility_heterogeneous_region hh hA hD hABC hDBC

/-- **Concrete Rational Refutation of Open Problem 2 (`ExactRat`)**. -/
theorem open_problem_2_negative_rat :
    ¬ ∃ U : UniversalMechanism ExactRat, UniversalMechanismValidIdentical U :=
  open_problem_2_negative

/-- **Concrete Rational Upper Boundary Tightness (`h = 1/3`, `ExactRat`)**. -/
theorem upper_boundary_third_feasible_rat :
    let h3 : QuantileVec ExactRat := fun _ => invOfNat 3
    let e3 := identicalEndowment (K := ExactRat) (invOfNat 3)
    let x := xThird (K := ExactRat)
    let z := detLottery (K := ExactRat) matchM2
    IsLottery e3 ∧
    IsEfficient x profileP0 h3 ∧ WeaklyDominates x e3 profileP0 h3 ∧
    IsEfficient x profilePB h3 ∧ WeaklyDominates x e3 profilePB h3 ∧
    IsEfficient z profilePC h3 ∧ WeaklyDominates z e3 profilePC h3 ∧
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
              (profilePC agentC).WeakPrefers rz rx) :=
  @upper_boundary_third_feasible ExactRat _

/-- **Concrete Rational Positive Result at `h = 0` (`ExactRat`, TTC)**. -/
theorem positive_zero_quantile_mechanism_rat {e : Agent → Item → ExactRat} (he : IsLottery e) :
    ∃ M : Mechanism ExactRat, MechanismValid M e (fun _ => 0) :=
  positive_zero_quantile_mechanism he

/-- **Concrete Real-Valued Small-Quantile Positive Result (`h ∈ [0, 1/6)`, Threshold-Hall + TTC)**. -/
theorem positive_small_quantile_mechanism_real {h : Real}
    (h0 : (0 : Real) ≤ h) (h6 : h < invOfNat 6)
    {e : Agent → Item → Real} (he : IsLottery e) :
    ∃ M : Mechanism Real, MechanismValid M e (fun _ => h) :=
  positive_small_quantile_mechanism h0 h6 he

/-- **Concrete Real-Valued Large-Quantile Positive Result (`h ∈ [1/2, 1)`, Priority-Capped Top-Choice & Uniform)**. -/
theorem positive_large_quantile_mechanism_real {h : Real}
    (hlo : invOfNat 2 ≤ h) (h1 : h < 1)
    {e : Agent → Item → Real} (he : IsLottery e) :
    ∃ M : Mechanism Real, MechanismValid M e (fun _ => h) :=
  positive_large_quantile_mechanism hlo h1 he

/-- **Concrete Rational Small-Quantile Positive Result (`h ∈ [0, 1/6)`, `ExactRat`)**. -/
theorem positive_small_quantile_mechanism_rat {h : ExactRat}
    (h0 : (0 : ExactRat) ≤ h) (h6 : h < invOfNat 6)
    {e : Agent → Item → ExactRat} (he : IsLottery e) :
    ∃ M : Mechanism ExactRat, MechanismValid M e (fun _ => h) :=
  positive_small_quantile_mechanism h0 h6 he

/-- **Concrete Rational Large-Quantile Positive Result (`h ∈ [1/2, 1)`, `ExactRat`)**. -/
theorem positive_large_quantile_mechanism_rat {h : ExactRat}
    (hlo : invOfNat 2 ≤ h) (h1 : h < 1)
    {e : Agent → Item → ExactRat} (he : IsLottery e) :
    ∃ M : Mechanism ExactRat, MechanismValid M e (fun _ => h) :=
  positive_large_quantile_mechanism hlo h1 he

end QuantileMatching
