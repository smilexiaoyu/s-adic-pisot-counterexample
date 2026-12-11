import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Binary substitutions with sorted images. The letter false is a. -/
set_option autoImplicit false
noncomputable section
namespace SadicPisot

abbrev Word := List Bool
abbrev Dir := List ℕ

def phi : ℝ := (1 + Real.sqrt 5) / 2
def lam : ℝ := 1 + phi

theorem phisq : phi ^ 2 = phi + 1 := by
  unfold phi
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]

theorem phirange : 1 < phi ∧ phi < 2 := by
  unfold phi
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have h' := Real.sqrt_nonneg 5
  constructor <;> nlinarith

theorem lam2 : 2 < lam := by unfold lam; linarith [phirange.1]
theorem lp : 0 < lam := by linarith [lam2]
theorem l1 : 1 ≤ lam := by linarith [lam2]
theorem lpow (n : ℕ) : 0 < lam ^ n := pow_pos lp n

def col : ℕ → Bool → ℕ × ℕ
  | 0, false => (1, 0)
  | 0, true => (0, 1)
  | k+1, c => (2 * (col k c).1 + (col k c).2, (col k c).1 + (col k c).2)

def img (k : ℕ) (c : Bool) : Word :=
  List.replicate (col k c).1 false ++ List.replicate (col k c).2 true

theorem col_pos {k : ℕ} (hk : 0 < k) (c : Bool) :
    0 < (col k c).2 ∧ (col k c).2 ≤ (col k c).1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => cases c <;> decide
    | succ k =>
      have h := ih (by omega)
      rw [col]
      dsimp
      omega

theorem det_one (k : ℕ) :
    (col k false).1 * (col k true).2 = (col k true).1 * (col k false).2 + 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [col, col]
    dsimp
    nlinarith

theorem tr_gt {k : ℕ} (hk : 0 < k) :
    2 < (col k false).1 + (col k true).2 := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => decide
    | succ k =>
      have h := col_pos (show 0 < k + 1 by omega) false
      rw [col]
      dsimp
      omega

theorem expanding (k : ℕ) (c : Bool) :
    phi * (col k c).1 + (col k c).2 = lam ^ k * (if c then 1 else phi) := by
  induction k with
  | zero => cases c <;> simp [col]
  | succ k ih =>
    rw [col, pow_succ, mul_right_comm, ← ih]
    dsimp
    push_cast
    unfold lam
    linear_combination -((col k c).1 : ℝ) * phisq

theorem contracting (k : ℕ) (c : Bool) :
    lam ^ k * ((col k c).1 - phi * (col k c).2 : ℝ) = (if c then -phi else 1) := by
  induction k with
  | zero => cases c <;> simp [col]
  | succ k ih =>
    rw [col, pow_succ, mul_assoc, ← ih]
    congr 1
    dsimp
    push_cast
    unfold lam
    linear_combination -(((col k c).1 : ℝ) + (col k c).2) * phisq

theorem col_bounds (k : ℕ) (c : Bool) :
    ((col k c).1 : ℝ) + (col k c).2 ≤ 2 * lam ^ k := by
  have h := expanding k c
  have h₁ := mul_le_mul_of_nonneg_right phirange.1.le
    (show (0:ℝ) ≤ (col k c).1 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left
    (show (if c then (1:ℝ) else phi) ≤ 2 by split <;> linarith [phirange.2]) (lpow k).le
  linarith

theorem col_lower {k : ℕ} (hk : 0 < k) :
    lam ^ k ≤ 3 * ((col k false).1 : ℝ) := by
  have h := expanding k false
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  have h₀ : ((col k false).2 : ℝ) ≤ (col k false).1 := by exact_mod_cast (col_pos hk false).2
  have h₁ := mul_le_mul_of_nonneg_right phirange.2.le
    (show (0:ℝ) ≤ (col k false).1 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left phirange.1.le (lpow k).le
  linarith

def wt (w : Word) : ℝ := (w.count false : ℝ) - phi * w.count true

@[simp] theorem wt_nil : wt [] = 0 := by simp [wt]
@[simp] theorem wt_app (u v : Word) : wt (u ++ v) = wt u + wt v := by
  simp only [wt, List.count_append, Nat.cast_add]
  ring

def act : Dir → Word → Word
  | [], w => w
  | k :: d, w => (act d w).flatMap (img k)

@[simp] theorem act_nil (d : Dir) : act d [] = [] := by
  induction d <;> simp [act, *]

theorem act_app (d : Dir) (u v : Word) : act d (u ++ v) = act d u ++ act d v := by
  induction d <;> simp [act, *, List.flatMap_append]

theorem act_comp (d e : Dir) (w : Word) : act (d ++ e) w = act d (act e w) := by
  induction d <;> simp [act, *]

@[simp] theorem act_single (k : ℕ) (c : Bool) : act [k] [c] = img k c := by
  simp [act]

theorem img_counts (k : ℕ) (c : Bool) :
    (img k c).count false = (col k c).1 ∧ (img k c).count true = (col k c).2 := by
  simp [img, List.count_replicate]

theorem wt_act (d : Dir) (w : Word) : lam ^ d.sum * wt (act d w) = wt w := by
  have aux (k : ℕ) (v : Word) : lam ^ k * wt (v.flatMap (img k)) = wt v := by
    induction v with
    | nil => simp
    | cons c v ih =>
      rw [List.flatMap_cons, wt_app, mul_add, ih]
      have e : lam ^ k * wt (img k c) = wt [c] := by
        unfold wt
        rw [(img_counts k c).1, (img_counts k c).2, contracting]
        cases c <;> simp
      rw [e, ← wt_app]
      rfl
  induction d with
  | nil => simp [act]
  | cons k d ih =>
    rw [act, List.sum_cons, pow_add, mul_comm (lam ^ k), mul_assoc, aux, ih]

end SadicPisot
