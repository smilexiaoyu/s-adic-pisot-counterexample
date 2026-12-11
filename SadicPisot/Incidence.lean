import SadicPisot.Words

/-! Actual incidence columns for arbitrary products, with the binary monic
quadratic criterion for irreducibility. -/
set_option autoImplicit false
namespace SadicPisot

theorem col_add (k t : ℕ) (c : Bool) :
    (col (k+t) c).1 = (col k false).1 * (col t c).1 + (col k true).1 * (col t c).2 ∧
    (col (k+t) c).2 = (col k false).2 * (col t c).1 + (col k true).2 * (col t c).2 := by
  induction k with
  | zero => simp [col]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [col, ih.1, ih.2]
    constructor <;> ring

theorem img_counts_word (k : ℕ) (w : Word) :
    (w.flatMap (img k)).count false =
      (col k false).1 * w.count false + (col k true).1 * w.count true ∧
    (w.flatMap (img k)).count true =
      (col k false).2 * w.count false + (col k true).2 * w.count true := by
  induction w with
  | nil => simp
  | cons c w ih =>
    rw [List.flatMap_cons, List.count_append, List.count_append, (img_counts k c).1,
        (img_counts k c).2, ih.1, ih.2]
    cases c <;> simp <;> constructor <;> ring

theorem incidence (d : Dir) (c : Bool) :
    (act d [c]).count false = (col d.sum c).1 ∧ (act d [c]).count true = (col d.sum c).2 := by
  induction d with
  | nil => cases c <;> exact ⟨rfl,rfl⟩
  | cons k d ih =>
    rw [act, List.sum_cons, (img_counts_word k _).1, (img_counts_word k _).2, ih.1, ih.2]
    exact ⟨(col_add _ _ _).1.symm, (col_add _ _ _).2.symm⟩

def PositiveUnitIrred (d : Dir) : Prop :=
  let a := (act d [false]).count false
  let b := (act d [true]).count false
  let c := (act d [false]).count true
  let e := (act d [true]).count true
  (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < e) ∧ a * e = b * c + 1 ∧
    ∀ x : ℤ, x ^ 2 - ((a:ℤ) + e) * x + 1 ≠ 0

theorem positive_unit_irred (d : Dir) (h : 0 < d.sum) : PositiveUnitIrred d := by
  unfold PositiveUnitIrred
  dsimp only
  rw [(incidence d false).1, (incidence d false).2, (incidence d true).1, (incidence d true).2]
  have h₁ := col_pos h false
  have h₂ := col_pos h true
  refine ⟨by omega,det_one _,?_⟩
  have ht : (2 : ℤ) < (col d.sum false).1 + (col d.sum true).2 := by exact_mod_cast tr_gt h
  set t := ((col d.sum false).1 : ℤ) + (col d.sum true).2
  intro x he
  have hp : x * (t - x) = 1 := by linarith
  by_cases hx : x ≤ 0
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg hx (show 0 ≤ t - x by omega)]
  by_cases hb : t - x ≤ 0
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x by omega) hb]
  by_cases ha : x = 1
  · subst x; linarith
  nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ t - x by omega) (show 0 ≤ x by omega)]

end SadicPisot
