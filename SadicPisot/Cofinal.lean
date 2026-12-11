import SadicPisot.Digits
import SadicPisot.Language
import SadicPisot.Incidence

/-! The obstruction in cofinal binary coordinates.

D j records a prefix of the directive sequence using the codes k for the
sorted substitution whose incidence columns are col k. Nonempty consecutive
products are checked on actual image counts. In the coordinate x - phi*y,
the generator (1,-1) acts by addition of lam.
-/
set_option autoImplicit false
noncomputable section
namespace SadicPisot

def Admissible (D : ℕ → Dir) : Prop :=
  (∀ j, j ≤ (D j).length) ∧ (∀ i j, i ≤ j → D i <+: D j) ∧ Recurs D ∧
  (∀ j (u d v : Dir), D j = u ++ d ++ v → d ≠ [] → PositiveUnitIrred d) ∧
  Balanced D

theorem admissible : Admissible block := by
  refine ⟨block_growth,fun _ _ => block_mono,recurs,?_,balanced⟩
  intro j u d v he hn
  apply positive_unit_irred
  cases d with
  | nil => contradiction
  | cons k d =>
    have h := block_good j k (by rw [he]; simp)
    rw [List.sum_cons]
    omega

def translate (D : ℕ → Dir) (x : ℝ) : Prop := Subtile D (x - lam)

theorem distinct : Subtile block ≠ translate block := by
  intro h
  have hx (n : ℕ) : Subtile block ((n:ℝ) * lam) := by
    induction n with
    | zero => simpa using full_interval 0 le_rfl (by norm_num)
    | succ n ih =>
      rw [h]
      unfold translate
      rw [Nat.cast_succ, add_mul, one_mul, add_sub_cancel_right]
      exact ih
  obtain ⟨n,hn⟩ := exists_nat_gt (cap + 3)
  have hb : (n:ℝ) * lam ≤ cap + 3 := by
    apply bounded_tile
    intro ε he
    obtain ⟨j,p,⟨q,hq⟩,hp⟩ := hx n ε he
    exact ⟨j,p,q,hq,hp⟩
  linarith [mul_le_mul_of_nonneg_left l1 (Nat.cast_nonneg (α := ℝ) n)]

/-- A necessary condition for a degree-one tiling on the line. -/
def NoOpenSelfOverlap (D : ℕ → Dir) : Prop :=
  Subtile D ≠ translate D →
  ∀ a b : ℝ, a < b → ¬ ∀ x : ℝ, a < x → x < b → Subtile D x ∧ translate D x

theorem binary_obstruction :
    ∃ D : ℕ → Dir, Admissible D ∧ ¬ NoOpenSelfOverlap D := by
  exact ⟨block,admissible,fun h => h distinct 3 4 (by norm_num) overlap⟩

end SadicPisot
