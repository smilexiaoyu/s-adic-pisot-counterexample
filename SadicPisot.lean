import SadicPisot.Stream
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Failure of Lebesgue almost-everywhere unique coverage for the binary
family. The transverse coordinate is x − φ y. Its lattice step is 1 + φ. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace SadicPisot

/-- Projected prefix closure for the letter c in nested a-supertiles. -/
def tile (s : ℕ → ℕ) (c : Bool) : Set ℝ :=
  {x | ∀ ε : ℝ, 0 < ε → ∃ d p, Starts s d ∧
    (∃ q, act d [false] = p ++ c :: q) ∧ |x - wt p| < ε}

/-- A collection of sets, so identical translates would only count once. -/
def collection (s : ℕ → ℕ) : Set (Set ℝ) :=
  {E | ∃ (c : Bool) (k : ℤ), E = {x | x - (k : ℝ) * lam ∈ tile s c}}

def DegreeOne (s : ℕ → ℕ) : Prop :=
  ∀ᵐ x : ℝ ∂volume, ∃! E : Set ℝ, E ∈ collection s ∧ x ∈ E

theorem no_degree_one (s : ℕ → ℕ)
    (hd : RauzyA s ≠ (fun x => RauzyA s (x - lam)))
    (ho : ∀ x : ℝ, 3 < x → x < 4 → RauzyA s x ∧ RauzyA s (x - lam)) :
    ¬ DegreeOne s := by
  let E : Set ℝ := {x | RauzyA s x}
  let F : Set ℝ := {x | RauzyA s (x - lam)}
  have he : E ∈ collection s := by
    refine ⟨false,0,?_⟩
    simp only [Int.cast_zero, zero_mul, sub_zero]
    rfl
  have hf : F ∈ collection s := by
    refine ⟨false,1,?_⟩
    simp only [Int.cast_one, one_mul]
    rfl
  intro h
  have hn : volume (Set.Ioo (3:ℝ) 4) = 0 := by
    apply measure_mono_null _ (ae_iff.mp h)
    intro x hx
    obtain ⟨hx₁,hx₂⟩ := ho x hx.1 hx.2
    intro hu
    have heq : E = F := hu.unique ⟨he,hx₁⟩ ⟨hf,hx₂⟩
    apply hd
    funext y
    apply propext
    change y ∈ E ↔ y ∈ F
    rw [heq]
  rw [Real.volume_Ioo] at hn
  exact (ENNReal.ofReal_pos.mpr (show (0:ℝ) < 4 - 3 by norm_num)).ne' hn

/-- A binary counterexample to the geometric conclusion, expressed in the
one-dimensional coordinate of the sorted family. -/
theorem tiling_counterexample : ∃ s : ℕ → ℕ, Hypotheses s ∧ ¬ DegreeOne s := by
  obtain ⟨s,hs,hd,ho⟩ := stream_counterexample
  exact ⟨s,hs,no_degree_one s hd ho⟩

end SadicPisot
