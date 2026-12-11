import SadicPisot.Blocks

/-! Balance in both coordinates and recurrence, using a cofinal presentation. -/
set_option autoImplicit false
noncomputable section
namespace SadicPisot

def Language (D : ℕ → Dir) (v : Word) : Prop :=
  ∃ j c p q, act (D j) [c] = p ++ v ++ q

def Balanced (D : ℕ → Dir) : Prop :=
  ∃ C : ℕ, ∀ u v, Language D u → Language D v → u.length = v.length →
    ∀ c : Bool, u.count c ≤ v.count c + C

theorem count_total (v : Word) : v.count false + v.count true = v.length := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    cases a <;> simp <;> omega

theorem prefix_bound (j : ℕ) (c : Bool) (p q : Word) (h : act (block j) [c] = p ++ q) :
    |wt p| ≤ cap + 2 := by
  cases q with
  | nil =>
    rw [List.append_nil] at h
    rw [← h]
    have hb : |wt [c]| ≤ 2 := by
      cases c <;> simp [wt, abs_le]
      constructor <;> linarith [phirange.1,phirange.2]
    have he := congrArg abs (wt_act (block j) [c])
    rw [abs_mul, abs_of_pos (lpow _)] at he
    have ht := mul_le_mul_of_nonneg_right (one_le_pow₀ l1 (n := (block j).sum))
      (abs_nonneg (wt (act (block j) [c])))
    linarith [cap_pos]
  | cons b q =>
    exact (block_bound j c p b q h).trans (by linarith [div_pos cap_pos (lpow j)])

theorem factor_bound {v : Word} (hv : Language block v) : |wt v| ≤ 2 * (cap + 2) := by
  obtain ⟨j,c,p,q,h⟩ := hv
  have h₁ := prefix_bound j c (p ++ v) q h
  rw [List.append_assoc] at h
  have h₂ := prefix_bound j c p (v ++ q) h
  rw [wt_app, abs_le] at h₁
  rw [abs_le] at h₂ ⊢
  constructor <;> linarith

theorem balanced : Balanced block := by
  obtain ⟨C,hC⟩ := exists_nat_gt (4 * (cap + 2))
  refine ⟨C,?_⟩
  intro u v hu hv he c
  have h₀ := abs_le.mp (factor_bound hu)
  have h₁ := abs_le.mp (factor_bound hv)
  have ht : (u.count false : ℝ) + u.count true = (v.count false : ℝ) + v.count true := by
    exact_mod_cast ((count_total u).trans (he.trans (count_total v).symm))
  unfold wt at h₀ h₁
  suffices (u.count c : ℝ) ≤ v.count c + (C:ℝ) by exact_mod_cast this
  by_contra! hn
  have hp := mul_nonneg (by linarith [phirange.1] : 0 ≤ phi)
    (show 0 ≤ (u.count c : ℝ) - v.count c by linarith [Nat.cast_nonneg (α := ℝ) C])
  cases c <;> linarith [congrArg (fun z : ℝ => phi * z) ht]

/-- All finite factors recur at arbitrarily late offsets. -/
def Recurs (D : ℕ → Dir) : Prop :=
  ∀ (j : ℕ) (u v w : Dir), D j = u ++ v ++ w → ∀ L : ℕ,
    ∃ i p q, D i = p ++ v ++ q ∧ L ≤ p.length

theorem recurs : Recurs block := by
  intro j u v w h L
  let n := j + L
  obtain ⟨s,hs⟩ := block_mono (show j ≤ n by unfold n; omega)
  refine ⟨n+1,block n ++ [K n] ++ u,w ++ s,?_,?_⟩
  · rw [block]
    have he : block n = u ++ v ++ w ++ s := by rw [← h]; exact hs.symm
    conv_lhs => rhs; rhs; rw [he]
    simp only [List.append_assoc]
  · have hn := block_growth n
    simp only [List.length_append, List.length_singleton]
    unfold n at *
    omega

theorem bounded_tile (x : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ j p q, act (block j) [false] = p ++ false :: q ∧ |x - wt p| < ε) :
    x ≤ cap + 3 := by
  obtain ⟨j,p,q,hp,he⟩ := h 1 (by norm_num)
  have ht := prefix_bound j false p _ hp
  linarith [(abs_le.mp ht).2,(abs_lt.mp he).2]

end SadicPisot
