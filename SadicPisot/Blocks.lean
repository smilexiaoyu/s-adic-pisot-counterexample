import SadicPisot.Words

/-! Recurrent directive prefixes and a uniform bound at level zero. -/
set_option autoImplicit false
noncomputable section
namespace SadicPisot

def N : ℕ → ℕ
  | 0 => 0
  | j+1 => 2 * N j + (N j + 10 - j)
def K (j : ℕ) := N j + 10 - j
def block : ℕ → Dir
  | 0 => []
  | j+1 => block j ++ ([K j] ++ block j)

theorem N_step (j : ℕ) : N (j+1) = 2 * N j + K j := rfl

theorem N_large (j : ℕ) : 10 * j ≤ N j := by
  induction j with
  | zero => simp
  | succ j ih => rw [N_step, K]; omega

theorem K_large (j : ℕ) : 10 ≤ K j := by unfold K; have := N_large j; omega
theorem K_pos (j : ℕ) : 0 < K j := by have := K_large j; omega
theorem K_spec (j : ℕ) : K j + j = N j + 10 := by unfold K; have := N_large j; omega

@[simp] theorem block_sum (j : ℕ) : (block j).sum = N j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [block, List.sum_append, List.sum_singleton, ih, N_step]
    omega

theorem block_mono {i j : ℕ} (h : i ≤ j) : block i <+: block j := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ n _ ih =>
    rw [block]
    exact ih.trans (List.prefix_append _ _)

theorem block_growth (j : ℕ) : j ≤ (block j).length := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [block, List.length_append, List.length_append, List.length_singleton]
    omega

theorem block_good (j : ℕ) : ∀ k ∈ block j, 10 ≤ k := by
  induction j with
  | zero => simp [block]
  | succ j ih =>
    intro k hk
    simp only [block, List.mem_append, List.mem_singleton] at hk
    rcases hk with h | h | h
    · exact ih _ h
    · exact h.symm ▸ K_large j
    · exact ih _ h

theorem act_cut (d : Dir) (w p : Word) (b : Bool) (q : Word)
    (h : act d w = p ++ b :: q) :
    ∃ u c v r s, w = u ++ c :: v ∧ act d [c] = r ++ b :: s ∧ p = act d u ++ r := by
  induction w generalizing p with
  | nil => simp at h
  | cons a w ih =>
    change act d ([a] ++ w) = _ at h
    rw [act_app] at h
    rcases List.append_eq_append_iff.mp h with ⟨t,hp,ht⟩ | ⟨t,ha,ht⟩
    · obtain ⟨u,c,v,r,s,hu,hr,he⟩ := ih t ht
      refine ⟨a :: u,c,v,r,s,by simp [hu],hr,?_⟩
      change p = act d ([a] ++ u) ++ r
      rw [act_app, List.append_assoc, hp, he]
    · cases t with
      | nil =>
        simp only [List.append_nil] at ha
        obtain ⟨u,c,v,r,s,hu,hr,he⟩ := ih [] ht.symm
        refine ⟨a :: u,c,v,r,s,by simp [hu],hr,?_⟩
        change p = act d ([a] ++ u) ++ r
        rw [act_app, List.append_assoc, ← he, ha, List.append_nil]
      | cons x t =>
        simp only [List.cons_append, List.cons.injEq] at ht
        exact ⟨[],a,w,p,t,rfl,by rw [ha, ← ht.1],by simp⟩

def Bound (d : Dir) (B : ℝ) : Prop :=
  ∀ (a : Bool) (p : Word) (b : Bool) (q : Word), act d [a] = p ++ b :: q → |wt p| ≤ B

theorem Bound.comp {d e : Dir} {B C : ℝ} (hd : Bound d B) (he : Bound e C) :
    Bound (d ++ e) (B + C / lam ^ d.sum) := by
  intro a p b q h
  rw [act_comp] at h
  obtain ⟨u,c,v,r,s,hu,hr,hp⟩ := act_cut d _ _ _ _ h
  have hw : |wt (act d u)| ≤ C / lam ^ d.sum := by
    rw [le_div_iff₀ (lpow _), mul_comm, ← abs_of_pos (lpow d.sum), ← abs_mul, wt_act]
    exact he _ _ _ _ hu
  rw [hp, wt_app, add_comm B]
  exact (abs_add_le _ _).trans (add_le_add hw (hd _ _ _ _ hr))

theorem bound_single (k : ℕ) : Bound [k] (4 * lam ^ k) := by
  intro a p b q h
  rw [act_single] at h
  have hl : (p.length : ℝ) ≤ 2 * lam ^ k := by
    have hs : p.length ≤ (img k a).length := (show p <+: img k a from ⟨_, h.symm⟩).length_le
    have he : (img k a).length = (col k a).1 + (col k a).2 := by simp [img]
    rw [he] at hs
    exact le_trans (by exact_mod_cast hs : (p.length : ℝ) ≤ (col k a).1 + (col k a).2) (col_bounds k a)
  have hf : (p.count false : ℝ) ≤ p.length := by exact_mod_cast List.count_le_length
  have ht : (p.count true : ℝ) ≤ p.length := by exact_mod_cast List.count_le_length
  have h' := mul_le_mul_of_nonneg_right phirange.2.le (Nat.cast_nonneg (α := ℝ) (p.count true))
  have h'' := mul_nonneg (by linarith [phirange.1] : 0 ≤ phi) (Nat.cast_nonneg (α := ℝ) (p.count true))
  unfold wt
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (p.count false), lpow k]

def cap : ℝ := 16 * lam ^ 10

theorem cap_pos : 0 < cap := mul_pos (by norm_num) (lpow _)

theorem step_estimate (j : ℕ) :
    (4 * lam ^ K j + (cap - cap / lam ^ j) / lam ^ K j) / lam ^ N j
      ≤ cap / lam ^ j - cap / lam ^ (j+1) := by
  have h₀ : 16 ≤ lam ^ K j := by
    calc
      (16:ℝ) = 2 ^ 4 := by norm_num
      _ ≤ lam ^ 4 := pow_le_pow_left₀ (by norm_num) lam2.le _
      _ ≤ _ := pow_le_pow_right₀ l1 (by have := K_large j; omega)
  have h₁ : (cap - cap / lam ^ j) / lam ^ K j ≤ lam ^ 10 := by
    rw [div_le_iff₀ (lpow _)]
    have := mul_le_mul_of_nonneg_left h₀ (lpow 10).le
    have hp := div_pos cap_pos (lpow j)
    unfold cap at *
    linarith
  have h₂ : lam ^ 10 ≤ lam ^ K j := pow_le_pow_right₀ l1 (K_large j)
  have h₃ : lam ^ K j / lam ^ N j = lam ^ 10 / lam ^ j := by
    rw [div_eq_div_iff (lpow _).ne' (lpow _).ne', ← pow_add, K_spec, mul_comm, pow_add]
  have h₄ : cap / lam ^ (j+1) ≤ (cap / lam ^ j) / 2 := by
    rw [pow_succ, ← div_div]
    exact div_le_div_of_nonneg_left (div_pos cap_pos (lpow _)).le (by norm_num) lam2.le
  calc
    _ ≤ 5 * lam ^ K j / lam ^ N j := div_le_div_of_nonneg_right (by linarith) (lpow _).le
    _ = 5 * (lam ^ 10 / lam ^ j) := by rw [mul_div_assoc, h₃]
    _ ≤ _ := by
      unfold cap at *
      simp only [mul_div_assoc] at h₄ ⊢
      linarith [div_pos (lpow 10) (lpow j)]

theorem block_bound (j : ℕ) : Bound (block j) (cap - cap / lam ^ j) := by
  induction j with
  | zero =>
    intro a p b q h
    have : p = [] := by
      have hl := congrArg List.length h
      simp [block, act] at hl
      exact List.eq_nil_of_length_eq_zero (by omega)
    simp [this]
  | succ j ih =>
    rw [block]
    have hv := ih.comp ((bound_single (K j)).comp ih)
    rw [block_sum, List.sum_singleton] at hv
    intro a p b q h
    exact (hv a p b q h).trans (by linarith [step_estimate j])

end SadicPisot
