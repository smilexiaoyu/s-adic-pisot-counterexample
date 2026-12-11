import SadicPisot.Blocks

/-! A greedy expansion using only the central substitutions of the nested blocks. -/
set_option autoImplicit false
noncomputable section
namespace SadicPisot

def Hit (d : Dir) (p : Word) : Prop := ∃ q : Word, act d [false] = p ++ false :: q

theorem first_a (j : ℕ) : Hit (block j) [] := by
  induction j with
  | zero => exact ⟨[], rfl⟩
  | succ j ih =>
    obtain ⟨q,h⟩ := ih
    have hpos := col_pos (K_pos j) false
    have hp : 0 < (col (K j) false).1 := by omega
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    have h' : ∃ s, img (K j) false = [false] ++ s := by
      unfold img
      rw [hm, List.replicate_succ]
      exact ⟨_, rfl⟩
    obtain ⟨s,hs⟩ := h'
    change act (block j) [false] = [false] ++ q at h
    unfold Hit
    rw [block, act_comp, act_comp, h, act_app, act_single, hs, List.append_assoc, act_app, h]
    exact ⟨_, rfl⟩

theorem lift_digit {j : ℕ} {p : Word} (hp : Hit (block j) p)
    (d : ℕ) (hd : d < (col (K j) false).1) :
    ∃ v, Hit (block (j+1)) v ∧ lam ^ N j * (wt v - wt p) = d := by
  obtain ⟨q,hq⟩ := hp
  obtain ⟨s,hs⟩ := first_a j
  change act (block j) [false] = [false] ++ s at hs
  have hi : ∃ t, img (K j) false = List.replicate d false ++ ([false] ++ t) := by
    have he : (col (K j) false).1 = d + (((col (K j) false).1 - d - 1) + 1) := by omega
    unfold img
    rw [he, List.replicate_add, List.replicate_succ, List.append_assoc]
    exact ⟨_, rfl⟩
  obtain ⟨t,ht⟩ := hi
  refine ⟨act (block j) (List.replicate d false) ++ p, ?_, ?_⟩
  · unfold Hit
    rw [block, act_comp, act_comp, hs, act_app, act_single, ht, List.append_assoc,
        List.append_assoc, act_app, act_app, hq]
    simp only [List.append_assoc]
    exact ⟨_, rfl⟩
  · rw [wt_app, add_sub_cancel_right, ← block_sum, wt_act]
    simp [wt, List.count_replicate]

theorem enough {j : ℕ} {r : ℝ} (hr : r * lam ^ j ≤ 4) :
    lam ^ N j * r < ((col (K j) false).1 : ℝ) := by
  have he : lam ^ K j * lam ^ j = lam ^ N j * lam ^ 10 := by
    rw [← pow_add, K_spec, pow_add]
  have hbig : (12:ℝ) < lam ^ 10 := by
    have := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num) lam2.le 10
    linarith
  have h₁ := mul_le_mul_of_nonneg_left hr (lpow (N j)).le
  have h₂ := mul_lt_mul_of_pos_left hbig (lpow (N j))
  have h₃ := mul_le_mul_of_nonneg_right (col_lower (K_pos j)) (lpow j).le
  apply lt_of_mul_lt_mul_right _ (lpow j).le
  linarith

theorem approx (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 4) (j : ℕ) :
    ∃ p, Hit (block j) p ∧ 0 ≤ x - wt p ∧ (x - wt p) * lam ^ j ≤ 4 := by
  induction j with
  | zero => exact ⟨[],first_a _,by simpa using hx,by simpa using hx'⟩
  | succ j ih =>
    obtain ⟨p,hp,h₀,h₁⟩ := ih
    have hr := mul_nonneg (lpow (N j)).le h₀
    obtain ⟨v,hv,he⟩ := lift_digit hp _ ((Nat.floor_lt hr).mpr (enough h₁))
    have ha := Nat.floor_le hr
    have hb := Nat.lt_floor_add_one (lam ^ N j * (x - wt p))
    have hc : 0 ≤ x - wt v := by
      apply nonneg_of_mul_nonneg_right _ (lpow (N j))
      linarith
    have hd : (x - wt v) * lam ^ N j < 1 := by linarith
    have hf := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ l1 (show j ≤ N j by have := N_large j; omega)) hc
    refine ⟨v,hv,hc,?_⟩
    rw [pow_succ, ← mul_assoc]
    have hg := mul_lt_mul_of_pos_right (hf.trans_lt hd) lp
    unfold lam at hg ⊢
    linarith [phirange.2]

/-- Closure of projected a-positions in a cofinal nested sequence of a-supertiles. -/
def Subtile (D : ℕ → Dir) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ j p, Hit (D j) p ∧ |x - wt p| < ε

theorem full_interval (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 4) : Subtile block x := by
  intro ε he
  obtain ⟨j,hj⟩ := exists_nat_gt (4 / ε)
  have hg : (j : ℝ) < lam ^ j := by
    have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 1 by norm_num) j
    norm_num at h
    exact lt_of_lt_of_le (by linarith : (j:ℝ) < 2 ^ j) (pow_le_pow_left₀ (by norm_num) lam2.le _)
  obtain ⟨p,hp,hq,hr⟩ := approx x hx hx' j
  refine ⟨j,p,hp,?_⟩
  rw [abs_of_nonneg hq]
  apply lt_of_mul_lt_mul_right _ (lpow j).le
  rw [mul_comm ε]
  exact hr.trans_lt ((div_lt_iff₀ he).mp (hj.trans hg))

theorem overlap (x : ℝ) (hx : 3 < x) (hx' : x < 4) :
    Subtile block x ∧ Subtile block (x - lam) := by
  unfold lam
  constructor <;> apply full_interval <;> linarith [phirange.1, phirange.2]

end SadicPisot
