import SadicPisot.Cofinal

/-! Passing from nested blocks to an infinite sequence. Both the language
and the subtile here quantify over *all* finite prefixes of the sequence. -/
set_option autoImplicit false
noncomputable section
namespace SadicPisot

def Starts (s : ℕ → ℕ) (d : Dir) : Prop := ∀ i (h : i < d.length), d[i] = s i

def directive (i : ℕ) := (block (i+1))[i]'(by have := block_growth (i+1); omega)

theorem starts_block (j : ℕ) : Starts directive (block j) := by
  intro i hi
  have hu := List.prefix_iff_getElem?.mp
    (block_mono (show j ≤ j + (i+1) by omega)) i hi
  have hv := List.prefix_iff_getElem?.mp
    (block_mono (show i+1 ≤ j + (i+1) by omega)) i
    (show i < (block (i+1)).length by have := block_growth (i+1); omega)
  exact Option.some.inj (hu.symm.trans hv)

theorem Starts.shrink {s : ℕ → ℕ} {d e : Dir} (h : Starts s e) (hd : d <+: e) :
    Starts s d := by
  intro i hi
  have ht := List.prefix_iff_getElem?.mp hd i hi
  have he : i < e.length := hi.trans_le hd.length_le
  rw [List.getElem?_eq_getElem he] at ht
  exact (Option.some.inj ht.symm).trans (h _ he)

theorem extend_block {d : Dir} (h : Starts directive d) :
    ∃ j e, block j = d ++ e ∧ 0 < e.sum := by
  let j := d.length + 1
  have hl : d.length < (block j).length := by have := block_growth j; unfold j at *; omega
  have hp : d <+: block j := by
    apply List.prefix_iff_getElem?.mpr
    intro i hi
    rw [List.getElem?_eq_getElem (hi.trans hl), starts_block j, h i hi]
  obtain ⟨e,he⟩ := hp
  refine ⟨j,e,he.symm,?_⟩
  cases e with
  | nil => simp [← he] at hl
  | cons t ts =>
    have ht := block_good j t (by rw [← he]; simp)
    rw [List.sum_cons]
    omega

def Legal (s : ℕ → ℕ) (v : Word) : Prop :=
  ∃ d c p q, Starts s d ∧ act d [c] = p ++ v ++ q

theorem legal_iff (v : Word) : Legal directive v ↔ Language block v := by
  constructor
  · rintro ⟨d,c,p,q,h,he⟩
    obtain ⟨j,e,hj,hs⟩ := extend_block h
    have hm : c ∈ act e [c] := by
      apply List.count_pos_iff.mp
      have hh := col_pos hs c
      cases c with
      | false => rw [(incidence e false).1]; omega
      | true => rw [(incidence e true).2]; omega
    obtain ⟨u,w,hu⟩ := List.mem_iff_append.mp hm
    change act e [c] = u ++ ([c] ++ w) at hu
    refine ⟨j,c,act d u ++ p,q ++ act d w,?_⟩
    rw [hj, act_comp, hu, act_app, act_app, he]
    simp only [List.append_assoc]
  · rintro ⟨j,c,p,q,he⟩
    exact ⟨block j,c,p,q,starts_block j,he⟩

theorem starts_a (d : Dir) : ∃ q, act d [false] = [false] ++ q := by
  induction d with
  | nil => exact ⟨[],rfl⟩
  | cons k d ih =>
    obtain ⟨q,hq⟩ := ih
    have hp : 0 < (col k false).1 := by
      by_cases hk : k = 0
      · subst k; decide
      have := col_pos (show 0 < k by omega) false
      omega
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [act, hq, List.flatMap_append]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,img,hm,List.replicate_succ]
    exact ⟨_,rfl⟩

/-- Closure of coordinates of all a-positions in all finite a-supertiles. -/
def RauzyA (s : ℕ → ℕ) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d p, Starts s d ∧ Hit d p ∧ |x - wt p| < ε

theorem rauzy_eq : RauzyA directive = Subtile block := by
  funext x
  apply propext
  constructor
  · intro h ε hε
    obtain ⟨d,p,hd,⟨q,hp⟩,he⟩ := h ε hε
    obtain ⟨j,e,hj,_⟩ := extend_block hd
    obtain ⟨u,hu⟩ := starts_a e
    refine ⟨j,p,⟨q ++ act d u,?_⟩,he⟩
    rw [hj, act_comp, hu, act_app, hp, List.append_assoc]
    rfl
  · intro h ε hε
    obtain ⟨j,p,hp,he⟩ := h ε hε
    exact ⟨block j,p,starts_block j,hp,he⟩

def Hypotheses (s : ℕ → ℕ) : Prop :=
  (∀ u d : Dir, Starts s (u ++ d) → d ≠ [] → PositiveUnitIrred d) ∧
  (∀ u v : Dir, Starts s (u ++ v) → ∀ L : ℕ, ∃ p : Dir, L ≤ p.length ∧ Starts s (p ++ v)) ∧
  (∃ C : ℕ, ∀ u v, Legal s u → Legal s v → u.length = v.length →
    ∀ c : Bool, u.count c ≤ v.count c + C)

theorem hypotheses : Hypotheses directive := by
  refine ⟨?_,?_,?_⟩
  · intro u d hd hn
    obtain ⟨j,e,he,_⟩ := extend_block hd
    exact admissible.2.2.2.1 j u d e he hn
  · intro u v hv L
    obtain ⟨j,e,he,_⟩ := extend_block hv
    obtain ⟨i,p,q,hp,hl⟩ := recurs j u v e he L
    refine ⟨p,hl,(starts_block i).shrink ?_⟩
    rw [hp]
    exact List.prefix_append _ _
  · obtain ⟨C,hC⟩ := balanced
    exact ⟨C,fun u v hu hv => hC u v ((legal_iff u).mp hu) ((legal_iff v).mp hv)⟩

/-- Distinct translates of the same closed subtile meet throughout (3,4). -/
theorem stream_counterexample :
    ∃ s : ℕ → ℕ, Hypotheses s ∧
      RauzyA s ≠ (fun x => RauzyA s (x - lam)) ∧
      ∀ x : ℝ, 3 < x → x < 4 → RauzyA s x ∧ RauzyA s (x - lam) := by
  refine ⟨directive,hypotheses,?_⟩
  rw [rauzy_eq]
  exact ⟨distinct,overlap⟩

end SadicPisot
