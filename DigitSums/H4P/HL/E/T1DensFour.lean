import DigitSums.H4P.HL.E.T1DensBox

/-!
# T1Dens (fourth moment): `E_x (E_h 𝒟_{P(h)}(f))⁴` as a Tao–Ziegler form average

`E_x (E_{h ∈ [M]^{s_0}} 𝒟^{D'}_{P(h)[-M,M]}(f)(x))⁴ = E_x E_{m ∈ box} ∏_{(c, ω)} f(x + Q_{c,ω}(m))`,
`c < 4`, `ω ∈ {0,1}^{D'} \ {0}`, with `Q_{c,ω}(m) = ∑_{i : ω_i = 1} P_i(h^{(c)}) (p^{(c)}_{i,0} - p^{(c)}_{i,1})`.
-/

open Finset MvPolynomial
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8
open H4P.HL.E.R9f.CFZBox

namespace H4P.HL.E.T1Dens

open T1Core (aOf SOf hBox)

theorem avg_pow_eq {α : Type*} (Θ : Finset α) (F : α → ℝ) (n : ℕ) :
    avg Θ F ^ n = avg (Fintype.piFinset fun _ : Fin n => Θ) (fun θs => ∏ c, F (θs c)) := by
  unfold avg
  rw [mul_pow, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  push_cast
  rw [inv_pow]
  congr 1
  rw [← prod_univ_sum (fun _ : Fin n => Θ) (fun _ θ => F θ)]
  simp

/-- Variables `(h^{(c)}, p^{(c)}_{i,b})`, `c < 4`. -/
abbrev σ3 (s0 D' : ℕ) := Fin 4 × (Fin s0 ⊕ (Fin D' × Bool))

noncomputable def term3 {s0 D' : ℕ} (P : Fin D' → MvPolynomial (Fin s0) ℤ) (c : Fin 4) (i : Fin D')
    (b : Bool) : MvPolynomial (σ3 s0 D') ℤ :=
  rename (fun a => (c, Sum.inl a)) (P i) * X (c, Sum.inr (i, b))

/-- `Q_{c,ω} = ∑_{i : ω_i = 1} P_i(h^{(c)}) (p^{(c)}_{i,0} - p^{(c)}_{i,1})`. -/
noncomputable def Q3 {s0 D' : ℕ} (P : Fin D' → MvPolynomial (Fin s0) ℤ)
    (cω : Fin 4 × (Fin D' → Bool)) : MvPolynomial (σ3 s0 D') ℤ :=
  ∑ i ∈ univ.filter (fun i => cω.2 i = true), (term3 P cω.1 i false - term3 P cω.1 i true)

def t3 (s0 D' Mb : ℕ) : σ3 s0 D' → ℤ := fun v => Sum.elim (fun _ => 0) (fun _ => -(Mb : ℤ) - 1) v.2
def M3 (s0 D' Mb : ℕ) : σ3 s0 D' → ℕ := fun v => Sum.elim (fun _ => Mb) (fun _ => 2 * Mb + 1) v.2

/-- The index set `{0,1,2,3} × ({0,1}^{D'} \ {0})`. -/
def T03 (D' : ℕ) : Finset (Fin 4 × (Fin D' → Bool)) := univ ×ˢ univ.erase (fun _ => false)

theorem eval_Q3 {s0 D' : ℕ} (P : Fin D' → MvPolynomial (Fin s0) ℤ) (mv : σ3 s0 D' → ℤ)
    (cω : Fin 4 × (Fin D' → Bool)) :
    eval mv (Q3 P cω) = ∑ i ∈ univ.filter (fun i => cω.2 i = true),
      eval (fun a => mv (cω.1, Sum.inl a)) (P i) *
        (mv (cω.1, Sum.inr (i, false)) - mv (cω.1, Sum.inr (i, true))) := by
  unfold Q3 term3
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_sub, map_mul, map_mul, eval_rename, eval_X, eval_X, ← mul_sub]
  rfl

/-- The parameter map. -/
def phi3 {s0 D' : ℕ} (θs : Fin 4 → (Fin s0 → ℤ) × (Fin D' → ℤ × ℤ)) : σ3 s0 D' → ℤ :=
  fun v => Sum.elim (fun a => (θs v.1).1 a)
    (fun ib => if ib.2 then ((θs v.1).2 ib.1).2 else ((θs v.1).2 ib.1).1) v.2

/-- **Structural identity for the fourth moment.** -/
theorem avg_AD_pow_four {s0 D' : ℕ} (P : Fin D' → MvPolynomial (Fin s0) ℤ) (Mb : ℕ)
    (Nt : ℕ) [NeZero Nt] (f : ZMod Nt → ℝ) :
    avg univ (fun x : ZMod Nt =>
        T1Core.Densify.AD (hBox s0 Mb) (aOf P) (SOf D' Mb) (fun _ z => f z) x ^ 4) =
      avg univ (fun x : ZMod Nt => avg (boxS (t3 s0 D' Mb) (M3 s0 D' Mb)) (fun mv =>
        ∏ i ∈ T03 D', f (x + ((eval mv (Q3 P i) : ℤ) : ZMod Nt)))) := by
  refine avg_congr fun x _ => ?_
  unfold T1Core.Densify.AD boxDualGen diffAvg
  rw [avg_avg_eq_product, avg_pow_eq]
  set Θ := hBox s0 Mb ×ˢ Fintype.piFinset (fun i : Fin D' => SOf D' Mb i ×ˢ SOf D' Mb i)
  have hc : ∀ θs ∈ Fintype.piFinset (fun _ : Fin 4 => Θ),
      (∏ c, ∏ ω ∈ (univ : Finset (Fin D' → Bool)).erase (fun _ => false),
        f (cubePt x (fun i => aOf P (θs c).1 i * (((θs c).2 i).1 - ((θs c).2 i).2)) ω)) =
      (fun mv => ∏ i ∈ T03 D', f (x + ((eval mv (Q3 P i) : ℤ) : ZMod Nt))) (phi3 θs) := by
    intro θs _
    simp only [T03]
    rw [prod_product]
    refine prod_congr rfl fun c _ => prod_congr rfl fun ω _ => ?_
    unfold cubePt
    congr 3
    rw [eval_Q3, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · simp only [phi3, Sum.elim_inl, Sum.elim_inr, aOf]
      rfl
    · rfl
  rw [avg_congr hc]
  refine avg_nbij' phi3
    (fun mv => fun c => (fun a => mv (c, Sum.inl a),
      fun i => (mv (c, Sum.inr (i, false)), mv (c, Sum.inr (i, true)))))
    (fun θs hθ => ?_) (fun mv hmv => ?_) (fun θs _ => ?_) (fun mv _ => ?_)
    (fun mv => ∏ i ∈ T03 D', f (x + ((eval mv (Q3 P i) : ℤ) : ZMod Nt)))
  · simp only [Θ, Fintype.mem_piFinset, mem_product, hBox, SOf, mem_Icc] at hθ
    rw [mem_boxS]
    rintro ⟨c, a | ⟨i, b⟩⟩
    · simp only [phi3, t3, M3, Sum.elim_inl]; have := (hθ c).1 a; omega
    · simp only [phi3, t3, M3, Sum.elim_inr]
      have := (hθ c).2 i
      cases b <;> simp <;> omega
  · rw [mem_boxS] at hmv
    simp only [Θ, Fintype.mem_piFinset, mem_product, hBox, SOf, mem_Icc]
    intro c
    refine ⟨fun a => ?_, fun i => ?_⟩
    · have := hmv (c, Sum.inl a); simp only [t3, M3, Sum.elim_inl] at this; omega
    · have h1 := hmv (c, Sum.inr (i, false)); have h2 := hmv (c, Sum.inr (i, true))
      simp only [t3, M3, Sum.elim_inr] at h1 h2
      push_cast at h1 h2
      omega
  · funext c; ext <;> simp [phi3]
  · funext v
    rcases v with ⟨c, a | ⟨i, b⟩⟩ <;> simp [phi3]
    cases b <;> rfl

/-! ## The hypotheses of `genForms'` for `Q_{c,ω}` -/

theorem Q3_deg {s0 D' d : ℕ} (hd : 1 ≤ d) (P : Fin D' → MvPolynomial (Fin s0) ℤ)
    (h : ∀ j, (P j).totalDegree ≤ d - 1) (cω : Fin 4 × (Fin D' → Bool)) :
    (Q3 P cω).totalDegree ≤ d := by
  unfold Q3
  refine totalDegree_finsetSum_le fun i _ => (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · have := totalDegree_term_le (fun a => ((cω.1, Sum.inl a) : σ3 s0 D')) (P i)
      ((cω.1, Sum.inr (i, false)) : σ3 s0 D') (h i)
    unfold term3; omega
  · have := totalDegree_term_le (fun a => ((cω.1, Sum.inl a) : σ3 s0 D')) (P i)
      ((cω.1, Sum.inr (i, true)) : σ3 s0 D') (h i)
    unfold term3; omega

theorem Q3_coeff {s0 D' : ℕ} (P : Fin D' → MvPolynomial (Fin s0) ℤ) {B : ℝ} (hB0 : 0 ≤ B)
    (h : ∀ j s, |((P j).coeff s : ℝ)| ≤ B) (cω : Fin 4 × (Fin D' → Bool)) (s) :
    |((Q3 P cω).coeff s : ℝ)| ≤ (D' : ℝ) * (B + B) := by
  have hinj : Function.Injective (fun a : Fin s0 => ((cω.1, Sum.inl a) : σ3 s0 D')) := by
    intro a a' haa; simpa using haa
  unfold Q3
  refine (coeff_sum_abs_le _ _ (fun _ => B + B) (fun i _ s => coeff_sub_abs_le _ _
    (coeff_term_abs_le _ hinj _ _ hB0 (h i)) (coeff_term_abs_le _ hinj _ _ hB0 (h i)) s) s).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  exact_mod_cast (card_filter_le _ _).trans (by simp)

/-- The evaluation points for non-constancy. -/
def aPt {s0 D' : ℕ} (c : Fin 4) (i : Fin D') (g0 : Fin s0 → ℤ) : σ3 s0 D' → ℤ :=
  fun v => if v.1 = c then Sum.elim g0 (fun kb => if kb = (i, false) then 1 else 0) v.2 else 0

def bPt {s0 D' : ℕ} (c : Fin 4) (g0 : Fin s0 → ℤ) : σ3 s0 D' → ℤ :=
  fun v => if v.1 = c then Sum.elim g0 (fun _ => 0) v.2 else 0

theorem eval_aPt_Q3 {s0 D' : ℕ} (P : Fin D' → MvPolynomial (Fin s0) ℤ) (c : Fin 4) (i : Fin D')
    (g0 : Fin s0 → ℤ) (c' : Fin 4) (ω' : Fin D' → Bool) :
    eval (aPt c i g0) (Q3 P (c', ω')) = if c' = c ∧ ω' i = true then eval g0 (P i) else 0 := by
  rw [eval_Q3]
  by_cases hc : c' = c
  · subst hc
    simp only [aPt, if_true, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, and_true,
      Bool.true_eq_false, and_false, if_false, sub_zero, true_and]
    have : ∀ k ∈ univ.filter (fun k => ω' k = true),
        eval (fun a => g0 a) (P k) * (if k = i then (1 : ℤ) else 0) =
          if k = i then eval g0 (P i) else 0 := by
      intro k _; split_ifs with hk
      · subst hk; simp
      · simp
    rw [sum_congr rfl this, sum_ite_eq']
    simp
  · rw [if_neg (fun h => hc h.1)]
    refine sum_eq_zero fun k _ => ?_
    simp [aPt, hc]

theorem eval_bPt_Q3 {s0 D' : ℕ} (P : Fin D' → MvPolynomial (Fin s0) ℤ) (c : Fin 4)
    (g0 : Fin s0 → ℤ) (cω : Fin 4 × (Fin D' → Bool)) : eval (bPt c g0) (Q3 P cω) = 0 := by
  rw [eval_Q3]
  refine sum_eq_zero fun k _ => ?_
  by_cases hc : cω.1 = c <;> simp [bPt, hc]

theorem Q3_nonconst {s0 D' : ℕ} (P : Fin D' → MvPolynomial (Fin s0) ℤ) (hP : ∀ j, P j ≠ 0)
    (cω : Fin 4 × (Fin D' → Bool)) (h1 : cω ∈ T03 D') (cω' : Fin 4 × (Fin D' → Bool))
    (hne : cω ≠ cω') :
    ∃ a b : σ3 s0 D' → ℤ, eval a (Q3 P cω - Q3 P cω') ≠ eval b (Q3 P cω - Q3 P cω') := by
  obtain ⟨c, ω⟩ := cω
  obtain ⟨c', ω'⟩ := cω'
  have hω0 : ω ≠ fun _ => false := (mem_erase.1 (mem_product.1 h1).2).1
  by_cases hc : c' = c
  · subst hc
    have hωω : ω ≠ ω' := fun h => hne (by rw [h])
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hωω
    obtain ⟨g0, hg0⟩ := exists_eval_ne_zero _ (hP i)
    refine ⟨aPt c' i g0, bPt c' g0, ?_⟩
    rw [map_sub, map_sub, eval_aPt_Q3, eval_aPt_Q3, eval_bPt_Q3, eval_bPt_Q3, sub_zero]
    cases h : ω i <;> cases h' : ω' i <;> simp_all
  · obtain ⟨i, hi⟩ : ∃ i, ω i = true := by
      by_contra hcon; push Not at hcon
      exact hω0 (funext fun i => by simpa using hcon i)
    obtain ⟨g0, hg0⟩ := exists_eval_ne_zero _ (hP i)
    refine ⟨aPt c i g0, bPt c g0, ?_⟩
    rw [map_sub, map_sub, eval_aPt_Q3, eval_aPt_Q3, eval_bPt_Q3, eval_bPt_Q3, sub_zero]
    simp [hi, hc, hg0]

theorem Q3_range {s0 D' d : ℕ} (hd : 1 ≤ d) (P : Fin D' → MvPolynomial (Fin s0) ℤ)
    (hdeg : ∀ j, (P j).totalDegree ≤ d - 1) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ j s, |((P j).coeff s : ℝ)| ≤ B) {Mb : ℕ} (hMb : 1 ≤ Mb)
    (cω : Fin 4 × (Fin D' → Bool))
    (mv : σ3 s0 D' → ℤ) (hmv : mv ∈ boxS (t3 s0 D' Mb) (M3 s0 D' Mb)) :
    |((eval mv (Q3 P cω) : ℤ) : ℝ)| ≤
      (D' : ℝ) * (((d - 1 + 1) ^ s0 : ℕ) * B) * (2 * (Mb : ℝ) ^ d) := by
  rw [mem_boxS] at hmv
  have hM1 : (1 : ℝ) ≤ Mb := by exact_mod_cast hMb
  rw [eval_Q3]; push_cast
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i ∈ univ.filter (fun i => cω.2 i = true),
      |((eval (fun a => mv (cω.1, Sum.inl a)) (P i) : ℤ) : ℝ) *
        ((mv (cω.1, Sum.inr (i, false)) : ℝ) - mv (cω.1, Sum.inr (i, true)))| ≤
        (((d - 1 + 1) ^ s0 : ℕ) * B) * (2 * (Mb : ℝ) ^ d) := by
    intro i _
    rw [abs_mul]
    have h1 := abs_eval_le (P i) (d - 1) (hdeg i) (hB i) hM1 (fun a => mv (cω.1, Sum.inl a)) (by
        intro a
        have := hmv (cω.1, Sum.inl a)
        simp only [t3, M3, Sum.elim_inl] at this
        exact abs_cast_le (by omega) (by omega))
    have hp : ∀ b, |(mv (cω.1, Sum.inr (i, b)) : ℝ)| ≤ Mb := by
      intro b
      have := hmv (cω.1, Sum.inr (i, b))
      simp only [t3, M3, Sum.elim_inr] at this
      push_cast at this
      exact abs_cast_le (by omega) (by omega)
    have h2 : |(mv (cω.1, Sum.inr (i, false)) : ℝ) - mv (cω.1, Sum.inr (i, true))| ≤ 2 * Mb := by
      refine (abs_sub _ _).trans ?_
      linarith [hp false, hp true]
    rw [Fintype.card_fin] at h1
    have hpow : 2 * (Mb : ℝ) ^ d = (Mb : ℝ) ^ (d - 1) * (2 * Mb) := by
      rw [show (Mb : ℝ) ^ d = (Mb : ℝ) ^ (d - 1) * Mb by rw [← pow_succ]; congr 1; omega]; ring
    rw [hpow, ← mul_assoc]
    exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  refine (sum_le_sum hterm).trans ?_
  have hcard : ((univ.filter (fun i => cω.2 i = true)).card : ℝ) ≤ D' := by
    exact_mod_cast (card_filter_le _ _).trans (by simp)
  have hnn : 0 ≤ (((d - 1 + 1) ^ s0 : ℕ) * B) * (2 * (Mb : ℝ) ^ d) := by positivity
  rw [sum_const, nsmul_eq_mul]
  have := mul_le_mul_of_nonneg_right hcard hnn
  push_cast at this ⊢
  linarith

end H4P.HL.E.T1Dens
