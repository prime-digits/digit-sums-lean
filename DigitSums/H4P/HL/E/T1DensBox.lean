import DigitSums.H4P.HL.E.T1DensPoly
import DigitSums.H4P.HL.E.T1DensSize

/-!
# T1Dens (doubled boxes): `E_{h,h'} ‖f‖^{2^{2D'}}_{□(P(h),P(h'))}` as a Tao–Ziegler form average

For the doubled box of a polynomial family `P`, the average over `h, h' ∈ [M]^{s_0}` of the
box-norm power of `f` on `ℤ/N_tℤ` equals `E_x E_{m ∈ box} ∏_ω f(x + Q_ω(m))` with the
`2^{2D'}` polynomials `Q_ω(h, h', p) = ∑_i P^{(2)}_i(h, h') p_{i, ω_i}`.
-/

open Finset MvPolynomial
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8
open H4P.HL.E.R9f.CFZBox

namespace H4P.HL.E.T1Dens

open T1Core (aOf SOf hBox)

/-- Variables `(h, h', p)`: `p_{i,b}` for `i < 2D'`, `b ∈ {0,1}`. -/
abbrev σ2 (s0 D' : ℕ) := (Fin s0 ⊕ Fin s0) ⊕ (Fin (D' + D') × Bool)

/-- The doubled family `(P(h), P(h'))`. -/
noncomputable def P2 {s0 D' : ℕ} (P : Fin D' → MvPolynomial (Fin s0) ℤ) :
    Fin (D' + D') → MvPolynomial (Fin s0 ⊕ Fin s0) ℤ :=
  Fin.append (fun i => rename Sum.inl (P i)) (fun i => rename Sum.inr (P i))

/-- `Q_ω = ∑_i P^{(2)}_i(h, h') p_{i, ω_i}`. -/
noncomputable def Q2 {s0 D' : ℕ} (P : Fin D' → MvPolynomial (Fin s0) ℤ)
    (ω : Fin (D' + D') → Bool) : MvPolynomial (σ2 s0 D') ℤ :=
  ∑ i, rename Sum.inl (P2 P i) * X (Sum.inr (i, ω i))

def t2 (s0 D' Mb : ℕ) : σ2 s0 D' → ℤ := Sum.elim (fun _ => 0) (fun _ => -(Mb : ℤ) - 1)
def M2 (s0 D' Mb : ℕ) : σ2 s0 D' → ℕ := Sum.elim (fun _ => Mb) (fun _ => 2 * Mb + 1)

theorem eval_P2 {s0 D' : ℕ} (P : Fin D' → MvPolynomial (Fin s0) ℤ) (h h' : Fin s0 → ℤ)
    (i : Fin (D' + D')) :
    eval (Sum.elim h h') (P2 P i) = Fin.append (aOf P h) (aOf P h') i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [P2, Fin.append_left, eval_rename, aOf]
  · simp [P2, eval_rename, aOf]

theorem append_SOf (D' M : ℕ) : Fin.append (SOf D' M) (SOf D' M) = SOf (D' + D') M := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [SOf, Fin.append_left]
  · simp [SOf]

/-- The parameter map `((h, h'), p) ↦ m`. -/
def phi2 {s0 D' : ℕ} (q : ((Fin s0 → ℤ) × (Fin s0 → ℤ)) × (Fin (D' + D') → ℤ × ℤ)) :
    σ2 s0 D' → ℤ :=
  Sum.elim (Sum.elim q.1.1 q.1.2) (fun ib => if ib.2 then (q.2 ib.1).2 else (q.2 ib.1).1)

theorem eval_Q2_phi2 {s0 D' : ℕ} (P : Fin D' → MvPolynomial (Fin s0) ℤ)
    (q : ((Fin s0 → ℤ) × (Fin s0 → ℤ)) × (Fin (D' + D') → ℤ × ℤ)) (ω : Fin (D' + D') → Bool) :
    eval (phi2 q) (Q2 P ω) =
      ∑ i, Fin.append (aOf P q.1.1) (aOf P q.1.2) i *
        (if ω i then (q.2 i).2 else (q.2 i).1) := by
  unfold Q2
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, eval_rename, eval_X]
  have : phi2 q ∘ Sum.inl = Sum.elim q.1.1 q.1.2 := rfl
  rw [this, eval_P2]
  simp only [phi2, Sum.elim_inr]

theorem avg_avg_eq_product {α β : Type*} (S : Finset α) (T : Finset β) (F : α → β → ℝ) :
    avg S (fun a => avg T (fun b => F a b)) = avg (S ×ˢ T) (fun q => F q.1 q.2) :=
  (avg_product S T (fun q => F q.1 q.2)).symm

/-- **Structural identity for the doubled box.** -/
theorem avg_boxPow_doubled {s0 D' : ℕ} (P : Fin D' → MvPolynomial (Fin s0) ℤ) (Mb : ℕ)
    (Nt : ℕ) [NeZero Nt] (f : ZMod Nt → ℝ) :
    avg (hBox s0 Mb ×ˢ hBox s0 Mb) (fun hh =>
        boxPow (Fin.append (aOf P hh.1) (aOf P hh.2)) (Fin.append (SOf D' Mb) (SOf D' Mb)) f) =
      avg univ (fun x : ZMod Nt => avg (boxS (t2 s0 D' Mb) (M2 s0 D' Mb)) (fun mv =>
        ∏ ω, f (x + ((eval mv (Q2 P ω) : ℤ) : ZMod Nt)))) := by
  unfold boxPow boxInner
  rw [append_SOf, avg_comm]
  refine avg_congr fun x _ => ?_
  rw [avg_avg_eq_product]
  have hc : ∀ q ∈ (hBox s0 Mb ×ˢ hBox s0 Mb) ×ˢ
      Fintype.piFinset (fun i : Fin (D' + D') => SOf (D' + D') Mb i ×ˢ SOf (D' + D') Mb i),
      (∏ ω, f (boxPt (Fin.append (aOf P q.1.1) (aOf P q.1.2)) x q.2 ω)) =
        (fun mv => ∏ ω, f (x + ((eval mv (Q2 P ω) : ℤ) : ZMod Nt))) (phi2 q) := by
    intro q _
    refine prod_congr rfl fun ω _ => ?_
    rw [eval_Q2_phi2]
    rfl
  rw [avg_congr hc]
  refine avg_nbij' phi2
    (fun mv => ((mv ∘ Sum.inl ∘ Sum.inl, mv ∘ Sum.inl ∘ Sum.inr),
      fun i => (mv (Sum.inr (i, false)), mv (Sum.inr (i, true)))))
    (fun q hq => ?_) (fun mv hmv => ?_) (fun q _ => ?_) (fun mv _ => ?_)
    (fun mv => ∏ ω, f (x + ((eval mv (Q2 P ω) : ℤ) : ZMod Nt)))
  · simp only [mem_product, hBox, Fintype.mem_piFinset, SOf, mem_Icc] at hq
    obtain ⟨⟨h1, h2⟩, h3⟩ := hq
    rw [mem_boxS]
    rintro ((a | a) | ⟨i, b⟩)
    · simp only [phi2, t2, M2, Sum.elim_inl]; have := h1 a; omega
    · simp only [phi2, t2, M2, Sum.elim_inl, Sum.elim_inr]; have := h2 a; omega
    · simp only [phi2, t2, M2, Sum.elim_inr]
      have := h3 i
      cases b <;> simp <;> omega
  · rw [mem_boxS] at hmv
    simp only [mem_product, hBox, Fintype.mem_piFinset, SOf, mem_Icc, Function.comp_apply]
    refine ⟨⟨fun a => ?_, fun a => ?_⟩, fun i => ?_⟩
    · have := hmv (Sum.inl (Sum.inl a)); simp only [t2, M2, Sum.elim_inl] at this; omega
    · have := hmv (Sum.inl (Sum.inr a)); simp only [t2, M2, Sum.elim_inl] at this; omega
    · have h1 := hmv (Sum.inr (i, false)); have h2 := hmv (Sum.inr (i, true))
      simp only [t2, M2, Sum.elim_inr] at h1 h2
      push_cast at h1 h2
      omega
  · ext <;> simp [phi2]
  · funext v
    rcases v with ((a | a) | ⟨i, b⟩) <;> simp [phi2]
    cases b <;> rfl

/-! ## The hypotheses of `genForms'` for `Q_ω` -/

theorem P2_cases {s0 D' : ℕ} (P : Fin D' → MvPolynomial (Fin s0) ℤ) (i : Fin (D' + D')) :
    ∃ j, P2 P i = rename Sum.inl (P j) ∨ P2 P i = rename Sum.inr (P j) := by
  refine Fin.addCases (fun j => ⟨j, Or.inl ?_⟩) (fun j => ⟨j, Or.inr ?_⟩) i
  · simp [P2]
  · simp [P2]

theorem P2_deg {s0 D' n : ℕ} (P : Fin D' → MvPolynomial (Fin s0) ℤ)
    (h : ∀ j, (P j).totalDegree ≤ n) (i : Fin (D' + D')) : (P2 P i).totalDegree ≤ n := by
  obtain ⟨j, hj | hj⟩ := P2_cases P i <;> rw [hj] <;>
    exact (totalDegree_rename_le _ _).trans (h j)

theorem P2_coeff {s0 D' : ℕ} (P : Fin D' → MvPolynomial (Fin s0) ℤ) {B : ℝ} (hB0 : 0 ≤ B)
    (h : ∀ j s, |((P j).coeff s : ℝ)| ≤ B) (i : Fin (D' + D')) (s) :
    |((P2 P i).coeff s : ℝ)| ≤ B := by
  obtain ⟨j, hj | hj⟩ := P2_cases P i <;> rw [hj]
  · exact coeff_rename_abs_le _ Sum.inl_injective _ hB0 (h j) s
  · exact coeff_rename_abs_le _ Sum.inr_injective _ hB0 (h j) s

theorem P2_ne_zero {s0 D' : ℕ} (P : Fin D' → MvPolynomial (Fin s0) ℤ) (h : ∀ j, P j ≠ 0)
    (i : Fin (D' + D')) : P2 P i ≠ 0 := by
  obtain ⟨j, hj | hj⟩ := P2_cases P i <;> rw [hj] <;> intro h0
  · exact h j ((rename_injective _ Sum.inl_injective) (h0.trans (map_zero _).symm))
  · exact h j ((rename_injective _ Sum.inr_injective) (h0.trans (map_zero _).symm))

theorem eval_Q2 {s0 D' : ℕ} (P : Fin D' → MvPolynomial (Fin s0) ℤ) (mv : σ2 s0 D' → ℤ)
    (ω : Fin (D' + D') → Bool) :
    eval mv (Q2 P ω) = ∑ i, eval (mv ∘ Sum.inl) (P2 P i) * mv (Sum.inr (i, ω i)) := by
  unfold Q2; rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, eval_rename, eval_X]

theorem Q2_deg {s0 D' d : ℕ} (hd : 1 ≤ d) (P : Fin D' → MvPolynomial (Fin s0) ℤ)
    (h : ∀ j, (P j).totalDegree ≤ d - 1) (ω : Fin (D' + D') → Bool) :
    (Q2 P ω).totalDegree ≤ d := by
  unfold Q2
  refine totalDegree_finsetSum_le fun i _ => ?_
  have := totalDegree_term_le Sum.inl (P2 P i) (Sum.inr (i, ω i)) (P2_deg P h i)
  omega

theorem Q2_coeff {s0 D' : ℕ} (P : Fin D' → MvPolynomial (Fin s0) ℤ) {B : ℝ} (hB0 : 0 ≤ B)
    (h : ∀ j s, |((P j).coeff s : ℝ)| ≤ B) (ω : Fin (D' + D') → Bool) (s) :
    |((Q2 P ω).coeff s : ℝ)| ≤ ((D' + D' : ℕ) : ℝ) * B := by
  unfold Q2
  refine (coeff_sum_abs_le _ _ (fun _ => B) (fun i _ s => coeff_term_abs_le _ Sum.inl_injective
    _ _ hB0 (P2_coeff P hB0 h i) s) s).trans ?_
  simp

theorem Q2_nonconst {s0 D' : ℕ} (P : Fin D' → MvPolynomial (Fin s0) ℤ) (hP : ∀ j, P j ≠ 0)
    (ω ω' : Fin (D' + D') → Bool) (hne : ω ≠ ω') :
    ∃ a b : σ2 s0 D' → ℤ, eval a (Q2 P ω - Q2 P ω') ≠ eval b (Q2 P ω - Q2 P ω') := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  obtain ⟨g0, hg0⟩ := exists_eval_ne_zero _ (P2_ne_zero P hP i)
  refine ⟨Sum.elim g0 (fun kb => if kb = (i, ω i) then 1 else 0), Sum.elim g0 (fun _ => 0), ?_⟩
  simp only [map_sub, eval_Q2, Sum.elim_comp_inl, Sum.elim_inr, mul_zero, sum_const_zero,
    sub_zero]
  rw [sum_eq_single i (fun k _ hk => by simp [hk]) (by simp), if_pos rfl, mul_one]
  rw [sum_eq_zero (fun k _ => by
    have : ((k, ω' k) = (i, ω i)) = False := by
      apply propext; constructor
      · intro h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, h2⟩ := h; exact hi h2.symm
      · exact False.elim
    simp [this]), sub_zero]
  exact hg0

theorem abs_cast_le {v : ℤ} {M : ℕ} (h1 : -(M : ℤ) ≤ v) (h2 : v ≤ M) : |(v : ℝ)| ≤ M := by
  have : |v| ≤ (M : ℤ) := abs_le.2 ⟨h1, h2⟩
  rw [← Int.cast_abs]; exact_mod_cast this

theorem Q2_range {s0 D' d : ℕ} (hd : 1 ≤ d) (P : Fin D' → MvPolynomial (Fin s0) ℤ)
    (hdeg : ∀ j, (P j).totalDegree ≤ d - 1) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ j s, |((P j).coeff s : ℝ)| ≤ B) {Mb : ℕ} (hMb : 1 ≤ Mb) (ω : Fin (D' + D') → Bool)
    (mv : σ2 s0 D' → ℤ) (hmv : mv ∈ boxS (t2 s0 D' Mb) (M2 s0 D' Mb)) :
    |((eval mv (Q2 P ω) : ℤ) : ℝ)| ≤
      ((D' + D' : ℕ) : ℝ) * (((d - 1 + 1) ^ (s0 + s0) : ℕ) * B) * (Mb : ℝ) ^ d := by
  rw [mem_boxS] at hmv
  have hM1 : (1 : ℝ) ≤ Mb := by exact_mod_cast hMb
  rw [eval_Q2]; push_cast
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i ∈ (univ : Finset (Fin (D' + D'))),
      |((eval (mv ∘ Sum.inl) (P2 P i) : ℤ) : ℝ) * (mv (Sum.inr (i, ω i)) : ℝ)| ≤
        (((d - 1 + 1) ^ (s0 + s0) : ℕ) * B) * (Mb : ℝ) ^ d := by
    intro i _
    rw [abs_mul]
    have h1 := abs_eval_le (P2 P i) (d - 1) (P2_deg P hdeg i) (P2_coeff P hB0 hB i) hM1
      (mv ∘ Sum.inl) (by
        rintro (a | a)
        · have := hmv (Sum.inl (Sum.inl a))
          simp only [t2, M2, Sum.elim_inl] at this
          simp only [Function.comp_apply]
          exact abs_cast_le (by omega) (by omega)
        · have := hmv (Sum.inl (Sum.inr a))
          simp only [t2, M2, Sum.elim_inl] at this
          simp only [Function.comp_apply]
          exact abs_cast_le (by omega) (by omega))
    have h2 : |(mv (Sum.inr (i, ω i)) : ℝ)| ≤ Mb := by
      have := hmv (Sum.inr (i, ω i))
      simp only [t2, M2, Sum.elim_inr] at this
      push_cast at this
      exact abs_cast_le (by omega) (by omega)
    have hcard : Fintype.card (Fin s0 ⊕ Fin s0) = s0 + s0 := by simp
    rw [hcard] at h1
    have hpow : (Mb : ℝ) ^ d = (Mb : ℝ) ^ (d - 1) * Mb := by
      rw [← pow_succ]; congr 1; omega
    rw [hpow, ← mul_assoc]
    exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  push_cast; ring_nf; exact le_rfl

end H4P.HL.E.T1Dens
