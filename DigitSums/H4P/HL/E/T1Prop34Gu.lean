import DigitSums.H4P.HL.E.T1DensNode

/-!
# T1Prop34 (Gowers uniformity of `μ - 1`, [TZ18, Prop. 3.3] for `μ^{(y)}_{u,j}`): general box forms

For any family of nonzero "step polynomials" `R_i ∈ ℤ[h]` (`i < D`) and any coordinate windows
`S_i = [t_i + 1, t_i + M_i]`, the average over `h` in a box of the box-norm power
`‖f‖^{2^D}_{□(R_1(h) S_1, …, R_D(h) S_D)}` on `ℤ/N_tℤ` is the Tao–Ziegler form average
`E_x E_{(h,p)} ∏_ω f(x + ∑_i R_i(h) p_{i,ω_i})`. With `genForms'` (from `R8c.majorantM4`):

* `guForms_sub` : `|E_h ‖μ - 1‖^{2^D}_{□(R(h) S)}| ≤ 2^{2^D} ε`,
* `guForms_add` : `|E_h ‖μ + 1‖^{2^D}_{□(R(h) S)} - 2^{2^D}| ≤ 2^{2^D} ε`,

under the size hypotheses of `MajorantM4`. Constant step polynomials `R_i = C q` give the
progression boxes `q[L]` of `U^{D_*}_{q[L]}`; this covers every instance of [TZ18, Prop. 3.3]
(`□^{D_*}`, `□^{D_* + D}`, `□^{D_* + 2D}`) used in [TZ18, Prop. 3.4].
-/

open Finset MvPolynomial
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8
open H4P.HL.E.R9f.CFZBox

namespace H4P.HL.E.T1Dens

variable {τ : Type*}

/-- `Q_ω = ∑_i R_i(h) p_{i, ω_i}` in the variables `τ ⊕ (Fin D × Bool)`. -/
noncomputable def QG {D : ℕ} (R : Fin D → MvPolynomial τ ℤ) (ω : Fin D → Bool) :
    MvPolynomial (τ ⊕ (Fin D × Bool)) ℤ :=
  ∑ i, rename Sum.inl (R i) * X (Sum.inr (i, ω i))

def tG {D : ℕ} (tH : τ → ℤ) (tS : Fin D → ℤ) : τ ⊕ (Fin D × Bool) → ℤ :=
  Sum.elim tH (fun ib => tS ib.1)
def MG {D : ℕ} (MH : τ → ℕ) (MS : Fin D → ℕ) : τ ⊕ (Fin D × Bool) → ℕ :=
  Sum.elim MH (fun ib => MS ib.1)

theorem eval_QG {D : ℕ} (R : Fin D → MvPolynomial τ ℤ) (mv : τ ⊕ (Fin D × Bool) → ℤ)
    (ω : Fin D → Bool) :
    eval mv (QG R ω) = ∑ i, eval (mv ∘ Sum.inl) (R i) * mv (Sum.inr (i, ω i)) := by
  unfold QG; rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, eval_rename, eval_X]

/-- **Structural identity for a general box family.** -/
theorem avg_boxPow_general [Fintype τ] [DecidableEq τ] {D : ℕ} (R : Fin D → MvPolynomial τ ℤ) (tH : τ → ℤ) (MH : τ → ℕ)
    (tS : Fin D → ℤ) (MS : Fin D → ℕ) (Nt : ℕ) [NeZero Nt] (f : ZMod Nt → ℝ) :
    avg (boxS tH MH) (fun h => boxPow (fun i => eval h (R i))
        (fun i => Icc (tS i + 1) (tS i + MS i)) f) =
      avg univ (fun x : ZMod Nt => avg (boxS (tG tH tS) (MG MH MS)) (fun mv =>
        ∏ ω, f (x + ((eval mv (QG R ω) : ℤ) : ZMod Nt)))) := by
  unfold boxPow boxInner
  rw [avg_comm]
  refine avg_congr fun x _ => ?_
  rw [avg_avg_eq_product]
  set PP := Fintype.piFinset (fun i : Fin D =>
    Icc (tS i + 1) (tS i + MS i) ×ˢ Icc (tS i + 1) (tS i + MS i))
  let phi : (τ → ℤ) × (Fin D → ℤ × ℤ) → τ ⊕ (Fin D × Bool) → ℤ :=
    fun q => Sum.elim q.1 (fun ib => if ib.2 then (q.2 ib.1).2 else (q.2 ib.1).1)
  have hc : ∀ q ∈ boxS tH MH ×ˢ PP,
      (∏ ω, f (boxPt (fun i => eval q.1 (R i)) x q.2 ω)) =
        (fun mv => ∏ ω, f (x + ((eval mv (QG R ω) : ℤ) : ZMod Nt))) (phi q) := by
    intro q _
    refine prod_congr rfl fun ω _ => ?_
    simp only [boxPt]
    congr 3
    rw [eval_QG]
    refine sum_congr rfl fun i _ => ?_
    have : phi q ∘ Sum.inl = q.1 := rfl
    rw [this]
    simp only [phi, Sum.elim_inr]
  rw [avg_congr hc]
  refine avg_nbij' phi
    (fun mv => (mv ∘ Sum.inl, fun i => (mv (Sum.inr (i, false)), mv (Sum.inr (i, true)))))
    (fun q hq => ?_) (fun mv hmv => ?_) (fun q _ => ?_) (fun mv _ => ?_)
    (fun mv => ∏ ω, f (x + ((eval mv (QG R ω) : ℤ) : ZMod Nt)))
  · obtain ⟨h1, h2⟩ := mem_product.1 hq
    rw [mem_boxS] at h1 ⊢
    simp only [PP, Fintype.mem_piFinset, mem_product, mem_Icc] at h2
    rintro (a | ⟨i, b⟩)
    · exact h1 a
    · simp only [phi, tG, MG, Sum.elim_inr]
      have := h2 i
      cases b <;> simp <;> omega
  · rw [mem_boxS] at hmv
    refine mem_product.2 ⟨?_, ?_⟩
    · rw [mem_boxS]; intro a; exact hmv (Sum.inl a)
    · simp only [PP, Fintype.mem_piFinset, mem_product, mem_Icc]
      intro i
      have h1 := hmv (Sum.inr (i, false)); have h2 := hmv (Sum.inr (i, true))
      simp only [tG, MG, Sum.elim_inr] at h1 h2
      omega
  · ext <;> simp [phi]
  · funext v
    rcases v with (a | ⟨i, b⟩) <;> simp [phi]
    cases b <;> rfl

theorem QG_deg {D d : ℕ} (hd : 1 ≤ d) (R : Fin D → MvPolynomial τ ℤ)
    (h : ∀ j, (R j).totalDegree ≤ d - 1) (ω : Fin D → Bool) : (QG R ω).totalDegree ≤ d := by
  unfold QG
  refine totalDegree_finsetSum_le fun i _ => ?_
  have := totalDegree_term_le (Sum.inl : τ → τ ⊕ (Fin D × Bool)) (R i) (Sum.inr (i, ω i)) (h i)
  omega

theorem QG_coeff [DecidableEq τ] {D : ℕ} (R : Fin D → MvPolynomial τ ℤ) {B : ℝ} (hB0 : 0 ≤ B)
    (h : ∀ j s, |((R j).coeff s : ℝ)| ≤ B) (ω : Fin D → Bool) (s) :
    |((QG R ω).coeff s : ℝ)| ≤ (D : ℝ) * B := by
  unfold QG
  refine (coeff_sum_abs_le _ _ (fun _ => B) (fun i _ s => coeff_term_abs_le _ Sum.inl_injective
    _ _ hB0 (h i) s) s).trans ?_
  simp

theorem QG_nonconst [DecidableEq τ] {D : ℕ} (R : Fin D → MvPolynomial τ ℤ) (hR : ∀ j, R j ≠ 0)
    (ω ω' : Fin D → Bool) (hne : ω ≠ ω') :
    ∃ a b : τ ⊕ (Fin D × Bool) → ℤ, eval a (QG R ω - QG R ω') ≠ eval b (QG R ω - QG R ω') := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  obtain ⟨g0, hg0⟩ := exists_eval_ne_zero _ (hR i)
  refine ⟨Sum.elim g0 (fun kb => if kb = (i, ω i) then 1 else 0), Sum.elim g0 (fun _ => 0), ?_⟩
  simp only [map_sub, eval_QG, Sum.elim_comp_inl, Sum.elim_inr, mul_zero, sum_const_zero,
    sub_zero]
  rw [sum_eq_single i (fun k _ hk => by simp [hk]) (by simp), if_pos rfl, mul_one]
  rw [sum_eq_zero (fun k _ => by
    have : ((k, ω' k) = (i, ω i)) = False := by
      apply propext; constructor
      · intro h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, h2⟩ := h; exact hi h2.symm
      · exact False.elim
    simp [this]), sub_zero]
  exact hg0

theorem QG_range [Fintype τ] [DecidableEq τ] {D : ℕ} (R : Fin D → MvPolynomial τ ℤ) (tH : τ → ℤ) (MH : τ → ℕ)
    (tS : Fin D → ℤ) (MS : Fin D → ℕ) {BR BS : ℝ}
    (hR : ∀ i, ∀ h ∈ boxS tH MH, |((eval h (R i) : ℤ) : ℝ)| ≤ BR)
    (hS : ∀ i, ∀ p : ℤ, tS i + 1 ≤ p → p ≤ tS i + MS i → |(p : ℝ)| ≤ BS)
    (ω : Fin D → Bool) (mv : τ ⊕ (Fin D × Bool) → ℤ) (hmv : mv ∈ boxS (tG tH tS) (MG MH MS)) :
    |((eval mv (QG R ω) : ℤ) : ℝ)| ≤ (D : ℝ) * (BR * BS) := by
  rw [mem_boxS] at hmv
  rw [eval_QG]; push_cast
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i ∈ (univ : Finset (Fin D)),
      |((eval (mv ∘ Sum.inl) (R i) : ℤ) : ℝ) * (mv (Sum.inr (i, ω i)) : ℝ)| ≤ BR * BS := by
    intro i _
    rw [abs_mul]
    have h1 := hR i (mv ∘ Sum.inl) (by rw [mem_boxS]; intro a; exact hmv (Sum.inl a))
    have h2 := hmv (Sum.inr (i, ω i))
    simp only [tG, MG, Sum.elim_inr] at h2
    exact mul_le_mul h1 (hS i _ h2.1 h2.2) (abs_nonneg _) ((abs_nonneg _).trans h1)
  refine (sum_le_sum hterm).trans ?_
  simp

/-- The hypotheses shared by `guForms_sub` / `guForms_add`. -/
theorem guForms_subfamilies [Fintype τ] [DecidableEq τ] {d : ℕ} {Lmax Cc : ℝ} {χ : ℝ → ℝ}
    {w : ℕ} {Rr : ℝ} {b r j : ℕ} {y u : ℤ} {Nt : ℕ} [NeZero Nt] {Hr AC ε : ℝ}
    (hM : MPt d Lmax Cc χ w Rr b r y u Nt Hr AC ε) (hj : j ≤ d) (hε : 0 ≤ ε) (hd : 1 ≤ d)
    {D : ℕ} (R : Fin D → MvPolynomial τ ℤ) (tH : τ → ℤ) (MH : τ → ℕ)
    (tS : Fin D → ℤ) (MS : Fin D → ℕ)
    (hσC : ((Fintype.card τ + 2 * D : ℕ) : ℝ) + 1 ≤ Cc) (hL : ((2 ^ D : ℕ) : ℝ) ≤ Lmax)
    (hMH : ∀ a, Hr ≤ MH a ∧ MH a ≤ Nt) (hMS : ∀ i, Hr ≤ MS i ∧ MS i ≤ Nt)
    (hMH1 : ∀ a, 1 ≤ MH a) (hMS1 : ∀ i, 1 ≤ MS i) (hNt : Hr ≤ Nt)
    (hne : ∀ i, R i ≠ 0) (hdeg : ∀ i, (R i).totalDegree ≤ d - 1)
    {B : ℝ} (hB0 : 0 ≤ B) (hcoef : ∀ i s, |((R i).coeff s : ℝ)| ≤ B) (hDB : (D : ℝ) * B ≤ AC)
    {BR BS : ℝ} (hR : ∀ i, ∀ h ∈ boxS tH MH, |((eval h (R i) : ℤ) : ℝ)| ≤ BR)
    (hS : ∀ i, ∀ p : ℤ, tS i + 1 ≤ p → p ≤ tS i + MS i → |(p : ℝ)| ≤ BS)
    (hrange : (D : ℝ) * (BR * BS) ≤ AC * Nt) :
    ∀ T ⊆ (univ : Finset (Fin D → Bool)),
      |avg univ (fun x : ZMod Nt => avg (boxS (tG tH tS) (MG MH MS)) (fun mv =>
        ∏ ω ∈ T, mT χ w Rr (bJ b r j) y u Nt (x + ((eval mv (QG R ω) : ℤ) : ZMod Nt)))) - 1|
        ≤ ε := fun T hT =>
  genForms' hM hj hε (QG R) (tG tH tS) (MG MH MS) univ
    (by
      have : Fintype.card (τ ⊕ (Fin D × Bool)) = Fintype.card τ + 2 * D := by simp; ring
      rw [this]; exact hσC)
    (by simpa using hL)
    (by rintro (a | ⟨i, b⟩); exact hMH a; exact hMS i)
    (by rintro (a | ⟨i, b⟩); exact hMH1 a; exact hMS1 i) hNt
    (fun ω _ => QG_deg hd R hdeg ω)
    (fun ω _ s => (QG_coeff R hB0 hcoef ω s).trans hDB)
    (fun ω _ ω' _ hne' => QG_nonconst R hne ω ω' hne')
    (fun ω _ mv hmv => (QG_range R tH MH tS MS hR hS ω mv hmv).trans hrange)
    T hT

/-- **[TZ18, Prop. 3.3] for `μ`, general box family**: `|E_h ‖μ - 1‖^{2^D}_{□(R(h) S)}| ≤ 2^{2^D} ε`. -/
theorem guForms_sub [Fintype τ] [DecidableEq τ] {d : ℕ} {Lmax Cc : ℝ} {χ : ℝ → ℝ}
    {w : ℕ} {Rr : ℝ} {b r j : ℕ} {y u : ℤ} {Nt : ℕ} [NeZero Nt] {Hr AC ε : ℝ}
    (hM : MPt d Lmax Cc χ w Rr b r y u Nt Hr AC ε) (hj : j ≤ d) (hε : 0 ≤ ε) (hd : 1 ≤ d)
    {D : ℕ} (R : Fin D → MvPolynomial τ ℤ) (tH : τ → ℤ) (MH : τ → ℕ)
    (tS : Fin D → ℤ) (MS : Fin D → ℕ)
    (hσC : ((Fintype.card τ + 2 * D : ℕ) : ℝ) + 1 ≤ Cc) (hL : ((2 ^ D : ℕ) : ℝ) ≤ Lmax)
    (hMH : ∀ a, Hr ≤ MH a ∧ MH a ≤ Nt) (hMS : ∀ i, Hr ≤ MS i ∧ MS i ≤ Nt)
    (hMH1 : ∀ a, 1 ≤ MH a) (hMS1 : ∀ i, 1 ≤ MS i) (hNt : Hr ≤ Nt)
    (hne : ∀ i, R i ≠ 0) (hdeg : ∀ i, (R i).totalDegree ≤ d - 1)
    {B : ℝ} (hB0 : 0 ≤ B) (hcoef : ∀ i s, |((R i).coeff s : ℝ)| ≤ B) (hDB : (D : ℝ) * B ≤ AC)
    {BR BS : ℝ} (hR : ∀ i, ∀ h ∈ boxS tH MH, |((eval h (R i) : ℤ) : ℝ)| ≤ BR)
    (hS : ∀ i, ∀ p : ℤ, tS i + 1 ≤ p → p ≤ tS i + MS i → |(p : ℝ)| ≤ BS)
    (hrange : (D : ℝ) * (BR * BS) ≤ AC * Nt) :
    |avg (boxS tH MH) (fun h => boxPow (fun i => eval h (R i))
        (fun i => Icc (tS i + 1) (tS i + MS i))
        (fun z => mT χ w Rr (bJ b r j) y u Nt z - 1))| ≤ 2 ^ (2 ^ D) * ε := by
  rw [avg_boxPow_general]
  have h := avg2_prod_sub_one univ (boxS (tG tH tS) (MG MH MS))
    (fun x mv ω => mT χ w Rr (bJ b r j) y u Nt (x + ((eval mv (QG R ω) : ℤ) : ZMod Nt)))
    univ univ_nonempty (guForms_subfamilies hM hj hε hd R tH MH tS MS hσC hL hMH hMS hMH1 hMS1
      hNt hne hdeg hB0 hcoef hDB hR hS hrange)
  simpa using h

/-- `|E_h ‖μ + 1‖^{2^D}_{□(R(h) S)} - 2^{2^D}| ≤ 2^{2^D} ε`. -/
theorem guForms_add [Fintype τ] [DecidableEq τ] {d : ℕ} {Lmax Cc : ℝ} {χ : ℝ → ℝ}
    {w : ℕ} {Rr : ℝ} {b r j : ℕ} {y u : ℤ} {Nt : ℕ} [NeZero Nt] {Hr AC ε : ℝ}
    (hM : MPt d Lmax Cc χ w Rr b r y u Nt Hr AC ε) (hj : j ≤ d) (hε : 0 ≤ ε) (hd : 1 ≤ d)
    {D : ℕ} (R : Fin D → MvPolynomial τ ℤ) (tH : τ → ℤ) (MH : τ → ℕ)
    (tS : Fin D → ℤ) (MS : Fin D → ℕ)
    (hσC : ((Fintype.card τ + 2 * D : ℕ) : ℝ) + 1 ≤ Cc) (hL : ((2 ^ D : ℕ) : ℝ) ≤ Lmax)
    (hMH : ∀ a, Hr ≤ MH a ∧ MH a ≤ Nt) (hMS : ∀ i, Hr ≤ MS i ∧ MS i ≤ Nt)
    (hMH1 : ∀ a, 1 ≤ MH a) (hMS1 : ∀ i, 1 ≤ MS i) (hNt : Hr ≤ Nt)
    (hne : ∀ i, R i ≠ 0) (hdeg : ∀ i, (R i).totalDegree ≤ d - 1)
    {B : ℝ} (hB0 : 0 ≤ B) (hcoef : ∀ i s, |((R i).coeff s : ℝ)| ≤ B) (hDB : (D : ℝ) * B ≤ AC)
    {BR BS : ℝ} (hR : ∀ i, ∀ h ∈ boxS tH MH, |((eval h (R i) : ℤ) : ℝ)| ≤ BR)
    (hS : ∀ i, ∀ p : ℤ, tS i + 1 ≤ p → p ≤ tS i + MS i → |(p : ℝ)| ≤ BS)
    (hrange : (D : ℝ) * (BR * BS) ≤ AC * Nt) :
    |avg (boxS tH MH) (fun h => boxPow (fun i => eval h (R i))
        (fun i => Icc (tS i + 1) (tS i + MS i))
        (fun z => mT χ w Rr (bJ b r j) y u Nt z + 1)) - 2 ^ (2 ^ D)| ≤ 2 ^ (2 ^ D) * ε := by
  rw [avg_boxPow_general]
  have h := avg2_prod_add_one univ (boxS (tG tH tS) (MG MH MS))
    (fun x mv ω => mT χ w Rr (bJ b r j) y u Nt (x + ((eval mv (QG R ω) : ℤ) : ZMod Nt)))
    univ (guForms_subfamilies hM hj hε hd R tH MH tS MS hσC hL hMH hMS hMH1 hMS1
      hNt hne hdeg hB0 hcoef hDB hR hS hrange)
  simpa using h

end H4P.HL.E.T1Dens
