import DigitSums.H4P.HL.E.T1CoreNodes
import DigitSums.H4P.HL.E.R8c_Final

/-!
# T1Dens (generic part): Tao–Ziegler form averages of `μ^{(y)}_{u,j}` on `ℤ/N_TZℤ` from `R8c.majorantM4`

`MPt` is the conclusion of `MajorantM4` (lem:majorant-m4, case (b)) at one point
`(X, H, b, r, y, u, N_TZ)`. `genForms` turns it into: for any finite system of polynomials
`Q_i` in variables indexed by an arbitrary finite type `σ` (degree `≤ d`, coefficients `≤ A^C`,
pairwise differences not constant as functions, `|Q_i| ≤ A^C N_TZ` on a box), and any
subfamily `T`, `E_{x ∈ ℤ/N_TZℤ} E_{m ∈ box} ∏_{i ∈ T} μ(x + Q_i(m)) = 1 + O(ε)`.
`avg_prod_add_one` / `avg_prod_sub_one` expand `∏ (μ ± 1)`.
-/

open Finset MvPolynomial
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8
open H4P.HL.E.R9f.CFZBox

namespace H4P.HL.E.T1Dens

/-! ## Averages -/

theorem avg_nbij' {α β : Type*} {S : Finset α} {T : Finset β} (φ : α → β) (ψ : β → α)
    (h1 : ∀ a ∈ S, φ a ∈ T) (h2 : ∀ b ∈ T, ψ b ∈ S) (h3 : ∀ a ∈ S, ψ (φ a) = a)
    (h4 : ∀ b ∈ T, φ (ψ b) = b) (f : β → ℝ) :
    avg S (fun a => f (φ a)) = avg T f := by
  unfold avg
  rw [Finset.card_nbij' φ ψ (fun a ha => h1 a ha) (fun a ha => h2 a ha) (fun a ha => h3 a ha)
    (fun a ha => h4 a ha), Finset.sum_nbij' φ ψ h1 h2 h3 h4 (fun a _ => rfl)]

theorem avg_sum {α ι : Type*} (S : Finset α) (U : Finset ι) (F : ι → α → ℝ) :
    avg S (fun x => ∑ T ∈ U, F T x) = ∑ T ∈ U, avg S (F T) := by
  unfold avg; rw [Finset.sum_comm, Finset.mul_sum]

theorem avg_congr {α : Type*} {S : Finset α} {f g : α → ℝ} (h : ∀ x ∈ S, f x = g x) :
    avg S f = avg S g := by
  unfold avg; rw [Finset.sum_congr rfl h]

theorem avg_one {α : Type*} {S : Finset α} (hS : S.Nonempty) : avg S (fun _ => (1 : ℝ)) = 1 :=
  avg_const hS 1

/-! ## `ℤ/N_tℤ ≅ [1, N_t]` -/

theorem wrapN_val (Nt : ℕ) [NeZero Nt] (x : ℤ) :
    wrapN Nt (((x : ZMod Nt).val : ℕ) : ℤ) = wrapN Nt x := by
  unfold wrapN
  rw [ZMod.val_intCast, Int.sub_emod, Int.emod_emod, ← Int.sub_emod]

theorem wrapN_mem (Nt : ℕ) [NeZero Nt] (n : ℤ) : wrapN Nt n ∈ Icc (1 : ℤ) Nt := by
  have hN : (0 : ℤ) < Nt := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Nt)
  unfold wrapN
  rw [mem_Icc]
  constructor
  · have := Int.emod_nonneg (n - 1) hN.ne'; omega
  · have := Int.emod_lt_of_pos (n - 1) hN; omega

theorem cast_wrapN (Nt : ℕ) [NeZero Nt] (n : ℤ) : ((wrapN Nt n : ℤ) : ZMod Nt) = (n : ZMod Nt) := by
  unfold wrapN
  push_cast [ZMod.intCast_mod]
  ring

theorem avg_zmod_Icc (Nt : ℕ) [NeZero Nt] (g : ZMod Nt → ℝ) :
    avg univ g = avg (Icc (1 : ℤ) Nt) (fun x => g (x : ZMod Nt)) := by
  symm
  refine avg_nbij' (fun x : ℤ => (x : ZMod Nt)) (fun z => wrapN Nt ((z.val : ℕ) : ℤ))
    (fun _ _ => mem_univ _) (fun z _ => wrapN_mem Nt _) (fun x hx => ?_) (fun z _ => ?_) g
  · rw [mem_Icc] at hx
    show wrapN Nt (((x : ZMod Nt).val : ℕ) : ℤ) = x
    rw [wrapN_val]; exact T1Core.wrapN_of_mem hx.1 hx.2
  · show ((wrapN Nt ((z.val : ℕ) : ℤ) : ℤ) : ZMod Nt) = z
    rw [cast_wrapN]; simp

/-- `μ^{(y)}_{u,j}` on `ℤ/N_tℤ`, with general `R` and `b_j`. -/
noncomputable def mT (χ : ℝ → ℝ) (w : ℕ) (R : ℝ) (bj : ℕ) (y u : ℤ) (Nt : ℕ) (z : ZMod Nt) : ℝ :=
  muP χ w R bj y (u + wrapN Nt ((z.val : ℕ) : ℤ))

theorem mT_cast (χ : ℝ → ℝ) (w : ℕ) (R : ℝ) (bj : ℕ) (y u : ℤ) (Nt : ℕ) [NeZero Nt] (x : ℤ) :
    mT χ w R bj y u Nt (x : ZMod Nt) = muP χ w R bj y (u + wrapN Nt x) := by
  unfold mT; rw [wrapN_val]

theorem muT_eq_mT (χ : ℝ → ℝ) (κ : ℝ) (w H b r j : ℕ) (y u : ℤ) (Nt : ℕ) :
    T1Core.muT χ κ w H b r j y u Nt = mT χ w (Rpar κ w H) (bJ b r j) y u Nt := rfl

/-! ## Boxes over a general index type -/

/-- The box `t + ∏_a [M_a]` in `ℤ^σ`. -/
def boxS {σ : Type*} [Fintype σ] [DecidableEq σ] (t : σ → ℤ) (M : σ → ℕ) : Finset (σ → ℤ) :=
  Fintype.piFinset fun a => Icc (t a + 1) (t a + M a)

theorem mem_boxS {σ : Type*} [Fintype σ] [DecidableEq σ] {t : σ → ℤ} {M : σ → ℕ} {v : σ → ℤ} :
    v ∈ boxS t M ↔ ∀ a, t a + 1 ≤ v a ∧ v a ≤ t a + M a := by
  simp [boxS, Fintype.mem_piFinset]

theorem boxS_nonempty {σ : Type*} [Fintype σ] [DecidableEq σ] (t : σ → ℤ) (M : σ → ℕ)
    (hM : ∀ a, 1 ≤ M a) : (boxS t M).Nonempty :=
  ⟨fun a => t a + 1, mem_boxS.2 fun a => ⟨le_rfl, by have := hM a; omega⟩⟩

theorem avg_boxS_reindex {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (e : σ ≃ τ) (t : σ → ℤ) (M : σ → ℕ) (G : (σ → ℤ) → ℝ) :
    avg (boxS t M) G = avg (boxS (t ∘ e.symm) (M ∘ e.symm)) (fun v => G (v ∘ e)) := by
  symm
  refine avg_nbij' (fun v : τ → ℤ => v ∘ e) (fun v => v ∘ e.symm) (fun v hv => ?_) (fun v hv => ?_)
    (fun v _ => ?_) (fun v _ => ?_) G
  · rw [mem_boxS] at hv ⊢
    intro a; have := hv (e a); simpa using this
  · rw [mem_boxS] at hv ⊢
    intro a; exact hv (e.symm a)
  · funext a; simp
  · funext a; simp

/-! ## Polynomial facts -/

/-- A polynomial taking two different values has a nonzero non-constant coefficient. -/
theorem nonconst_of_eval {σ : Type*} (P : MvPolynomial σ ℤ) (a b : σ → ℤ)
    (h : eval a P ≠ eval b P) : ∃ s : σ →₀ ℕ, s ≠ 0 ∧ P.coeff s ≠ 0 := by
  classical
  by_contra hc
  push Not at hc
  have hP : P = C (P.coeff 0) := by
    ext s
    rw [coeff_C]
    by_cases hs : s = 0
    · subst hs; simp
    · rw [ite_eq_right_iff.mpr (fun h => absurd h.symm hs)]; exact hc s hs
  apply h
  rw [hP, eval_C, eval_C]

theorem coeff_rename_abs_le {σ τ : Type*} (f : σ → τ) (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ s, |(P.coeff s : ℝ)| ≤ B)
    (s : τ →₀ ℕ) : |((rename f P).coeff s : ℝ)| ≤ B := by
  by_cases h : ∃ u : σ →₀ ℕ, Finsupp.mapDomain f u = s ∧ P.coeff u ≠ 0
  · obtain ⟨u, rfl, -⟩ := h
    rw [coeff_rename_mapDomain f hf]; exact hB u
  · push Not at h
    rw [coeff_rename_eq_zero f P s fun u hu => h u hu]; simpa using hB0

/-! ## `MajorantM4` at a point -/

/-- The conclusion of `MajorantM4` at one point `(X, H, b, r, y, u, N_TZ)`, with
`Hr = (H_*')^{1/2}` and `AC = A^{C}`. -/
def MPt (d : ℕ) (Lmax Cc : ℝ) (χ : ℝ → ℝ) (w : ℕ) (R : ℝ) (b r : ℕ) (y u : ℤ) (Nt : ℕ)
    (Hr AC ε : ℝ) : Prop :=
  ∀ L m : ℕ, 1 ≤ L → (L : ℝ) ≤ Lmax → 1 ≤ m → (m : ℝ) ≤ Cc →
    ∀ (jj : Fin L → ℕ), (∀ i, jj i ≤ d) →
    ∀ (t : Fin m → ℤ) (M : Fin m → ℕ), (∀ a, Hr ≤ M a ∧ M a ≤ Nt) →
    ∀ (I : Finset ℤ), (∃ a₁ a₂ : ℤ, I = Icc a₁ a₂) → I ⊆ Icc 1 (Nt : ℤ) → Hr ≤ (#I : ℝ) →
    ∀ P : Fin L → MvPolynomial (Fin m) ℤ, TZForms d AC Nt t M P →
      |formsAvg χ w R b r y u Nt I t M P jj - 1| ≤ ε

/-- **Generic form average.** -/
theorem genForms {d : ℕ} {Lmax Cc : ℝ} {χ : ℝ → ℝ} {w : ℕ} {R : ℝ} {b r j : ℕ} {y u : ℤ}
    {Nt : ℕ} [NeZero Nt] {Hr AC ε : ℝ} (hM : MPt d Lmax Cc χ w R b r y u Nt Hr AC ε)
    (hj : j ≤ d) (hε : 0 ≤ ε)
    {σ ι : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq ι]
    (Q : ι → MvPolynomial σ ℤ) (t : σ → ℤ) (M : σ → ℕ) (T0 : Finset ι)
    (hσ1 : 1 ≤ Fintype.card σ) (hσC : (Fintype.card σ : ℝ) ≤ Cc) (hL : (#T0 : ℝ) ≤ Lmax)
    (hMb : ∀ a, Hr ≤ M a ∧ M a ≤ Nt) (hM1 : ∀ a, 1 ≤ M a) (hNt : Hr ≤ Nt)
    (hdeg : ∀ i ∈ T0, (Q i).totalDegree ≤ d)
    (hcoef : ∀ i ∈ T0, ∀ s, |((Q i).coeff s : ℝ)| ≤ AC)
    (hnc : ∀ i ∈ T0, ∀ i' ∈ T0, i ≠ i' →
      ∃ a b : σ → ℤ, eval a (Q i - Q i') ≠ eval b (Q i - Q i'))
    (hrange : ∀ i ∈ T0, ∀ mv ∈ boxS t M, |((eval mv (Q i) : ℤ) : ℝ)| ≤ AC * Nt)
    (T : Finset ι) (hT : T ⊆ T0) :
    |avg univ (fun x : ZMod Nt => avg (boxS t M) (fun mv =>
        ∏ i ∈ T, mT χ w R (bJ b r j) y u Nt (x + ((eval mv (Q i) : ℤ) : ZMod Nt)))) - 1| ≤ ε := by
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · simp only [prod_empty]
    rw [avg_one (boxS_nonempty t M hM1), avg_one univ_nonempty, sub_self, abs_zero]
    exact hε
  set L := #T with hLdef
  have hL1 : 1 ≤ L := hTne.card_pos
  set eT : Fin L ≃ T := T.equivFin.symm
  set m := Fintype.card σ
  set e : σ ≃ Fin m := Fintype.equivFin σ
  set P : Fin L → MvPolynomial (Fin m) ℤ := fun l => rename e (Q (eT l)) with hP
  have hmemT : ∀ l, (eT l : ι) ∈ T0 := fun l => hT (eT l).2
  obtain ⟨i0, hi0⟩ := hTne
  have hAC0 : 0 ≤ AC := (abs_nonneg _).trans (hcoef i0 (hT hi0) 0)
  have hTZ : TZForms d AC Nt (t ∘ e.symm) (M ∘ e.symm) P := by
    refine ⟨fun l => (totalDegree_rename_le _ _).trans (hdeg _ (hmemT l)),
      fun l s _ => coeff_rename_abs_le e e.injective _ hAC0 (hcoef _ (hmemT l)) s,
      fun l l' hll' => ?_, fun l mv hmv => ?_⟩
    · have hne : (eT l : ι) ≠ eT l' := fun h => hll' (eT.injective (Subtype.ext h))
      obtain ⟨a, b', hab⟩ := hnc _ (hmemT l) _ (hmemT l') hne
      refine nonconst_of_eval _ (a ∘ e.symm) (b' ∘ e.symm) ?_
      simp only [hP, map_sub, eval_rename]
      simpa [Function.comp_def] using hab
    · simp only [hP, eval_rename]
      refine hrange _ (hmemT l) _ ?_
      rw [mem_boxS]; intro a
      have := (mem_boxS.1 hmv) (e a); simpa using this
  have hcardI : ((#(Icc (1 : ℤ) Nt) : ℕ) : ℝ) = Nt := by simp
  have key := hM L m hL1 (le_trans (by exact_mod_cast card_le_card hT) hL) hσ1 hσC (fun _ => j)
    (fun _ => hj) (t ∘ e.symm) (M ∘ e.symm) (fun a => hMb _) (Icc 1 Nt) ⟨1, Nt, rfl⟩ subset_rfl
    (by rw [hcardI]; exact hNt) P hTZ
  convert key using 2
  rw [avg_zmod_Icc]
  unfold formsAvg
  congr 1
  have hbox : boxS (t ∘ e.symm) (M ∘ e.symm) = boxM (t ∘ e.symm) (M ∘ e.symm) := rfl
  have hin : ∀ x : ℤ, avg (boxS t M) (fun mv => ∏ i ∈ T, mT χ w R (bJ b r j) y u Nt
      ((x : ZMod Nt) + ((eval mv (Q i) : ℤ) : ZMod Nt))) =
      (1 / (#(boxM (t ∘ e.symm) (M ∘ e.symm)) : ℝ)) * ∑ v ∈ boxM (t ∘ e.symm) (M ∘ e.symm),
        ∏ l, muP χ w R (bJ b r j) y (u + wrapN Nt (x + eval v (P l))) := by
    intro x
    rw [avg_boxS_reindex e, hbox]
    unfold avg
    rw [one_div]
    congr 1
    refine sum_congr rfl fun v _ => ?_
    show ∏ i ∈ T, mT χ w R (bJ b r j) y u Nt (↑x + ↑((eval (v ∘ ⇑e)) (Q i))) = _
    rw [← Finset.prod_coe_sort T, ← Equiv.prod_comp eT]
    refine prod_congr rfl fun l _ => ?_
    simp only [hP, eval_rename]
    rw [← Int.cast_add, mT_cast]
  rw [avg_congr (fun x _ => hin x)]
  unfold avg
  rw [Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [one_div]; ring

/-! ## Expanding `∏ (μ ± 1)` -/

theorem prod_add_one_eq {ι : Type*} [DecidableEq ι] (T0 : Finset ι) (f : ι → ℝ) :
    ∏ i ∈ T0, (f i + 1) = ∑ T ∈ T0.powerset, ∏ i ∈ T, f i := by
  rw [Finset.prod_add]; simp

theorem prod_sub_one_eq {ι : Type*} [DecidableEq ι] (T0 : Finset ι) (f : ι → ℝ) :
    ∏ i ∈ T0, (f i - 1) = ∑ T ∈ T0.powerset, (∏ i ∈ T, f i) * (-1) ^ #(T0 \ T) := by
  simp_rw [sub_eq_add_neg]; rw [Finset.prod_add]; simp [Finset.prod_const]

theorem sum_sign_eq_zero {ι : Type*} [DecidableEq ι] (T0 : Finset ι) (h : T0.Nonempty) :
    ∑ T ∈ T0.powerset, ((-1 : ℝ)) ^ #(T0 \ T) = 0 := by
  have := Finset.prod_add (fun _ => (1 : ℝ)) (fun _ => (-1 : ℝ)) T0
  simp only [add_neg_cancel, prod_const, one_pow, one_mul] at this
  rw [← this, zero_pow (Finset.card_pos.mpr h).ne']

theorem avg_mul_const {α : Type*} (S : Finset α) (f : α → ℝ) (c : ℝ) :
    avg S (fun x => f x * c) = avg S f * c := by
  unfold avg; simp only; rw [← Finset.sum_mul]; ring

theorem avg2_prod_add_one {α β ι : Type*} [DecidableEq ι] (S1 : Finset α) (S2 : Finset β)
    (g : α → β → ι → ℝ) (T0 : Finset ι) {ε : ℝ}
    (h : ∀ T ⊆ T0, |avg S1 (fun x => avg S2 (fun v => ∏ i ∈ T, g x v i)) - 1| ≤ ε) :
    |avg S1 (fun x => avg S2 (fun v => ∏ i ∈ T0, (g x v i + 1))) - 2 ^ #T0| ≤ 2 ^ #T0 * ε := by
  have e1 : avg S1 (fun x => avg S2 (fun v => ∏ i ∈ T0, (g x v i + 1))) =
      ∑ T ∈ T0.powerset, avg S1 (fun x => avg S2 (fun v => ∏ i ∈ T, g x v i)) := by
    simp_rw [prod_add_one_eq, avg_sum]
  have e2 : (2 : ℝ) ^ #T0 = ∑ _T ∈ T0.powerset, (1 : ℝ) := by simp
  rw [e1, e2, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun T hT => h T (mem_powerset.1 hT)).trans ?_
  simp

theorem avg2_prod_sub_one {α β ι : Type*} [DecidableEq ι] (S1 : Finset α) (S2 : Finset β)
    (g : α → β → ι → ℝ) (T0 : Finset ι) (hT0 : T0.Nonempty) {ε : ℝ}
    (h : ∀ T ⊆ T0, |avg S1 (fun x => avg S2 (fun v => ∏ i ∈ T, g x v i)) - 1| ≤ ε) :
    |avg S1 (fun x => avg S2 (fun v => ∏ i ∈ T0, (g x v i - 1)))| ≤ 2 ^ #T0 * ε := by
  have e1 : avg S1 (fun x => avg S2 (fun v => ∏ i ∈ T0, (g x v i - 1))) =
      ∑ T ∈ T0.powerset, (avg S1 (fun x => avg S2 (fun v => ∏ i ∈ T, g x v i)) - 1) *
        (-1) ^ #(T0 \ T) := by
    simp_rw [prod_sub_one_eq, avg_sum, avg_mul_const, sub_mul, sum_sub_distrib, one_mul,
      sum_sign_eq_zero T0 hT0, sub_zero]
  rw [e1]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ T ∈ T0.powerset, |(avg S1 (fun x => avg S2 (fun v => ∏ i ∈ T, g x v i)) - 1) *
      (-1 : ℝ) ^ #(T0 \ T)| ≤ ε := by
    intro T hT
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    exact h T (mem_powerset.1 hT)
  refine (sum_le_sum this).trans ?_
  simp

/-! ## Adding a dummy variable (so that `m ≥ 1` always) -/

/-- The box over `Option σ`: a dummy coordinate in `[1, N_t]`. -/
def tO {σ : Type*} (t : σ → ℤ) : Option σ → ℤ := fun o => Option.elim o 0 t
def MO {σ : Type*} (Nt : ℕ) (M : σ → ℕ) : Option σ → ℕ := fun o => Option.elim o Nt M

theorem avg_boxS_option {σ : Type*} [Fintype σ] [DecidableEq σ] (t : σ → ℤ) (M : σ → ℕ)
    (Nt : ℕ) (hNt : 1 ≤ Nt) (G : (σ → ℤ) → ℝ) :
    avg (boxS (tO t) (MO Nt M)) (fun v => G (v ∘ some)) = avg (boxS t M) G := by
  have h1 : avg (boxS (tO t) (MO Nt M)) (fun v => G (v ∘ some)) =
      avg (Icc (1 : ℤ) Nt ×ˢ boxS t M) (fun p => G p.2) := by
    refine avg_nbij' (fun v : Option σ → ℤ => (v none, v ∘ some))
      (fun p => fun o => Option.elim o p.1 p.2) (fun v hv => ?_) (fun p hp => ?_)
      (fun v _ => ?_) (fun p _ => ?_) (fun p => G p.2)
    · rw [mem_boxS] at hv
      refine mem_product.2 ⟨?_, ?_⟩
      · have := hv none; simp only [tO, MO, Option.elim] at this; rw [mem_Icc]; omega
      · rw [mem_boxS]; intro a; exact hv (some a)
    · obtain ⟨h1, h2⟩ := mem_product.1 hp
      rw [mem_boxS] at h2 ⊢
      rintro (_ | a)
      · simp only [tO, MO, Option.elim]; rw [mem_Icc] at h1; omega
      · exact h2 a
    · funext o; cases o <;> rfl
    · rfl
  rw [h1, avg_product]
  simp only
  rw [avg_const ⟨1, by simp [hNt]⟩]

/-- **Generic form average, any number of variables** (a dummy variable is added). -/
theorem genForms' {d : ℕ} {Lmax Cc : ℝ} {χ : ℝ → ℝ} {w : ℕ} {R : ℝ} {b r j : ℕ} {y u : ℤ}
    {Nt : ℕ} [NeZero Nt] {Hr AC ε : ℝ} (hM : MPt d Lmax Cc χ w R b r y u Nt Hr AC ε)
    (hj : j ≤ d) (hε : 0 ≤ ε)
    {σ ι : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq ι]
    (Q : ι → MvPolynomial σ ℤ) (t : σ → ℤ) (M : σ → ℕ) (T0 : Finset ι)
    (hσC : (Fintype.card σ : ℝ) + 1 ≤ Cc) (hL : (#T0 : ℝ) ≤ Lmax)
    (hMb : ∀ a, Hr ≤ M a ∧ M a ≤ Nt) (hM1 : ∀ a, 1 ≤ M a) (hNt : Hr ≤ Nt)
    (hdeg : ∀ i ∈ T0, (Q i).totalDegree ≤ d)
    (hcoef : ∀ i ∈ T0, ∀ s, |((Q i).coeff s : ℝ)| ≤ AC)
    (hnc : ∀ i ∈ T0, ∀ i' ∈ T0, i ≠ i' →
      ∃ a b : σ → ℤ, eval a (Q i - Q i') ≠ eval b (Q i - Q i'))
    (hrange : ∀ i ∈ T0, ∀ mv ∈ boxS t M, |((eval mv (Q i) : ℤ) : ℝ)| ≤ AC * Nt)
    (T : Finset ι) (hT : T ⊆ T0) :
    |avg univ (fun x : ZMod Nt => avg (boxS t M) (fun mv =>
        ∏ i ∈ T, mT χ w R (bJ b r j) y u Nt (x + ((eval mv (Q i) : ℤ) : ZMod Nt)))) - 1| ≤ ε := by
  have hNt1 : 1 ≤ Nt := Nat.pos_of_ne_zero (NeZero.ne Nt)
  have key := genForms hM hj hε (fun i => rename (some : σ → Option σ) (Q i)) (tO t) (MO Nt M) T0
    (by simp) (by simpa using hσC) hL
    (by rintro (_ | a); exact ⟨hNt, le_rfl⟩; exact hMb a)
    (by rintro (_ | a); exact hNt1; exact hM1 a) hNt
    (fun i hi => (totalDegree_rename_le _ _).trans (hdeg i hi))
    (fun i hi s => by
      rcases T0.eq_empty_or_nonempty with h | ⟨i0, hi0⟩
      · simp [h] at hi
      exact coeff_rename_abs_le _ (Option.some_injective σ) _
        ((abs_nonneg _).trans (hcoef i hi 0)) (hcoef i hi) s)
    (fun i hi i' hi' hii' => by
      obtain ⟨a, b', hab⟩ := hnc i hi i' hi' hii'
      refine ⟨fun o => Option.elim o 0 a, fun o => Option.elim o 0 b', ?_⟩
      simp only [← map_sub, eval_rename]
      exact hab)
    (fun i hi mv hmv => by
      simp only [eval_rename]
      refine hrange i hi _ ?_
      rw [mem_boxS] at hmv ⊢; intro a; exact hmv (some a))
    T hT
  convert key using 3
  refine avg_congr fun x _ => ?_
  rw [← avg_boxS_option t M Nt hNt1]
  simp only [eval_rename]

end H4P.HL.E.T1Dens
