import DigitSums.H4P.HL.E.T1Prop34Gu

/-!
# T1Prop34 (case `K' = 0` of [TZ18, Prop. 3.4]): clearing denominators + Gowers–Cauchy–Schwarz

Abstract form of [TZ18, Prop. 3.4], case `K' = 0` (TZ tex l.751–794), on `ℤ/Nℤ`:
if each of `K` functions `F_j(x) = E_{θ ∈ Θ_j} ∏_{ω ≠ 0} f_{j,ω}(x + ω · V_j(θ))` (`1`-bounded
`f_{j,ω}`) is almost invariant (`δ` in total variation) under the shifts
`h = (a_i (p_i - p_i'))_i` of a box `□(a_1 S_1, …, a_m S_m)`, then
`|E_x ν₀(x) ∏_j F_j(x)| ≤ K δ E|ν₀| + |‖ν₀‖^{2^m}_{□(a S)}|^{1/2^m}`.
(`ν₀ = μ - 1`; `‖μ - 1‖_{□}` is then small by `guForms_sub`.)
-/

open Finset MvPolynomial
open H4P.HL.E.R9f.CFZBox

namespace H4P.HL.E.T1Dens

theorem prod_avg_eq {K : ℕ} {β : Type*} (Θ : Fin K → Finset β) (φ : Fin K → β → ℝ) :
    ∏ j, avg (Θ j) (φ j) = avg (Fintype.piFinset Θ) (fun θ => ∏ j, φ j (θ j)) := by
  unfold avg
  rw [prod_mul_distrib, Fintype.card_piFinset, prod_univ_sum]
  push_cast
  rw [prod_inv_distrib]

theorem abs_prod_sub_prod_le {K : ℕ} (a b : Fin K → ℝ) (ha : ∀ j, |a j| ≤ 1)
    (hb : ∀ j, |b j| ≤ 1) : |∏ j, a j - ∏ j, b j| ≤ ∑ j, |a j - b j| := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have h1 := ih (fun j => a j.succ) (fun j => b j.succ) (fun j => ha _) (fun j => hb _)
    have hpa : |∏ j : Fin K, a j.succ| ≤ 1 := by
      rw [abs_prod]; exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ => ha _
    have e : a 0 * ∏ j : Fin K, a j.succ - b 0 * ∏ j : Fin K, b j.succ =
        (a 0 - b 0) * ∏ j : Fin K, a j.succ + b 0 * (∏ j : Fin K, a j.succ - ∏ j : Fin K, b j.succ) := by
      ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hpa (abs_nonneg _)).trans (by simp)
    · rw [abs_mul]
      exact (mul_le_mul (hb 0) h1 (abs_nonneg _) zero_le_one).trans (by simp)

theorem avg_const_le {α : Type*} (S : Finset α) {c : ℝ} (hc : 0 ≤ c) :
    avg S (fun _ => c) ≤ c := by
  rcases S.eq_empty_or_nonempty with rfl | h
  · simp [avg, hc]
  · rw [avg_const h]

/-- `x + ∑_i [ω_i] v_i` in `ℤ/Nℤ`. -/
def vtx {N m : ℕ} (x : ZMod N) (v : Fin m → ℤ) (ω : Fin m → Bool) : ZMod N :=
  x + ((∑ i, if ω i then v i else 0 : ℤ) : ZMod N)

/-- A generalized dual `E_{θ ∈ Θ} ∏_{ω ≠ 0} f_ω(x + ω · V(θ))`. -/
noncomputable def gDual {N m : ℕ} {β : Type*} (Θ : Finset β) (V : β → Fin m → ℤ)
    (f : (Fin m → Bool) → ZMod N → ℝ) (x : ZMod N) : ℝ :=
  avg Θ (fun θ => ∏ ω ∈ (univ : Finset (Fin m → Bool)).erase (fun _ => false), f ω (vtx x (V θ) ω))

theorem abs_gDual_le {N m : ℕ} {β : Type*} (Θ : Finset β) (V : β → Fin m → ℤ)
    (f : (Fin m → Bool) → ZMod N → ℝ) (hf : ∀ ω y, |f ω y| ≤ 1) (x : ZMod N) :
    |gDual Θ V f x| ≤ 1 := by
  unfold gDual
  refine (abs_avg_le _ _).trans ((avg_le_avg fun θ _ => ?_).trans (avg_const_le_one Θ))
  rw [abs_prod]; exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun ω _ => hf ω _

/-- Total-variation almost invariance of `V_*Θ` under the shifts of the box `□(a S)`. -/
def ShiftInv {m : ℕ} {β : Type*} (Θ : Finset β) (V : β → Fin m → ℤ) (a : Fin m → ℤ)
    (S : Fin m → Finset ℤ) (δ : ℝ) : Prop :=
  ∀ p ∈ Fintype.piFinset (fun i => S i ×ˢ S i), ∀ g : (Fin m → ℤ) → ℝ, (∀ v, |g v| ≤ 1) →
    |avg Θ (fun θ => g (fun i => V θ i + a i * ((p i).1 - (p i).2))) - avg Θ (fun θ => g (V θ))|
      ≤ δ

theorem vtx_add {N m : ℕ} (x : ZMod N) (v h : Fin m → ℤ) (ω : Fin m → Bool) :
    vtx x (fun i => v i + h i) ω = vtx (cubePt x h ω) v ω := by
  unfold vtx cubePt
  rw [add_assoc]
  congr 1
  push_cast
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [add_comm]

/-- `|boxInner (ν₀, g_ω)| ≤ |‖ν₀‖^{2^m}|^{1/2^m}` for `1`-bounded `g_ω`. -/
theorem abs_boxInner_update_le {N m : ℕ} [NeZero N] (a : Fin m → ℤ) (S : Fin m → Finset ℤ)
    (ν0 : ZMod N → ℝ) (g : (Fin m → Bool) → ZMod N → ℝ) (hg : ∀ ω y, |g ω y| ≤ 1) :
    |boxInner a S (Function.update g (fun _ => false) ν0)| ≤
      |boxPow a S ν0| ^ ((2 ^ m : ℕ) : ℝ)⁻¹ := by
  have h := boxInner_gcs a S (Function.update g (fun _ => false) ν0)
  have hle : ∏ ω : Fin m → Bool, |boxPow a S (Function.update g (fun _ => false) ν0 ω)| ≤
      |boxPow a S ν0| := by
    rw [← mul_prod_erase univ _ (mem_univ (fun _ => false))]
    rw [Function.update_self]
    have : ∏ ω ∈ univ.erase (fun _ : Fin m => false),
        |boxPow a S (Function.update g (fun _ => false) ν0 ω)| ≤ 1 := by
      refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun ω hω => ?_
      rw [Function.update_of_ne (mem_erase.1 hω).1]
      refine (T1Core.Densify.abs_boxPow_le_of_abs_le a S _ (fun _ => 1) (hg ω)).trans ?_
      unfold boxPow boxInner
      refine (avg_le_avg fun x _ => ?_).trans (avg_const_le_one _)
      refine (avg_le_avg fun p _ => ?_).trans (avg_const_le_one _)
      simp
    exact (mul_le_mul_of_nonneg_left this (abs_nonneg _)).trans (by simp)
  have h2 := h.trans hle
  have hpos : (2 ^ m : ℕ) ≠ 0 := by positivity
  calc |boxInner a S (Function.update g (fun _ => false) ν0)|
      = (|boxInner a S (Function.update g (fun _ => false) ν0)| ^ (2 ^ m : ℕ)) ^
          ((2 ^ m : ℕ) : ℝ)⁻¹ := (Real.pow_rpow_inv_natCast (abs_nonneg _) hpos).symm
    _ ≤ |boxPow a S ν0| ^ ((2 ^ m : ℕ) : ℝ)⁻¹ :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast h2) (by positivity)

theorem avg_swap3 {α β γ : Type*} (A : Finset α) (B : Finset β) (C : Finset γ)
    (F : α → β → γ → ℝ) (c : β → ℝ) :
    avg A (fun a => avg B (fun b => c b * avg C (fun z => F a b z))) =
      avg C (fun z => avg B (fun b => c b * avg A (fun a => F a b z))) := by
  unfold avg
  simp only [mul_sum]
  calc ∑ a ∈ A, ∑ b ∈ B, ∑ z ∈ C, (A.card : ℝ)⁻¹ * ((B.card : ℝ)⁻¹ * (c b * ((C.card : ℝ)⁻¹ * F a b z)))
      = ∑ a ∈ A, ∑ z ∈ C, ∑ b ∈ B, (A.card : ℝ)⁻¹ * ((B.card : ℝ)⁻¹ * (c b * ((C.card : ℝ)⁻¹ * F a b z))) :=
        sum_congr rfl fun a _ => sum_comm
    _ = ∑ z ∈ C, ∑ a ∈ A, ∑ b ∈ B, (A.card : ℝ)⁻¹ * ((B.card : ℝ)⁻¹ * (c b * ((C.card : ℝ)⁻¹ * F a b z))) :=
        sum_comm
    _ = ∑ z ∈ C, ∑ b ∈ B, ∑ a ∈ A, (A.card : ℝ)⁻¹ * ((B.card : ℝ)⁻¹ * (c b * ((C.card : ℝ)⁻¹ * F a b z))) :=
        sum_congr rfl fun z _ => sum_comm
    _ = _ := by
        refine sum_congr rfl fun z _ => sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
        ring

set_option maxHeartbeats 800000 in
/-- **[TZ18, Prop. 3.4], case `K' = 0`, abstract form.** -/
theorem K0_abstract {N m K : ℕ} [NeZero N] {β : Type*} (a : Fin m → ℤ) (S : Fin m → Finset ℤ)
    (hS : ∀ i, (S i).Nonempty) (ν0 : ZMod N → ℝ) (Θ : Fin K → Finset β)
    (V : Fin K → β → Fin m → ℤ) (f : Fin K → (Fin m → Bool) → ZMod N → ℝ)
    (hf : ∀ j ω y, |f j ω y| ≤ 1) {δ : ℝ} (hinv : ∀ j, ShiftInv (Θ j) (V j) a S δ) :
    |avg univ (fun x => ν0 x * ∏ j, gDual (Θ j) (V j) (f j) x)| ≤
      K * δ * avg univ (fun x => |ν0 x|) + |boxPow a S ν0| ^ ((2 ^ m : ℕ) : ℝ)⁻¹ := by
  set PP := Fintype.piFinset (fun i => S i ×ˢ S i)
  have hPP : PP.Nonempty := Fintype.piFinset_nonempty.2 fun i => (hS i).product (hS i)
  set hv : (Fin m → ℤ × ℤ) → Fin m → ℤ := fun p i => a i * ((p i).1 - (p i).2)
  -- shifted duals
  set Fh : (Fin m → ℤ × ℤ) → Fin K → ZMod N → ℝ := fun p j x =>
    avg (Θ j) (fun θ => ∏ ω ∈ (univ : Finset (Fin m → Bool)).erase (fun _ => false),
      f j ω (vtx x (fun i => V j θ i + hv p i) ω))
  have hFh1 : ∀ p j x, |Fh p j x| ≤ 1 := by
    intro p j x
    refine (abs_avg_le _ _).trans ((avg_le_avg fun θ _ => ?_).trans (avg_const_le_one _))
    rw [abs_prod]; exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun ω _ => hf j ω _
  have hFh : ∀ p ∈ PP, ∀ j x, |Fh p j x - gDual (Θ j) (V j) (f j) x| ≤ δ := by
    intro p hp j x
    have := hinv j p hp (fun v => ∏ ω ∈ (univ : Finset (Fin m → Bool)).erase (fun _ => false),
      f j ω (vtx x v ω)) (fun v => by
        rw [abs_prod]; exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun ω _ => hf j ω _)
    exact this
  -- step 1: replace `∏ F_j` by `E_p ∏ F^{(p)}_j`
  have hstep1 : |avg univ (fun x => ν0 x * ∏ j, gDual (Θ j) (V j) (f j) x) -
      avg PP (fun p => avg univ (fun x => ν0 x * ∏ j, Fh p j x))| ≤
      K * δ * avg univ (fun x => |ν0 x|) := by
    have e : avg univ (fun x => ν0 x * ∏ j, gDual (Θ j) (V j) (f j) x) =
        avg PP (fun _ => avg univ (fun x => ν0 x * ∏ j, gDual (Θ j) (V j) (f j) x)) :=
      (avg_const hPP _).symm
    rw [e, ← avg_sub]
    refine (abs_avg_le _ _).trans ?_
    refine (avg_le_avg fun p hp => ?_).trans (avg_const hPP _).le
    rw [← avg_sub]
    refine (abs_avg_le _ _).trans ?_
    rw [← avg_const_mul]
    refine avg_le_avg fun x _ => ?_
    rw [← mul_sub, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine (abs_prod_sub_prod_le _ _ (fun j => abs_gDual_le _ _ _ (hf j) x)
      (fun j => hFh1 p j x)).trans ?_
    refine (sum_le_sum fun j _ => (abs_sub_comm _ _).le.trans (hFh p hp j x)).trans ?_
    simp
  -- step 2: each `E_x ν₀ ∏_j F^{(p)}_j` averaged over `p` is an average of box inner products
  set g : (Fin K → β) → (Fin m → Bool) → ZMod N → ℝ := fun θ ω y =>
    ∏ j, f j ω (vtx y (V j (θ j)) ω)
  have hg1 : ∀ θ ω y, |g θ ω y| ≤ 1 := by
    intro θ ω y
    rw [abs_prod]; exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ => hf j ω _
  have hstep2 : avg PP (fun p => avg univ (fun x => ν0 x * ∏ j, Fh p j x)) =
      avg (Fintype.piFinset Θ) (fun θ =>
        boxInner a S (Function.update (g θ) (fun _ => false) ν0)) := by
    have e1 : ∀ p x, ∏ j, Fh p j x = avg (Fintype.piFinset Θ) (fun θ =>
        ∏ ω ∈ (univ : Finset (Fin m → Bool)).erase (fun _ => false),
          g θ ω (cubePt x (hv p) ω)) := by
      intro p x
      simp only [Fh]
      rw [prod_avg_eq]
      refine avg_congr fun θ _ => ?_
      rw [prod_comm]
      refine prod_congr rfl fun ω _ => prod_congr rfl fun j _ => ?_
      rw [vtx_add]
    simp_rw [e1]
    have e2 : ∀ θ, boxInner a S (Function.update (g θ) (fun _ => false) ν0) =
        avg univ (fun x => ν0 x * boxDualGen a S (g θ) x) :=
      fun θ => (avg_mul_boxDualGen_eq_boxInner a S ν0 (g θ)).symm
    simp_rw [e2]
    unfold boxDualGen diffAvg
    exact avg_swap3 PP univ (Fintype.piFinset Θ) (fun p x θ =>
      ∏ ω ∈ (univ : Finset (Fin m → Bool)).erase (fun _ => false), g θ ω (cubePt x (hv p) ω)) ν0
  rw [hstep2] at hstep1
  have hbd : |avg (Fintype.piFinset Θ) (fun θ =>
      boxInner a S (Function.update (g θ) (fun _ => false) ν0))| ≤
      |boxPow a S ν0| ^ ((2 ^ m : ℕ) : ℝ)⁻¹ := by
    refine (abs_avg_le _ _).trans ?_
    refine (avg_le_avg fun θ _ => abs_boxInner_update_le a S ν0 (g θ) (hg1 θ)).trans ?_
    exact avg_const_le _ (by positivity)
  set A := avg univ (fun x => ν0 x * ∏ j, gDual (Θ j) (V j) (f j) x)
  set B := avg (Fintype.piFinset Θ) (fun θ =>
    boxInner a S (Function.update (g θ) (fun _ => false) ν0))
  have := abs_add_le (A - B) B
  rw [sub_add_cancel] at this
  exact this.trans (add_le_add hstep1 hbd)

end H4P.HL.E.T1Dens
