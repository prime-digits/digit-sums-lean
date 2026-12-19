import DigitSums.H4P.HL.E.T1GVNEngine
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# T1GVN (systems): formal polynomial systems, the van der Corput step, realization

Following [TZ18, §4] (arXiv 1603.07817v1, Definitions "polynomial system", "realization"),
a *formal system* is a list of nodes, each carrying a position polynomial, a slot and an
active flag. Positions live in `ℤ[z, h̃_0, …, h̃_{s-1}]` (variable `none` = `z`), in the
*`z`-coordinates* `z = W m + r`, `h̃ = W h` in which Peluse's polynomials become monomials:
`P_i(m) = ((W m + r)^i - r^i)/W = (z^i - r^i)/W`. So formal systems have fixed integer
coefficients, independent of `X`; the parameters `W, r` only enter through the realization.

* `step S ρ κ` : the van der Corput step of [TZ18, §4.1] relative to the reference polynomial
  `ρ` (`𝒜₀` = nodes with `pos - ρ` free of `z`, made inactive; `𝒜₁` = the rest, duplicated
  with `z ↦ z + h̃'`, `z ↦ z + h̃''`), two new fine variables of kind `κ` (`false`: range `[1, M]`,
  "direction variables"; `true`: range `[-M, M]`, "box variables").
* `lam` : the realized average `E_h E_x E_{m ∈ [M₀]} ∏_n g_n(x + W⁻¹(n.pos(W m + r, W h) - r^{slot}))`
  on `ℤ/Nℤ`, with `g_n = f_{slot}` (active) or `G_{slot}` (inactive).
* `lam_step` : `Λ(S)² ≤ B₁ (2 Λ(step S ρ κ) + 4 (2M/M₀)² (B₂(T₁) + B₂(T₂)))` (from `vdc_step`).
-/

open Finset MvPolynomial
open H4P.HL.E.R9f.CFZBox

namespace H4P.HL.E.T1GVN

/-! ## Formal systems -/

/-- Positions: polynomials in `z` (`none`) and `s` fine variables. -/
abbrev Pol (s : ℕ) := MvPolynomial (Option (Fin s)) ℤ

structure Node (s : ℕ) where
  pos : Pol s
  slot : ℕ
  act : Bool

structure Sys where
  s : ℕ
  kind : Fin s → Bool
  nodes : List (Node s)

/-- `P` does not involve `z`. -/
def ZFree {s : ℕ} (P : Pol s) : Prop := ∀ e ∈ P.support, e none = 0

open Classical in
noncomputable def A0 (S : Sys) (ρ : Pol S.s) : List (Node S.s) :=
  S.nodes.filter fun n => ZFree (n.pos - ρ)

open Classical in
noncomputable def A1 (S : Sys) (ρ : Pol S.s) : List (Node S.s) :=
  S.nodes.filter fun n => ¬ ZFree (n.pos - ρ)

/-- Old fine variables into the enlarged set. -/
noncomputable def liftP {s : ℕ} : Pol s →ₐ[ℤ] Pol (s + 2) :=
  rename (Option.map (Fin.castAdd 2))

/-- `z ↦ z + h̃_{s + t}`. -/
noncomputable def shiftP {s : ℕ} (t : Fin 2) : Pol s →ₐ[ℤ] Pol (s + 2) :=
  aeval fun o => Option.elim o (X none + X (some (Fin.natAdd s t)))
    (fun i => X (some (Fin.castAdd 2 i)))

/-- **The van der Corput step** relative to `ρ`, with new variables of kind `κ`. -/
noncomputable def step (S : Sys) (ρ : Pol S.s) (κ : Bool) : Sys where
  s := S.s + 2
  kind := Fin.append S.kind fun _ => κ
  nodes := (A0 S ρ).map (fun n => ⟨liftP (n.pos - ρ), n.slot, false⟩) ++
    (A1 S ρ).map (fun n => ⟨shiftP 0 (n.pos - ρ), n.slot, n.act⟩) ++
    (A1 S ρ).map (fun n => ⟨shiftP 1 (n.pos - ρ), n.slot, n.act⟩)

/-- Derivations: finitely many steps. -/
inductive Reach : Sys → Sys → Prop
  | refl (S : Sys) : Reach S S
  | step (S : Sys) (ρ : Pol S.s) (κ : Bool) (T : Sys) : Reach (step S ρ κ) T → Reach S T

/-! ## Realization -/

section Real

variable {N : ℕ} [NeZero N]

/-- The realized point `z = r + W m`, `h̃_i = W h_i`. -/
def ptv {s : ℕ} (W r : ℕ) (m : ℤ) (h : Fin s → ℤ) : Option (Fin s) → ℤ :=
  fun o => Option.elim o ((r : ℤ) + W * m) (fun i => (W : ℤ) * h i)

/-- The realized position `W⁻¹ (P(W m + r, W h) - r^{slot})` in `ℤ/Nℤ`. -/
noncomputable def rpos {s : ℕ} (N W r : ℕ) (P : Pol s) (slot : ℕ) (m : ℤ) (h : Fin s → ℤ) :
    ZMod N :=
  (W : ZMod N)⁻¹ * (((eval (ptv W r m h) P : ℤ) : ZMod N) - (r : ZMod N) ^ slot)

/-- The function at a node. -/
noncomputable def nfun {s : ℕ} (f G : ℕ → ZMod N → ℝ) (n : Node s) : ZMod N → ℝ :=
  if n.act then f n.slot else G n.slot

/-- The range of a fine variable of kind `κ`. -/
def krange (M : ℕ) (κ : Bool) : Finset ℤ := if κ then Icc (-(M : ℤ)) M else Icc 1 M

/-- The box of fine variables. -/
def fbox {s : ℕ} (kind : Fin s → Bool) (M : ℕ) : Finset (Fin s → ℤ) :=
  Fintype.piFinset fun i => krange M (kind i)

/-- The realized system average. -/
noncomputable def lam (N W r M0 M : ℕ) [NeZero N] (f G : ℕ → ZMod N → ℝ) (S : Sys) : ℝ :=
  avg (fbox S.kind M) fun h => avg univ fun x => avg (Icc (1 : ℤ) M0) fun m =>
    (S.nodes.map fun n => nfun f G n (x + rpos N W r n.pos n.slot m h)).prod

end Real

/-! ## Realized positions under the step -/

theorem eval_aeval' {σ τ : Type*} (g : σ → MvPolynomial τ ℤ) (x : τ → ℤ) (P : MvPolynomial σ ℤ) :
    eval x (aeval g P) = eval (fun i => eval x (g i)) P := by
  have := comp_aeval_apply g (aeval x : MvPolynomial τ ℤ →ₐ[ℤ] ℤ) P
  simpa [coe_aeval_eq_eval] using this

theorem eval_ptv_liftP {s : ℕ} (W r : ℕ) (P : Pol s) (m : ℤ) (h : Fin (s + 2) → ℤ) :
    eval (ptv W r m h) (liftP P) = eval (ptv W r m (fun i => h (Fin.castAdd 2 i))) P := by
  unfold liftP
  rw [eval_rename]
  exact congrArg (fun g => eval g P) (funext fun o => by cases o <;> rfl)

theorem eval_ptv_shiftP {s : ℕ} (W r : ℕ) (t : Fin 2) (P : Pol s) (m : ℤ)
    (h : Fin (s + 2) → ℤ) :
    eval (ptv W r m h) (shiftP t P) =
      eval (ptv W r (m + h (Fin.natAdd s t)) (fun i => h (Fin.castAdd 2 i))) P := by
  unfold shiftP
  rw [eval_aeval']
  refine congrArg (fun g => eval g P) (funext fun o => ?_)
  cases o with
  | none => simp [ptv]; ring
  | some i => simp [ptv]

theorem eval_ptv_zfree {s : ℕ} (W r : ℕ) (P : Pol s) (hP : ZFree P) (m m' : ℤ)
    (h : Fin s → ℤ) : eval (ptv W r m h) P = eval (ptv W r m' h) P := by
  rw [eval_eq, eval_eq]
  refine sum_congr rfl fun e he => ?_
  congr 1
  refine prod_congr rfl fun o ho => ?_
  cases o with
  | none =>
    have : e none = 0 := hP e he
    simp [this]
  | some i => rfl

theorem rpos_sub {N : ℕ} [NeZero N] {s : ℕ} (W r : ℕ) (P ρ : Pol s) (slot : ℕ) (m : ℤ)
    (h : Fin s → ℤ) :
    rpos N W r (P - ρ) slot m h =
      rpos N W r P slot m h - (W : ZMod N)⁻¹ * ((eval (ptv W r m h) ρ : ℤ) : ZMod N) := by
  unfold rpos
  rw [map_sub]; push_cast; ring

/-! ## Averages over the enlarged box -/

/-- Fine variables of `step`: old ones, then the two new ones. -/
def splitV {s : ℕ} (h : Fin (s + 2) → ℤ) : (Fin s → ℤ) × (ℤ × ℤ) :=
  (fun i => h (Fin.castAdd 2 i), (h (Fin.natAdd s 0), h (Fin.natAdd s 1)))

def joinV {s : ℕ} (p : (Fin s → ℤ) × (ℤ × ℤ)) : Fin (s + 2) → ℤ :=
  Fin.append p.1 ![p.2.1, p.2.2]

theorem avg_fbox_step {s : ℕ} (kind : Fin s → Bool) (κ : Bool) (M : ℕ)
    (Φ : (Fin (s + 2) → ℤ) → ℝ) :
    avg (fbox (Fin.append kind fun _ : Fin 2 => κ) M) Φ =
      avg (fbox kind M) fun h => avg (krange M κ ×ˢ krange M κ) fun ss =>
        Φ (joinV (h, ss)) := by
  rw [show (avg (fbox kind M) fun h => avg (krange M κ ×ˢ krange M κ) fun ss =>
      Φ (joinV (h, ss))) = avg (fbox kind M ×ˢ (krange M κ ×ˢ krange M κ)) (fun p => Φ (joinV p))
      from (avg_product _ _ (fun p => Φ (joinV p))).symm]
  unfold avg
  have hjs : ∀ h : Fin (s + 2) → ℤ, joinV (splitV h) = h := by
    intro h
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [joinV, splitV]
    · simp only [joinV, splitV, Fin.append_right]
      fin_cases i <;> rfl
  have hsj : ∀ p : (Fin s → ℤ) × (ℤ × ℤ), splitV (joinV p) = p := by
    intro p; simp [joinV, splitV]
  have hbij : ∀ (Ψ : (Fin (s + 2) → ℤ) → ℝ),
      ∑ h ∈ fbox (Fin.append kind fun _ : Fin 2 => κ) M, Ψ h =
        ∑ p ∈ fbox kind M ×ˢ (krange M κ ×ˢ krange M κ), Ψ (joinV p) := by
    intro Ψ
    refine Finset.sum_nbij' splitV joinV ?_ ?_ (fun h _ => hjs h) (fun p _ => hsj p) ?_
    · intro h hh
      simp only [fbox, Fintype.mem_piFinset] at hh
      simp only [mem_product, splitV, fbox, Fintype.mem_piFinset]
      refine ⟨fun i => ?_, ?_, ?_⟩
      · have := hh (Fin.castAdd 2 i); rwa [Fin.append_left] at this
      · have := hh (Fin.natAdd s 0); rwa [Fin.append_right] at this
      · have := hh (Fin.natAdd s 1); rwa [Fin.append_right] at this
    · intro p hp
      simp only [mem_product, fbox, Fintype.mem_piFinset] at hp
      simp only [fbox, Fintype.mem_piFinset]
      intro i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [joinV, Fin.append_left]; exact hp.1 i
      · simp only [joinV, Fin.append_right]
        fin_cases i
        · simpa using hp.2.1
        · simpa using hp.2.2
    · intro h _; rw [hjs]
  have hcard : (fbox (Fin.append kind fun _ : Fin 2 => κ) M).card =
      (fbox kind M ×ˢ (krange M κ ×ˢ krange M κ)).card := by
    have := hbij (fun _ => 1)
    simp only [sum_const, nsmul_eq_mul, mul_one] at this
    exact_mod_cast this
  rw [hcard, hbij]

theorem joinV_castAdd {s : ℕ} (p : (Fin s → ℤ) × (ℤ × ℤ)) (i : Fin s) :
    joinV p (Fin.castAdd 2 i) = p.1 i := by simp [joinV]

theorem joinV_natAdd0 {s : ℕ} (p : (Fin s → ℤ) × (ℤ × ℤ)) :
    joinV p (Fin.natAdd s 0) = p.2.1 := by simp [joinV]

theorem joinV_natAdd1 {s : ℕ} (p : (Fin s → ℤ) × (ℤ × ℤ)) :
    joinV p (Fin.natAdd s 1) = p.2.2 := by simp [joinV]

/-! ## The realized step -/

section Step

variable {N : ℕ} [NeZero N]

/-- `H_h(x) = ∏_{n ∈ 𝒜₀} G(x + n.pos - ρ)`. -/
noncomputable def hw0 (W r : ℕ) (G : ℕ → ZMod N → ℝ) (S : Sys) (ρ : Pol S.s)
    (h : Fin S.s → ℤ) (x : ZMod N) : ℝ :=
  ((A0 S ρ).map fun n => G n.slot (x + rpos N W r (n.pos - ρ) n.slot 0 h)).prod

/-- `K_{m,h}(x) = ∏_{n ∈ 𝒜₁} G(x + n.pos - ρ)`. -/
noncomputable def kw1 (W r : ℕ) (G : ℕ → ZMod N → ℝ) (S : Sys) (ρ : Pol S.s) (m : ℤ)
    (h : Fin S.s → ℤ) (x : ZMod N) : ℝ :=
  ((A1 S ρ).map fun n => G n.slot (x + rpos N W r (n.pos - ρ) n.slot m h)).prod

theorem abs_list_prod_le {α : Type*} (l : List α) (a b : α → ℝ) (h : ∀ i ∈ l, |a i| ≤ b i) :
    |(l.map a).prod| ≤ (l.map b).prod := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.map_cons, List.prod_cons, abs_mul]
    have h1 := h c (by simp)
    have h2 := ih fun i hi => h i (by simp [hi])
    exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

theorem list_prod_nonneg {α : Type*} (l : List α) (b : α → ℝ) (h : ∀ i ∈ l, 0 ≤ b i) :
    0 ≤ (l.map b).prod := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_nonneg (h c (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem avg_univ_shift (Φ : ZMod N → ℝ) (c : ZMod N) :
    avg univ (fun x => Φ (x + c)) = avg univ Φ := by
  unfold avg
  congr 1
  exact Fintype.sum_equiv (Equiv.addRight c) _ _ (fun _ => rfl)

theorem lam_eq_lamAvg (W r M0 M : ℕ) (f G : ℕ → ZMod N → ℝ) (S : Sys) (ρ : Pol S.s) :
    lam N W r M0 M f G S = lamAvg (fbox S.kind M) M0
      (fun h x => ((A0 S ρ).map fun n => nfun f G n (x + rpos N W r (n.pos - ρ) n.slot 0 h)).prod)
      (fun m h x => ((A1 S ρ).map fun n =>
        nfun f G n (x + rpos N W r (n.pos - ρ) n.slot m h)).prod) := by
  unfold lam lamAvg
  refine avg_congr' fun h _ => ?_
  rw [avg_comm, avg_comm (univ : Finset (ZMod N))]
  refine avg_congr' fun m _ => ?_
  set c : ZMod N := -((W : ZMod N)⁻¹ * ((eval (ptv W r m h) ρ : ℤ) : ZMod N))
  refine (avg_univ_shift _ c).symm.trans ?_
  refine avg_congr' fun x _ => ?_
  classical
  rw [← List.prod_map_filter_mul_prod_map_filter_not (fun n : Node S.s => ZFree (n.pos - ρ))]
  unfold A0 A1
  congr 1
  · congr 1
    refine List.map_congr_left fun n hn => ?_
    have hz : ZFree (n.pos - ρ) := by simpa using (List.mem_filter.mp hn).2
    congr 1
    have e : rpos N W r (n.pos - ρ) n.slot 0 h = rpos N W r (n.pos - ρ) n.slot m h := by
      unfold rpos; rw [eval_ptv_zfree W r _ hz 0 m h]
    rw [e, rpos_sub]; ring
  · congr 1
    refine List.map_congr_left fun n _ => ?_
    congr 1
    rw [rpos_sub]; ring

theorem lam_step_eq (W r M0 M : ℕ) (f G : ℕ → ZMod N → ℝ) (S : Sys) (ρ : Pol S.s) (κ : Bool) :
    lam N W r M0 M f G (step S ρ κ) = lamAvg' (fbox S.kind M) M0 (krange M κ)
      (fun h x => hw0 W r G S ρ h x)
      (fun m h x => ((A1 S ρ).map fun n =>
        nfun f G n (x + rpos N W r (n.pos - ρ) n.slot m h)).prod) := by
  unfold lam lamAvg'
  refine (avg_fbox_step S.kind κ M _).trans ?_
  refine avg_congr' fun h _ => ?_
  rw [avg_comm]
  refine avg_congr' fun x _ => ?_
  rw [avg_comm]
  refine avg_congr' fun m _ => ?_
  refine avg_congr' fun ss _ => ?_
  show ((((A0 S ρ).map (fun n => (⟨liftP (n.pos - ρ), n.slot, false⟩ : Node (S.s + 2)))) ++
    ((A1 S ρ).map (fun n => (⟨shiftP 0 (n.pos - ρ), n.slot, n.act⟩ : Node (S.s + 2)))) ++
    ((A1 S ρ).map (fun n => (⟨shiftP 1 (n.pos - ρ), n.slot, n.act⟩ : Node (S.s + 2))))).map
      fun n => nfun f G n (x + rpos N W r n.pos n.slot m (joinV (h, ss)))).prod = _
  rw [List.map_append, List.map_append, List.prod_append, List.prod_append, List.map_map,
    List.map_map, List.map_map]
  congr 1
  · congr 1
    · unfold hw0
      congr 1
      refine List.map_congr_left fun n hn => ?_
      have hz : ZFree (n.pos - ρ) := by
        classical
        unfold A0 at hn; simpa using (List.mem_filter.mp hn).2
      simp only [Function.comp_apply, nfun, Bool.false_eq_true, ↓reduceIte]
      congr 2
      unfold rpos
      rw [eval_ptv_liftP, eval_ptv_zfree W r _ hz m 0]
      simp only [joinV_castAdd]
    · congr 1
      refine List.map_congr_left fun n _ => ?_
      simp only [Function.comp_apply, nfun]
      congr 2
      unfold rpos
      rw [eval_ptv_shiftP, joinV_natAdd0]
      simp only [joinV_castAdd]
  · congr 1
    refine List.map_congr_left fun n _ => ?_
    simp only [Function.comp_apply, nfun]
    congr 2
    unfold rpos
    rw [eval_ptv_shiftP, joinV_natAdd1]
    simp only [joinV_castAdd]

theorem krange_nonempty (M : ℕ) (hM : 1 ≤ M) (κ : Bool) : (krange M κ).Nonempty := by
  unfold krange; split_ifs
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp; omega⟩

theorem krange_abs_le (M : ℕ) (κ : Bool) : ∀ t ∈ krange M κ, |t| ≤ M := by
  intro t ht
  unfold krange at ht; split_ifs at ht
  · rw [mem_Icc] at ht; exact abs_le.mpr ht
  · rw [mem_Icc] at ht; rw [abs_of_pos (by omega)]; exact ht.2

/-- **The realized van der Corput step.** -/
theorem lam_step (W r M0 M : ℕ) (hM0 : 1 ≤ M0) (hM : 1 ≤ M) (f G : ℕ → ZMod N → ℝ)
    (hfG : ∀ i x, |f i x| ≤ G i x) (hG0 : ∀ i x, 0 ≤ G i x) (S : Sys) (ρ : Pol S.s)
    (κ : Bool) :
    (lam N W r M0 M f G S) ^ 2 ≤
      bnd1 (fbox S.kind M) (hw0 W r G S ρ) * (2 * lam N W r M0 M f G (step S ρ κ) +
        4 * (2 * M / M0) ^ 2 * (bnd2 (fbox S.kind M) (win1 M) (hw0 W r G S ρ) (kw1 W r G S ρ) +
          bnd2 (fbox S.kind M) (win2 M0 M) (hw0 W r G S ρ) (kw1 W r G S ρ))) := by
  have hnf : ∀ {s : ℕ} (n : Node s) (y : ZMod N), |nfun f G n y| ≤ G n.slot y := by
    intro s n y; unfold nfun; split_ifs
    · exact hfG _ _
    · rw [abs_of_nonneg (hG0 _ _)]
  rw [lam_eq_lamAvg W r M0 M f G S ρ, lam_step_eq W r M0 M f G S ρ κ]
  refine vdc_step _ M0 M hM0 _ (krange_nonempty M hM κ) (krange_abs_le M κ) _ _ _ _ ?_ ?_
  · intro h x
    exact abs_list_prod_le _ _ _ fun n _ => hnf n _
  · intro m h x
    exact abs_list_prod_le _ _ _ fun n _ => hnf n _

end Step

end H4P.HL.E.T1GVN

#print axioms H4P.HL.E.T1GVN.lam_step
