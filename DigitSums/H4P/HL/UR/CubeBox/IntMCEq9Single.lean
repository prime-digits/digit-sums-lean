import DigitSums.H4P.HL.UR.CubeBox.IntMCEq9Claims

/-!
# mcL: the first test on the paths `ω ≠ 0` (`F1pP`), family form of `claim_eq9_single_path`

* `MC.undoP` (PROVED, port of `claim_eq9_undo` with each step's label draw law): undoing the
  path shifts costs `Σ_i G_{h_i}/R_{h_i}` times the `(x, M)`-mass;
* `MC.smassP_anti` (PROVED).
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4.Int H4.IntU
open scoped Classical

namespace MC

variable (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ)

theorem smassP_anti {N : ℕ} (ms : MSched ct.H N q)
    (Q Q' : ℤ → ℕ → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop)
    (h : ∀ x M u t t', Q x M u t t' → Q' x M u t t') :
    smassP ct m ρ ms Q' ≤ smassP ct m ρ ms Q := by
  unfold smassP
  refine sum_le_sum fun x _ => sum_le_sum fun M _ => sum_le_sum fun u _ =>
    sum_le_sum fun t _ => sum_le_sum fun t' _ => ?_
  by_cases hq : Q x M u t t'
  · rw [if_pos (h _ _ _ _ _ hq), if_pos hq]
  · rw [if_neg hq]
    split_ifs
    · exact lawWP_nonneg ct m ρ ms _ _ _ _ _
    · exact le_rfl

set_option maxHeartbeats 2000000 in
/-- **PROVED** (port of `claim_eq9_undo`). -/
theorem undoP {N : ℕ} (ms : MSched ct.H N q) (hs : ct.SchedOK ms.s)
    (ω : Fin N → Bool) (E : ℤ → Prop) :
    smassP ct m ρ ms (fun x M u t t' => E (ct.zc ms.s x M u t t' ω)) ≤
      bmassP ct m ρ E +
      (∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, jwP ct m ρ x M) *
        ∑ i : Fin N, (ct.G (ms.s.band i) : ℝ) / ct.R (ms.s.band i) := by
  classical
  unfold smassP bmassP
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun M _ => ?_
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ := ⟨_, rfl⟩
  rw [← hw]
  obtain ⟨F, hF⟩ : ∃ F : Fin N → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → ℝ, F = fun i u t t' =>
    (labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i) (ct.cornerPos ms.s x M u t t' i)
        (t i) *
      (labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
        (ct.cornerPos ms.s x M u t t' i) (t' i) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Fin N → ℕ → ℕ → ℤ, D = fun (i : Fin N) (a b : ℕ) => if ω i then (a : ℤ) - (b : ℤ) else 0 :=
    ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (Fin ct.H → ℤ) → ℝ, ψ = fun v =>
    if E ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * v h) then 0 else 1 := ⟨_, rfl⟩
  obtain ⟨Gs, hGs⟩ : ∃ Gs : Fin N → ℕ, Gs = fun i => ct.G (ms.s.band i) := ⟨_, rfl⟩
  have hdl0 : ∀ (ι : Fin q → Bool) (hb : Fin ct.H) (M p : ℕ) (c : ℤ) (t : ℕ),
      0 ≤ (labCtx ct m ρ ι).dlaw hb M p c t :=
    fun ι hb M p c t => Ctx.dlaw_nonneg (labCtx ct m ρ ι) hb M p c t
  have hdw0 : ∀ (ι : Fin q → Bool) (hb : Fin ct.H) (M p : ℕ) (c : ℤ) (t : ℕ),
      0 ≤ (labCtx ct m ρ ι).dwt hb M p c t :=
    fun ι hb M p c t => Finset.prod_nonneg fun _ _ => le_max_left _ _
  have hdl1 : ∀ (ι : Fin q → Bool) (hb : Fin ct.H) (M p : ℕ) (c : ℤ),
      ∑ t ∈ Finset.range (ct.G hb), (labCtx ct m ρ ι).dlaw hb M p c t ≤ 1 := by
    intro ι hb M p c
    unfold Ctx.dlaw
    rw [← Finset.sum_div]
    exact div_le_one_of_le₀ le_rfl (Finset.sum_nonneg fun _ _ => hdw0 _ _ _ _ _ _)
  have habs := claim_eq9_undo_abs ms.s.band (fun h : Fin ct.H => ct.R h) Gs F
    (fun i u t t' => by rw [hF]; exact mul_nonneg (hdl0 _ _ _ _ _ _) (hdl0 _ _ _ _ _ _))
    (by
      intro j u h a t t' hjh
      have hc : ct.cornerPos ms.s x M (Function.update u h a) t t' j = ct.cornerPos ms.s x M u t t' j := by
        unfold Ctx.cornerPos
        congr 2
        refine Finset.sum_congr rfl fun h' _ => ?_
        by_cases hlt : h' < ms.s.band j
        · have : h' ≠ h := fun e => by subst e; exact absurd hjh (not_le.2 hlt)
          simp [hlt, Function.update_of_ne this]
        · simp [hlt]
      simp only [hF, hc])
    (by
      intro i u t t' t2 t2' h
      have hc : ct.cornerPos ms.s x M u t t' i = ct.cornerPos ms.s x M u t2 t2' i := by
        unfold Ctx.cornerPos
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : ms.s.corner i j = true
        · have hlt := (hs i).2.2.2.2 j hj
          have := h j (Or.inl (by exact_mod_cast hlt))
          simp [hj, this.1, this.2]
        · simp [hj]
      simp only [hF]
      rw [hc, (h i (Or.inr rfl)).1, (h i (Or.inr rfl)).2])
    (by
      intro i u t t'
      have hc : ∀ a b, ct.cornerPos ms.s x M u (Function.update t i a) (Function.update t' i b) i
          = ct.cornerPos ms.s x M u t t' i := by
        intro a b
        unfold Ctx.cornerPos
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hji : j = i
        · subst hji
          have : ms.s.corner j j = false := by
            by_contra hh
            have := (hs j).2.2.2.2 j (by simpa using hh)
            exact lt_irrefl _ this
          simp [this]
        · simp [Function.update_of_ne hji]
      simp only [hF, hc, Function.update_self, hGs]
      rw [← Finset.sum_mul_sum]
      exact mul_le_one₀ (hdl1 _ _ _ _ _) (Finset.sum_nonneg fun _ _ => hdl0 _ _ _ _ _ _)
        (hdl1 _ _ _ _ _))
    D
    (by
      intro i a b ha hb
      simp only [hD]
      split_ifs
      · push_cast
        rw [abs_le]
        have : (a : ℝ) < Gs i := by exact_mod_cast ha
        have : (b : ℝ) < Gs i := by exact_mod_cast hb
        constructor <;> nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a), (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
      · simp)
    ψ (fun v => by simp only [hψ]; split_ifs <;> norm_num)
    (fun v => by simp only [hψ]; split_ifs <;> norm_num) Finset.univ
  have hbox : claim_eq9_box Gs Finset.univ = ct.tbox ms.s := by
    unfold claim_eq9_box Ctx.tbox
    simp [hGs]
  rw [hbox] at habs
  have hzc : ∀ u t t', ct.zc ms.s x M u t t' ω = (x : ℤ) + ∑ h : Fin ct.H, ct.q h M *
      ((u h : ℤ) + ∑ i ∈ Finset.univ, if ms.s.band i = h then D i (t i) (t' i) else 0) := by
    intro u t t'
    have key : (∑ i : Fin N, if ω i then ct.q (ms.s.band i) M * ((t i : ℤ) - t' i) else 0) =
        ∑ h : Fin ct.H, ct.q h M *
          ∑ i ∈ Finset.univ, (if ms.s.band i = h then D i (t i) (t' i) else 0) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mul_ite, mul_zero]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, if_true, hD]
      split_ifs <;> simp
    unfold Ctx.zc
    rw [key]
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  have hjw0 : 0 ≤ jwP ct m ρ x M := jwP_nonneg ct m ρ _ _
  have e1 : ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
      (if E (ct.zc ms.s x M u t t' ω) then 0 else lawWP ct m ρ ms x M u t t') =
      jwP ct m ρ x M * ∑ u ∈ Fintype.piFinset (fun h : Fin ct.H => Finset.range (ct.R h)), w *
        ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, (∏ j ∈ Finset.univ, F j u t t') *
          ψ (fun h => (u h : ℤ) + ∑ i ∈ Finset.univ, if ms.s.band i = h then D i (t i) (t' i) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    rw [hzc]
    simp only [hψ, lawWP, hF, hw]
    split_ifs <;> ring
  have e2 : ∑ u ∈ ct.ubox, (if E ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) then 0
      else jwP ct m ρ x M * w) =
      jwP ct m ρ x M * ∑ u ∈ Fintype.piFinset (fun h : Fin ct.H => Finset.range (ct.R h)), w * ψ (fun h => (u h : ℤ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [hψ]
    split_ifs <;> ring
  rw [e1, e2, ← mul_add]
  rw [← hw, hGs] at habs
  exact mul_le_mul_of_nonneg_left habs hjw0

end MC

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.MC.smassP_anti
#print axioms H4P.HL.UR.DC.IntMC.MC.undoP
