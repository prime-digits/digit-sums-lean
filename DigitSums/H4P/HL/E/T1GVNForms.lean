import DigitSums.H4P.HL.E.T1DensGen
import DigitSums.H4P.HL.E.T1GVNPoly

/-!
# T1GVN (forms): the forms condition for `z`-coordinate systems with several slots

`T1Dens.genForms'` turns `MajorantM4` at a point (`MPt`) into `E_x E_m ∏ μ_j(x + Q_i(m)) = 1 + O(ε)`
for integer polynomials `Q_i` and a single slot `j`. Here:

* `genFormsM` : the same with a slot `j_i` for each form, and only the non-constant coefficients
  bounded (constant terms are arbitrary residues mod `N_TZ`);
* `formsZ_pt` : the version for formal `z`-coordinate polynomials `Z_i` realized at
  `W⁻¹ (Z_i(r + W v, W v) - r^{j_i})` (the realized positions of `T1GVNSys`), via the exact
  quotient `quotP` of `T1GVNPoly`: the non-constancy of `Z_i - Z_{i'}` is only needed formally.
-/

open Finset MvPolynomial
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8
open H4P.HL.E.R9f.CFZBox H4P.HL.E.T1Dens

namespace H4P.HL.E.T1GVN

theorem coeff_rename_abs_le' {σ τ : Type*} (f : σ → τ) (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ s, s ≠ 0 → |(P.coeff s : ℝ)| ≤ B)
    (s : τ →₀ ℕ) (hs : s ≠ 0) : |((rename f P).coeff s : ℝ)| ≤ B := by
  by_cases h : ∃ u : σ →₀ ℕ, Finsupp.mapDomain f u = s ∧ P.coeff u ≠ 0
  · obtain ⟨u, rfl, -⟩ := h
    rw [coeff_rename_mapDomain f hf]
    refine hB u fun hu => hs ?_
    rw [hu, Finsupp.mapDomain_zero]
  · push Not at h
    rw [coeff_rename_eq_zero f P s fun u hu => h u hu]; simpa using hB0

/-- **Generic form average, several slots** (`genForms` with a slot for each form, and only the
non-constant coefficients bounded). -/
theorem genFormsM0 {d : ℕ} {Lmax Cc : ℝ} {χ : ℝ → ℝ} {w : ℕ} {R : ℝ} {b r : ℕ} {y u : ℤ}
    {Nt : ℕ} [NeZero Nt] {Hr AC ε : ℝ} (hM : MPt d Lmax Cc χ w R b r y u Nt Hr AC ε)
    (hε : 0 ≤ ε) (hAC0 : 0 ≤ AC)
    {σ ι : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq ι]
    (Q : ι → MvPolynomial σ ℤ) (jj : ι → ℕ) (hj : ∀ i, jj i ≤ d) (t : σ → ℤ) (M : σ → ℕ)
    (T0 : Finset ι)
    (hσ1 : 1 ≤ Fintype.card σ) (hσC : (Fintype.card σ : ℝ) ≤ Cc) (hL : (#T0 : ℝ) ≤ Lmax)
    (hMb : ∀ a, Hr ≤ M a ∧ M a ≤ Nt) (hNt : Hr ≤ Nt)
    (hdeg : ∀ i ∈ T0, (Q i).totalDegree ≤ d)
    (hcoef : ∀ i ∈ T0, ∀ s, s ≠ 0 → |((Q i).coeff s : ℝ)| ≤ AC)
    (hnc : ∀ i ∈ T0, ∀ i' ∈ T0, i ≠ i' →
      ∃ a b : σ → ℤ, eval a (Q i - Q i') ≠ eval b (Q i - Q i'))
    (hrange : ∀ i ∈ T0, ∀ mv ∈ boxS t M, |((eval mv (Q i) : ℤ) : ℝ)| ≤ AC * Nt)
    (T : Finset ι) (hT : T ⊆ T0) (hTne : T.Nonempty) :
    |avg univ (fun x : ZMod Nt => avg (boxS t M) (fun mv =>
        ∏ i ∈ T, mT χ w R (bJ b r (jj i)) y u Nt (x + ((eval mv (Q i) : ℤ) : ZMod Nt)))) - 1| ≤ ε := by
  set L := #T with hLdef
  have hL1 : 1 ≤ L := hTne.card_pos
  set eT : Fin L ≃ T := T.equivFin.symm
  set m := Fintype.card σ
  set e : σ ≃ Fin m := Fintype.equivFin σ
  set P : Fin L → MvPolynomial (Fin m) ℤ := fun l => rename e (Q (eT l)) with hP
  have hmemT : ∀ l, (eT l : ι) ∈ T0 := fun l => hT (eT l).2
  have hTZ : TZForms d AC Nt (t ∘ e.symm) (M ∘ e.symm) P := by
    refine ⟨fun l => (totalDegree_rename_le _ _).trans (hdeg _ (hmemT l)),
      fun l s hs => coeff_rename_abs_le' e e.injective _ hAC0 (hcoef _ (hmemT l)) s hs,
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
  have key := hM L m hL1 (le_trans (by exact_mod_cast card_le_card hT) hL) hσ1 hσC
    (fun l => jj (eT l)) (fun _ => hj _) (t ∘ e.symm) (M ∘ e.symm) (fun a => hMb _) (Icc 1 Nt)
    ⟨1, Nt, rfl⟩ subset_rfl (by rw [hcardI]; exact hNt) P hTZ
  convert key using 2
  rw [avg_zmod_Icc]
  unfold formsAvg
  congr 1
  have hbox : boxS (t ∘ e.symm) (M ∘ e.symm) = boxM (t ∘ e.symm) (M ∘ e.symm) := rfl
  have hin : ∀ x : ℤ, avg (boxS t M) (fun mv => ∏ i ∈ T, mT χ w R (bJ b r (jj i)) y u Nt
      ((x : ZMod Nt) + ((eval mv (Q i) : ℤ) : ZMod Nt))) =
      (1 / (#(boxM (t ∘ e.symm) (M ∘ e.symm)) : ℝ)) * ∑ v ∈ boxM (t ∘ e.symm) (M ∘ e.symm),
        ∏ l, muP χ w R (bJ b r (jj (eT l))) y (u + wrapN Nt (x + eval v (P l))) := by
    intro x
    rw [avg_boxS_reindex e, hbox]
    unfold avg
    rw [one_div]
    congr 1
    refine sum_congr rfl fun v _ => ?_
    show ∏ i ∈ T, mT χ w R (bJ b r (jj i)) y u Nt (↑x + ↑((eval (v ∘ ⇑e)) (Q i))) = _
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

/-- `genFormsM0` with a dummy variable (any number of variables, including none) and with the
empty sub-product allowed. -/
theorem genFormsM {d : ℕ} {Lmax Cc : ℝ} {χ : ℝ → ℝ} {w : ℕ} {R : ℝ} {b r : ℕ} {y u : ℤ}
    {Nt : ℕ} [NeZero Nt] {Hr AC ε : ℝ} (hM : MPt d Lmax Cc χ w R b r y u Nt Hr AC ε)
    (hε : 0 ≤ ε) (hAC0 : 0 ≤ AC)
    {σ ι : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq ι]
    (Q : ι → MvPolynomial σ ℤ) (jj : ι → ℕ) (hj : ∀ i, jj i ≤ d) (t : σ → ℤ) (M : σ → ℕ)
    (T0 : Finset ι)
    (hσC : (Fintype.card σ : ℝ) + 1 ≤ Cc) (hL : (#T0 : ℝ) ≤ Lmax)
    (hMb : ∀ a, Hr ≤ M a ∧ M a ≤ Nt) (hM1 : ∀ a, 1 ≤ M a) (hNt : Hr ≤ Nt)
    (hdeg : ∀ i ∈ T0, (Q i).totalDegree ≤ d)
    (hcoef : ∀ i ∈ T0, ∀ s, s ≠ 0 → |((Q i).coeff s : ℝ)| ≤ AC)
    (hnc : ∀ i ∈ T0, ∀ i' ∈ T0, i ≠ i' →
      ∃ a b : σ → ℤ, eval a (Q i - Q i') ≠ eval b (Q i - Q i'))
    (hrange : ∀ i ∈ T0, ∀ mv ∈ boxS t M, |((eval mv (Q i) : ℤ) : ℝ)| ≤ AC * Nt)
    (T : Finset ι) (hT : T ⊆ T0) :
    |avg univ (fun x : ZMod Nt => avg (boxS t M) (fun mv =>
        ∏ i ∈ T, mT χ w R (bJ b r (jj i)) y u Nt (x + ((eval mv (Q i) : ℤ) : ZMod Nt)))) - 1| ≤ ε := by
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · simp only [prod_empty]
    rw [avg_one (boxS_nonempty t M hM1), avg_one univ_nonempty, sub_self, abs_zero]
    exact hε
  have hNt1 : 1 ≤ Nt := Nat.pos_of_ne_zero (NeZero.ne Nt)
  have key := genFormsM0 hM hε hAC0 (fun i => rename (some : σ → Option σ) (Q i)) jj hj (tO t)
    (MO Nt M) T0 (by simp) (by simpa using hσC) hL
    (by rintro (_ | a); exact ⟨hNt, le_rfl⟩; exact hMb a) hNt
    (fun i hi => (totalDegree_rename_le _ _).trans (hdeg i hi))
    (fun i hi s hs => coeff_rename_abs_le' _ (Option.some_injective σ) _ hAC0 (hcoef i hi) s hs)
    (fun i hi i' hi' hii' => by
      obtain ⟨a, b', hab⟩ := hnc i hi i' hi' hii'
      refine ⟨fun o => Option.elim o 0 a, fun o => Option.elim o 0 b', ?_⟩
      simp only [← map_sub, eval_rename]
      exact hab)
    (fun i hi mv hmv => by
      simp only [eval_rename]
      refine hrange i hi _ ?_
      rw [mem_boxS] at hmv ⊢; intro a; exact hmv (some a))
    T hT hTne
  convert key using 3
  refine avg_congr fun x _ => ?_
  rw [← avg_boxS_option t M Nt hNt1]
  simp only [eval_rename]

/-! ## Realized `z`-coordinate forms -/

/-- The realized position of a formal polynomial: `W⁻¹ (Z(realize v) - r^{slot})`. -/
noncomputable def rposZ {σ : Type*} (N W r : ℕ) (isZ : σ → Bool) (Z : MvPolynomial σ ℤ)
    (slot : ℕ) (v : σ → ℤ) : ZMod N :=
  (W : ZMod N)⁻¹ * (((eval (realize isZ W r v) Z : ℤ) : ZMod N) - (r : ZMod N) ^ slot)

/-- The integer form attached to `Z`: `Q + ê` with `ê` the residue of `W⁻¹ (Z(realize 0) - r^{slot})`. -/
noncomputable def formP {σ : Type*} (N W r : ℕ) (isZ : σ → Bool) (Z : MvPolynomial σ ℤ)
    (slot : ℕ) : MvPolynomial σ ℤ :=
  quotP isZ W r Z + C ((((W : ZMod N)⁻¹ * (((eval (realize isZ W r 0) Z : ℤ) : ZMod N) -
    (r : ZMod N) ^ slot)).val : ℕ) : ℤ)

theorem cast_eval_formP {σ : Type*} (N W r : ℕ) [NeZero N] (hW : 1 ≤ W)
    (hWu : (W : ZMod N) * (W : ZMod N)⁻¹ = 1) (isZ : σ → Bool) (Z : MvPolynomial σ ℤ)
    (slot : ℕ) (v : σ → ℤ) :
    ((eval v (formP N W r isZ Z slot) : ℤ) : ZMod N) = rposZ N W r isZ Z slot v := by
  obtain ⟨K, N0, -, hZ⟩ := sigP_coeff isZ Z
  have hq := eval_quotP isZ W r Z (hZ W r).1 v
  unfold formP rposZ
  rw [eval_add, eval_C]
  push_cast
  rw [ZMod.natCast_zmod_val]
  have hq' : ((W : ℤ) : ZMod N) * ((eval v (quotP isZ W r Z) : ℤ) : ZMod N) =
      ((eval (realize isZ W r v) Z : ℤ) : ZMod N) - ((eval (realize isZ W r 0) Z : ℤ) : ZMod N) := by
    rw [← Int.cast_mul, hq]; push_cast; ring
  push_cast at hq'
  have hinv : (W : ZMod N)⁻¹ * (W : ZMod N) = 1 := by rw [mul_comm]; exact hWu
  calc ((eval v (quotP isZ W r Z) : ℤ) : ZMod N) +
        (W : ZMod N)⁻¹ * (((eval (realize isZ W r 0) Z : ℤ) : ZMod N) - (r : ZMod N) ^ slot)
      = (W : ZMod N)⁻¹ * ((W : ZMod N) * ((eval v (quotP isZ W r Z) : ℤ) : ZMod N)) +
        (W : ZMod N)⁻¹ * (((eval (realize isZ W r 0) Z : ℤ) : ZMod N) - (r : ZMod N) ^ slot) := by
        rw [← mul_assoc, hinv, one_mul]
    _ = _ := by rw [hq']; ring

/-- **The forms condition for realized `z`-coordinate systems.** -/
theorem formsZ_pt {d : ℕ} {Lmax Cc : ℝ} {χ : ℝ → ℝ} {w : ℕ} {R : ℝ} {b r : ℕ} {y u : ℤ}
    {Nt : ℕ} [NeZero Nt] {Hr AC ε : ℝ} (hM : MPt d Lmax Cc χ w R b r y u Nt Hr AC ε)
    (hε : 0 ≤ ε) (hAC2 : 2 ≤ AC) (W : ℕ) (hW : 1 ≤ W)
    (hWu : (W : ZMod Nt) * (W : ZMod Nt)⁻¹ = 1)
    {σ ι : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq ι] (isZ : σ → Bool)
    (Z : ι → MvPolynomial σ ℤ) (jj : ι → ℕ) (hj : ∀ i, jj i ≤ d) (t : σ → ℤ) (M : σ → ℕ)
    (T0 : Finset ι)
    (hσC : (Fintype.card σ : ℝ) + 1 ≤ Cc) (hL : (#T0 : ℝ) ≤ Lmax)
    (hMb : ∀ a, Hr ≤ M a ∧ M a ≤ Nt) (hM1 : ∀ a, 1 ≤ M a) (hNt : Hr ≤ Nt)
    (hdeg : ∀ i ∈ T0, (Z i).totalDegree ≤ d)
    (hcoef : ∀ i ∈ T0, ∀ s, |((sigP isZ W r (Z i)).coeff s : ℝ)| ≤ AC)
    (hnc : ∀ i ∈ T0, ∀ i' ∈ T0, i ≠ i' →
      ∃ a b : σ → ℤ, eval a (Z i - Z i') ≠ eval b (Z i - Z i'))
    (hrange : ∀ i ∈ T0, ∀ mv, (mv ∈ boxS t M ∨ mv = 0) →
      |((eval (realize isZ W r mv) (Z i) : ℤ) : ℝ)| ≤ AC * Nt / 4)
    (T : Finset ι) (hT : T ⊆ T0) :
    |avg univ (fun x : ZMod Nt => avg (boxS t M) (fun mv =>
        ∏ i ∈ T, mT χ w R (bJ b r (jj i)) y u Nt (x + rposZ Nt W r isZ (Z i) (jj i) mv))) - 1| ≤
      ε := by
  have hAC0 : 0 ≤ AC := by linarith
  have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have key := genFormsM hM hε hAC0 (fun i => formP Nt W r isZ (Z i) (jj i)) jj hj t M T0 hσC hL
    hMb hM1 hNt
    (fun i hi => (totalDegree_add _ _).trans (max_le ((totalDegree_quotP_le _ _ _ _).trans
      (hdeg i hi)) (by rw [totalDegree_C]; omega)))
    (fun i hi s hs => by
      unfold formP
      rw [coeffAdd, coeff_C, if_neg (Ne.symm hs), add_zero]
      exact (abs_coeff_quotP_le isZ W r hW _ s).trans (hcoef i hi s))
    (fun i hi i' hi' hii' => by
      obtain ⟨K, N0, -, hZ⟩ := sigP_coeff isZ (Z i - Z i')
      obtain ⟨v, v', hvv⟩ := quotP_nonconst isZ W r hW (Z i - Z i') (hZ W r).1 (hnc i hi i' hi' hii')
      refine ⟨v, v', fun h => hvv ?_⟩
      -- `formP` differences differ from `quotP` of the difference by a constant
      obtain ⟨K1, N1, -, h1⟩ := sigP_coeff isZ (Z i)
      obtain ⟨K2, N2, -, h2⟩ := sigP_coeff isZ (Z i')
      have e1 := eval_quotP isZ W r (Z i) (h1 W r).1
      have e2 := eval_quotP isZ W r (Z i') (h2 W r).1
      have e3 := eval_quotP isZ W r (Z i - Z i') (hZ W r).1
      have hW0 : (W : ℤ) ≠ 0 := by exact_mod_cast (show W ≠ 0 by omega)
      unfold formP at h
      simp only [map_sub, eval_add, eval_C] at h
      apply mul_left_cancel₀ hW0
      have a1 := e3 v; have a2 := e3 v'
      have b1 := e1 v; have b2 := e1 v'; have c1 := e2 v; have c2 := e2 v'
      simp only [map_sub] at a1 a2
      nlinarith [a1, a2, b1, b2, c1, c2, h])
    (fun i hi mv hmv => by
      obtain ⟨K1, N1, -, h1⟩ := sigP_coeff isZ (Z i)
      have e1 := eval_quotP isZ W r (Z i) (h1 W r).1 mv
      have r1 := hrange i hi mv (Or.inl hmv)
      have r0 := hrange i hi 0 (Or.inr rfl)
      unfold formP
      rw [eval_add, eval_C]
      have hval : ((((W : ZMod Nt)⁻¹ * (((eval (realize isZ W r 0) (Z i) : ℤ) : ZMod Nt) -
          (r : ZMod Nt) ^ jj i)).val : ℕ) : ℝ) ≤ Nt :=
        by exact_mod_cast (ZMod.val_lt _).le
      have hq : |((eval mv (quotP isZ W r (Z i)) : ℤ) : ℝ)| ≤ AC * Nt / 2 := by
        have e1' : (W : ℝ) * ((eval mv (quotP isZ W r (Z i)) : ℤ) : ℝ) =
            ((eval (realize isZ W r mv) (Z i) : ℤ) : ℝ) -
              ((eval (realize isZ W r 0) (Z i) : ℤ) : ℝ) := by exact_mod_cast e1
        have hab : |(W : ℝ) * ((eval mv (quotP isZ W r (Z i)) : ℤ) : ℝ)| ≤ AC * Nt / 2 := by
          rw [e1']; refine (abs_sub _ _).trans ?_; linarith
        rw [abs_mul, abs_of_pos (by linarith)] at hab
        calc |((eval mv (quotP isZ W r (Z i)) : ℤ) : ℝ)|
            ≤ (W : ℝ) * |((eval mv (quotP isZ W r (Z i)) : ℤ) : ℝ)| := by
              nlinarith [abs_nonneg ((eval mv (quotP isZ W r (Z i)) : ℤ) : ℝ)]
          _ ≤ _ := hab
      have hNt0 : (0 : ℝ) ≤ Nt := Nat.cast_nonneg _
      push_cast
      set q : ℝ := ((eval mv (quotP isZ W r (Z i)) : ℤ) : ℝ)
      set e : ℝ := ((((W : ZMod Nt)⁻¹ * (((eval (realize isZ W r 0) (Z i) : ℤ) : ZMod Nt) -
          (r : ZMod Nt) ^ jj i)).val : ℕ) : ℝ)
      have he0 : 0 ≤ e := Nat.cast_nonneg _
      calc |q + e| ≤ |q| + |e| := abs_add_le _ _
        _ = |q| + e := by rw [abs_of_nonneg he0]
        _ ≤ AC * Nt / 2 + Nt := add_le_add hq hval
        _ ≤ AC * Nt := by nlinarith)
    T hT
  convert key using 4
  funext x
  refine avg_congr fun mv _ => prod_congr rfl fun i _ => ?_
  rw [cast_eval_formP Nt W r hW hWu]

end H4P.HL.E.T1GVN

#print axioms H4P.HL.E.T1GVN.formsZ_pt
