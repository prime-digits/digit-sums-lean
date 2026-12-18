import DigitSums.H4P.HL.E.R9_Defs

/-!
# Node R9 (Duet E seat r9): the two-form system `x + e + q t_i` and `lem:majorant-m4`

Paper: H4 v7.3 (`duetE-work/T2/h4v73.tex`), `lem:majorant-m4` (statement l.294–303, the forms
condition, case (b)), used in the proof of `lem:transfer-T1` at Step 5 (l.347, "forms
`x + qt, x + qt'`") and Step 6 (l.349, the strip).

This file is self-contained over Duet D's `R8_Majorant` (which defines `MajorantM4`, `formsAvg`,
`TZForms`, `wrapN`, `boxM`): it does not import the R8 seat's E files (they are being edited
concurrently). The lemmas `avgL_sq_le_r9`, `piece_le_r9` follow the R8 seat's draft
`E/R8_Strip.lean` (`avgL_sq_le`, `piece_le`), restated here.

* `P2r9 q e` : the system `P_i(t) = e + q t_i`, `i ∈ {0, 1}`, on `ℤ²`.
* `tzForms_P2r9` : it satisfies `TZForms d AC Ntz` on the box `[1, L]²` whenever `d ≥ 1`,
  `1 ≤ q ≤ AC`, `1 ≤ AC` and `|e| + qL ≤ N_TZ`.
* `piece_le_r9` : `∑_{x∈I} |E_{t∈[L]} g(x+e+qt)|² ≤ C² #I · formsAvg(I, [1,L]², P2r9 q e)` for
  `|g| ≤ C μ(u + (· mod N_TZ))`.
* `formsAvg_le_two` : the instance of `MajorantM4` (`ε = 1`) for this system.
-/

open Finset Filter Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8

namespace H4P.HL.E.R9

/-- `wrapN` is the identity on `[1, N] ⊆ [1, N_TZ]`. -/
theorem wrapN_of_mem_r9 {N Ntz : ℕ} (hN : N ≤ Ntz) {n : ℤ} (hn : 1 ≤ n ∧ n ≤ (N : ℤ)) :
    wrapN Ntz n = n := by
  unfold wrapN
  have h1 : 0 ≤ n - 1 := by linarith [hn.1]
  have h2 : n - 1 < (Ntz : ℤ) := by
    have : (N : ℤ) ≤ Ntz := by exact_mod_cast hN
    linarith [hn.2]
  rw [Int.emod_eq_of_lt h1 h2]; ring

/-- `P_i(t) = e + q t_i`, `i ∈ {0,1}`. -/
noncomputable def P2r9 (q : ℕ) (e : ℤ) : Fin 2 → MvPolynomial (Fin 2) ℤ :=
  fun i => MvPolynomial.C e + MvPolynomial.C (q : ℤ) * MvPolynomial.X i

theorem eval_P2r9 (q : ℕ) (e : ℤ) (tt : Fin 2 → ℤ) (i : Fin 2) :
    MvPolynomial.eval tt (P2r9 q e i) = e + (q : ℤ) * tt i := by
  simp [P2r9]

theorem card_box2_r9 (L : ℕ) : #(boxM (fun _ : Fin 2 => (0 : ℤ)) (fun _ => L)) = L ^ 2 := by
  simp [boxM, Fintype.card_piFinset, Int.card_Icc, sq]

/-- **The two-form system is admissible for `MajorantM4`.** -/
theorem tzForms_P2r9 (d : ℕ) (hd : 1 ≤ d) (q L : ℕ) (hq : 1 ≤ q) (e : ℤ) (AC : ℝ) (Ntz : ℕ)
    (hqA : (q : ℝ) ≤ AC) (hA1 : 1 ≤ AC) (hrange : |e| + ((q * L : ℕ) : ℤ) ≤ (Ntz : ℤ)) :
    TZForms d AC Ntz (fun _ : Fin 2 => (0 : ℤ)) (fun _ => L) (P2r9 q e) := by
  refine { deg := ?_, coeff := ?_, nonconst := ?_, range := ?_ }
  · intro i
    unfold P2r9
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_C]; omega
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]; omega
  · intro i s hs
    have hcs : (P2r9 q e i).coeff s = if Finsupp.single i 1 = s then (q : ℤ) else 0 := by
      unfold P2r9
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_of_ne_zero hs, zero_add,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      split_ifs <;> simp
    rw [hcs]
    split_ifs
    · rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]; exact hqA
    · rw [Int.cast_zero, abs_zero]; linarith
  · intro i i' hii'
    have hs1 : Finsupp.single i 1 ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
    refine ⟨Finsupp.single i 1, hs1, ?_⟩
    unfold P2r9
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_add, MvPolynomial.coeff_add,
      MvPolynomial.coeff_C_of_ne_zero hs1, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_same,
      MvPolynomial.coeff_X,
      if_neg (fun h => hii' ((Finsupp.single_left_inj one_ne_zero).mp h).symm)]
    simp only [zero_add, mul_one, mul_zero, sub_zero]
    exact_mod_cast (show q ≠ 0 by omega)
  · intro i tt htt
    have hm := (Fintype.mem_piFinset.mp htt) i
    rw [mem_Icc] at hm
    have h1 : 1 ≤ tt i := by simpa using hm.1
    have h2 : tt i ≤ (L : ℤ) := by simpa using hm.2
    rw [eval_P2r9]
    have hqt0 : 0 ≤ (q : ℤ) * tt i := mul_nonneg (by positivity) (by omega)
    have hqL : (q : ℤ) * tt i ≤ ((q * L : ℕ) : ℤ) := by
      push_cast; exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have habs : |e + (q : ℤ) * tt i| ≤ (Ntz : ℤ) := by
      have := abs_add_le e ((q : ℤ) * tt i)
      rw [abs_of_nonneg hqt0] at this
      linarith
    have hR : |((e + (q : ℤ) * tt i : ℤ) : ℝ)| ≤ (Ntz : ℝ) := by
      rw [← Int.cast_abs]; exact_mod_cast habs
    have hN0 : (0 : ℝ) ≤ Ntz := Nat.cast_nonneg _
    calc |((e + (q : ℤ) * tt i : ℤ) : ℝ)| ≤ (Ntz : ℝ) := hR
      _ = 1 * Ntz := (one_mul _).symm
      _ ≤ AC * Ntz := mul_le_mul_of_nonneg_right hA1 hN0

/-- `|E_{t∈[L]} g(x+qt)|² ≤ C² E_{t,t'∈[L]} μ(x+qt) μ(x+qt')`, over the box `[1,L]²`. -/
theorem avgL_sq_le_r9 (g μ : ℤ → ℝ) (Cp : ℝ) (hCp : 0 ≤ Cp) (hμ : ∀ n, 0 ≤ μ n)
    (hg : ∀ n, |g n| ≤ Cp * μ n) (q L : ℕ) (x : ℤ) :
    avgL q L g x ^ 2 ≤ Cp ^ 2 * ((1 / (L : ℝ)) ^ 2 *
      ∑ tt ∈ boxM (fun _ : Fin 2 => (0 : ℤ)) (fun _ => L), ∏ i, μ (x + (q : ℤ) * tt i)) := by
  set S : ℝ := ∑ t ∈ Icc 1 L, μ (x + (q : ℤ) * t)
  have hS0 : 0 ≤ S := sum_nonneg fun t _ => hμ _
  have hL0 : (0 : ℝ) ≤ 1 / (L : ℝ) := by positivity
  have habs : |avgL q L g x| ≤ 1 / (L : ℝ) * (Cp * S) := by
    unfold avgL
    rw [abs_mul, abs_of_nonneg hL0]
    refine mul_le_mul_of_nonneg_left ?_ hL0
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun t _ => hg _
  have hconv : S = ∑ s ∈ Icc ((0 : ℤ) + 1) (0 + (L : ℤ)), μ (x + (q : ℤ) * s) := by
    refine Finset.sum_nbij' (fun t => (t : ℤ)) (fun s => s.toNat) ?_ ?_ ?_ ?_ ?_
    · intro t ht; rw [mem_Icc] at ht ⊢; omega
    · intro s hs; rw [mem_Icc] at hs ⊢; omega
    · intro t _; simp
    · intro s hs; rw [mem_Icc] at hs; exact Int.toNat_of_nonneg (by omega)
    · intro t _; rfl
  have hsq : S ^ 2 = ∑ tt ∈ boxM (fun _ : Fin 2 => (0 : ℤ)) (fun _ => L),
      ∏ i, μ (x + (q : ℤ) * tt i) := by
    rw [boxM, ← Finset.prod_univ_sum (fun _ : Fin 2 => Icc ((0 : ℤ) + 1) (0 + (L : ℤ)))
      (fun _ s => μ (x + (q : ℤ) * s)), Fin.prod_univ_two, ← hconv, sq]
  calc avgL q L g x ^ 2 = |avgL q L g x| ^ 2 := (sq_abs _).symm
    _ ≤ (1 / (L : ℝ) * (Cp * S)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = Cp ^ 2 * ((1 / (L : ℝ)) ^ 2 * S ^ 2) := by ring
    _ = _ := by rw [hsq]

/-- **One piece**: for an interval `I` and a shift `e`,
`∑_{x∈I} |E_t g(x+e+qt)|² ≤ C² #I · formsAvg(I, [1,L]², e + q t_i)`. -/
theorem piece_le_r9 (χ : ℝ → ℝ) (w : ℕ) (R : ℝ) (b r k : ℕ) (g : ℤ → ℝ) (Cp : ℝ)
    (hCp : 0 ≤ Cp) (hR : 1 ≤ R) (y u : ℤ) (Ntz : ℕ)
    (hg : ∀ n, |g n| ≤ Cp * muP χ w R (bJ b r k) y (u + wrapN Ntz n)) (q L : ℕ) (hL : 1 ≤ L)
    (e : ℤ) (I : Finset ℤ) (hI : 0 < #I) :
    ∑ x ∈ I, avgL q L g (x + e) ^ 2 ≤ Cp ^ 2 * #I *
      formsAvg χ w R b r y u Ntz I (fun _ => 0) (fun _ => L) (P2r9 q e) (fun _ => k) := by
  set μ : ℤ → ℝ := fun n => muP χ w R (bJ b r k) y (u + wrapN Ntz n)
  have hμ : ∀ n, 0 ≤ μ n := fun n => by
    have := muP_ge χ w R hR (bJ b r k) y (u + wrapN Ntz n); simp only [μ]; linarith
  have hI' : (#I : ℝ) ≠ 0 := by exact_mod_cast hI.ne'
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  calc ∑ x ∈ I, avgL q L g (x + e) ^ 2
      ≤ ∑ x ∈ I, Cp ^ 2 * ((1 / (L : ℝ)) ^ 2 *
          ∑ tt ∈ boxM (fun _ : Fin 2 => (0 : ℤ)) (fun _ => L), ∏ i, μ (x + e + (q : ℤ) * tt i)) :=
        sum_le_sum fun x _ => avgL_sq_le_r9 g μ Cp hCp hμ hg q L (x + e)
    _ = _ := by
        unfold formsAvg
        rw [card_box2_r9]
        simp only [eval_P2r9, ← mul_sum]
        have hassoc : ∀ x : ℤ, ∀ tt : Fin 2 → ℤ, ∏ i, μ (x + e + (q : ℤ) * tt i) =
            ∏ i, muP χ w R (bJ b r k) y (u + wrapN Ntz (x + (e + (q : ℤ) * tt i))) := by
          intro x tt; refine Fintype.prod_congr _ _ fun i => ?_; simp only [μ, add_assoc]
        simp only [hassoc]
        push_cast
        field_simp

/-- **The `MajorantM4` instance used by R9 (`ε = 1`, `L = m = 2`)**: at a point `X` where
`MajorantM4`'s conclusion holds with `ε = 1`, for every admissible two-form datum the form
average is `≤ 2`. -/
theorem formsAvg_le_two {d : ℕ} {Lmax Cc κ : ℝ} {χ : ℝ → ℝ} {w : ℝ → ℕ} (hd : 1 ≤ d)
    (hL2 : 2 ≤ Lmax) (hC2 : 2 ≤ Cc) {X : ℝ} {H b r : ℕ}
    (hMX : ∀ y ∈ yWin (Xp (w X) X) \ H4P.HL.D.R15.Ew (w X) X, ∀ u ∈ uWin (Xp (w X) X) (Ns d (w X) H),
      ∀ Ntz : ℕ, Ntz.Prime → 8 * Ns d (w X) H ≤ Ntz → Ntz ≤ 16 * Ns d (w X) H →
      ∀ L m : ℕ, 1 ≤ L → (L : ℝ) ≤ Lmax → 1 ≤ m → (m : ℝ) ≤ Cc →
      ∀ (jj : Fin L → ℕ), (∀ i, jj i ≤ d) →
      ∀ (t : Fin m → ℤ) (M : Fin m → ℕ),
        (∀ a, (2 * (Hp (w X) H : ℝ)) ^ (1 / 2 : ℝ) ≤ M a ∧ M a ≤ Ntz) →
      ∀ (I : Finset ℤ), (∃ a₁ a₂ : ℤ, I = Icc a₁ a₂) → I ⊆ Icc 1 (Ntz : ℤ) →
        (2 * (Hp (w X) H : ℝ)) ^ (1 / 2 : ℝ) ≤ (#I : ℝ) →
      ∀ P : Fin L → MvPolynomial (Fin m) ℤ,
        TZForms d (Apar κ (w X) ^ Cc) Ntz t M P →
          |formsAvg χ (w X) (Rpar κ (w X) H) b r y u Ntz I t M P jj - 1| ≤ 1)
    {y u : ℤ} (hy : y ∈ yWin (Xp (w X) X) \ H4P.HL.D.R15.Ew (w X) X)
    (hu : u ∈ uWin (Xp (w X) X) (Ns d (w X) H)) {Ntz : ℕ} (hp : Ntz.Prime)
    (hp1 : 8 * Ns d (w X) H ≤ Ntz) (hp2 : Ntz ≤ 16 * Ns d (w X) H) {k : ℕ} (hkd : k ≤ d)
    {q L : ℕ} (hq : 1 ≤ q) (hqA : (q : ℝ) ≤ Apar κ (w X) ^ Cc) (hA1 : 1 ≤ Apar κ (w X) ^ Cc)
    (hLs : (2 * (Hp (w X) H : ℝ)) ^ (1 / 2 : ℝ) ≤ L) (hLN : L ≤ Ntz) (e : ℤ)
    (hrange : |e| + ((q * L : ℕ) : ℤ) ≤ (Ntz : ℤ)) (I : Finset ℤ)
    (hIcc : ∃ a₁ a₂ : ℤ, I = Icc a₁ a₂) (hIsub : I ⊆ Icc 1 (Ntz : ℤ))
    (hIs : (2 * (Hp (w X) H : ℝ)) ^ (1 / 2 : ℝ) ≤ (#I : ℝ)) :
    formsAvg χ (w X) (Rpar κ (w X) H) b r y u Ntz I (fun _ => 0) (fun _ => L) (P2r9 q e)
      (fun _ => k) ≤ 2 := by
  have h := hMX y hy u hu Ntz hp hp1 hp2 2 2 (by norm_num) (by exact_mod_cast hL2) (by norm_num)
    (by exact_mod_cast hC2) (fun _ => k) (fun _ => hkd) (fun _ => 0) (fun _ => L)
    (fun _ => ⟨hLs, hLN⟩) I hIcc hIsub hIs (P2r9 q e)
    (tzForms_P2r9 d hd q L hq e _ Ntz hqA hA1 hrange)
  have := (abs_le.mp h).2
  linarith

end H4P.HL.E.R9
