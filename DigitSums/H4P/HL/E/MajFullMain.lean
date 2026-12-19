import DigitSums.H4P.HL.E.MajFullLocalA
import DigitSums.H4P.HL.E.PSharpMinor

/-!
# `lem:majorant-m4` (Paper 4 v7.6, l.294–314), PROVED as frozen

`majorantM4Full` proves `MajFullDefs.MajorantM4Full d η L_max C κ χ w` (all parts of the frozen
v7.6 statement) under exactly the lemma's hypotheses: `d ≥ 2`, `η ∈ (0, 1/d]`, `L_max ≥ 1`,
`C ≥ 1`, `κ ∈ (0, (32 L_max)^{-1}]`, `χ` admissible, `w → ∞`, `W ≤ (log log X)^{1/100}`.
No Input (published result) is used.

Sources of the parts:
* `|E_w^cont| ≪ w^{-1/2} X'`: C3's `card_EwCont_le_mul`;
* `W(u+n) + b_j ≠ 0`, `ν ≥ 0`: admissibility (`R8c.bJ_coprime`) and D's `nuW_nonneg`;
* domination with `C ≍ (κη)^{-2}`: seat r8's `R8b.r8Dom_of` (constant `4 max(B/χ(0)², 1)²`,
  `B = 4/(κη)`), with the two-sided bound proved here;
* case (b) mod `N_TZ`: seat r8c's `R8c.majorantM4`; its `ν`-products: the chain
  `SieveReductionAll → SieveReduction`, `LocalFactors`, `GYMainTerm`, `ParamFacts` (all proved by
  seats r8/r8c) assembled by `R8.nuForms_of`;
* case (a): the general-forms sieve reduction `MajFull.sieveReductionAllG_of` (seat r8c's proof,
  generalised), the local factors `MajFull.localFactorsA_of` (new), seat r8c's `gyMainTerm`,
  seat r8's `paramFacts_of`;
* the variants without wraparound: `wrapN N n = n` for `n ∈ [1, N]`.

`W ≤ (log log X)^{1/100}` gives the two growth conditions the earlier seats assumed,
`W ≤ log X` and `w ≤ (log log X)/2` (`hwll_of`, via Bertrand: `w ≤ 3W`).
-/

open Finset Filter Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8 H4P.HL.E.R8

namespace H4P.HL.E.MajFull

/-! ## Growth conditions from `W ≤ (log log X)^{1/100}` -/

theorem hWlog_of {w : ℝ → ℕ} (hW : H4P.HL.E.PSharp.WSmall w) :
    ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X := by
  filter_upwards [H4P.HL.E.PSharp.ev_Wpow_le_log hW 1] with X hX
  simpa using hX

/-- `w ≤ 3 · w#` (Bertrand). -/
theorem le_three_primorial (w : ℕ) : w ≤ 3 * primorial w := by
  have hW1 : 1 ≤ primorial w := HL2a.primorial_pos w
  rcases Nat.lt_or_ge w 2 with h | h
  · omega
  · obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (w / 2) (by omega)
    have hpw : p ≤ w := by omega
    have : p ≤ primorial w := Nat.le_of_dvd (HL2a.primorial_pos w)
      (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hp⟩))
    omega

theorem hwll_of {w : ℝ → ℕ} (hW : H4P.HL.E.PSharp.WSmall w) :
    ∀ᶠ X : ℝ in atTop, (w X : ℝ) ≤ Real.log (Real.log X) / 2 := by
  filter_upwards [hW, (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 36]
    with X hWX hy
  simp only [Function.comp] at hy
  set y := Real.log (Real.log X) with hydef
  have hy0 : 0 < y := by linarith
  have h3 : (w X : ℝ) ≤ 3 * (primorial (w X) : ℝ) := by exact_mod_cast le_three_primorial (w X)
  -- `y^{1/100} · y^{1/2} ≤ y` and `y^{1/2} ≥ 6`
  have hsq : (6 : ℝ) ≤ y ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow, show (6 : ℝ) = Real.sqrt 36 by
      rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hy
  have hprod : y ^ ((1 : ℝ) / 100) * y ^ ((1 : ℝ) / 2) ≤ y := by
    rw [← Real.rpow_add hy0]
    calc y ^ ((1 : ℝ) / 100 + 1 / 2) ≤ y ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = y := Real.rpow_one y
  have hp0 : 0 ≤ y ^ ((1 : ℝ) / 100) := Real.rpow_nonneg hy0.le _
  have : 6 * y ^ ((1 : ℝ) / 100) ≤ y := by
    calc 6 * y ^ ((1 : ℝ) / 100) ≤ y ^ ((1 : ℝ) / 2) * y ^ ((1 : ℝ) / 100) :=
          mul_le_mul_of_nonneg_right hsq hp0
      _ ≤ y := by rw [mul_comm]; exact hprod
  linarith

/-! ## Elementary identities -/

theorem wrapN_id (N : ℕ) (n : ℤ) (h1 : 1 ≤ n) (h2 : n ≤ N) : wrapN N n = n := by
  unfold wrapN
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  ring

/-- The `μ`-product is an average of `ν`-products (D's `prod_muP_eq` for arbitrary arguments). -/
theorem prod_muP_eq_gen {L : ℕ} (χ : ℝ → ℝ) (w : ℕ) (R : ℝ) (b r : ℕ) (y u : ℤ)
    (jj : Fin L → ℕ) (v : Fin L → ℤ) :
    ∏ i, muP χ w R (bJ b r (jj i)) y (u + v i) =
      (1 / 4 : ℝ) ^ L * ∑ S ∈ (univ : Finset (Fin L × Bool)).powerset,
        ∏ a ∈ S, nuW χ w R (bJ b r (jj a.1)) (u + v a.1 + (if a.2 then y else 0)) := by
  classical
  have h1 : ∀ i : Fin L, muP χ w R (bJ b r (jj i)) y (u + v i) =
      (1 / 4 : ℝ) * ∏ s : Bool,
        (1 + nuW χ w R (bJ b r (jj i)) (u + v i + (if s then y else 0))) := by
    intro i
    rw [Fintype.prod_bool]
    simp only [muP, if_true, Bool.false_eq_true, if_false, add_zero]
    ring
  rw [Finset.prod_congr rfl (fun i _ => h1 i), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin,
    ← Fintype.prod_prod_type (f := fun a : Fin L × Bool =>
      1 + nuW χ w R (bJ b r (jj a.1)) (u + v a.1 + (if a.2 then y else 0))),
    Finset.prod_one_add]

theorem formsAvgA_eq {L m : ℕ} (χ : ℝ → ℝ) (w : ℕ) (R : ℝ) (b r : ℕ) (y u : ℤ) (Ntz : ℕ)
    (I : Finset ℤ) (t : Fin m → ℤ) (M : Fin m → ℕ) (α : Fin L → Fin (m + 1) → ℤ)
    (γ : Fin L → ℤ) (jj : Fin L → ℕ) :
    formsAvgA χ w R b r y u Ntz I t M α γ jj =
      (1 / 4 : ℝ) ^ L * ∑ S ∈ (univ : Finset (Fin L × Bool)).powerset,
        nuAvgG χ w R b r y u Ntz I t M (affG α γ) jj S := by
  classical
  unfold formsAvgA nuAvgG
  simp only [prod_muP_eq_gen, nuAtG, GzG_affG]
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun mv _ => Finset.sum_congr rfl fun S _ => ?_
  ring

theorem abs_formsAvgA_sub_one_le {L m : ℕ} {χ : ℝ → ℝ} {w : ℕ} {R : ℝ} {b r : ℕ} {y u : ℤ}
    {Ntz : ℕ} {I : Finset ℤ} {t : Fin m → ℤ} {M : Fin m → ℕ} {α : Fin L → Fin (m + 1) → ℤ}
    {γ : Fin L → ℤ} {jj : Fin L → ℕ} (ε : ℝ)
    (h : ∀ S : Finset (Fin L × Bool),
      |nuAvgG χ w R b r y u Ntz I t M (affG α γ) jj S - 1| ≤ ε) :
    |formsAvgA χ w R b r y u Ntz I t M α γ jj - 1| ≤ ε := by
  classical
  rw [formsAvgA_eq]
  set PS := (univ : Finset (Fin L × Bool)).powerset with hPS
  have hcard := quarter_pow_mul_card L
  rw [← hPS] at hcard
  have e : (1 / 4 : ℝ) ^ L * ∑ S ∈ PS, nuAvgG χ w R b r y u Ntz I t M (affG α γ) jj S - 1 =
      (1 / 4 : ℝ) ^ L * ∑ S ∈ PS, (nuAvgG χ w R b r y u Ntz I t M (affG α γ) jj S - 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, mul_sub, hcard]
  have h4 : (0 : ℝ) < (1 / 4 : ℝ) ^ L := by positivity
  rw [e, abs_mul, abs_of_pos h4]
  calc (1 / 4 : ℝ) ^ L * |∑ S ∈ PS, (nuAvgG χ w R b r y u Ntz I t M (affG α γ) jj S - 1)|
      ≤ (1 / 4 : ℝ) ^ L * ∑ _S ∈ PS, ε := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => h S)
    _ = ε := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hcard, one_mul]

theorem nuProdA_eq {L m : ℕ} (χ : ℝ → ℝ) (w : ℕ) (R : ℝ) (b r : ℕ) (y u : ℤ) (Ntz : ℕ)
    (I : Finset ℤ) (t : Fin m → ℤ) (M : Fin m → ℕ) (α : Fin L → Fin (m + 1) → ℤ)
    (γ : Fin L → ℤ) (jj : Fin L → ℕ) :
    nuProdA χ w R b r y u Ntz I t M α γ jj = nuAvgG χ w R b r y u Ntz I t M (affG α γ) jj univ := by
  unfold nuProdA nuAvgG
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun mv _ => ?_
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_bool]
  simp only [nuAtG, GzG_affG, if_true, Bool.false_eq_true, if_false, add_zero]
  ring

theorem nuProdB_eq {L m : ℕ} (χ : ℝ → ℝ) (w : ℕ) (R : ℝ) (b r : ℕ) (y u : ℤ) (Ntz : ℕ)
    (I : Finset ℤ) (t : Fin m → ℤ) (M : Fin m → ℕ) (P : Fin L → MvPolynomial (Fin m) ℤ)
    (jj : Fin L → ℕ) :
    nuProdB χ w R b r y u Ntz I t M P jj = nuAvg χ w R b r y u Ntz I t M P jj univ := by
  unfold nuProdB nuAvg
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun mv _ => ?_
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_bool]
  simp only [nuAt, if_true, Bool.false_eq_true, if_false, add_zero]
  ring

/-! ## The variants without wraparound -/

theorem formsAvgANW_eq {L m : ℕ} {χ : ℝ → ℝ} {w : ℕ} {R : ℝ} {b r : ℕ} {y u : ℤ} {Ntz : ℕ}
    {I : Finset ℤ} {t : Fin m → ℤ} {M : Fin m → ℕ} {α : Fin L → Fin (m + 1) → ℤ}
    {γ : Fin L → ℤ} {jj : Fin L → ℕ} (h : InRange Ntz I t M (affVal α γ)) :
    formsAvgANW χ w R b r y u I t M α γ jj = formsAvgA χ w R b r y u Ntz I t M α γ jj := by
  unfold formsAvgANW formsAvgA
  refine congrArg ((1 / (#I : ℝ)) * (1 / (#(boxM t M) : ℝ)) * ·) ?_
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun mv hmv => ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [wrapN_id Ntz _ (h i x hx mv hmv).1 (h i x hx mv hmv).2]

theorem nuProdANW_eq {L m : ℕ} {χ : ℝ → ℝ} {w : ℕ} {R : ℝ} {b r : ℕ} {y u : ℤ} {Ntz : ℕ}
    {I : Finset ℤ} {t : Fin m → ℤ} {M : Fin m → ℕ} {α : Fin L → Fin (m + 1) → ℤ}
    {γ : Fin L → ℤ} {jj : Fin L → ℕ} (h : InRange Ntz I t M (affVal α γ)) :
    nuProdANW χ w R b r y u I t M α γ jj = nuProdA χ w R b r y u Ntz I t M α γ jj := by
  unfold nuProdANW nuProdA
  refine congrArg ((1 / (#I : ℝ)) * (1 / (#(boxM t M) : ℝ)) * ·) ?_
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun mv hmv => ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [wrapN_id Ntz _ (h i x hx mv hmv).1 (h i x hx mv hmv).2]

theorem tzVal_cons {L m : ℕ} (P : Fin L → MvPolynomial (Fin m) ℤ) (i : Fin L) (x : ℤ)
    (mv : Fin m → ℤ) : tzVal P i (Fin.cons x mv) = x + MvPolynomial.eval mv (P i) := by
  simp [tzVal]

theorem formsAvgNW_eq {L m : ℕ} {χ : ℝ → ℝ} {w : ℕ} {R : ℝ} {b r : ℕ} {y u : ℤ} {Ntz : ℕ}
    {I : Finset ℤ} {t : Fin m → ℤ} {M : Fin m → ℕ} {P : Fin L → MvPolynomial (Fin m) ℤ}
    {jj : Fin L → ℕ} (h : InRange Ntz I t M (tzVal P)) :
    formsAvgNW χ w R b r y u I t M P jj = formsAvg χ w R b r y u Ntz I t M P jj := by
  unfold formsAvgNW formsAvg
  refine congrArg ((1 / (#I : ℝ)) * (1 / (#(boxM t M) : ℝ)) * ·) ?_
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun mv hmv => ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 := (h i x hx mv hmv).1
  have h2 := (h i x hx mv hmv).2
  rw [tzVal_cons] at h1 h2
  rw [wrapN_id Ntz _ h1 h2]

theorem nuProdBNW_eq {L m : ℕ} {χ : ℝ → ℝ} {w : ℕ} {R : ℝ} {b r : ℕ} {y u : ℤ} {Ntz : ℕ}
    {I : Finset ℤ} {t : Fin m → ℤ} {M : Fin m → ℕ} {P : Fin L → MvPolynomial (Fin m) ℤ}
    {jj : Fin L → ℕ} (h : InRange Ntz I t M (tzVal P)) :
    nuProdBNW χ w R b r y u I t M P jj = nuProdB χ w R b r y u Ntz I t M P jj := by
  unfold nuProdBNW nuProdB
  refine congrArg ((1 / (#I : ℝ)) * (1 / (#(boxM t M) : ℝ)) * ·) ?_
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun mv hmv => ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 := (h i x hx mv hmv).1
  have h2 := (h i x hx mv hmv).2
  rw [tzVal_cons] at h1 h2
  rw [wrapN_id Ntz _ h1 h2]

/-! ## Case (a): the `ν`-products -/

/-- The data and an affine system give the general-forms system hypotheses. -/
theorem sysOKG_of {d : ℕ} (hd : 1 ≤ d) {Lmax Cc κ : ℝ} {w : ℕ} {X : ℝ} {H : ℕ} {u : ℤ}
    {Ntz L m : ℕ} {jj : Fin L → ℕ} {t : Fin m → ℤ} {M : Fin m → ℕ} {I : Finset ℤ}
    {α : Fin L → Fin (m + 1) → ℤ} {γ : Fin L → ℤ}
    (hD : DataOK d Lmax Cc w X H u Ntz jj t M I)
    (hA : AffForms w (Apar κ w ^ Cc) Ntz I t M α γ) :
    SysOKG d Lmax Cc κ w X H u Ntz jj t M I (affG α γ) :=
  ⟨hD.hu, hD.hN, hD.hN8, hD.hN16, hD.hL1, hD.hL, hD.hm1, hD.hm, hD.hjj, hD.hM, hD.hI,
    hD.hIsub, hD.hIcard, fun i => (totalDegree_affG α γ i).trans hd,
    fun i x hx mv hmv => by rw [GzG_affG]; exact hA.range i x hx mv hmv⟩

/-- **The `ν`-product forms condition for affine systems**, every sub-product `S`. -/
theorem nuFormsA {d : ℕ} (hd : 1 ≤ d) {η Lmax Cc κ : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    (hκL : κ ≤ (32 * Lmax)⁻¹) (hCc : 0 ≤ Cc) {χ : ℝ → ℝ} (hχ : ChiAdm χ) {w : ℝ → ℕ}
    (hw : Tendsto w atTop atTop)
    (hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X)
    (hwll : ∀ᶠ X : ℝ in atTop, (w X : ℝ) ≤ Real.log (Real.log X) / 2) :
    ∀ ε : ℝ, 0 < ε → EvU d η w fun X H b r =>
      ∀ y ∈ yWin (Xp (w X) X) \ H4P.HL.D.R15.Ew (w X) X, ∀ (u : ℤ) (Ntz L m : ℕ)
        (jj : Fin L → ℕ) (t : Fin m → ℤ) (M : Fin m → ℕ) (I : Finset ℤ),
        DataOK d Lmax Cc (w X) X H u Ntz jj t M I →
        ∀ (α : Fin L → Fin (m + 1) → ℤ) (γ : Fin L → ℤ),
          AffForms (w X) (Apar κ (w X) ^ Cc) Ntz I t M α γ →
          ∀ S : Finset (Fin L × Bool),
            |nuAvgG χ (w X) (Rpar κ (w X) H) b r y u Ntz I t M (affG α γ) jj S - 1| ≤ ε := by
  intro ε hε
  set δ : ℝ := min (ε / 2) 1 with hδdef
  have hδ : 0 < δ := lt_min (by linarith) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδε : δ ≤ ε / 2 := min_le_left _ _
  obtain ⟨δ₀, hδ₀, w₀, R₀, hGYc⟩ := H4P.HL.E.R8c.gyMainTerm (2 * ⌈Lmax⌉₊) χ hχ 1 δ hδ
  have hSR := sieveReductionAllG_of hd hη hκ hκL hCc hχ hw hWlog
  filter_upwards [hSR (ε / 4) (by linarith), localFactorsA_of (d := d) (η := η) (Lmax := Lmax)
      hκ hCc hw δ₀ hδ₀, H4P.HL.E.R8b.paramFacts_of hd hη hκ hw hWlog hwll w₀ R₀]
    with X hSX hLX hPX
  intro H b r hv y hy u Ntz L m jj t M I hD α γ hA S
  obtain ⟨hw₀, hR₀, hll⟩ := hPX H b r hv
  have hLc : L ≤ ⌈Lmax⌉₊ := by
    have h1 : (L : ℝ) ≤ (⌈Lmax⌉₊ : ℝ) := hD.hL.trans (Nat.le_ceil Lmax)
    exact_mod_cast h1
  have hcard : Fintype.card S ≤ 2 * ⌈Lmax⌉₊ := by
    rw [Fintype.card_coe]
    calc #S ≤ Fintype.card (Fin L × Bool) := Finset.card_le_univ S
      _ = L * 2 := by simp
      _ ≤ 2 * ⌈Lmax⌉₊ := by omega
  have hG : ∀ c : Fin L → ℤ,
      |GYSum χ (Rpar κ (w X) H) (w X) (omegaSysG (w X) b r y u Ntz (affG α γ) jj c S) - 1| ≤ δ :=
    fun c => hGYc (w X) hw₀ (Rpar κ (w X) H) hR₀ hll S hcard _
      (hLX H b r hv y hy u Ntz L m jj t M I α γ hD.hL hA S c)
  have hyY : y ∈ yWin (Xp (w X) X) := (mem_sdiff.mp hy).1
  obtain ⟨hup, hlo⟩ := hSX H b r hv y hyY u Ntz L m jj t M I (affG α γ) (sysOKG_of hd hD hA) S
  have h1 := hup (1 + δ) (by linarith) fun c => by
    have := (abs_le.mp (hG c)).2; linarith
  have h2 := hlo (1 - δ) (by linarith) fun c => by
    have := (abs_le.mp (hG c)).1; linarith
  have hεδ : 0 ≤ ε / 4 * δ := by positivity
  rw [abs_le]
  constructor <;> nlinarith

/-! ## Case (b): the `ν`-products -/

theorem sysOK_of {d : ℕ} {Lmax Cc κ : ℝ} {w : ℕ} {X : ℝ} {H : ℕ} {u : ℤ}
    {Ntz L m : ℕ} {jj : Fin L → ℕ} {t : Fin m → ℤ} {M : Fin m → ℕ} {I : Finset ℤ}
    {P : Fin L → MvPolynomial (Fin m) ℤ}
    (hD : DataOK d Lmax Cc w X H u Ntz jj t M I) (hP : TZForms d (Apar κ w ^ Cc) Ntz t M P) :
    SysOK d Lmax Cc κ w X H u Ntz jj t M I P :=
  ⟨hD.hu, hD.hN, hD.hN8, hD.hN16, hD.hL1, hD.hL, hD.hm1, hD.hm, hD.hjj, hD.hM, hD.hI,
    hD.hIsub, hD.hIcard, hP⟩

theorem nuFormsB {d : ℕ} (hd : 1 ≤ d) {η Lmax Cc κ : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    (hκL : κ ≤ (32 * Lmax)⁻¹) (hCc : 0 ≤ Cc) {χ : ℝ → ℝ} (hχ : ChiAdm χ) {w : ℝ → ℕ}
    (hw : Tendsto w atTop atTop)
    (hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X)
    (hwll : ∀ᶠ X : ℝ in atTop, (w X : ℝ) ≤ Real.log (Real.log X) / 2) :
    NuForms d η Lmax Cc κ χ w :=
  nuForms_of (H4P.HL.E.R8b.sieveReduction_of_all
      (H4P.HL.E.R8c.sieveReductionAll_of hd hη hκ hκL hCc hχ hw hWlog))
    (Requested.mainTermUnif_of H4P.HL.E.R8c.gyMainTerm hχ
      (H4P.HL.E.R8b.localFactors_of' hκ hCc hw)
      (H4P.HL.E.R8b.paramFacts_of hd hη hκ hw hWlog hwll))

/-! ## The domination constant -/

theorem cdom_bounds {χ0 k : ℝ} (hχ0 : 0 < χ0) (hk0 : 0 < k) (hk1 : k ≤ 1) :
    64 / χ0 ^ 4 * k⁻¹ ^ 2 ≤ 4 * max (4 / k / χ0 ^ 2) 1 ^ 2 ∧
      4 * max (4 / k / χ0 ^ 2) 1 ^ 2 ≤ (64 / χ0 ^ 4 + 4) * k⁻¹ ^ 2 := by
  have hA : 0 ≤ 4 / k / χ0 ^ 2 := by positivity
  have hkinv : 1 ≤ k⁻¹ := one_le_inv_iff₀.mpr ⟨hk0, hk1⟩
  have e : (4 / k / χ0 ^ 2) ^ 2 = 16 / χ0 ^ 4 * k⁻¹ ^ 2 := by field_simp; ring
  have hχ4 : 0 ≤ 16 / χ0 ^ 4 := by positivity
  constructor
  · have h1 : (4 / k / χ0 ^ 2) ^ 2 ≤ max (4 / k / χ0 ^ 2) 1 ^ 2 :=
      pow_le_pow_left₀ hA (le_max_left _ _) 2
    calc 64 / χ0 ^ 4 * k⁻¹ ^ 2 = 4 * (16 / χ0 ^ 4 * k⁻¹ ^ 2) := by ring
      _ = 4 * (4 / k / χ0 ^ 2) ^ 2 := by rw [e]
      _ ≤ _ := by linarith
  · have h1 : max (4 / k / χ0 ^ 2) 1 ^ 2 ≤ (4 / k / χ0 ^ 2) ^ 2 + 1 := by
      rcases le_total (4 / k / χ0 ^ 2) 1 with h | h
      · rw [max_eq_right h]; nlinarith
      · rw [max_eq_left h]; linarith
    have h2 : (1 : ℝ) ≤ k⁻¹ ^ 2 := one_le_pow₀ hkinv
    calc 4 * max (4 / k / χ0 ^ 2) 1 ^ 2 ≤ 4 * ((4 / k / χ0 ^ 2) ^ 2 + 1) := by linarith
      _ = 4 * (16 / χ0 ^ 4 * k⁻¹ ^ 2) + 4 := by rw [e]; ring
      _ ≤ 4 * (16 / χ0 ^ 4 * k⁻¹ ^ 2) + 4 * k⁻¹ ^ 2 := by linarith
      _ = (64 / χ0 ^ 4 + 4) * k⁻¹ ^ 2 := by ring

/-! ## The full lemma -/

set_option maxHeartbeats 1600000 in
/-- **`lem:majorant-m4` (Paper 4 v7.6), PROVED as frozen**, with no Input. -/
theorem majorantM4Full {d : ℕ} (hd : 2 ≤ d) {η Lmax Cc κ : ℝ} (hη : 0 < η)
    (hηd : η ≤ 1 / (d : ℝ)) (hLmax : 1 ≤ Lmax) (hCc : 1 ≤ Cc) (hκ : 0 < κ)
    (hκL : κ ≤ (32 * Lmax)⁻¹) {χ : ℝ → ℝ} (hχ : ChiAdm χ) {w : ℝ → ℕ}
    (hw : Tendsto w atTop atTop) (hW : H4P.HL.E.PSharp.WSmall w) :
    MajorantM4Full d η Lmax Cc κ χ w := by
  have hd1 : 1 ≤ d := by omega
  have hCc0 : 0 ≤ Cc := by linarith
  have hWlog := hWlog_of hW
  have hwll := hwll_of hW
  have hκ1 : κ ≤ 1 := hκL.trans (inv_le_one_of_one_le₀ (by linarith))
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hη1 : η ≤ 1 := hηd.trans ((div_le_one hd0).2 (by exact_mod_cast hd1))
  have hκη1 : κ * η ≤ 1 := by nlinarith
  have hκη0 : 0 < κ * η := by positivity
  have hNF := nuFormsB hd1 hη hκ hκL hCc0 hχ hw hWlog hwll
  have hNA := nuFormsA hd1 hη hκ hκL hCc0 hχ hw hWlog hwll
  have hMB := H4P.HL.E.R8c.majorantM4 hd1 hη hκ hκL hCc0 hχ hw hWlog hwll
  refine
    { ewCard := ?_
      nonzero := ?_
      dom := ?_
      formsA := ?_
      formsB := ?_
      noWrapA := ?_
      noWrapB := ?_
      nuA := ?_
      nuB := ?_ }
  · -- `|E_w^cont| ≤ 9 w^{-1/2} X'`
    refine ⟨9, ?_⟩
    have hbig : ∀ᶠ X : ℝ in atTop, 3 * Real.log X ^ 2 ≤ X := by
      filter_upwards [(Real.isLittleO_pow_log_id_atTop (n := 2)).bound (by norm_num : (0 : ℝ) < 1 / 3),
        eventually_ge_atTop (1 : ℝ)] with X hX hX1
      simp only [id, Real.norm_eq_abs] at hX
      rw [abs_of_nonneg (pow_nonneg (Real.log_nonneg hX1) 2), abs_of_nonneg (by linarith)] at hX
      linarith
    filter_upwards [hWlog, hwll, hw.eventually_ge_atTop 1, hbig, eventually_ge_atTop (3 : ℝ)]
      with X hWX hwX hw1 hbX hX3
    have hw1R : (1 : ℝ) ≤ w X := by exact_mod_cast hw1
    have hX0 : 0 < X := by linarith
    have hL1 : 1 ≤ Real.log X := by
      rw [Real.le_log_iff_exp_le hX0]
      exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hX3
    have hWp : (0 : ℝ) < primorial (w X) := by exact_mod_cast HL2a.primorial_pos (w X)
    have hsw : Real.sqrt (w X) ≤ Xp (w X) X := by
      have h1 : Real.sqrt (w X) ≤ (w X : ℝ) := by
        rw [Real.sqrt_le_left (by linarith)]; nlinarith
      have h2 : (w X : ℝ) ≤ Real.log X := by
        have := le_three_primorial (w X)
        have h3 : (w X : ℝ) ≤ 3 * primorial (w X) := by exact_mod_cast this
        have hll : Real.log (Real.log X) ≤ Real.log X := by
          have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < Real.log X); linarith
        linarith
      have h3 : Real.log X ≤ Xp (w X) X := by
        unfold Xp
        rw [le_div_iff₀ hWp]
        have : (primorial (w X) : ℝ) * Real.log X ≤ Real.log X * Real.log X :=
          mul_le_mul_of_nonneg_right hWX (by linarith)
        nlinarith
      linarith
    have hc := card_EwCont_le_mul (w X : ℝ) (Xp (w X) X) hw1R hsw
    have he : (w X : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (w X) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg (by linarith), one_div]
      norm_num
    unfold H4P.HL.D.R15.Ew
    rw [he]
    calc ((#(EwCont (w X : ℝ) (Xp (w X) X)) : ℕ) : ℝ) ≤ 9 * Xp (w X) X / Real.sqrt (w X) := hc
      _ = 9 * (1 / Real.sqrt (w X)) * Xp (w X) X := by ring
  · -- `W(u+n) + b_j ≠ 0` and `ν ≥ 0`
    filter_upwards [hw.eventually_ge_atTop 2, H4P.HL.E.R8b.paramFacts_of hd1 hη hκ hw hWlog hwll 0 1]
      with X hw2 hPX
    intro H b r hv j hj z
    obtain ⟨-, hR1, -⟩ := hPX H b r hv
    refine ⟨fun h0 => ?_, nuW_nonneg χ (w X) _ hR1 _ z⟩
    have hco := H4P.HL.E.R8c.bJ_coprime hv.2.2 hj
    have hW2 : 2 ≤ primorial (w X) := Nat.le_of_dvd (HL2a.primorial_pos _)
      (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), Nat.prime_two⟩))
    have hdvd : (primorial (w X) : ℤ) ∣ (bJ b r j : ℤ) := ⟨-z, by linarith⟩
    have hdvd' : primorial (w X) ∣ bJ b r j := by exact_mod_cast hdvd
    have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.symm hco) hdvd'
    omega
  · -- the domination
    have hχ0 := hχ.pos
    obtain ⟨hlo, hhi⟩ := cdom_bounds hχ0 hκη0 hκη1
    refine ⟨64 / χ 0 ^ 4, 64 / χ 0 ^ 4 + 4, by positivity, by positivity,
      4 * max (4 / (κ * η) / χ 0 ^ 2) 1 ^ 2, hlo, hhi, fun k hk hkd => ?_⟩
    exact H4P.HL.E.R8b.r8Dom_of hχ hk hkd (by positivity)
      (H4P.HL.E.R8b.gbParams_of hd hη hκ hκ1 le_rfl hWlog)
  · -- case (a)
    intro ε hε
    filter_upwards [hNA ε hε] with X hX
    intro H b r hv y hy u Ntz L m jj t M I hD α γ hA
    exact abs_formsAvgA_sub_one_le ε (hX H b r hv y hy u Ntz L m jj t M I hD α γ hA)
  · -- case (b)
    intro ε hε
    filter_upwards [hMB ε hε] with X hX
    intro H b r hv y hy u Ntz L m jj t M I hD P hP
    exact hX H b r hv y hy u hD.hu Ntz hD.hN hD.hN8 hD.hN16 L m hD.hL1 hD.hL hD.hm1 hD.hm jj
      hD.hjj t M hD.hM I hD.hI hD.hIsub hD.hIcard P hP
  · -- case (a), no wraparound
    intro ε hε
    filter_upwards [hNA ε hε] with X hX
    intro H b r hv y hy u Ntz L m jj t M I hD α γ hA hR
    rw [formsAvgANW_eq hR]
    exact abs_formsAvgA_sub_one_le ε (hX H b r hv y hy u Ntz L m jj t M I hD α γ hA)
  · -- case (b), no wraparound
    intro ε hε
    filter_upwards [hMB ε hε] with X hX
    intro H b r hv y hy u Ntz L m jj t M I hD P hP hR
    rw [formsAvgNW_eq hR]
    exact hX H b r hv y hy u hD.hu Ntz hD.hN hD.hN8 hD.hN16 L m hD.hL1 hD.hL hD.hm1 hD.hm jj
      hD.hjj t M hD.hM I hD.hI hD.hIsub hD.hIcard P hP
  · -- case (a), `ν`-products
    intro ε hε
    filter_upwards [hNA ε hε] with X hX
    intro H b r hv y hy u Ntz L m jj t M I hD α γ hA
    have h := hX H b r hv y hy u Ntz L m jj t M I hD α γ hA univ
    refine ⟨by rw [nuProdA_eq]; exact h, fun hR => ?_⟩
    rw [nuProdANW_eq hR, nuProdA_eq]; exact h
  · -- case (b), `ν`-products
    intro ε hε
    filter_upwards [hNF ε hε] with X hX
    intro H b r hv y hy u Ntz L m jj t M I hD P hP
    have h := hX H b r hv y hy u Ntz L m jj t M I P (sysOK_of hD hP) univ
    refine ⟨by rw [nuProdB_eq]; exact h, fun hR => ?_⟩
    rw [nuProdBNW_eq hR, nuProdB_eq]; exact h

end H4P.HL.E.MajFull
