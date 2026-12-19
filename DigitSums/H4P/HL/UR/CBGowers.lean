import DigitSums.H4P.HL.UR.DCCore

/-!
# CBGowers — the cube box `CubeBoxInput` from local `U^{r+1}(ℤ)` Gowers bounds

Paper 4 v7.6, Section 4, `lem:dual-insert` (l.426–452) and the joint proof of `thm:ur-uniform`,
`cor:prime-tuples` (l.454–462).  The open node of `DCFinal.lean` is `CubeBoxInput`: Proposition
`box` for the Fejér-weighted local `r`-cube average `locCube r (win ψ a Y) Y J` with absolute inner
means, at a Fejér scale `J ≤ Y` of our choice.

This file proves (no `sorry`, standard axioms only)

  `cubeBox_of_gowersBox : GowersBoxInput → CubeBoxInput`

where `GowersBoxInput` is the same Proposition `box` (single dilate, pairs of dilates, savings
`u₀, c, c₂(·)` chosen before `P`) for the **unnormalized local Gowers sum**

  `gowersZ (r+1) A Y = ∑_{y ∈ [0,Y)} ∑_{h ∈ (-Y,Y)^{r+1}} ∏_{ω ∈ {0,1}^{r+1}} 𝒞^{|ω|} A(y + ω·h)`

of the window `A = 1_{[a,a')} ψ(a + ·)` (`Y = a' - a`).  For `A` supported on `[0,Y)` every
nonzero cube has all its vertices in `[0,Y)`, hence `y ∈ [0,Y)` and `h ∈ (-Y,Y)^{r+1}`, so `gowersZ`
is the full sum over `ℤ × ℤ^{r+1}`, i.e. `‖1_{[a,a')} ψ‖_{U^{r+1}(ℤ)}^{2^{r+1}}` (unnormalized; the
trivial bound is `≤ Y (2Y)^{r+1}`), see `gowersZ_eq_of_le` (independence of the cutoff).

The reduction is loss-free in the exponent up to the factor `(r+2)/2^{r+1}` and uses no Fourier
analysis: with `J = Y`,
1. Jensen over the Fejér weights (which sum to `1`): `locCube² ≤ ∑_s W(s) |mean_y cube(s)|²`;
2. `W(s) = ∏_j w_Y(s_j) ≤ Y^{-r}` pointwise (`w_Y ≤ 1/Y`), all terms being `≥ 0`;
3. `|∑_y cube(y,s)|² = ∑_{s₀ ∈ (-Y,Y)} ∑_y cube(y, (s₀,s))` (support in `[0,Y)`), so
   `∑_{s ∈ (-Y,Y)^r} |∑_y cube(y,s)|² = gowersZ (r+1) A Y`.
Hence `Y^{r+2} · locCube r A Y Y ² ≤ ‖gowersZ (r+1) A Y‖` (`locCube_sq_mul_le`).

`GowersBoxInput` is NOT a literature input: it is the local `U^{r+1}` uniformity of the digit
phases `e(γ s_b(P(kx)) + R(x))` and `e(γ(s_b(P(k₁x)) - s_b(P(k₂x))) + R(x))` on intervals,
which the paper's proof of `lem:dual-insert` asserts via the `(K'+r)`-dimensional terminal cube of
the difference basis closed by Lemma `cube` at `t = K' + r + 1` (l.452).  It is the isolated open
node after this file.
-/

open Finset BigOperators Polynomial

namespace H4P.HL.UR.DC.CB

open H4P.SpecHL H4P.HL.UR H4P.HL.UR.DC

/-! ### The local Gowers sum -/

/-- Unnormalized local Gowers sum of order `n` of `A` with cutoff `Y`:
`∑_{y ∈ [0,Y)} ∑_{h ∈ (-Y,Y)^n} ∏_{ω ∈ {0,1}^n} 𝒞^{|ω|} A(y + ω·h)`.  For `A` supported on `[0,Y)`
this is `‖A‖_{U^n(ℤ)}^{2^n}` (sum over all of `ℤ × ℤ^n`), see `gowersZ_eq_of_le`. -/
noncomputable def gowersZ (n : ℕ) (A : ℤ → ℂ) (Y : ℕ) : ℂ :=
  ∑ y ∈ Ico (0 : ℤ) Y, ∑ h ∈ Fintype.piFinset (fun _ : Fin n => Ioo (-(Y : ℤ)) Y), cubeProdZ A y h

/-- inner (unnormalized) cube sum `∑_{y ∈ [0,Y)} cube(y, s)`. -/
noncomputable def csum (r : ℕ) (A : ℤ → ℂ) (Y : ℕ) (s : Fin r → ℤ) : ℂ :=
  ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s

lemma cubeProdZ_eq_zero_of {r : ℕ} (A : ℤ → ℂ) (Y : ℕ)
    (hA : ∀ y : ℤ, y ∉ Ico (0 : ℤ) Y → A y = 0) (y : ℤ) (hy : y ∉ Ico (0 : ℤ) Y)
    (s : Fin r → ℤ) : cubeProdZ A y s = 0 := by
  unfold cubeProdZ
  refine Finset.prod_eq_zero (Finset.mem_univ (fun _ => false)) ?_
  simp [hA y hy, conjPow]

/-- a vertex outside the support kills the cube. -/
lemma cubeProdZ_eq_zero_of_vertex {r : ℕ} (A : ℤ → ℂ) (y : ℤ) (s : Fin r → ℤ)
    (ω : Fin r → Bool) (hω : A (y + ∑ j : Fin r, if ω j then s j else 0) = 0) :
    cubeProdZ A y s = 0 := by
  unfold cubeProdZ
  refine Finset.prod_eq_zero (Finset.mem_univ ω) ?_
  rw [hω]; simp [conjPow]

lemma cubeProdZ_cons {r : ℕ} (A : ℤ → ℂ) (y s₀ : ℤ) (s : Fin r → ℤ) :
    cubeProdZ A y (Fin.cons s₀ s) = cubeProdZ A y s * starRingEnd ℂ (cubeProdZ A (y + s₀) s) := by
  rw [← cubeProdZ_succ]
  unfold cubeProdZ
  rw [map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun ω _ => ?_
  rw [conjPow_mul, conjPow_conj]
  have : ∀ t : ℤ, y + t + s₀ = y + s₀ + t := fun t => by ring
  rw [this]

lemma sum_shift (Y : ℕ) (y : ℤ) (hy : y ∈ Ico (0 : ℤ) Y) (g : ℤ → ℂ)
    (hg : ∀ t, t ∉ Ico (0 : ℤ) Y → g t = 0) :
    ∑ t ∈ Ico (0 : ℤ) Y, g t = ∑ s₀ ∈ Ioo (-(Y : ℤ)) Y, g (y + s₀) := by
  have h1 : ∑ s₀ ∈ Ioo (-(Y : ℤ)) Y, g (y + s₀) =
      ∑ t ∈ (Ioo (-(Y : ℤ)) Y).map (addLeftEmbedding y), g t := by
    rw [sum_map]; rfl
  rw [h1]
  refine sum_subset ?_ ?_
  · intro t ht
    simp only [mem_Ico] at hy ht
    simp only [mem_map, mem_Ioo, addLeftEmbedding_apply]
    exact ⟨t - y, ⟨by omega, by omega⟩, by ring⟩
  · intro t _ ht; exact hg t ht

/-- `|∑_y cube(y,s)|² = ∑_{s₀ ∈ (-Y,Y)} ∑_y cube(y,(s₀,s))` for `A` supported on `[0,Y)`. -/
lemma normSq_csum (r : ℕ) (A : ℤ → ℂ) (Y : ℕ) (hA : ∀ y : ℤ, y ∉ Ico (0 : ℤ) Y → A y = 0)
    (s : Fin r → ℤ) :
    ((‖csum r A Y s‖ ^ 2 : ℝ) : ℂ) =
      ∑ s₀ ∈ Ioo (-(Y : ℤ)) Y, ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y (Fin.cons s₀ s) := by
  calc ((‖csum r A Y s‖ ^ 2 : ℝ) : ℂ) = csum r A Y s * starRingEnd ℂ (csum r A Y s) := by
        rw [Complex.mul_conj']; push_cast; ring
    _ = ∑ y ∈ Ico (0 : ℤ) Y, ∑ s₀ ∈ Ioo (-(Y : ℤ)) Y, cubeProdZ A y (Fin.cons s₀ s) := by
        have hc : csum r A Y s = ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s := rfl
        rw [hc, map_sum, sum_mul]
        refine sum_congr rfl fun y hy => ?_
        have hs := sum_shift Y y hy (fun t => starRingEnd ℂ (cubeProdZ A t s))
          (fun t ht => by rw [cubeProdZ_eq_zero_of A Y hA t ht, map_zero])
        beta_reduce at hs
        rw [hs, mul_sum]
        refine sum_congr rfl fun s₀ _ => ?_
        rw [cubeProdZ_cons]
    _ = _ := sum_comm

lemma sum_piFinset_succ {M : Type*} [AddCommMonoid M] (r : ℕ) (S : Finset ℤ)
    (F : (Fin (r + 1) → ℤ) → M) :
    ∑ h ∈ Fintype.piFinset (fun _ : Fin (r + 1) => S), F h =
      ∑ s ∈ Fintype.piFinset (fun _ : Fin r => S), ∑ s₀ ∈ S, F (Fin.cons s₀ s) := by
  rw [← sum_product' (Fintype.piFinset (fun _ : Fin r => S)) S (fun s s₀ => F (Fin.cons s₀ s))]
  refine sum_nbij' (fun h => (Fin.tail h, h 0)) (fun p => Fin.cons p.2 p.1) ?_ ?_ ?_ ?_ ?_
  · intro h hh
    simp only [mem_product, Fintype.mem_piFinset] at hh ⊢
    exact ⟨fun j => hh j.succ, hh 0⟩
  · intro p hp
    simp only [mem_product, Fintype.mem_piFinset] at hp ⊢
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa using hp.2
    · simpa using hp.1 j
  · intro h _; simp
  · intro p _; simp
  · intro h _; simp

lemma gowersZ_succ (r : ℕ) (A : ℤ → ℂ) (Y : ℕ) :
    gowersZ (r + 1) A Y = ∑ s ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(Y : ℤ)) Y),
      ∑ s₀ ∈ Ioo (-(Y : ℤ)) Y, ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y (Fin.cons s₀ s) := by
  unfold gowersZ
  rw [sum_comm, sum_piFinset_succ r _ (fun h => ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y h)]

/-- `gowersZ (r+1) A Y = ∑_{s ∈ (-Y,Y)^r} |∑_y cube(y,s)|²` (real, `≥ 0`). -/
lemma gowersZ_succ_eq (r : ℕ) (A : ℤ → ℂ) (Y : ℕ) (hA : ∀ y : ℤ, y ∉ Ico (0 : ℤ) Y → A y = 0) :
    gowersZ (r + 1) A Y = ((∑ s ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(Y : ℤ)) Y),
      ‖csum r A Y s‖ ^ 2 : ℝ) : ℂ) := by
  rw [gowersZ_succ]; push_cast
  refine sum_congr rfl fun s _ => ?_
  rw [← normSq_csum r A Y hA s]; push_cast; ring

lemma norm_gowersZ_succ (r : ℕ) (A : ℤ → ℂ) (Y : ℕ) (hA : ∀ y : ℤ, y ∉ Ico (0 : ℤ) Y → A y = 0) :
    ‖gowersZ (r + 1) A Y‖ = ∑ s ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(Y : ℤ)) Y),
      ‖csum r A Y s‖ ^ 2 := by
  rw [gowersZ_succ_eq r A Y hA, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg fun s _ => sq_nonneg _)]

/-- **Cutoff independence.**  For `A` supported on `[0,Y)` and `Y ≤ Y'`, enlarging the box does not
change `gowersZ`: every nonzero cube has `y ∈ [0,Y)` and `h ∈ (-Y,Y)^n`.  So `gowersZ n A Y` is the
full sum `∑_{y ∈ ℤ} ∑_{h ∈ ℤ^n} ∏_ω 𝒞^{|ω|} A(y + ω·h) = ‖A‖_{U^n(ℤ)}^{2^n}` (unnormalized). -/
theorem gowersZ_eq_of_le (n : ℕ) (A : ℤ → ℂ) (Y Y' : ℕ) (hYY : Y ≤ Y')
    (hA : ∀ y : ℤ, y ∉ Ico (0 : ℤ) Y → A y = 0) : gowersZ n A Y' = gowersZ n A Y := by
  unfold gowersZ
  symm
  refine sum_subset_zero_on_sdiff ?_ ?_ ?_
  · intro y hy; simp only [mem_Ico] at hy ⊢; omega
  · intro y hy
    rw [mem_sdiff] at hy
    exact sum_eq_zero fun h _ => cubeProdZ_eq_zero_of A Y hA y hy.2 h
  · intro y hy
    refine sum_subset ?_ ?_
    · intro h hh
      simp only [Fintype.mem_piFinset, mem_Ioo] at hh ⊢
      intro j; have := hh j; omega
    · intro h _ hh
      simp only [Fintype.mem_piFinset, not_forall] at hh
      obtain ⟨j, hj⟩ := hh
      refine cubeProdZ_eq_zero_of_vertex A y h (Pi.single j true) (hA _ ?_)
      have hsum : (∑ i : Fin n, if (Pi.single j true : Fin n → Bool) i then h i else 0) = h j := by
        rw [Fintype.sum_eq_single j]
        · simp
        · intro i hi; simp [hi]
      rw [hsum]
      simp only [mem_Ico] at hy ⊢
      simp only [mem_Ioo, not_and_or, not_lt] at hj
      omega

/-- Trivial bound: for `‖A‖ ≤ 1`, `‖gowersZ n A Y‖ ≤ Y (2Y)^n`; `GowersSingle`/`GowersPair` ask for
a power saving `X^{-(r+2)c}` over it. -/
lemma norm_gowersZ_le (n : ℕ) (A : ℤ → ℂ) (hA1 : ∀ y, ‖A y‖ ≤ 1) (Y : ℕ) :
    ‖gowersZ n A Y‖ ≤ (Y : ℝ) * (2 * (Y : ℝ)) ^ n := by
  unfold gowersZ
  have hcube : ∀ y (h : Fin n → ℤ), ‖cubeProdZ A y h‖ ≤ 1 := by
    intro y h
    unfold cubeProdZ
    exact prod_norm_le_one _ _ fun ω _ => by rw [norm_conjPow]; exact hA1 _
  have hcard : ((Fintype.piFinset (fun _ : Fin n => Ioo (-(Y : ℤ)) Y)).card : ℝ) ≤
      (2 * (Y : ℝ)) ^ n := by
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Ioo]
    push_cast
    gcongr
    have : (((Y : ℤ) - -(Y : ℤ)).toNat : ℝ) ≤ 2 * Y := by
      have h1 : ((Y : ℤ) - -(Y : ℤ)).toNat = 2 * Y := by omega
      rw [h1]; push_cast; ring_nf; rfl
    have h2 : (((Y : ℤ) - -(Y : ℤ) - 1).toNat : ℝ) ≤ (((Y : ℤ) - -(Y : ℤ)).toNat : ℝ) := by
      exact_mod_cast (by omega)
    linarith
  calc ‖∑ y ∈ Ico (0 : ℤ) Y, ∑ h ∈ Fintype.piFinset (fun _ : Fin n => Ioo (-(Y : ℤ)) Y),
        cubeProdZ A y h‖
      ≤ ∑ y ∈ Ico (0 : ℤ) Y, ∑ h ∈ Fintype.piFinset (fun _ : Fin n => Ioo (-(Y : ℤ)) Y),
        ‖cubeProdZ A y h‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun y _ => norm_sum_le _ _)
    _ ≤ ∑ _y ∈ Ico (0 : ℤ) Y, ∑ _h ∈ Fintype.piFinset (fun _ : Fin n => Ioo (-(Y : ℤ)) Y),
        (1 : ℝ) := sum_le_sum fun y _ => sum_le_sum fun h _ => hcube y h
    _ ≤ (Y : ℝ) * (2 * (Y : ℝ)) ^ n := by
        simp only [sum_const, nsmul_eq_mul, mul_one, Int.card_Ico, sub_zero, Int.toNat_natCast]
        exact mul_le_mul_of_nonneg_left hcard (by positivity)

/-! ### Fejér weights -/

lemma fejerWeight_le (J : ℕ) (hJ : 1 ≤ J) (s : ℤ) : fejerWeight J s ≤ 1 / (J : ℝ) := by
  unfold fejerWeight
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  split_ifs
  · rw [div_le_div_iff₀ (by positivity) hJ0]
    have ha : (0 : ℝ) ≤ |(s : ℝ)| := abs_nonneg _
    nlinarith
  · positivity

lemma fejerProd_sum_eq_one (r J : ℕ) (hJ : 1 ≤ J) :
    ∑ s ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J), ∏ j : Fin r, fejerWeight J (s j)
      = 1 := by
  rw [← Finset.prod_univ_sum, fejerWeight_sum_eq_one J hJ]
  simp

lemma fejerProd_le (r J : ℕ) (hJ : 1 ≤ J) (s : Fin r → ℤ) :
    ∏ j : Fin r, fejerWeight J (s j) ≤ (1 / (J : ℝ)) ^ r := by
  calc ∏ j : Fin r, fejerWeight J (s j) ≤ ∏ _j : Fin r, (1 / (J : ℝ)) :=
        Finset.prod_le_prod₀ (fun j _ => fejerWeight_nonneg J (s j))
          (fun j _ => fejerWeight_le J hJ (s j))
    _ = (1 / (J : ℝ)) ^ r := by simp

/-- weighted Jensen for squares. -/
lemma wjensen {ι : Type*} (S : Finset ι) (w a : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hsum : ∑ i ∈ S, w i = 1) : (∑ i ∈ S, w i * a i) ^ 2 ≤ ∑ i ∈ S, w i * a i ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i) * a i)
  have e1 : ∑ i ∈ S, Real.sqrt (w i) * (Real.sqrt (w i) * a i) = ∑ i ∈ S, w i * a i :=
    sum_congr rfl fun i hi => by rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
  have e2 : ∑ i ∈ S, Real.sqrt (w i) ^ 2 = ∑ i ∈ S, w i :=
    sum_congr rfl fun i hi => Real.sq_sqrt (hw i hi)
  have e3 : ∑ i ∈ S, (Real.sqrt (w i) * a i) ^ 2 = ∑ i ∈ S, w i * a i ^ 2 :=
    sum_congr rfl fun i hi => by rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [e1, e2, e3, hsum, one_mul] at h
  exact h

/-! ### The key inequality -/

/-- **Local cube ≤ local Gowers sum.**  For `A` supported on `[0,Y)`, `Y ≥ 1`, at Fejér scale
`J = Y`: `locCube r A Y Y ² · Y^{r+2} ≤ ‖gowersZ (r+1) A Y‖`. -/
theorem locCube_sq_mul_le (r Y : ℕ) (hY : 1 ≤ Y) (A : ℤ → ℂ)
    (hA : ∀ y : ℤ, y ∉ Ico (0 : ℤ) Y → A y = 0) :
    locCube r A Y Y ^ 2 * (Y : ℝ) ^ (r + 2) ≤ ‖gowersZ (r + 1) A Y‖ := by
  set S := Fintype.piFinset (fun _ : Fin r => Ioo (-(Y : ℤ)) Y) with hS
  set W : (Fin r → ℤ) → ℝ := fun s => ∏ j : Fin r, fejerWeight Y (s j) with hW
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY
  have hloc : locCube r A Y Y = ∑ s ∈ S, W s * ((Y : ℝ)⁻¹ * ‖csum r A Y s‖) := by
    unfold locCube csum
    refine sum_congr rfl fun s _ => ?_
    rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hW0 : ∀ s ∈ S, 0 ≤ W s := fun s _ => prod_nonneg fun j _ => fejerWeight_nonneg Y (s j)
  have hWsum : ∑ s ∈ S, W s = 1 := fejerProd_sum_eq_one r Y hY
  have hJ := wjensen S W (fun s => (Y : ℝ)⁻¹ * ‖csum r A Y s‖) hW0 hWsum
  rw [← hloc] at hJ
  have h2 : ∑ s ∈ S, W s * ((Y : ℝ)⁻¹ * ‖csum r A Y s‖) ^ 2 ≤
      ∑ s ∈ S, (1 / (Y : ℝ)) ^ r * ((Y : ℝ)⁻¹ * ‖csum r A Y s‖) ^ 2 :=
    sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (fejerProd_le r Y hY s) (sq_nonneg _)
  have h3 : ∑ s ∈ S, (1 / (Y : ℝ)) ^ r * ((Y : ℝ)⁻¹ * ‖csum r A Y s‖) ^ 2 =
      ((Y : ℝ) ^ (r + 2))⁻¹ * ‖gowersZ (r + 1) A Y‖ := by
    rw [norm_gowersZ_succ r A Y hA, ← hS, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_pow, one_div, inv_pow, inv_pow, pow_add]
    field_simp
  have hfin : locCube r A Y Y ^ 2 ≤ ((Y : ℝ) ^ (r + 2))⁻¹ * ‖gowersZ (r + 1) A Y‖ :=
    hJ.trans (h2.trans h3.le)
  have hYp : (0 : ℝ) < (Y : ℝ) ^ (r + 2) := by positivity
  calc locCube r A Y Y ^ 2 * (Y : ℝ) ^ (r + 2)
      ≤ ((Y : ℝ) ^ (r + 2))⁻¹ * ‖gowersZ (r + 1) A Y‖ * (Y : ℝ) ^ (r + 2) :=
        mul_le_mul_of_nonneg_right hfin hYp.le
    _ = ‖gowersZ (r + 1) A Y‖ := by field_simp

lemma two_add_le_two_pow (r : ℕ) : r + 2 ≤ 2 ^ (r + 1) := by
  have := @Nat.lt_two_pow_self (r + 1)
  omega

/-- Scaled form: `(Y^{2^r} locCube)² ≤ Y^{2^{r+1} - (r+2)} ‖gowersZ (r+1) A Y‖`. -/
theorem scaled_locCube_sq_le (r Y : ℕ) (hY : 1 ≤ Y) (A : ℤ → ℂ)
    (hA : ∀ y : ℤ, y ∉ Ico (0 : ℤ) Y → A y = 0) :
    ((Y : ℝ) ^ (2 ^ r) * locCube r A Y Y) ^ 2 ≤
      (Y : ℝ) ^ (2 ^ (r + 1) - (r + 2)) * ‖gowersZ (r + 1) A Y‖ := by
  have hk := locCube_sq_mul_le r Y hY A hA
  have hsplit : (2 ^ r) * 2 = (2 ^ (r + 1) - (r + 2)) + (r + 2) := by
    have := two_add_le_two_pow r
    rw [← pow_succ]; omega
  calc ((Y : ℝ) ^ (2 ^ r) * locCube r A Y Y) ^ 2
      = (Y : ℝ) ^ (2 ^ (r + 1) - (r + 2)) * (locCube r A Y Y ^ 2 * (Y : ℝ) ^ (r + 2)) := by
        rw [mul_pow, ← pow_mul, hsplit, pow_add]; ring
    _ ≤ (Y : ℝ) ^ (2 ^ (r + 1) - (r + 2)) * ‖gowersZ (r + 1) A Y‖ :=
        mul_le_mul_of_nonneg_left hk (by positivity)

/-! ### Exponent bookkeeping -/

lemma rpow_combine (X : ℝ) (hX : 0 < X) (r : ℕ) (c : ℝ) :
    X ^ (2 ^ (r + 1) - (r + 2)) * (X ^ (1 - c)) ^ (r + 2) =
      ((X ^ (1 - (r + 2 : ℝ) * c / 2 ^ (r + 1))) ^ (2 ^ r)) ^ 2 := by
  have hle := two_add_le_two_pow r
  rw [← pow_mul, ← Real.rpow_natCast X, ← Real.rpow_natCast (X ^ (1 - c)),
    ← Real.rpow_natCast (X ^ _), ← Real.rpow_mul hX.le, ← Real.rpow_mul hX.le,
    ← Real.rpow_add hX]
  congr 1
  rw [Nat.cast_sub hle]
  push_cast
  field_simp
  ring

/-! ### The local Gowers input -/

/-- Single dilate, local `U^{r+1}(ℤ)` box at `(r, u₀, c, D)`:
`‖1_{[a,a')} ψ_k‖_{U^{r+1}(ℤ)}^{2^{r+1}} ≤ C X^{(r+2)(1-c)}` (unnormalized) for `k ≤ X^{u₀}`, every
interval `[a,a') ⊆ [X, 2X]` and every twist `R` of degree `≤ D`. -/
def GowersSingle (b : ℕ) (P : ℤ[X]) (γ : ℝ) (r : ℕ) (u₀ c : ℝ) (D : ℕ) : Prop :=
  ∃ C : ℝ, ∃ X₁ : ℕ, ∀ X : ℕ, X₁ ≤ X → ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (X : ℝ) ^ u₀ →
    ∀ a a' : ℕ, X ≤ a → a < a' → a' ≤ 2 * X → ∀ R : ℝ[X], R.natDegree ≤ D →
      ‖gowersZ (r + 1) (win (psi1 b P γ k R) a (a' - a)) (a' - a)‖
        ≤ C * ((X : ℝ) ^ (1 - c)) ^ (r + 2)

/-- Pairs of dilates, local `U^{r+1}(ℤ)` box at `(r, u, c, D)`: the sum over `k₁, k₂ ∈ [K, 2K)`
(`X^u ≤ K ≤ X`) of `‖1_{[a,a')} ψ_{k₁,k₂}‖_{U^{r+1}(ℤ)}^{2^{r+1}}`, intervals and twists depending
on the pair, is `≤ C K² X^{(r+2)(1-c)}`. -/
def GowersPair (b : ℕ) (P : ℤ[X]) (γ : ℝ) (r : ℕ) (u c : ℝ) (D : ℕ) : Prop :=
  ∃ C : ℝ, ∃ X₂ : ℕ, ∀ X : ℕ, X₂ ≤ X → ∀ K : ℕ, (X : ℝ) ^ u ≤ K → K ≤ X →
    ∀ a a' : ℕ → ℕ → ℕ, (∀ k₁ k₂, X ≤ a k₁ k₂ ∧ a' k₁ k₂ ≤ 2 * X) →
    ∀ R : ℕ → ℕ → ℝ[X], (∀ k₁ k₂, (R k₁ k₂).natDegree ≤ D) →
      ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ Ico K (2 * K),
        ‖gowersZ (r + 1) (win (psi2 b P γ k₁ k₂ (R k₁ k₂)) (a k₁ k₂) (a' k₁ k₂ - a k₁ k₂))
          (a' k₁ k₂ - a k₁ k₂)‖
        ≤ C * (K : ℝ) ^ 2 * ((X : ℝ) ^ (1 - c)) ^ (r + 2)

/-- **The isolated open node after this file.**  Proposition `box` for local `U^{r+1}(ℤ)` Gowers
sums of the digit phases, with savings `u₀, c₁, c₂(·)` chosen before `P` (as `thm:ur-uniform`
requires: `c = c(b, d, γ, D₀, r)`, v7.6 l.103). -/
def GowersBoxInput : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ d : ℕ, 1 ≤ d → ∀ γ : ℝ, (∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) →
  ∀ D₀ r : ℕ, 2 ≤ r →
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ → ℝ, (∀ u, 0 < u → 0 < c₂ u) ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
        GowersSingle b P γ r u₀ c₁ D₀ ∧ ∀ u : ℝ, 0 < u → GowersPair b P γ r u (c₂ u) D₀

/-! ### Gowers box ⟹ cube box -/

theorem cubeSingle_of_gowersSingle (b : ℕ) (P : ℤ[X]) (γ : ℝ) (r : ℕ) (u₀ c : ℝ) (D : ℕ)
    (h : GowersSingle b P γ r u₀ c D) :
    CubeSingle b P γ r u₀ ((r + 2 : ℝ) * c / 2 ^ (r + 1)) D := by
  obtain ⟨C, X₁, hC⟩ := h
  refine ⟨2 * max 1 C, X₁, fun X hX k hk hku a a' ha haa ha' R hR => ?_⟩
  refine ⟨a' - a, by omega, le_rfl, ?_⟩
  have hY : 1 ≤ a' - a := by omega
  have hYX : a' - a ≤ X := by omega
  have hX0 : (0 : ℝ) < X := by
    have : 1 ≤ X := by omega
    exact_mod_cast this
  have hsq := scaled_locCube_sq_le r (a' - a) hY (win (psi1 b P γ k R) a (a' - a))
    (win_supp _ a (a' - a))
  have hG := hC X hX k hk hku a a' ha haa ha' R hR
  set T := ((a' - a : ℕ) : ℝ) ^ (2 ^ r) * locCube r (win (psi1 b P γ k R) a (a' - a)) (a' - a)
    (a' - a) with hT
  have hT0 : 0 ≤ T := mul_nonneg (by positivity) (locCube_nonneg _ _ _ _)
  set Z := ((X : ℝ) ^ (1 - (r + 2 : ℝ) * c / 2 ^ (r + 1))) ^ (2 ^ r) with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have hYXr : ((a' - a : ℕ) : ℝ) ^ (2 ^ (r + 1) - (r + 2)) ≤ (X : ℝ) ^ (2 ^ (r + 1) - (r + 2)) :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hYX) _
  have key : T ^ 2 ≤ C * Z ^ 2 := by
    calc T ^ 2 ≤ ((a' - a : ℕ) : ℝ) ^ (2 ^ (r + 1) - (r + 2)) *
          ‖gowersZ (r + 1) (win (psi1 b P γ k R) a (a' - a)) (a' - a)‖ := hsq
      _ ≤ (X : ℝ) ^ (2 ^ (r + 1) - (r + 2)) * (C * ((X : ℝ) ^ (1 - c)) ^ (r + 2)) :=
          mul_le_mul hYXr hG (norm_nonneg _) (by positivity)
      _ = C * ((X : ℝ) ^ (2 ^ (r + 1) - (r + 2)) * ((X : ℝ) ^ (1 - c)) ^ (r + 2)) := by ring
      _ = C * Z ^ 2 := by rw [rpow_combine (X : ℝ) hX0 r c]
  have key4 : T ^ 2 ≤ 2 ^ 2 * (C * Z ^ 2) := by nlinarith [sq_nonneg T]
  exact le_of_pow_le_two_pow 2 (by norm_num) T Z C hT0 hZ0 key4

theorem cubePair_of_gowersPair (b : ℕ) (P : ℤ[X]) (γ : ℝ) (r : ℕ) (u c : ℝ) (D : ℕ)
    (h : GowersPair b P γ r u c D) :
    CubePair b P γ r u ((r + 2 : ℝ) * c / 2 ^ (r + 1)) D := by
  obtain ⟨C, X₂, hC⟩ := h
  refine ⟨2 * max 1 C, max X₂ 1, fun X hX K hKu hKX a a' haa R hR => ?_⟩
  have hX1 : 1 ≤ X := le_of_max_le_right hX
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX1
  refine ⟨fun k₁ k₂ => a' k₁ k₂ - a k₁ k₂,
    fun k₁ k₂ hlt => ⟨show 1 ≤ a' k₁ k₂ - a k₁ k₂ by omega, le_rfl⟩, ?_⟩
  have hG := hC X (le_of_max_le_left hX) K hKu hKX a a' haa R hR
  set m := 2 ^ (r + 1) - (r + 2) with hm
  set G : ℕ → ℕ → ℝ := fun k₁ k₂ =>
    ‖gowersZ (r + 1) (win (psi2 b P γ k₁ k₂ (R k₁ k₂)) (a k₁ k₂) (a' k₁ k₂ - a k₁ k₂))
      (a' k₁ k₂ - a k₁ k₂)‖ with hGdef
  set T : ℕ → ℕ → ℝ := fun k₁ k₂ =>
    ((a' k₁ k₂ - a k₁ k₂ : ℕ) : ℝ) ^ (2 ^ r) *
      locCube r (win (psi2 b P γ k₁ k₂ (R k₁ k₂)) (a k₁ k₂) (a' k₁ k₂ - a k₁ k₂))
        (a' k₁ k₂ - a k₁ k₂) (a' k₁ k₂ - a k₁ k₂) with hTdef
  have hT0 : ∀ k₁ k₂, 0 ≤ T k₁ k₂ := fun k₁ k₂ =>
    mul_nonneg (by positivity) (locCube_nonneg _ _ _ _)
  have hTG : ∀ k₁ k₂, T k₁ k₂ ^ 2 ≤ (X : ℝ) ^ m * G k₁ k₂ := by
    intro k₁ k₂
    rcases Nat.eq_zero_or_pos (a' k₁ k₂ - a k₁ k₂) with h0 | hpos
    · have : T k₁ k₂ = 0 := by
        simp only [hTdef, h0, Nat.cast_zero]
        rw [zero_pow (by positivity), zero_mul]
      rw [this]
      have : 0 ≤ (X : ℝ) ^ m * G k₁ k₂ := mul_nonneg (by positivity) (norm_nonneg _)
      nlinarith
    · have hYX : a' k₁ k₂ - a k₁ k₂ ≤ X := by
        have := haa k₁ k₂; omega
      have hsq := scaled_locCube_sq_le r (a' k₁ k₂ - a k₁ k₂) hpos
        (win (psi2 b P γ k₁ k₂ (R k₁ k₂)) (a k₁ k₂) (a' k₁ k₂ - a k₁ k₂)) (win_supp _ _ _)
      refine hsq.trans ?_
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hYX) _) (norm_nonneg _)
  -- Cauchy over the `K × K` pairs
  set s := (Ico K (2 * K)) ×ˢ (Ico K (2 * K)) with hsdef
  have hsum_eq : ∀ f : ℕ → ℕ → ℝ, ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ Ico K (2 * K), f k₁ k₂
      = ∑ p ∈ s, f p.1 p.2 := fun f => by rw [hsdef, Finset.sum_product']
  have hcard : (s.card : ℝ) = (K : ℝ) ^ 2 := by
    rw [hsdef, Finset.card_product, Nat.card_Ico]
    have : 2 * K - K = K := by omega
    rw [this]; push_cast; ring
  rw [hsum_eq]
  set Stot := ∑ p ∈ s, T p.1 p.2 with hStot
  have hS0 : 0 ≤ Stot := sum_nonneg fun p _ => hT0 p.1 p.2
  set Z := ((X : ℝ) ^ (1 - (r + 2 : ℝ) * c / 2 ^ (r + 1))) ^ (2 ^ r) with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have hCS : Stot ^ 2 ≤ (K : ℝ) ^ 2 * ∑ p ∈ s, T p.1 p.2 ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := s) (f := fun p => T p.1 p.2)
    rwa [hcard] at this
  have hGs : ∑ p ∈ s, G p.1 p.2 ≤ C * (K : ℝ) ^ 2 * ((X : ℝ) ^ (1 - c)) ^ (r + 2) := by
    rw [← hsum_eq]; exact hG
  have key : Stot ^ 2 ≤ C * ((K : ℝ) ^ 2 * Z) ^ 2 := by
    calc Stot ^ 2 ≤ (K : ℝ) ^ 2 * ∑ p ∈ s, T p.1 p.2 ^ 2 := hCS
      _ ≤ (K : ℝ) ^ 2 * ∑ p ∈ s, (X : ℝ) ^ m * G p.1 p.2 :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => hTG p.1 p.2) (by positivity)
      _ = (K : ℝ) ^ 2 * ((X : ℝ) ^ m * ∑ p ∈ s, G p.1 p.2) := by rw [← mul_sum]
      _ ≤ (K : ℝ) ^ 2 * ((X : ℝ) ^ m * (C * (K : ℝ) ^ 2 * ((X : ℝ) ^ (1 - c)) ^ (r + 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGs (by positivity))
            (by positivity)
      _ = C * ((K : ℝ) ^ 2) ^ 2 * ((X : ℝ) ^ m * ((X : ℝ) ^ (1 - c)) ^ (r + 2)) := by ring
      _ = C * ((K : ℝ) ^ 2 * Z) ^ 2 := by rw [hm, rpow_combine (X : ℝ) hX0 r c]; ring
  have key4 : Stot ^ 2 ≤ 2 ^ 2 * (C * ((K : ℝ) ^ 2 * Z) ^ 2) := by nlinarith [sq_nonneg Stot]
  have := le_of_pow_le_two_pow 2 (by norm_num) Stot ((K : ℝ) ^ 2 * Z) C hS0 (by positivity) key4
  calc Stot ≤ 2 * max 1 C * ((K : ℝ) ^ 2 * Z) := this
    _ = 2 * max 1 C * (K : ℝ) ^ 2 * Z := by ring

/-- **Local Gowers box ⟹ cube box.** -/
theorem cubeBox_of_gowersBox (h : GowersBoxInput) : CubeBoxInput := by
  intro b hb d hd γ hγ D₀ r hr
  obtain ⟨u₀, hu₀, c₁, hc₁, c₂, hc₂, hP⟩ := h b hb d hd γ hγ D₀ r hr
  refine ⟨u₀, hu₀, (r + 2 : ℝ) * c₁ / 2 ^ (r + 1), by positivity,
    fun u => (r + 2 : ℝ) * c₂ u / 2 ^ (r + 1), fun u hu => by have := hc₂ u hu; positivity,
    fun P hPd hPl => ?_⟩
  obtain ⟨hS, hPair⟩ := hP P hPd hPl
  exact ⟨cubeSingle_of_gowersSingle b P γ r u₀ c₁ D₀ hS,
    fun u hu => cubePair_of_gowersPair b P γ r u (c₂ u) D₀ (hPair u hu)⟩

/-! ### Final theorems from the local Gowers box -/

/-- **`thm:ur-uniform`** (exact frozen spec `H4P.SpecHL.ur_uniform`) from the local Gowers box. -/
theorem ur_uniform_of_gowersBox (h : GowersBoxInput) : type_of% @H4P.SpecHL.ur_uniform :=
  ur_uniform_of_cubeBox (cubeBox_of_gowersBox h)

/-- **`cor:prime-tuples`** (exact frozen spec) from the local Gowers box and [KKL26, Thm 1.1]. -/
theorem prime_tuples_of_gowersBox_and_KKL26 (h : GowersBoxInput) (hKKL : KKL26_PolyPET) :
    type_of% @H4P.SpecHL.prime_tuples :=
  prime_tuples_of_cubeBox_and_KKL26 (cubeBox_of_gowersBox h) hKKL

/-- **`lem:dual-insert`** (its conclusion, `DualBoxInput`) from the local Gowers box. -/
theorem dual_insert_of_gowersBox (h : GowersBoxInput) : DualBoxInput :=
  dual_insert_of_cubeBox (cubeBox_of_gowersBox h)

end H4P.HL.UR.DC.CB

#print axioms H4P.HL.UR.DC.CB.gowersZ_eq_of_le
#print axioms H4P.HL.UR.DC.CB.locCube_sq_mul_le
#print axioms H4P.HL.UR.DC.CB.scaled_locCube_sq_le
#print axioms H4P.HL.UR.DC.CB.cubeSingle_of_gowersSingle
#print axioms H4P.HL.UR.DC.CB.cubePair_of_gowersPair
#print axioms H4P.HL.UR.DC.CB.cubeBox_of_gowersBox
#print axioms H4P.HL.UR.DC.CB.ur_uniform_of_gowersBox
#print axioms H4P.HL.UR.DC.CB.prime_tuples_of_gowersBox_and_KKL26
#print axioms H4P.HL.UR.DC.CB.dual_insert_of_gowersBox
