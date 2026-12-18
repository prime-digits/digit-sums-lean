import DigitSums.H4P.HL.E.R8c_Sieve2

/-!
# Seat r8c: the `ν`-average as a weighted mean of GY sums (paper l.317–323)

`nuAvg_decomp`: for one system, with `Cset K = [-K, K]^L` the wrap patterns,
`nuAvg = ∑_c w_c · GYSum(ω_c) + Err`, `w_c ≥ 0`, `∑ w_c = 1`, and
`|Err| ≤ Nc^ρ Cχ^{2ρ} (2K+1)^L (m+1) · 2 ⌊R⌋^{4ρ} (1 + 2L(d+1)) / ms` where `ρ = |S|`, `Nc =
φ(W)/W · log R`, `Cχ ≥ sup|χ|` and `ms` is a lower bound for all side lengths of the box. This is
a fixed-parameter statement; the asymptotics are in `R8c_Sieve4`.

No Input is used.
-/

open Finset Function

namespace H4P.HL.E.R8c

open H4P.HL.D.R8 H4P.HL.E.R8

variable {L m : ℕ}

/-- The wrap patterns `[-K, K]^L`. -/
def Cset (L K : ℕ) : Finset (Fin L → ℤ) := Fintype.piFinset fun _ => Icc (-(K : ℤ)) K

theorem card_Cset (L K : ℕ) : #(Cset L K) = (2 * K + 1) ^ L := by
  unfold Cset
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
  congr 1
  omega

variable (w b r : ℕ) (y u : ℤ) (N : ℕ) (P : Fin L → MvPolynomial (Fin m) ℤ) (jj : Fin L → ℕ)

/-- The cell of `z`. -/
noncomputable def cz (z : Fin (m + 1) → ℤ) : Fin L → ℤ := fun i => (Gz P i z - 1) / (N : ℤ)

theorem cz_cell (hN : 0 < N) (z : Fin (m + 1) → ℤ) (i : Fin L) :
    cz N P z i * N ≤ Gz P i z - 1 ∧ Gz P i z - 1 ≤ cz N P z i * N + ((N : ℤ) - 1) :=
  (cell_iff (by exact_mod_cast hN) _ _).mpr rfl

theorem indC_eq (hN : 0 < N) (c : Fin L → ℤ) (z : Fin (m + 1) → ℤ) :
    indC N P c z = if c = cz N P z then 1 else 0 := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  unfold indC
  by_cases h : c = cz N P z
  · rw [if_pos h]
    refine prod_eq_one fun i _ => ?_
    have := (cell_iff hN' (c i) (Gz P i z - 1)).mpr (by rw [h]; rfl)
    rw [if_pos this.1, if_pos this.2, one_mul]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ cz N P z i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    refine prod_eq_zero (mem_univ i) ?_
    by_cases h1 : c i * N ≤ Gz P i z - 1
    · by_cases h2 : Gz P i z - 1 ≤ c i * N + ((N : ℤ) - 1)
      · exact absurd ((cell_iff hN' _ _).mp ⟨h1, h2⟩) hi
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

theorem sum_indC_psi (hN : 0 < N) (K : ℕ) (z : Fin (m + 1) → ℤ) (hz : cz N P z ∈ Cset L K)
    (S : Finset (Fin L × Bool)) (dd dd' : S → ℕ) :
    ∑ c ∈ Cset L K, indC N P c z * psiC w b r y u N P jj c S dd dd' z =
      psiC w b r y u N P jj (cz N P z) S dd dd' z := by
  simp_rw [indC_eq N P hN, ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq']
  rw [if_pos hz]

theorem sum_indC (hN : 0 < N) (K : ℕ) (z : Fin (m + 1) → ℤ) (hz : cz N P z ∈ Cset L K) :
    ∑ c ∈ Cset L K, indC N P c z = 1 := by
  simp_rw [indC_eq N P hN]
  rw [sum_ite_eq']
  rw [if_pos hz]

theorem cz_mem (hN : 0 < N) (K : ℕ) (z : Fin (m + 1) → ℤ) (hx : z 0 ∈ Icc 1 (N : ℤ))
    (hP : ∀ i, |MvPolynomial.eval (Fin.tail z) (P i)| ≤ K * N) : cz N P z ∈ Cset L K := by
  unfold Cset
  rw [Fintype.mem_piFinset]
  intro i
  obtain ⟨h1, h2⟩ := cz_cell N P hN z i
  rw [mem_Icc] at hx ⊢
  obtain ⟨he1, he2⟩ := abs_le.mp (hP i)
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  unfold Gz at h1 h2
  constructor
  · by_contra hc
    push Not at hc
    have : (cz N P z i + K + 1) * N ≤ 0 := by
      have : cz N P z i + K + 1 ≤ 0 := by omega
      nlinarith
    nlinarith
  · by_contra hc
    push Not at hc
    have : 0 ≤ (cz N P z i - K - 1) * N := by
      have : 0 ≤ cz N P z i - K - 1 := by omega
      nlinarith
    nlinarith

/-! ## The pointwise expansion -/

theorem gyWeight_eq_zero {χ : ℝ → ℝ} {R : ℝ} {W e : ℕ} (he : ¬ Squarefree e) :
    gyWeight χ R W e = 0 := by
  unfold gyWeight
  rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree he]
  simp

theorem nA_coprime (hW : 1 < primorial w) (hb : ∀ i, Nat.Coprime (bJ b r (jj i)) (primorial w))
    (a : Fin L × Bool) (z : Fin (m + 1) → ℤ) :
    nA w b r y u N P jj a z ≠ 0 ∧
      Nat.Coprime (nA w b r y u N P jj a z).natAbs (primorial w) := by
  have h0 : IsCoprime ((bJ b r (jj a.1) : ℕ) : ℤ) ((primorial w : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (hb a.1)
  have h1 := h0.add_mul_left_left (u + wrapN N (Gz P a.1 z) + (if a.2 then y else 0))
  have heq : nA w b r y u N P jj a z = ((bJ b r (jj a.1) : ℕ) : ℤ) +
      ((primorial w : ℕ) : ℤ) * (u + wrapN N (Gz P a.1 z) + (if a.2 then y else 0)) := by
    unfold nA; ring
  rw [← heq] at h1
  constructor
  · intro hz
    rw [hz, isCoprime_zero_left, Int.isUnit_iff] at h1
    rcases h1 with h1 | h1 <;> omega
  · have := Int.isCoprime_iff_gcd_eq_one.mp h1
    exact this

theorem prod_nuAt_eq (χ : ℝ → ℝ) (hχ : ∀ t : ℝ, 1 < |t| → χ t = 0) {R : ℝ} (hR : 1 < R)
    (hW : 1 < primorial w) (hb : ∀ i, Nat.Coprime (bJ b r (jj i)) (primorial w))
    (hN : 0 < N) (K : ℕ) (S : Finset (Fin L × Bool)) (z : Fin (m + 1) → ℤ)
    (hz : cz N P z ∈ Cset L K) :
    ∏ a ∈ S, nuAt χ w R b r y u N P jj (z 0) (Fin.tail z) a =
      ((Nat.totient (primorial w) : ℝ) / primorial w * Real.log R) ^ #S *
        ∑ dd ∈ Fintype.piFinset (fun _ : S => Icc 1 ⌊R⌋₊),
          ∑ dd' ∈ Fintype.piFinset (fun _ : S => Icc 1 ⌊R⌋₊),
            (∏ a, gyWeight χ R (primorial w) (dd a) * gyWeight χ R (primorial w) (dd' a)) *
              ∑ c ∈ Cset L K, indC N P c z * psiC w b r y u N P jj c S dd dd' z := by
  set Nc := (Nat.totient (primorial w) : ℝ) / primorial w * Real.log R with hNc
  have hnu : ∀ a : Fin L × Bool, nuAt χ w R b r y u N P jj (z 0) (Fin.tail z) a =
      Nc * (∑ e ∈ Icc 1 ⌊R⌋₊, gyWeight χ R (primorial w) e *
        (if (e : ℤ) ∣ nA w b r y u N P jj a z then 1 else 0)) ^ 2 := by
    intro a
    obtain ⟨hne, hco⟩ := nA_coprime w b r y u N P jj hW hb a z
    rw [← sieveSum_expand χ hχ hR _ hne hco]
    rfl
  rw [← Finset.prod_coe_sort S]
  simp_rw [hnu]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_coe, prod_sq_sum]
  congr 1
  refine sum_congr rfl fun dd _ => sum_congr rfl fun dd' _ => ?_
  have hsplit : ∏ a : S, (gyWeight χ R (primorial w) (dd a) *
        (if (dd a : ℤ) ∣ nA w b r y u N P jj a.1 z then (1 : ℝ) else 0)) *
      (gyWeight χ R (primorial w) (dd' a) *
        (if (dd' a : ℤ) ∣ nA w b r y u N P jj a.1 z then (1 : ℝ) else 0)) =
      (∏ a : S, gyWeight χ R (primorial w) (dd a) * gyWeight χ R (primorial w) (dd' a)) *
        ∏ a : S, ((if (dd a : ℤ) ∣ nA w b r y u N P jj a.1 z then (1 : ℝ) else 0) *
          (if (dd' a : ℤ) ∣ nA w b r y u N P jj a.1 z then 1 else 0)) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun a _ => by ring
  rw [hsplit]
  by_cases hsq : ∀ a, Squarefree (dd a) ∧ Squarefree (dd' a)
  · rw [prod_ind_eq_psi w b r y u N P jj hN (cz N P z) z (cz_cell N P hN z) S dd dd' hsq,
      sum_indC_psi w b r y u N P jj hN K z hz]
  · push Not at hsq
    obtain ⟨a, ha⟩ := hsq
    have h0 : ∏ a : S, gyWeight χ R (primorial w) (dd a) * gyWeight χ R (primorial w) (dd' a)
        = 0 := by
      refine prod_eq_zero (mem_univ a) ?_
      by_cases h1 : Squarefree (dd a)
      · rw [gyWeight_eq_zero (ha h1), mul_zero]
      · rw [gyWeight_eq_zero h1, zero_mul]
    rw [h0, zero_mul, zero_mul]

/-! ## The error for one `(d, d', c)` -/

theorem err_one {d : ℕ} (hdeg : ∀ i, (P i).totalDegree ≤ d) (a₁ a₂ : ℤ) (h12 : a₁ ≤ a₂)
    (t : Fin m → ℤ) (M : Fin m → ℕ) (hM : ∀ j, 1 ≤ M j) {ms : ℝ} (hms : 0 < ms)
    (hmsI : ms ≤ #(Icc a₁ a₂)) (hmsM : ∀ j, ms ≤ M j) (c : Fin L → ℤ)
    (S : Finset (Fin L × Bool)) (dd dd' : S → ℕ) :
    |∑ z ∈ Fintype.piFinset (fun i => Icc (loZ a₁ t i) (hiZ a₂ t M i)),
        indC N P c z * psiC w b r y u N P jj c S dd dd' z -
      (∑ z ∈ Fintype.piFinset (fun i => Icc (loZ a₁ t i) (hiZ a₂ t M i)), indC N P c z) *
        ∏ p ∈ (∏ a, dd a * dd' a).primeFactors,
          omegaSys w b r y u N P jj c S p (univ.filter fun a => p ∣ dd a * dd' a)| ≤
      (m + 1) * ((#(Fintype.piFinset (fun i => Icc (loZ a₁ t i) (hiZ a₂ t M i))) : ℝ) *
        (2 * ((∏ p ∈ (∏ a, dd a * dd' a).primeFactors, p : ℕ) : ℝ) *
          (1 + 2 * L * (d + 1))) / ms) := by
  set D := ∏ p ∈ (∏ a, dd a * dd' a).primeFactors, p with hD
  have hD0 : 0 < D := prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hn : ∀ j, loZ a₁ t j ≤ hiZ a₂ t M j := by
    refine Fin.cases ?_ (fun j => ?_)
    · simpa [loZ, hiZ] using h12
    · simp only [loZ, hiZ, Fin.cons_succ]
      have := hM j
      omega
  have hmain := equi_main hD0 (psiC_per w b r y u N P jj c S dd dd')
    (fun z => abs_le.mpr ⟨by linarith [(psiC_mem w b r y u N P jj c S dd dd' z).1],
      (psiC_mem w b r y u N P jj c S dd dd' z).2⟩)
    (loZ a₁ t) (hiZ a₂ t M) hn (indC N P c) (indC_mem N P c)
    (V := 2 * L * (d + 1)) (fun z j => tv_indC N P hdeg c z j _ _)
  rw [cube_avg_psi] at hmain
  refine hmain.trans ?_
  have hside : ∀ j : Fin (m + 1), ms ≤ ((hiZ a₂ t M j + 1 - loZ a₁ t j).toNat : ℝ) := by
    refine Fin.cases ?_ (fun j => ?_)
    · rw [side_zero]; exact hmsI
    · rw [side_succ]; exact hmsM j
  have hnum : 0 ≤ (#(Fintype.piFinset (fun i => Icc (loZ a₁ t i) (hiZ a₂ t M i))) : ℝ) *
      (2 * (D : ℝ) * (1 + 2 * L * (d + 1))) := by positivity
  calc ∑ j : Fin (m + 1), (#(Fintype.piFinset (fun i => Icc (loZ a₁ t i) (hiZ a₂ t M i))) : ℝ) *
        (2 * (D : ℝ) * (1 + 2 * L * (d + 1))) / ((hiZ a₂ t M j + 1 - loZ a₁ t j).toNat : ℝ)
      ≤ ∑ _j : Fin (m + 1), (#(Fintype.piFinset (fun i => Icc (loZ a₁ t i) (hiZ a₂ t M i))) : ℝ) *
        (2 * (D : ℝ) * (1 + 2 * L * (d + 1))) / ms := by
        refine sum_le_sum fun j _ => ?_
        exact div_le_div_of_nonneg_left hnum hms (hside j)
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring


/-! ## Bounds on the weights -/

theorem abs_gyWeight_le {χ : ℝ → ℝ} {Cχ : ℝ} (hCχ : ∀ t, |χ t| ≤ Cχ) (R : ℝ) (W e : ℕ) :
    |gyWeight χ R W e| ≤ Cχ := by
  unfold gyWeight
  split_ifs
  · rw [abs_mul]
    have h1 : |(ArithmeticFunction.moebius e : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have h2 := hCχ (Real.log e / Real.log R)
    calc |(ArithmeticFunction.moebius e : ℝ)| * |χ (Real.log e / Real.log R)| ≤ 1 * Cχ :=
          mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = Cχ := one_mul _
  · rw [abs_zero]; exact (abs_nonneg _).trans (hCχ 0)

theorem abs_Lambda_le {χ : ℝ → ℝ} {Cχ : ℝ} (hCχ : ∀ t, |χ t| ≤ Cχ) (R : ℝ) (W : ℕ)
    {S : Finset (Fin L × Bool)} (dd dd' : S → ℕ) :
    |∏ a, gyWeight χ R W (dd a) * gyWeight χ R W (dd' a)| ≤ (Cχ ^ 2) ^ #S := by
  rw [abs_prod]
  have hC : 0 ≤ Cχ := (abs_nonneg _).trans (hCχ 0)
  calc ∏ a, |gyWeight χ R W (dd a) * gyWeight χ R W (dd' a)| ≤ ∏ _a : S, Cχ ^ 2 := by
        refine prod_le_prod₀ (fun a _ => abs_nonneg _) fun a _ => ?_
        rw [abs_mul, sq]
        exact mul_le_mul (abs_gyWeight_le hCχ R W _) (abs_gyWeight_le hCχ R W _)
          (abs_nonneg _) hC
    _ = (Cχ ^ 2) ^ #S := by rw [prod_const, card_univ, Fintype.card_coe]

theorem rad_le {S : Finset (Fin L × Bool)} {B : ℕ} (dd dd' : S → ℕ)
    (hdd : dd ∈ Fintype.piFinset (fun _ : S => Icc 1 B))
    (hdd' : dd' ∈ Fintype.piFinset (fun _ : S => Icc 1 B)) :
    ((∏ p ∈ (∏ a, dd a * dd' a).primeFactors, p : ℕ) : ℝ) ≤ (B : ℝ) ^ (2 * #S) := by
  rw [Fintype.mem_piFinset] at hdd hdd'
  have hpos : 0 < ∏ a, dd a * dd' a := prod_pos fun a _ =>
    Nat.mul_pos (mem_Icc.mp (hdd a)).1 (mem_Icc.mp (hdd' a)).1
  have h1 := Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd _)
  have h2 : ∏ a, dd a * dd' a ≤ ∏ _a : S, B * B :=
    prod_le_prod fun a _ => Nat.mul_le_mul (mem_Icc.mp (hdd a)).2 (mem_Icc.mp (hdd' a)).2
  rw [prod_const, card_univ, Fintype.card_coe, ← sq, ← pow_mul] at h2
  exact_mod_cast h1.trans h2

/-! ## The decomposition -/

theorem nuAvg_decomp {d : ℕ} (χ : ℝ → ℝ) (hχ : ∀ t : ℝ, 1 < |t| → χ t = 0) {Cχ : ℝ}
    (hCχ : ∀ t, |χ t| ≤ Cχ) {R : ℝ} (hR : 1 < R) (hW : 1 < primorial w)
    (hb : ∀ i, Nat.Coprime (bJ b r (jj i)) (primorial w)) (hN : 0 < N)
    (hdeg : ∀ i, (P i).totalDegree ≤ d) (a₁ a₂ : ℤ) (h12 : a₁ ≤ a₂)
    (hI : Icc a₁ a₂ ⊆ Icc 1 (N : ℤ)) (t : Fin m → ℤ) (M : Fin m → ℕ) (hM : ∀ j, 1 ≤ M j)
    {ms : ℝ} (hms : 0 < ms) (hmsI : ms ≤ #(Icc a₁ a₂)) (hmsM : ∀ j, ms ≤ M j) (K : ℕ)
    (hP : ∀ i, ∀ mv ∈ boxM t M, |MvPolynomial.eval mv (P i)| ≤ K * N)
    (S : Finset (Fin L × Bool)) :
    ∃ wt : (Fin L → ℤ) → ℝ, (∀ c, 0 ≤ wt c) ∧ ∑ c ∈ Cset L K, wt c = 1 ∧
      |nuAvg χ w R b r y u N (Icc a₁ a₂) t M P jj S -
          ∑ c ∈ Cset L K, wt c * GYSum χ R w (omegaSys w b r y u N P jj c S)| ≤
        ((Nat.totient (primorial w) : ℝ) / primorial w * Real.log R) ^ #S * (Cχ ^ 2) ^ #S *
          ((2 * K + 1) ^ L : ℕ) *
          ((m + 1) * (2 * (⌊R⌋₊ : ℝ) ^ (4 * #S) * (1 + 2 * L * (d + 1)) / ms)) := by
  classical
  set Z := Fintype.piFinset (fun i => Icc (loZ a₁ t i) (hiZ a₂ t M i)) with hZ
  set Nc := (Nat.totient (primorial w) : ℝ) / primorial w * Real.log R with hNc
  set DD := Fintype.piFinset (fun _ : S => Icc 1 ⌊R⌋₊) with hDD
  set Λ : (S → ℕ) → (S → ℕ) → ℝ := fun dd dd' =>
    ∏ a, gyWeight χ R (primorial w) (dd a) * gyWeight χ R (primorial w) (dd' a) with hΛ
  set ψ := fun c dd dd' z => psiC w b r y u N P jj c S dd dd' z with hψ
  set av : (Fin L → ℤ) → (S → ℕ) → (S → ℕ) → ℝ := fun c dd dd' =>
    ∏ p ∈ (∏ a, dd a * dd' a).primeFactors,
      omegaSys w b r y u N P jj c S p (univ.filter fun a => p ∣ dd a * dd' a) with hav
  set Ic : (Fin L → ℤ) → ℝ := fun c => ∑ z ∈ Z, indC N P c z with hIc
  have hn : ∀ j, loZ a₁ t j ≤ hiZ a₂ t M j := by
    refine Fin.cases ?_ (fun j => ?_)
    · simpa [loZ, hiZ] using h12
    · simp only [loZ, hiZ, Fin.cons_succ]
      have := hM j
      omega
  have hZpos : (0 : ℝ) < #Z := by
    have : loZ a₁ t ∈ Z := by
      rw [hZ, Fintype.mem_piFinset]; intro i; exact mem_Icc.mpr ⟨le_rfl, hn i⟩
    exact_mod_cast card_pos.mpr ⟨_, this⟩
  have hNc0 : 0 ≤ Nc := by
    have : 0 ≤ Real.log R := Real.log_nonneg hR.le
    positivity
  -- membership of the cell of each `z ∈ Z`
  have hczZ : ∀ z ∈ Z, cz N P z ∈ Cset L K := by
    intro z hz
    rw [hZ, Fin.mem_piFinset_iff_zero_tail] at hz
    have hz0 : z 0 ∈ Icc a₁ a₂ := by simpa [loZ, hiZ] using hz.1
    have hzt : Fin.tail z ∈ boxM t M := by
      have h2 := hz.2
      rw [Fintype.mem_piFinset] at h2
      unfold boxM
      rw [Fintype.mem_piFinset]
      intro j
      simpa [Fin.tail, loZ, hiZ] using h2 j
    exact cz_mem N P hN K z (hI hz0) fun i => hP i _ hzt
  -- the weights
  refine ⟨fun c => Ic c / #Z, fun c => div_nonneg
    (sum_nonneg fun z _ => (indC_mem N P c z).1) hZpos.le, ?_, ?_⟩
  · rw [← sum_div, div_eq_one_iff_eq hZpos.ne', hIc]
    simp only
    rw [sum_comm]
    rw [sum_congr rfl fun z hz => sum_indC N P hN K z (hczZ z hz)]
    simp
  -- (a) the `ν`-average
  have ha : nuAvg χ w R b r y u N (Icc a₁ a₂) t M P jj S =
      (1 / #Z) * (Nc ^ #S * ∑ dd ∈ DD, ∑ dd' ∈ DD, Λ dd dd' *
        ∑ c ∈ Cset L K, ∑ z ∈ Z, indC N P c z * ψ c dd dd' z) := by
    unfold nuAvg
    rw [sum_box]
    have hc := card_box a₁ a₂ t M
    rw [← hZ] at hc
    rw [show (1 / (#(Icc a₁ a₂) : ℝ)) * (1 / #(boxM t M)) = 1 / #Z by
      rw [hc, one_div_mul_one_div]]
    congr 1
    rw [sum_congr rfl fun z hz =>
      prod_nuAt_eq w b r y u N P jj χ hχ hR hW hb hN K S z (hczZ z hz)]
    rw [← mul_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun dd _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun dd' _ => ?_
    rw [← mul_sum]
    congr 1
    rw [sum_comm]
  -- (b) the weighted GY sums
  have hb' : ∑ c ∈ Cset L K, Ic c / #Z * GYSum χ R w (omegaSys w b r y u N P jj c S) =
      (1 / #Z) * (Nc ^ #S * ∑ dd ∈ DD, ∑ dd' ∈ DD, Λ dd dd' *
        ∑ c ∈ Cset L K, Ic c * av c dd dd') := by
    unfold GYSum
    rw [Fintype.card_coe]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun dd _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun dd' _ => ?_
    refine sum_congr rfl fun c _ => ?_
    simp only [hav, hΛ]
    ring
  have hdiff : nuAvg χ w R b r y u N (Icc a₁ a₂) t M P jj S -
      ∑ c ∈ Cset L K, Ic c / #Z * GYSum χ R w (omegaSys w b r y u N P jj c S) =
      (1 / #Z) * (Nc ^ #S * ∑ dd ∈ DD, ∑ dd' ∈ DD, Λ dd dd' *
        ∑ c ∈ Cset L K, (∑ z ∈ Z, indC N P c z * ψ c dd dd' z - Ic c * av c dd dd')) := by
    rw [ha, hb']
    simp only [sum_sub_distrib, mul_sub]
  rw [hdiff]
  -- the bound
  set E := (m + 1) * ((#Z : ℝ) * (2 * (⌊R⌋₊ : ℝ) ^ (2 * #S) * (1 + 2 * L * (d + 1))) / ms)
    with hE
  have hG : ∀ dd ∈ DD, ∀ dd' ∈ DD, ∀ c,
      |∑ z ∈ Z, indC N P c z * ψ c dd dd' z - Ic c * av c dd dd'| ≤ E := by
    intro dd hdd dd' hdd' c
    refine (err_one w b r y u N P jj hdeg a₁ a₂ h12 t M hM hms hmsI hmsM c S dd dd').trans ?_
    have hD := rad_le dd dd' hdd hdd'
    have h1 : (0 : ℝ) ≤ 1 + 2 * L * (d + 1) := by positivity
    rw [hE]
    gcongr
  have hCχ0 : 0 ≤ Cχ := (abs_nonneg _).trans (hCχ 0)
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  calc |1 / (#Z : ℝ) * (Nc ^ #S * ∑ dd ∈ DD, ∑ dd' ∈ DD, Λ dd dd' *
        ∑ c ∈ Cset L K, (∑ z ∈ Z, indC N P c z * ψ c dd dd' z - Ic c * av c dd dd'))|
      ≤ 1 / (#Z : ℝ) * (Nc ^ #S * ∑ dd ∈ DD, ∑ dd' ∈ DD, (Cχ ^ 2) ^ #S *
        ∑ c ∈ Cset L K, E) := by
        rw [abs_mul, abs_of_nonneg (by positivity), abs_mul, abs_of_nonneg (by positivity)]
        gcongr
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun dd hdd => ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun dd' hdd' => ?_)
        rw [abs_mul]
        refine mul_le_mul (abs_Lambda_le hCχ R _ dd dd') ?_ (abs_nonneg _) (by positivity)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => hG dd hdd dd' hdd' c)
    _ = _ := by
        have hcard : (#DD : ℝ) = (⌊R⌋₊ : ℝ) ^ #S := by
          rw [hDD, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_coe,
            Nat.card_Icc]
          push_cast; ring_nf
        simp only [sum_const, nsmul_eq_mul, card_Cset]
        rw [hcard, hE]
        field_simp
        ring

end H4P.HL.E.R8c
