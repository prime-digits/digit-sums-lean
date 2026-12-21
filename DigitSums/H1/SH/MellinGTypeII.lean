import DigitSums.H1.SH.MellinGLS

/-!
# R1 (Q13191): the Type II sum with a decaying Mellin weight

`blockSum_good_w`, `typeII_summed_w` are `CoreLam.blockSum_good`, `CoreLam.typeII_summed` with the
sup bound `C1` of the Mellin transform on `[-T1, T1]` replaced by a continuous weight
`φ(t) ≤ min(1, B/(1+|t|))` (`MellinDataW`, `T1 = 2^{I0}`): the large-sieve cost `(M + sR²T)` is
paid per dyadic layer in `t`, so `T1` enters only through the number `I0 + 1` of layers.
-/
open Finset MeasureTheory Complex
noncomputable section
namespace DigitSums.H1.SH
namespace CoreLam

/-- Mellin data with a decaying weight `φ` in place of the sup bound `C1`. -/
structure MellinDataW (Qs : Finset ℕ) (Fq Ftq : ℕ → ℝ → ℂ) (φ : ℝ → ℝ) (C2 T1 : ℝ) : Prop where
  integrable : ∀ q ∈ Qs, Integrable (Ftq q)
  cont : ∀ q ∈ Qs, Continuous (Ftq q)
  inv : ∀ q ∈ Qs, ∀ x : ℝ, 0 < x →
    Fq q x = (1 / (2 * Real.pi)) * ∫ t : ℝ, Ftq q t * (x : ℂ) ^ (-((t : ℂ) * I))
  bound1 : ∀ q ∈ Qs, ∀ t, ‖Ftq q t‖ ≤ φ t
  bound2 : ∀ q ∈ Qs, ∀ t, T1 ≤ |t| → ‖Ftq q t‖ ≤ C2 * (1 + |t|) ^ (-(2 : ℝ))


open Classical in
/-- **A good dyadic block, summed over `q, χ, ψ`.** -/
theorem blockSum_good_w (CLS : ℝ) (hCLS : 0 < CLS) (hLS : LSHyp CLS)
    (CK2 ε : ℝ) (hK2 : ∀ X : ℝ, 1 ≤ X → ∀ m : ℕ, 1 ≤ m →
      ∑ q ∈ (Icc 1 ⌊X⌋₊).filter (m ∣ ·), (1 : ℝ) / Nat.totient q ≤ CK2 * X ^ ε / Nat.totient m)
    (s : ℕ) (hs : 1 ≤ s) (Q' : ℝ) (hQ' : 1 / 2 ≤ Q') (Qs : Finset ℕ)
    (hQs : ∀ q ∈ Qs, 1 ≤ q ∧ (q : ℝ) ≤ 2 * Q' ∧ Nat.Coprime q s)
    (N : ℝ) (hN : 1 ≤ N) (Fq Ftq : ℕ → ℝ → ℂ) (C2 : ℝ) (I0 : ℕ)
    (φ : ℝ → ℝ) (hφc : Continuous φ) (B : ℝ) (hB : 1 ≤ B)
    (hφ0 : ∀ t, 0 ≤ φ t) (hφ1 : ∀ t, φ t ≤ 2) (hφB : ∀ t, φ t ≤ B / (1 + |t|))
    (hC2 : 0 ≤ C2) (hCK2 : 0 ≤ CK2) (hMD : MellinDataW Qs Fq Ftq φ C2 ((2 : ℝ) ^ I0))
    (U0 : ℕ) (hU0 : 1 ≤ U0) (a b : ℕ → ℂ) (Ba Bb : ℝ) (hBa : 0 < Ba) (hBb : 0 < Bb)
    (ha : ∀ m : ℕ, (m : ℝ) ≤ 4 * N → ‖a m‖ ≤ Ba) (hb : ∀ k : ℕ, (k : ℝ) ≤ 4 * N → ‖b k‖ ≤ Bb)
    (M K : ℕ) (hM1 : 1 ≤ M) (hK1 : 1 ≤ K) (hMU : U0 < 2 * M) (hKU : U0 < 2 * K)
    (hMK : (M : ℝ) * K < 2 * N) :
    ∑ q ∈ Qs, (1 / (Nat.totient q : ℝ)) * ∑ χ : DirichletCharacter ℂ q,
        ∑ ψ : DirichletCharacter ℂ s,
          ‖∑ m ∈ Ioc M (2 * M), ∑ k ∈ Ioc K (2 * K),
            a m * b k * lamPair χ ψ m * lamPair χ ψ k * Fq q ((m * k : ℕ) : ℝ)‖
      ≤ Ba * Bb * (1 / (2 * Real.pi) * CK2 * (2 * Q') ^ ε * CLS * (I0 + 1) *
            (8 * N + 16 * ((Nat.log 2 ⌊2 * Q'⌋₊ : ℝ) + 1) * Real.sqrt (s * B) *
              Real.sqrt (N / U0) * Real.sqrt (2 * N) + 16 * ⌊2 * Q'⌋₊ * s * B * Real.sqrt (2 * N))
          + Qs.card * s.totient * (C2 * I2 * (2 * N) / (2 * Real.pi))) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  set R0 := ⌊2 * Q'⌋₊ with hR0
  have hR01 : 1 ≤ R0 := Nat.le_floor (by push_cast; linarith)
  set Rs := (Icc 1 R0).filter (fun r => Nat.Coprime r s) with hRs
  have hM0 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hK0 : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hMN : (M : ℝ) < 2 * N := lt_of_le_of_lt (le_mul_of_one_le_right (by positivity) hK0) hMK
  have hKN : (K : ℝ) < 2 * N := lt_of_le_of_lt (le_mul_of_one_le_left (by positivity) hM0) hMK
  set Φψ : (Σ r : ℕ, DirichletCharacter ℂ r) → DirichletCharacter ℂ s → ℝ := fun x ψ =>
    ∫ t in (-((2 : ℝ) ^ I0))..((2 : ℝ) ^ I0), φ t * (‖dirPoly M a x.2 ψ t‖ * ‖dirPoly K b x.2 ψ t‖) with hΦψ
  set Φ : (Σ r : ℕ, DirichletCharacter ℂ r) → ℝ := fun x => ∑ ψ : DirichletCharacter ℂ s, Φψ x ψ
    with hΦ
  have hΦψ0 : ∀ x ψ, 0 ≤ Φψ x ψ := fun x ψ =>
    intervalIntegral.integral_nonneg (by
      have : (0 : ℝ) ≤ (2 : ℝ) ^ I0 := by positivity
      linarith) fun t _ => mul_nonneg (hφ0 t) (by positivity)
  have hΦ0 : ∀ x, 0 ≤ Φ x := fun x => Finset.sum_nonneg fun ψ _ => hΦψ0 x ψ
  set c1 : ℝ := 1 / (2 * Real.pi) with hc1
  set c2 := C2 * I2 * ((M * Ba) * (K * Bb)) / (2 * Real.pi) with hc2
  have hc10 : 0 ≤ c1 := by positivity
  have hc20 : 0 ≤ c2 := by have := I2_nonneg; positivity
  -- Step 1: each block
  have hblock : ∀ q ∈ Qs, ∀ (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ s),
      ‖∑ m ∈ Ioc M (2 * M), ∑ k ∈ Ioc K (2 * K),
          a m * b k * lamPair χ ψ m * lamPair χ ψ k * Fq q ((m * k : ℕ) : ℝ)‖
        ≤ c1 * Φψ (primData χ) ψ + c2 := by
    intro q hq χ ψ
    have hS1 : ∀ m ∈ Ioc M (2 * M), 1 ≤ m := fun m hm => by
      have := (Finset.mem_Ioc.1 hm).1; omega
    have hS2 : ∀ k ∈ Ioc K (2 * K), 1 ≤ k := fun k hk => by
      have := (Finset.mem_Ioc.1 hk).1; omega
    have e : ∑ m ∈ Ioc M (2 * M), ∑ k ∈ Ioc K (2 * K),
          a m * b k * lamPair χ ψ m * lamPair χ ψ k * Fq q ((m * k : ℕ) : ℝ)
        = ∑ m ∈ Ioc M (2 * M), ∑ k ∈ Ioc K (2 * K),
          (a m * lamPair χ ψ m) * (b k * lamPair χ ψ k) * Fq q ((m * k : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => by ring
    rw [e]
    refine (block_mellin_w (Fq q) (Ftq q) (hMD.integrable q hq) (hMD.cont q hq) (hMD.inv q hq)
      φ hφc C2 ((2 : ℝ) ^ I0) (by positivity) hC2 (hMD.bound1 q hq) (hMD.bound2 q hq) _ _ hS1 hS2
      (fun m => a m * lamPair χ ψ m) (fun k => b k * lamPair χ ψ k)).trans ?_
    have hA : ∀ t : ℝ, ∑ m ∈ Ioc M (2 * M), (a m * lamPair χ ψ m) * (m : ℂ) ^ (-((t : ℂ) * I))
        = dirPoly M a χ.primitiveCharacter ψ t := fun t =>
      Finset.sum_congr rfl fun m _ => by simp only [lamPair]; ring
    have hB : ∀ t : ℝ, ∑ k ∈ Ioc K (2 * K), (b k * lamPair χ ψ k) * (k : ℂ) ^ (-((t : ℂ) * I))
        = dirPoly K b χ.primitiveCharacter ψ t := fun t =>
      Finset.sum_congr rfl fun m _ => by simp only [lamPair]; ring
    simp_rw [hA, hB]
    have hlam : ∀ n, ‖lamPair χ ψ n‖ ≤ 1 := fun n => by
      simp only [lamPair, norm_mul]
      calc ‖χ.primitiveCharacter (n : ZMod χ.conductor)‖ * ‖ψ (n : ZMod s)‖ ≤ 1 * 1 :=
            mul_le_mul (DirichletCharacter.norm_le_one _ _) (DirichletCharacter.norm_le_one _ _)
              (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hSA : ∑ m ∈ Ioc M (2 * M), ‖a m * lamPair χ ψ m‖ ≤ M * Ba := by
      calc ∑ m ∈ Ioc M (2 * M), ‖a m * lamPair χ ψ m‖ ≤ ∑ m ∈ Ioc M (2 * M), Ba := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm2 : (m : ℝ) ≤ 4 * N := by
              have := (Finset.mem_Ioc.1 hm).2
              have : (m : ℝ) ≤ 2 * M := by exact_mod_cast this
              linarith
            rw [norm_mul]
            exact (mul_le_of_le_one_right (norm_nonneg _) (hlam m)).trans (ha m hm2)
        _ = M * Ba := by
            rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, show 2 * M - M = M by omega]
    have hSB : ∑ k ∈ Ioc K (2 * K), ‖b k * lamPair χ ψ k‖ ≤ K * Bb := by
      calc ∑ k ∈ Ioc K (2 * K), ‖b k * lamPair χ ψ k‖ ≤ ∑ k ∈ Ioc K (2 * K), Bb := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk2 : (k : ℝ) ≤ 4 * N := by
              have := (Finset.mem_Ioc.1 hk).2
              have : (k : ℝ) ≤ 2 * K := by exact_mod_cast this
              linarith
            rw [norm_mul]
            exact (mul_le_of_le_one_right (norm_nonneg _) (hlam k)).trans (hb k hk2)
        _ = K * Bb := by
            rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, show 2 * K - K = K by omega]
    have hI2 := I2_nonneg
    have hprod : (∑ m ∈ Ioc M (2 * M), ‖a m * lamPair χ ψ m‖) *
        (∑ k ∈ Ioc K (2 * K), ‖b k * lamPair χ ψ k‖) ≤ (M * Ba) * (K * Bb) :=
      mul_le_mul hSA hSB (by positivity) (by positivity)
    have : (1 / (2 * Real.pi)) * ((Φψ (primData χ) ψ) +
        C2 * I2 * ((∑ m ∈ Ioc M (2 * M), ‖a m * lamPair χ ψ m‖) *
          ∑ k ∈ Ioc K (2 * K), ‖b k * lamPair χ ψ k‖))
        ≤ c1 * Φψ (primData χ) ψ + c2 := by
      rw [hc1, hc2]
      have := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ C2 * I2)
      have h2 : 0 < 1 / (2 * Real.pi) := by positivity
      calc (1 / (2 * Real.pi)) * ((Φψ (primData χ) ψ) + C2 * I2 *
            ((∑ m ∈ Ioc M (2 * M), ‖a m * lamPair χ ψ m‖) *
              ∑ k ∈ Ioc K (2 * K), ‖b k * lamPair χ ψ k‖))
          ≤ (1 / (2 * Real.pi)) * ((Φψ (primData χ) ψ) + C2 * I2 * ((M * Ba) * (K * Bb))) := by
            gcongr
        _ = _ := by ring
    exact this
  -- Step 2: sum over `q, χ, ψ`
  have hw : ∀ q, 0 ≤ (1 / (Nat.totient q : ℝ)) := fun q => by positivity
  have hstep2 : ∑ q ∈ Qs, (1 / (Nat.totient q : ℝ)) * ∑ χ : DirichletCharacter ℂ q,
        ∑ ψ : DirichletCharacter ℂ s,
          ‖∑ m ∈ Ioc M (2 * M), ∑ k ∈ Ioc K (2 * K),
            a m * b k * lamPair χ ψ m * lamPair χ ψ k * Fq q ((m * k : ℕ) : ℝ)‖
      ≤ c1 * (∑ q ∈ Qs, (1 / (Nat.totient q : ℝ)) * ∑ χ : DirichletCharacter ℂ q, Φ (primData χ))
        + Qs.card * s.totient * c2 := by
    have hs' : NeZero s := ⟨by omega⟩
    have hcs := card_dirichletCharacter s
    calc _ ≤ ∑ q ∈ Qs, (1 / (Nat.totient q : ℝ)) * ∑ χ : DirichletCharacter ℂ q,
          ∑ ψ : DirichletCharacter ℂ s, (c1 * Φψ (primData χ) ψ + c2) :=
          Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun ψ _ => hblock q hq χ ψ) (hw q)
      _ = ∑ q ∈ Qs, (c1 * ((1 / (Nat.totient q : ℝ)) * ∑ χ : DirichletCharacter ℂ q,
            Φ (primData χ)) + s.totient * c2) := by
          refine Finset.sum_congr rfl fun q hq => ?_
          have hq' : NeZero q := ⟨by have := (hQs q hq).1; omega⟩
          have hcq := card_dirichletCharacter q
          have hφq : (Nat.totient q : ℝ) ≠ 0 := by
            have := Nat.totient_pos.2 (hQs q hq).1; positivity
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          rw [hcs, hcq]
          simp only [hΦ]
          field_simp
      _ = c1 * (∑ q ∈ Qs, (1 / (Nat.totient q : ℝ)) * ∑ χ : DirichletCharacter ℂ q,
            Φ (primData χ)) + Qs.card * s.totient * c2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
  -- Step 3: regrouping and `K2`
  have hRsdiv : ∀ q ∈ Qs, ∀ r, r ∣ q → r ∈ Rs := by
    intro q hq r hr
    obtain ⟨hq1, hq2, hq3⟩ := hQs q hq
    have hr1 : 1 ≤ r := Nat.pos_of_dvd_of_pos hr hq1
    have hrq : r ≤ q := Nat.le_of_dvd hq1 hr
    simp only [hRs, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hr1, Nat.le_floor ?_⟩, Nat.Coprime.coprime_dvd_left hr hq3⟩
    have : (r : ℝ) ≤ q := by exact_mod_cast hrq
    linarith
  have hreg := regroup_primitive Qs Rs hRsdiv (fun q => 1 / (Nat.totient q : ℝ)) hw Φ hΦ0
  have hX1 : (1 : ℝ) ≤ 2 * Q' := by linarith
  have hK2' : ∀ r ∈ Rs, ∑ q ∈ Qs.filter (r ∣ ·), (1 / (Nat.totient q : ℝ))
      ≤ CK2 * (2 * Q') ^ ε * (1 / (Nat.totient r : ℝ)) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.1 (Finset.mem_filter.1 hr).1).1
    refine le_trans ?_ ((hK2 (2 * Q') hX1 r hr1).trans (le_of_eq (by ring)))
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ => hw q
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
    obtain ⟨hq1, hq2, -⟩ := hQs q hq.1
    exact ⟨⟨hq1, Nat.le_floor hq2⟩, hq.2⟩
  have hYdef : ∀ r, ∑ χ' ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
      (fun χ' => χ'.IsPrimitive), Φ ⟨r, χ'⟩ = YsumW s M K ((2 : ℝ) ^ I0) φ a b r := fun r => rfl
  have hY0 : ∀ r, 0 ≤ YsumW s M K ((2 : ℝ) ^ I0) φ a b r := fun r =>
    Finset.sum_nonneg fun χ _ => Finset.sum_nonneg fun ψ _ =>
      intervalIntegral.integral_nonneg (by
        have : (0 : ℝ) ≤ (2 : ℝ) ^ I0 := by positivity
        linarith) fun t _ => mul_nonneg (hφ0 t) (by positivity)
  have hstep3 : ∑ q ∈ Qs, (1 / (Nat.totient q : ℝ)) * ∑ χ : DirichletCharacter ℂ q, Φ (primData χ)
      ≤ CK2 * (2 * Q') ^ ε * ∑ r ∈ Rs, (1 / (Nat.totient r : ℝ)) * YsumW s M K ((2 : ℝ) ^ I0) φ a b r := by
    refine hreg.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    rw [hYdef]
    calc YsumW s M K ((2 : ℝ) ^ I0) φ a b r * ∑ q ∈ Qs.filter (r ∣ ·), (1 / (Nat.totient q : ℝ))
        ≤ YsumW s M K ((2 : ℝ) ^ I0) φ a b r * (CK2 * (2 * Q') ^ ε * (1 / (Nat.totient r : ℝ))) :=
          mul_le_mul_of_nonneg_left (hK2' r hr) (hY0 r)
      _ = _ := by ring
  -- Step 4: the large sieve
  have hα : ∑ n ∈ Ioc M (2 * M), ‖a n‖ ^ 2 ≤ M * Ba ^ 2 := by
    calc ∑ n ∈ Ioc M (2 * M), ‖a n‖ ^ 2 ≤ ∑ n ∈ Ioc M (2 * M), Ba ^ 2 := by
          refine Finset.sum_le_sum fun n hn => ?_
          have : (n : ℝ) ≤ 2 * M := by exact_mod_cast (Finset.mem_Ioc.1 hn).2
          exact pow_le_pow_left₀ (norm_nonneg _) (ha n (by linarith)) 2
      _ = M * Ba ^ 2 := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, show 2 * M - M = M by omega]
  have hβ : ∑ n ∈ Ioc K (2 * K), ‖b n‖ ^ 2 ≤ K * Bb ^ 2 := by
    calc ∑ n ∈ Ioc K (2 * K), ‖b n‖ ^ 2 ≤ ∑ n ∈ Ioc K (2 * K), Bb ^ 2 := by
          refine Finset.sum_le_sum fun n hn => ?_
          have : (n : ℝ) ≤ 2 * K := by exact_mod_cast (Finset.mem_Ioc.1 hn).2
          exact pow_le_pow_left₀ (norm_nonneg _) (hb n (by linarith)) 2
      _ = K * Bb ^ 2 := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, show 2 * K - K = K by omega]
  have hls := ls_block_w CLS hCLS hLS s R0 M K I0 hs hR01 hM1 hK1 a b (M * Ba ^ 2) (K * Bb ^ 2)
    (by positivity) (by positivity) hα hβ φ hφc B hB hφ0 hφ1 hφB
  -- arithmetic
  set K' : ℝ := (Nat.log 2 R0 : ℝ) + 1 with hK'
  set sM := Real.sqrt M
  set sK := Real.sqrt K
  have hsMK : Real.sqrt ((M * Ba ^ 2) * (K * Bb ^ 2)) = Ba * Bb * (sM * sK) := by
    rw [show (M : ℝ) * Ba ^ 2 * (K * Bb ^ 2) = (Ba * Bb) ^ 2 * (M * K) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity)]
  rw [hsMK] at hls
  have hsM0 : 0 ≤ sM := Real.sqrt_nonneg _
  have hsK0 : 0 ≤ sK := Real.sqrt_nonneg _
  have hMM : sM * sM = M := Real.mul_self_sqrt (by positivity)
  have hKK : sK * sK = K := Real.mul_self_sqrt (by positivity)
  have hsMKle : sM * sK ≤ Real.sqrt (2 * N) := by
    rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt hMK.le
  have hU0r : (1 : ℝ) ≤ U0 := by exact_mod_cast hU0
  have hMU' : (M : ℝ) ≤ 4 * (N / U0) := by
    have h1 : (U0 : ℝ) < 2 * K := by exact_mod_cast hKU
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith
  have hKU' : (K : ℝ) ≤ 4 * (N / U0) := by
    have h1 : (U0 : ℝ) < 2 * M := by exact_mod_cast hMU
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith
  have hsq4 : Real.sqrt (4 * (N / U0)) = 2 * Real.sqrt (N / U0) := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsMle : sM ≤ 2 * Real.sqrt (N / U0) := by rw [← hsq4]; exact Real.sqrt_le_sqrt hMU'
  have hsKle : sK ≤ 2 * Real.sqrt (N / U0) := by rw [← hsq4]; exact Real.sqrt_le_sqrt hKU'
  have hsS : 0 ≤ Real.sqrt s := Real.sqrt_nonneg _
  have hK'0 : 0 ≤ K' := by positivity
  have hR0r : (0 : ℝ) ≤ R0 := by positivity
  have hP : sM * sK * (4 * (sM * sK) + 4 * K' * Real.sqrt (s * B) * (sM + sK) + 16 * R0 * s * B)
      ≤ 8 * N + 16 * K' * Real.sqrt (s * B) * Real.sqrt (N / U0) * Real.sqrt (2 * N)
        + 16 * R0 * s * B * Real.sqrt (2 * N) := by
    have hsB0 : 0 ≤ Real.sqrt (s * B) := Real.sqrt_nonneg _
    have t1 : sM * sK * (4 * (sM * sK)) ≤ 8 * N := by
      have : sM * sK * (4 * (sM * sK)) = 4 * ((sM * sM) * (sK * sK)) := by ring
      rw [this, hMM, hKK]; linarith
    have t2 : sM * sK * (4 * K' * Real.sqrt (s * B) * (sM + sK))
        ≤ 16 * K' * Real.sqrt (s * B) * Real.sqrt (N / U0) * Real.sqrt (2 * N) := by
      have h1 : sM + sK ≤ 4 * Real.sqrt (N / U0) := by linarith
      have h2 : 0 ≤ 4 * K' * Real.sqrt (s * B) := by positivity
      calc sM * sK * (4 * K' * Real.sqrt (s * B) * (sM + sK))
          ≤ Real.sqrt (2 * N) * (4 * K' * Real.sqrt (s * B) * (4 * Real.sqrt (N / U0))) :=
            mul_le_mul hsMKle (mul_le_mul_of_nonneg_left h1 h2) (by positivity) (by positivity)
        _ = _ := by ring
    have t3 : sM * sK * (16 * R0 * s * B) ≤ 16 * R0 * s * B * Real.sqrt (2 * N) := by
      have : (0:ℝ) ≤ B := by linarith
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hsMKle (by positivity)
    have e : sM * sK * (4 * (sM * sK) + 4 * K' * Real.sqrt (s * B) * (sM + sK) + 16 * R0 * s * B)
        = sM * sK * (4 * (sM * sK)) + sM * sK * (4 * K' * Real.sqrt (s * B) * (sM + sK))
          + sM * sK * (16 * R0 * s * B) := by ring
    rw [e]; linarith
  have hc2le : c2 ≤ Ba * Bb * (C2 * I2 * (2 * N) / (2 * Real.pi)) := by
    rw [hc2]
    have hI2 := I2_nonneg
    have : (M * Ba) * (K * Bb) ≤ Ba * Bb * (2 * N) := by
      have : (M * Ba) * (K * Bb) = Ba * Bb * (M * K) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hMK.le (by positivity)
    rw [div_le_iff₀ hpi, mul_div_assoc', div_mul_cancel₀ _ hpi.ne']
    calc C2 * I2 * ((M * Ba) * (K * Bb)) ≤ C2 * I2 * (Ba * Bb * (2 * N)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  refine hstep2.trans ?_
  have hQc : (0 : ℝ) ≤ Qs.card * s.totient := by positivity
  have hfin1 : c1 * (∑ q ∈ Qs, (1 / (Nat.totient q : ℝ)) * ∑ χ : DirichletCharacter ℂ q,
      Φ (primData χ)) ≤ Ba * Bb * (1 / (2 * Real.pi) * CK2 * (2 * Q') ^ ε * CLS * (I0 + 1) *
        (8 * N + 16 * K' * Real.sqrt (s * B) * Real.sqrt (N / U0) * Real.sqrt (2 * N)
          + 16 * R0 * s * B * Real.sqrt (2 * N))) := by
    have hQe : 0 ≤ CK2 * (2 * Q') ^ ε := by positivity
    calc c1 * (∑ q ∈ Qs, (1 / (Nat.totient q : ℝ)) * ∑ χ : DirichletCharacter ℂ q,
          Φ (primData χ))
        ≤ c1 * (CK2 * (2 * Q') ^ ε * (CLS * (Ba * Bb * (sM * sK)) *
          ((I0 + 1) * (4 * (sM * sK) + 4 * K' * Real.sqrt (s * B) * (sM + sK) + 16 * R0 * s * B)))) :=
          mul_le_mul_of_nonneg_left (hstep3.trans (mul_le_mul_of_nonneg_left hls hQe)) hc10
      _ = c1 * CK2 * (2 * Q') ^ ε * CLS * (Ba * Bb) * (I0 + 1) * (sM * sK *
          (4 * (sM * sK) + 4 * K' * Real.sqrt (s * B) * (sM + sK) + 16 * R0 * s * B)) := by ring
      _ ≤ c1 * CK2 * (2 * Q') ^ ε * CLS * (Ba * Bb) * (I0 + 1) * (8 * N +
          16 * K' * Real.sqrt (s * B) * Real.sqrt (N / U0) * Real.sqrt (2 * N)
          + 16 * R0 * s * B * Real.sqrt (2 * N)) :=
          mul_le_mul_of_nonneg_left hP (by positivity)
      _ = _ := by rw [hc1]; ring
  have hfin2 := mul_le_mul_of_nonneg_left hc2le hQc
  calc _ ≤ Ba * Bb * (1 / (2 * Real.pi) * CK2 * (2 * Q') ^ ε * CLS * (I0 + 1) *
        (8 * N + 16 * K' * Real.sqrt (s * B) * Real.sqrt (N / U0) * Real.sqrt (2 * N)
          + 16 * R0 * s * B * Real.sqrt (2 * N)))
        + Qs.card * s.totient * (Ba * Bb * (C2 * I2 * (2 * N) / (2 * Real.pi))) :=
        add_le_add hfin1 hfin2
    _ = _ := by rw [hK']; ring


open Classical in
/-- **The summed Type II bound (Steps 7–9), general coefficients.** For the Type II sum of
Vaughan's identity with coefficients `a_m`, `b_k` (vanishing for `m, k ≤ U₀`, bounded by
`B_a`, `B_b` on `[1, 4N]`) and twist `λ = χ* ψ`, summed over `q ∈ Qs`, `χ mod q` (weight
`1/φ(q)`) and `ψ mod s`. -/
theorem typeII_summed_w (CLS : ℝ) (hCLS : 0 < CLS) (hLS : LSHyp CLS)
    (CK2 ε : ℝ) (hK2 : ∀ X : ℝ, 1 ≤ X → ∀ m : ℕ, 1 ≤ m →
      ∑ q ∈ (Icc 1 ⌊X⌋₊).filter (m ∣ ·), (1 : ℝ) / Nat.totient q ≤ CK2 * X ^ ε / Nat.totient m)
    (s : ℕ) (hs : 1 ≤ s) (Q' : ℝ) (hQ' : 1 / 2 ≤ Q') (Qs : Finset ℕ)
    (hQs : ∀ q ∈ Qs, 1 ≤ q ∧ (q : ℝ) ≤ 2 * Q' ∧ Nat.Coprime q s)
    (N : ℝ) (hN : 1 ≤ N) (Fq Ftq : ℕ → ℝ → ℂ) (C2 : ℝ) (I0 : ℕ)
    (φ : ℝ → ℝ) (hφc : Continuous φ) (B : ℝ) (hB : 1 ≤ B)
    (hφ0 : ∀ t, 0 ≤ φ t) (hφ1 : ∀ t, φ t ≤ 2) (hφB : ∀ t, φ t ≤ B / (1 + |t|))
    (hC2 : 0 ≤ C2) (hCK2 : 0 ≤ CK2) (hMD : MellinDataW Qs Fq Ftq φ C2 ((2 : ℝ) ^ I0))
    (hsupp : ∀ q ∈ Qs, ∀ x : ℝ, 2 * N ≤ x → Fq q x = 0)
    (U0 : ℕ) (hU0 : 1 ≤ U0) (a b : ℕ → ℂ) (ha0 : ∀ m, m ≤ U0 → a m = 0)
    (hb0 : ∀ k, k ≤ U0 → b k = 0) (Ba Bb : ℝ) (hBa : 0 < Ba) (hBb : 0 < Bb)
    (ha : ∀ m : ℕ, (m : ℝ) ≤ 4 * N → ‖a m‖ ≤ Ba) (hb : ∀ k : ℕ, (k : ℝ) ≤ 4 * N → ‖b k‖ ≤ Bb) :
    ∑ q ∈ Qs, (1 / (Nat.totient q : ℝ)) * ∑ χ : DirichletCharacter ℂ q,
        ∑ ψ : DirichletCharacter ℂ s,
          ‖∑ m ∈ Icc 1 ⌊2 * N⌋₊, ∑ k ∈ Icc 1 (⌊2 * N⌋₊ / m),
            a m * b k * lamPair χ ψ m * lamPair χ ψ k * Fq q ((m * k : ℕ) : ℝ)‖
      ≤ ((Nat.log 2 ⌊2 * N⌋₊ + 1 : ℕ) : ℝ) ^ 2 * (Ba * Bb * (1 / (2 * Real.pi) * CK2 *
            (2 * Q') ^ ε * CLS * (I0 + 1) *
            (8 * N + 16 * ((Nat.log 2 ⌊2 * Q'⌋₊ : ℝ) + 1) * Real.sqrt (s * B) *
              Real.sqrt (N / U0) * Real.sqrt (2 * N) + 16 * ⌊2 * Q'⌋₊ * s * B * Real.sqrt (2 * N))
          + Qs.card * s.totient * (C2 * I2 * (2 * N) / (2 * Real.pi)))) := by
  set X := ⌊2 * N⌋₊ with hX
  set I := Nat.log 2 X + 1 with hI
  have hXI : X < 2 ^ I := Nat.lt_pow_succ_log_self (by norm_num) X
  set Bound := Ba * Bb * (1 / (2 * Real.pi) * CK2 *
            (2 * Q') ^ ε * CLS * (I0 + 1) *
            (8 * N + 16 * ((Nat.log 2 ⌊2 * Q'⌋₊ : ℝ) + 1) * Real.sqrt (s * B) *
              Real.sqrt (N / U0) * Real.sqrt (2 * N) + 16 * ⌊2 * Q'⌋₊ * s * B * Real.sqrt (2 * N))
          + Qs.card * s.totient * (C2 * I2 * (2 * N) / (2 * Real.pi))) with hBound
  have hBound0 : 0 ≤ Bound := by
    have := I2_nonneg
    have : 0 ≤ (2 * Q') ^ ε := Real.rpow_nonneg (by linarith) _
    positivity
  have hw : ∀ q, 0 ≤ (1 / (Nat.totient q : ℝ)) := fun q => by positivity
  set Bblk : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ s → ℕ → ℕ → ℂ :=
    fun q χ ψ i j => ∑ m ∈ Ioc (2 ^ i) (2 * 2 ^ i), ∑ k ∈ Ioc (2 ^ j) (2 * 2 ^ j),
      a m * b k * lamPair χ ψ m * lamPair χ ψ k * Fq q ((m * k : ℕ) : ℝ) with hBblk
  -- the dyadic decomposition, pointwise in `(q, χ, ψ)`
  have hdec : ∀ q ∈ Qs, ∀ (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ s),
      ‖∑ m ∈ Icc 1 X, ∑ k ∈ Icc 1 (X / m),
          a m * b k * lamPair χ ψ m * lamPair χ ψ k * Fq q ((m * k : ℕ) : ℝ)‖
        ≤ ∑ i ∈ range I, ∑ j ∈ range I, ‖Bblk q χ ψ i j‖ := by
    intro q hq χ ψ
    rw [typeII_dyadic X I hXI a b (lamPair χ ψ) (fun n => Fq q (n : ℝ)) (ha0 1 hU0) (hb0 1 hU0)
      fun n hn => hsupp q hq n ?_]
    · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    · have h1 : (X : ℝ) + 1 ≤ n := by exact_mod_cast hn
      have h2 := Nat.lt_floor_add_one (2 * N)
      rw [← hX] at h2
      linarith
  -- each block, summed
  have hblk : ∀ i j, ∑ q ∈ Qs, (1 / (Nat.totient q : ℝ)) * ∑ χ : DirichletCharacter ℂ q,
      ∑ ψ : DirichletCharacter ℂ s, ‖Bblk q χ ψ i j‖ ≤ Bound := by
    intro i j
    set M := 2 ^ i with hM
    set K := 2 ^ j with hK
    have hM1 : 1 ≤ M := Nat.one_le_two_pow
    have hK1 : 1 ≤ K := Nat.one_le_two_pow
    by_cases hgood : U0 < 2 * M ∧ U0 < 2 * K ∧ (M : ℝ) * K < 2 * N
    · exact blockSum_good_w CLS hCLS hLS CK2 ε hK2 s hs Q' hQ' Qs hQs N hN Fq Ftq C2 I0 φ hφc B hB
        hφ0 hφ1 hφB hC2 hCK2 hMD U0 hU0 a b Ba Bb hBa hBb ha hb M K hM1 hK1 hgood.1 hgood.2.1 hgood.2.2
    · refine le_trans (le_of_eq ?_) hBound0
      refine Finset.sum_eq_zero fun q hq => ?_
      rw [Finset.sum_eq_zero fun χ _ => Finset.sum_eq_zero fun ψ _ => ?_, mul_zero]
      rw [norm_eq_zero]
      refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun k hk => ?_
      have hm' := Finset.mem_Ioc.1 hm
      have hk' := Finset.mem_Ioc.1 hk
      simp only [not_and_or, not_lt] at hgood
      rcases hgood with h | h | h
      · rw [ha0 m (by omega)]; ring
      · rw [hb0 k (by omega)]; ring
      · rw [hsupp q hq _ ?_]; · ring
        have hmk : M * K ≤ m * k := Nat.mul_le_mul hm'.1.le hk'.1.le
        have : ((M * K : ℕ) : ℝ) ≤ ((m * k : ℕ) : ℝ) := by exact_mod_cast hmk
        push_cast at this ⊢
        linarith
  calc _ ≤ ∑ q ∈ Qs, (1 / (Nat.totient q : ℝ)) * ∑ χ : DirichletCharacter ℂ q,
        ∑ ψ : DirichletCharacter ℂ s, ∑ i ∈ range I, ∑ j ∈ range I, ‖Bblk q χ ψ i j‖ :=
        Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun ψ _ => hdec q hq χ ψ) (hw q)
    _ = ∑ i ∈ range I, ∑ j ∈ range I, ∑ q ∈ Qs, (1 / (Nat.totient q : ℝ)) *
          ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ s, ‖Bblk q χ ψ i j‖ :=
        swap_sums Qs _ I (fun q χ ψ i j => ‖Bblk q χ ψ i j‖)
    _ ≤ ∑ i ∈ range I, ∑ j ∈ range I, Bound :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hblk i j
    _ = (I : ℝ) ^ 2 * Bound := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
        ring


end CoreLam
end DigitSums.H1.SH

#print axioms DigitSums.H1.SH.CoreLam.typeII_summed_w
