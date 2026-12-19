import DigitSums.H1.SH.CoreMuChar
/-!
# Core estimate of `prop:small-height` for `f = μ`: the generalised Type II bound

`blockSum_gen` and `typeII_gen` are `blockSum_good` and `typeII_summed` of `CoreLamTypeII.lean`
(same proofs, adapted) with

* general nonnegative weights `w(q)` in place of `1/φ(q)`, and a hypothesis
  `∑_{q ∈ Qs, r ∣ q} w(q) ≤ W/φ(r)` for conductors `r` coprime to `e₀` in place of (K2);
* only the characters `χ` whose conductor is coprime to `e₀`.

For `μ` they are applied to `Qs_d = {q : rad(d) ∣ q}`, `w = 1/φ`, `e₀ = d` (the terms with
`(d, cond χ) > 1` vanish since `λ'(d) = 0`), where
`∑_{q ∈ Qs_d, r ∣ q} 1/φ(q) ≪ (2Q')^ε / (φ(r) φ(rad d))` gives the saving needed to sum over `d`.
-/

open Finset MeasureTheory Complex

noncomputable section

namespace DigitSums.H1.SH

open DigitSums.H1.Spec (e)

namespace CoreMu

open CoreLam

open Classical in
/-- **A good dyadic block, summed over `q, χ, ψ`, with general weights `w(q)`** and only the
characters `χ` whose conductor is coprime to `e₀`. -/
theorem blockSum_gen (CLS : ℝ) (hCLS : 0 < CLS) (hLS : LSHyp CLS)
    (s : ℕ) (hs : 1 ≤ s) (Q' : ℝ) (hQ' : 1 / 2 ≤ Q') (Qs : Finset ℕ)
    (hQs : ∀ q ∈ Qs, 1 ≤ q ∧ (q : ℝ) ≤ 2 * Q' ∧ Nat.Coprime q s)
    (w : ℕ → ℝ) (hw : ∀ q, 0 ≤ w q) (e0 : ℕ) (Wt : ℝ) (hWt0 : 0 ≤ Wt)
    (hWt : ∀ r, 1 ≤ r → Nat.Coprime r e0 → ∑ q ∈ Qs.filter (r ∣ ·), w q ≤ Wt / Nat.totient r)
    (N : ℝ) (hN : 1 ≤ N) (Fq Ftq : ℕ → ℝ → ℂ) (C1 C2 T1 : ℝ) (hT1 : 1 ≤ T1) (hC1 : 0 ≤ C1)
    (hC2 : 0 ≤ C2) (hMD : MellinData Qs Fq Ftq C1 C2 T1)
    (U0 : ℕ) (hU0 : 1 ≤ U0) (a b : ℕ → ℂ) (Ba Bb : ℝ) (hBa : 0 < Ba) (hBb : 0 < Bb)
    (ha : ∀ m : ℕ, (m : ℝ) ≤ 4 * N → ‖a m‖ ≤ Ba) (hb : ∀ k : ℕ, (k : ℝ) ≤ 4 * N → ‖b k‖ ≤ Bb)
    (M K : ℕ) (hM1 : 1 ≤ M) (hK1 : 1 ≤ K) (hMU : U0 < 2 * M) (hKU : U0 < 2 * K)
    (hMK : (M : ℝ) * K < 2 * N) :
    ∑ q ∈ Qs, w q * ∑ χ : DirichletCharacter ℂ q,
        ∑ ψ : DirichletCharacter ℂ s,
          (if Nat.Coprime χ.conductor e0 then
          ‖∑ m ∈ Ioc M (2 * M), ∑ k ∈ Ioc K (2 * K),
            a m * b k * lamPair χ ψ m * lamPair χ ψ k * Fq q ((m * k : ℕ) : ℝ)‖ else 0)
      ≤ Ba * Bb * (C1 / (2 * Real.pi) * Wt * CLS *
            (4 * N + 8 * (Nat.log 2 ⌊2 * Q'⌋₊ + 1) * Real.sqrt (s * T1) *
              Real.sqrt (N / U0) * Real.sqrt (2 * N) + 8 * ⌊2 * Q'⌋₊ * (s * T1) * Real.sqrt (2 * N))
          + (∑ q ∈ Qs, w q * Nat.totient q) * s.totient * (C2 * I2 * (2 * N) / (2 * Real.pi))) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  set R0 := ⌊2 * Q'⌋₊ with hR0
  have hR01 : 1 ≤ R0 := Nat.le_floor (by push_cast; linarith)
  set Rs := (Icc 1 R0).filter (fun r => Nat.Coprime r s) with hRs
  have hM0 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hK0 : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hMN : (M : ℝ) < 2 * N := lt_of_le_of_lt (le_mul_of_one_le_right (by positivity) hK0) hMK
  have hKN : (K : ℝ) < 2 * N := lt_of_le_of_lt (le_mul_of_one_le_left (by positivity) hM0) hMK
  set Φψ : (Σ r : ℕ, DirichletCharacter ℂ r) → DirichletCharacter ℂ s → ℝ := fun x ψ =>
    ∫ t in (-T1)..T1, ‖dirPoly M a x.2 ψ t‖ * ‖dirPoly K b x.2 ψ t‖ with hΦψ
  set Φ : (Σ r : ℕ, DirichletCharacter ℂ r) → ℝ := fun x => ∑ ψ : DirichletCharacter ℂ s, Φψ x ψ
    with hΦ
  have hΦψ0 : ∀ x ψ, 0 ≤ Φψ x ψ := fun x ψ =>
    intervalIntegral.integral_nonneg (by linarith) fun t _ => by positivity
  have hΦ0 : ∀ x, 0 ≤ Φ x := fun x => Finset.sum_nonneg fun ψ _ => hΦψ0 x ψ
  set c1 := C1 / (2 * Real.pi) with hc1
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
    refine (block_mellin (Fq q) (Ftq q) (hMD.integrable q hq) (hMD.cont q hq) (hMD.inv q hq)
      C1 C2 T1 (by linarith) hC2 (hMD.bound1 q hq) (hMD.bound2 q hq) _ _ hS1 hS2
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
    have : (1 / (2 * Real.pi)) * ((C1 * Φψ (primData χ) ψ) +
        C2 * I2 * ((∑ m ∈ Ioc M (2 * M), ‖a m * lamPair χ ψ m‖) *
          ∑ k ∈ Ioc K (2 * K), ‖b k * lamPair χ ψ k‖))
        ≤ c1 * Φψ (primData χ) ψ + c2 := by
      rw [hc1, hc2]
      have := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ C2 * I2)
      have h2 : 0 < 1 / (2 * Real.pi) := by positivity
      calc (1 / (2 * Real.pi)) * ((C1 * Φψ (primData χ) ψ) + C2 * I2 *
            ((∑ m ∈ Ioc M (2 * M), ‖a m * lamPair χ ψ m‖) *
              ∑ k ∈ Ioc K (2 * K), ‖b k * lamPair χ ψ k‖))
          ≤ (1 / (2 * Real.pi)) * ((C1 * Φψ (primData χ) ψ) + C2 * I2 * ((M * Ba) * (K * Bb))) := by
            gcongr
        _ = _ := by ring
    exact this
  -- Step 2: sum over `q, χ, ψ`
  set Φ' : (Σ r : ℕ, DirichletCharacter ℂ r) → ℝ := fun x =>
    if Nat.Coprime x.1 e0 then Φ x else 0 with hΦ'
  have hΦ'0 : ∀ x, 0 ≤ Φ' x := fun x => by
    simp only [hΦ']; split_ifs
    · exact hΦ0 x
    · exact le_rfl
  have hstep2 : ∑ q ∈ Qs, w q * ∑ χ : DirichletCharacter ℂ q,
        ∑ ψ : DirichletCharacter ℂ s,
          (if Nat.Coprime χ.conductor e0 then
          ‖∑ m ∈ Ioc M (2 * M), ∑ k ∈ Ioc K (2 * K),
            a m * b k * lamPair χ ψ m * lamPair χ ψ k * Fq q ((m * k : ℕ) : ℝ)‖ else 0)
      ≤ c1 * (∑ q ∈ Qs, w q * ∑ χ : DirichletCharacter ℂ q, Φ' (primData χ))
        + (∑ q ∈ Qs, w q * Nat.totient q) * s.totient * c2 := by
    have hs' : NeZero s := ⟨by omega⟩
    have hcs := card_dirichletCharacter s
    have hper : ∀ q ∈ Qs, ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ s,
          (if Nat.Coprime χ.conductor e0 then
          ‖∑ m ∈ Ioc M (2 * M), ∑ k ∈ Ioc K (2 * K),
            a m * b k * lamPair χ ψ m * lamPair χ ψ k * Fq q ((m * k : ℕ) : ℝ)‖ else 0)
        ≤ c1 * ∑ χ : DirichletCharacter ℂ q, Φ' (primData χ)
          + Nat.totient q * s.totient * c2 := by
      intro q hq
      have hq' : NeZero q := ⟨by have := (hQs q hq).1; omega⟩
      have hcq := card_dirichletCharacter q
      calc _ ≤ ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ s,
            ((if Nat.Coprime χ.conductor e0 then c1 * Φψ (primData χ) ψ else 0) + c2) := by
            refine Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun ψ _ => ?_
            split_ifs
            · exact hblock q hq χ ψ
            · linarith
        _ = c1 * ∑ χ : DirichletCharacter ℂ q, Φ' (primData χ)
            + Nat.totient q * s.totient * c2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
            rw [hcs, hcq, Finset.mul_sum]
            have : ∀ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ s,
                (if Nat.Coprime χ.conductor e0 then c1 * Φψ (primData χ) ψ else 0)
                = c1 * Φ' (primData χ) := fun χ => by
              simp only [hΦ', hΦ, primData]
              split_ifs
              · rw [Finset.mul_sum]
              · simp
            rw [Finset.sum_congr rfl fun χ _ => this χ]
            ring
    calc _ ≤ ∑ q ∈ Qs, w q * (c1 * ∑ χ : DirichletCharacter ℂ q, Φ' (primData χ)
          + Nat.totient q * s.totient * c2) :=
          Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (hper q hq) (hw q)
      _ = _ := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
          congr 1
          · refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun χ _ => ?_
            ring
          · refine Finset.sum_congr rfl fun q _ => ?_
            ring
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
  have hreg := regroup_primitive Qs Rs hRsdiv w hw Φ' hΦ'0
  have hYdef : ∀ r, ∑ χ' ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
      (fun χ' => χ'.IsPrimitive), Φ ⟨r, χ'⟩ = Ysum s M K T1 a b r := fun r => rfl
  have hY0 := Ysum_nonneg s M K (by linarith : (0 : ℝ) ≤ T1) a b
  have hstep3 : ∑ q ∈ Qs, w q * ∑ χ : DirichletCharacter ℂ q, Φ' (primData χ)
      ≤ Wt * ∑ r ∈ Rs, (1 / (Nat.totient r : ℝ)) * Ysum s M K T1 a b r := by
    refine hreg.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.1 (Finset.mem_filter.1 hr).1).1
    have hφr : (0 : ℝ) < Nat.totient r := by exact_mod_cast Nat.totient_pos.2 hr1
    by_cases hre : Nat.Coprime r e0
    · have e1 : ∑ χ' ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
          (fun χ' => χ'.IsPrimitive), Φ' ⟨r, χ'⟩ = Ysum s M K T1 a b r := by
        rw [← hYdef]
        refine Finset.sum_congr rfl fun χ' _ => ?_
        simp only [hΦ']
        rw [if_pos hre]
      rw [e1]
      calc Ysum s M K T1 a b r * ∑ q ∈ Qs.filter (r ∣ ·), w q
          ≤ Ysum s M K T1 a b r * (Wt / Nat.totient r) :=
            mul_le_mul_of_nonneg_left (hWt r hr1 hre) (hY0 r)
        _ = _ := by ring
    · have e1 : ∑ χ' ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
          (fun χ' => χ'.IsPrimitive), Φ' ⟨r, χ'⟩ = 0 := by
        refine Finset.sum_eq_zero fun χ' _ => ?_
        simp only [hΦ']
        rw [if_neg hre]
      rw [e1, zero_mul]
      have := hY0 r
      positivity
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
  have hls := ls_block CLS hCLS hLS s R0 M K T1 hs hR01 hM1 hK1 hT1 a b (M * Ba ^ 2) (K * Bb ^ 2)
    (by positivity) (by positivity) hα hβ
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
  have hsT : 0 ≤ Real.sqrt (s * T1) := Real.sqrt_nonneg _
  have hK'0 : 0 ≤ K' := by positivity
  have hR0r : (0 : ℝ) ≤ R0 := by positivity
  have hP : sM * sK * (2 * (sM * sK) + 2 * K' * Real.sqrt (s * T1) * (sM + sK) + 8 * R0 * (s * T1))
      ≤ 4 * N + 8 * K' * Real.sqrt (s * T1) * Real.sqrt (N / U0) * Real.sqrt (2 * N)
        + 8 * R0 * (s * T1) * Real.sqrt (2 * N) := by
    have t1 : sM * sK * (2 * (sM * sK)) ≤ 4 * N := by
      have : sM * sK * (2 * (sM * sK)) = 2 * ((sM * sM) * (sK * sK)) := by ring
      rw [this, hMM, hKK]; linarith
    have t2 : sM * sK * (2 * K' * Real.sqrt (s * T1) * (sM + sK))
        ≤ 8 * K' * Real.sqrt (s * T1) * Real.sqrt (N / U0) * Real.sqrt (2 * N) := by
      have h1 : sM + sK ≤ 4 * Real.sqrt (N / U0) := by linarith
      have h2 : 0 ≤ 2 * K' * Real.sqrt (s * T1) := by positivity
      calc sM * sK * (2 * K' * Real.sqrt (s * T1) * (sM + sK))
          ≤ Real.sqrt (2 * N) * (2 * K' * Real.sqrt (s * T1) * (4 * Real.sqrt (N / U0))) :=
            mul_le_mul hsMKle (mul_le_mul_of_nonneg_left h1 h2) (by positivity) (by positivity)
        _ = _ := by ring
    have t3 : sM * sK * (8 * R0 * (s * T1)) ≤ 8 * R0 * (s * T1) * Real.sqrt (2 * N) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hsMKle (by positivity)
    have e : sM * sK * (2 * (sM * sK) + 2 * K' * Real.sqrt (s * T1) * (sM + sK) + 8 * R0 * (s * T1))
        = sM * sK * (2 * (sM * sK)) + sM * sK * (2 * K' * Real.sqrt (s * T1) * (sM + sK))
          + sM * sK * (8 * R0 * (s * T1)) := by ring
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
  have hQc : (0 : ℝ) ≤ (∑ q ∈ Qs, w q * Nat.totient q) * s.totient := by
    have : 0 ≤ ∑ q ∈ Qs, w q * Nat.totient q :=
      Finset.sum_nonneg fun q _ => mul_nonneg (hw q) (by positivity)
    positivity
  have hfin1 : c1 * (∑ q ∈ Qs, w q * ∑ χ : DirichletCharacter ℂ q,
      Φ' (primData χ)) ≤ Ba * Bb * (C1 / (2 * Real.pi) * Wt * CLS *
        (4 * N + 8 * K' * Real.sqrt (s * T1) * Real.sqrt (N / U0) * Real.sqrt (2 * N)
          + 8 * R0 * (s * T1) * Real.sqrt (2 * N))) := by
    have hQe : 0 ≤ Wt := hWt0
    calc c1 * (∑ q ∈ Qs, w q * ∑ χ : DirichletCharacter ℂ q,
          Φ' (primData χ))
        ≤ c1 * (Wt * (CLS * (Ba * Bb * (sM * sK)) *
          (2 * (sM * sK) + 2 * K' * Real.sqrt (s * T1) * (sM + sK) + 8 * R0 * (s * T1)))) :=
          mul_le_mul_of_nonneg_left (hstep3.trans (mul_le_mul_of_nonneg_left hls hQe)) hc10
      _ = c1 * Wt * CLS * (Ba * Bb) * (sM * sK *
          (2 * (sM * sK) + 2 * K' * Real.sqrt (s * T1) * (sM + sK) + 8 * R0 * (s * T1))) := by ring
      _ ≤ c1 * Wt * CLS * (Ba * Bb) * (4 * N + 8 * K' * Real.sqrt (s * T1) *
          Real.sqrt (N / U0) * Real.sqrt (2 * N) + 8 * R0 * (s * T1) * Real.sqrt (2 * N)) :=
          mul_le_mul_of_nonneg_left hP (by positivity)
      _ = _ := by rw [hc1]; ring
  have hfin2 := mul_le_mul_of_nonneg_left hc2le hQc
  calc _ ≤ Ba * Bb * (C1 / (2 * Real.pi) * Wt * CLS *
        (4 * N + 8 * K' * Real.sqrt (s * T1) * Real.sqrt (N / U0) * Real.sqrt (2 * N)
          + 8 * R0 * (s * T1) * Real.sqrt (2 * N)))
        + (∑ q ∈ Qs, w q * Nat.totient q) * s.totient *
          (Ba * Bb * (C2 * I2 * (2 * N) / (2 * Real.pi))) :=
        add_le_add hfin1 hfin2
    _ = _ := by rw [hK']; ring

open Classical in
/-- **The summed Type II bound with general weights** `w(q)` and characters restricted to
conductors coprime to `e₀` (generalises `typeII_summed`, which is `w = 1/φ`, `e₀ = 1`). -/
theorem typeII_gen (CLS : ℝ) (hCLS : 0 < CLS) (hLS : LSHyp CLS)
    (s : ℕ) (hs : 1 ≤ s) (Q' : ℝ) (hQ' : 1 / 2 ≤ Q') (Qs : Finset ℕ)
    (hQs : ∀ q ∈ Qs, 1 ≤ q ∧ (q : ℝ) ≤ 2 * Q' ∧ Nat.Coprime q s)
    (w : ℕ → ℝ) (hw : ∀ q, 0 ≤ w q) (e0 : ℕ) (Wt : ℝ) (hWt0 : 0 ≤ Wt)
    (hWt : ∀ r, 1 ≤ r → Nat.Coprime r e0 → ∑ q ∈ Qs.filter (r ∣ ·), w q ≤ Wt / Nat.totient r)
    (N : ℝ) (hN : 1 ≤ N) (Fq Ftq : ℕ → ℝ → ℂ) (C1 C2 T1 : ℝ) (hT1 : 1 ≤ T1) (hC1 : 0 ≤ C1)
    (hC2 : 0 ≤ C2) (hMD : MellinData Qs Fq Ftq C1 C2 T1)
    (hsupp : ∀ q ∈ Qs, ∀ x : ℝ, 2 * N ≤ x → Fq q x = 0)
    (U0 : ℕ) (hU0 : 1 ≤ U0) (a b : ℕ → ℂ) (ha0 : ∀ m, m ≤ U0 → a m = 0)
    (hb0 : ∀ k, k ≤ U0 → b k = 0) (Ba Bb : ℝ) (hBa : 0 < Ba) (hBb : 0 < Bb)
    (ha : ∀ m : ℕ, (m : ℝ) ≤ 4 * N → ‖a m‖ ≤ Ba) (hb : ∀ k : ℕ, (k : ℝ) ≤ 4 * N → ‖b k‖ ≤ Bb) :
    ∑ q ∈ Qs, w q * ∑ χ : DirichletCharacter ℂ q,
        ∑ ψ : DirichletCharacter ℂ s,
          (if Nat.Coprime χ.conductor e0 then
          ‖∑ m ∈ Icc 1 ⌊2 * N⌋₊, ∑ k ∈ Icc 1 (⌊2 * N⌋₊ / m),
            a m * b k * lamPair χ ψ m * lamPair χ ψ k * Fq q ((m * k : ℕ) : ℝ)‖ else 0)
      ≤ ((Nat.log 2 ⌊2 * N⌋₊ + 1 : ℕ) : ℝ) ^ 2 * (Ba * Bb * (C1 / (2 * Real.pi) * Wt * CLS *
            (4 * N + 8 * (Nat.log 2 ⌊2 * Q'⌋₊ + 1) * Real.sqrt (s * T1) *
              Real.sqrt (N / U0) * Real.sqrt (2 * N) + 8 * ⌊2 * Q'⌋₊ * (s * T1) * Real.sqrt (2 * N))
          + (∑ q ∈ Qs, w q * Nat.totient q) * s.totient * (C2 * I2 * (2 * N) / (2 * Real.pi)))) := by
  set X := ⌊2 * N⌋₊ with hX
  set I := Nat.log 2 X + 1 with hI
  have hXI : X < 2 ^ I := Nat.lt_pow_succ_log_self (by norm_num) X
  set Bound := Ba * Bb * (C1 / (2 * Real.pi) * Wt * CLS *
            (4 * N + 8 * (Nat.log 2 ⌊2 * Q'⌋₊ + 1) * Real.sqrt (s * T1) *
              Real.sqrt (N / U0) * Real.sqrt (2 * N) + 8 * ⌊2 * Q'⌋₊ * (s * T1) * Real.sqrt (2 * N))
          + (∑ q ∈ Qs, w q * Nat.totient q) * s.totient * (C2 * I2 * (2 * N) / (2 * Real.pi)))
    with hBound
  have hBound0 : 0 ≤ Bound := by
    have := I2_nonneg
    have : 0 ≤ ∑ q ∈ Qs, w q * Nat.totient q :=
      Finset.sum_nonneg fun q _ => mul_nonneg (hw q) (by positivity)
    positivity
  set B : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ s → ℕ → ℕ → ℂ :=
    fun q χ ψ i j => ∑ m ∈ Ioc (2 ^ i) (2 * 2 ^ i), ∑ k ∈ Ioc (2 ^ j) (2 * 2 ^ j),
      a m * b k * lamPair χ ψ m * lamPair χ ψ k * Fq q ((m * k : ℕ) : ℝ) with hB
  -- the dyadic decomposition, pointwise in `(q, χ, ψ)`
  have hdec : ∀ q ∈ Qs, ∀ (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ s),
      ‖∑ m ∈ Icc 1 X, ∑ k ∈ Icc 1 (X / m),
          a m * b k * lamPair χ ψ m * lamPair χ ψ k * Fq q ((m * k : ℕ) : ℝ)‖
        ≤ ∑ i ∈ range I, ∑ j ∈ range I, ‖B q χ ψ i j‖ := by
    intro q hq χ ψ
    rw [typeII_dyadic X I hXI a b (lamPair χ ψ) (fun n => Fq q (n : ℝ)) (ha0 1 hU0) (hb0 1 hU0)
      fun n hn => hsupp q hq n ?_]
    · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    · have h1 : (X : ℝ) + 1 ≤ n := by exact_mod_cast hn
      have h2 := Nat.lt_floor_add_one (2 * N)
      rw [← hX] at h2
      linarith
  -- each block, summed
  have hblk : ∀ i j, ∑ q ∈ Qs, w q * ∑ χ : DirichletCharacter ℂ q,
      ∑ ψ : DirichletCharacter ℂ s, (if Nat.Coprime χ.conductor e0 then ‖B q χ ψ i j‖ else 0)
        ≤ Bound := by
    intro i j
    set M := 2 ^ i with hM
    set K := 2 ^ j with hK
    have hM1 : 1 ≤ M := Nat.one_le_two_pow
    have hK1 : 1 ≤ K := Nat.one_le_two_pow
    by_cases hgood : U0 < 2 * M ∧ U0 < 2 * K ∧ (M : ℝ) * K < 2 * N
    · exact blockSum_gen CLS hCLS hLS s hs Q' hQ' Qs hQs w hw e0 Wt hWt0 hWt N hN Fq Ftq C1 C2
        T1 hT1 hC1 hC2 hMD U0 hU0 a b Ba Bb hBa hBb ha hb M K hM1 hK1 hgood.1 hgood.2.1 hgood.2.2
    · refine le_trans (le_of_eq ?_) hBound0
      refine Finset.sum_eq_zero fun q hq => ?_
      rw [Finset.sum_eq_zero fun χ _ => Finset.sum_eq_zero fun ψ _ => ?_, mul_zero]
      split_ifs
      swap; · rfl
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
  calc _ ≤ ∑ q ∈ Qs, w q * ∑ χ : DirichletCharacter ℂ q,
        ∑ ψ : DirichletCharacter ℂ s, ∑ i ∈ range I, ∑ j ∈ range I,
          (if Nat.Coprime χ.conductor e0 then ‖B q χ ψ i j‖ else 0) := by
        refine Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun ψ _ => ?_) (hw q)
        split_ifs
        · exact hdec q hq χ ψ
        · simp
    _ = ∑ i ∈ range I, ∑ j ∈ range I, ∑ q ∈ Qs, w q *
          ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ s,
            (if Nat.Coprime χ.conductor e0 then ‖B q χ ψ i j‖ else 0) :=
        swap_sums Qs w I (fun q χ ψ i j =>
          (if Nat.Coprime χ.conductor e0 then ‖B q χ ψ i j‖ else 0))
    _ ≤ ∑ i ∈ range I, ∑ j ∈ range I, Bound :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hblk i j
    _ = (I : ℝ) ^ 2 * Bound := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
        ring


end CoreMu

end DigitSums.H1.SH
