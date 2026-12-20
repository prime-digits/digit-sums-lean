import Mathlib
import DigitSums.H1A.SignedECollLiouD
/-!
# The collected bound of the signed sampler for `λ` (`SignedECollLiou`)

`collected_liou : SignedCollected weightLiouville` — the last open node of v4.3 `thm:main`(iii).
Route (samp's plan): `λ = 1_□ ⋆ μ` (`liou_expand`), i.e.
`Σ_{m ∈ S} λ(m) E(m) = Σ_{d² ≤ 2^n} T(d²)`, `T(d²) = Σ_{t : d²t ∈ S} μ(t) E(d²t)`;

* tail `d > D₀ = 2^{W₀}`: `‖T(d²)‖ ≤ (2^n/d²) M₀`, `Σ_{d > D₀} 1/d² ≤ 1/D₀` (`inv_sq_tail`),
  so the tail is `≤ 2^n M₀/2^{W₀} ≤ 2^n Z`;
* `d ≤ D₀`: `per_d` (Möbius identity on `{t : d²t ∈ S}`, rows reindexed `a' = d²a`, moment
  engines `typeI_total_mom`, `typeII_total_mom`): `‖T(d²)‖ ≤ 2 V M₀ + (1/d)(t₂ + 2t₃)`;
  summed: `2^{W₀+1} V M₀ ≤ 2·2^n Z` and `H(D₀)(t₂ + 2t₃) ≤ 2 (W₀ + 2)(2·2^n Z + t₂ + t₃)`;
* `collect_num` and `2W₀ + 2 ≤ n` give the loss `36 (n+3)²`.
-/

namespace SignedE

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler H1ADivisor H1AVaughan
  ColumnCS CollLiou
open scoped BigOperators

noncomputable section

/-- The final numerics: `2W₀ + 2 ≤ n` turns `H(2^{W₀}) ≤ W₀ + 2` into the loss `36 (n+3)²`. -/
lemma CollLiou.fin_num (n w H NZ X : ℝ) (hw : 0 ≤ w) (hwn : 2 * w + 2 ≤ n) (hH : H ≤ w + 2)
    (hX0 : 0 ≤ X) (hNZ : NZ ≤ X) :
    NZ + 2 * H * (36 * (n + 3) * X) ≤ 36 * (n + 3) ^ 2 * X := by
  have hn : 0 ≤ n + 3 := by linarith
  have k : 2 * H * (36 * (n + 3) * X) ≤ 2 * (w + 2) * (36 * (n + 3) * X) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have k2 : 1 + 2 * (w + 2) * (36 * (n + 3)) ≤ 36 * (n + 3) ^ 2 := by
    have : 0 ≤ (n + 3) * (n - 2 * w - 2) := mul_nonneg hn (by linarith)
    nlinarith
  have k3 := mul_le_mul_of_nonneg_right k2 hX0
  nlinarith

open TauI in
/-- **`SignedCollected` for `λ`** (v4.3 ll. 1027–1061 for `ν = λ`). -/
theorem collected_liou : SignedCollected weightLiouville := by
  intro Q L U uE vE hL hu hv hI2 huv hu1 hVW
  have hn1 := Q.n_pos
  have hnR : (1 : ℝ) ≤ Q.P.n := by exact_mod_cast hn1
  have hM0 := Q.hM0
  have hZ := Q.Zq_nonneg
  have hC := Q.C1_nonneg
  obtain ⟨_, _, hZ2⟩ := pieces Q hu1
  set N : ℕ := 2 ^ Q.P.n with hN
  set S := oddSet Q.P.n L U with hSdef
  set D₀ : ℕ := 2 ^ Q.P.W₀ with hD₀
  have hD₀1 : 1 ≤ D₀ := Nat.one_le_two_pow
  have hS : ∀ m ∈ S, 1 ≤ m ∧ m ≤ N := by
    intro m hm
    simp only [hSdef, oddSet, mem_filter, mem_range] at hm
    exact ⟨by omega, hm.1.le⟩
  set T : ℕ → ℂ := fun s => ∑ t ∈ (Icc 1 N).filter (fun t => s * t ∈ S),
    ((weightMob t : ℝ) : ℂ) * Q.E (s * t) with hT
  rw [liou_expand Q.E S N hS]
  -- step 1: triangle inequality over the squares
  have h1 : ‖∑ s ∈ Icc 1 N, ((sqR s : ℝ) : ℂ) * T s‖ ≤ ∑ s ∈ Icc 1 N, sqR s * ‖T s‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun s _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sqR_nonneg s)]
  refine h1.trans ?_
  rw [sum_sqR_mul N (fun s => ‖T s‖)]
  set fd := (Icc 1 N).filter (fun d => d * d ≤ N) with hfd
  rw [← sum_filter_add_sum_filter_not fd (fun d => d ≤ D₀)]
  -- step 2: the tail `d > D₀`
  have htail_pt : ∀ d ∈ fd.filter (fun d => ¬ d ≤ D₀), ‖T (d * d)‖ ≤
      Q.M0 * ((N : ℝ) * (1 / ((d : ℝ) * d))) := by
    intro d hd
    have hd1 : 1 ≤ d := (mem_Icc.1 (mem_filter.1 (mem_filter.1 hd).1).1).1
    have hdd : 0 < d * d := Nat.mul_pos hd1 hd1
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ t ∈ (Icc 1 N).filter (fun t => d * d * t ∈ S),
        ‖((weightMob t : ℝ) : ℂ) * Q.E (d * d * t)‖ ≤ Q.M0 := by
      intro t ht
      have h := (mem_filter.1 ht).2
      simp only [hSdef, oddSet, mem_filter] at h
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hw : |weightMob t| ≤ 1 := by
        unfold weightMob; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      calc |weightMob t| * ‖Q.E (d * d * t)‖ ≤ 1 * Q.M0 :=
            mul_le_mul hw (Q.hE _ h.1 h.2.2.2) (norm_nonneg _) (by norm_num)
        _ = Q.M0 := one_mul _
    refine (sum_le_sum hpt).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_comm]
    apply mul_le_mul_of_nonneg_left _ hM0
    have hsub : (Icc 1 N).filter (fun t => d * d * t ∈ S) ⊆ Icc 1 (N / (d * d)) := by
      intro t ht
      obtain ⟨ht1, ht2⟩ := mem_filter.1 ht
      have h3 : d * d * t < N := by
        simp only [hSdef, oddSet, mem_filter, mem_range] at ht2; exact ht2.1
      refine mem_Icc.2 ⟨(mem_Icc.1 ht1).1, ?_⟩
      rw [Nat.le_div_iff_mul_le hdd, mul_comm]; exact h3.le
    have hc := card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
    have hc' : (((Icc 1 N).filter (fun t => d * d * t ∈ S)).card : ℝ) ≤ ((N / (d * d) : ℕ) : ℝ) := by
      exact_mod_cast hc
    refine hc'.trans ((natdiv_le N (d * d)).trans (le_of_eq ?_))
    push_cast; ring
  have htail : ∑ d ∈ fd.filter (fun d => ¬ d ≤ D₀), ‖T (d * d)‖ ≤ (N : ℝ) * Q.Zq := by
    refine (sum_le_sum htail_pt).trans ?_
    rw [← mul_sum, ← mul_sum]
    have hsub : fd.filter (fun d => ¬ d ≤ D₀) ⊆ Ioc D₀ N := by
      intro d hd
      obtain ⟨hd1, hd2⟩ := mem_filter.1 hd
      exact mem_Ioc.2 ⟨by omega, (mem_Icc.1 (mem_filter.1 hd1).1).2⟩
    have hs := (sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)).trans
      (inv_sq_tail D₀ hD₀1 N)
    have he : (1 : ℝ) / D₀ ≤ Q.ε := by
      have := inv_pow_le_eps1 Q.P.W₀ Q.Km
      rw [hD₀]; push_cast; exact this
    have hN0 : (0 : ℝ) ≤ N := by positivity
    calc Q.M0 * ((N : ℝ) * ∑ d ∈ fd.filter (fun d => ¬ d ≤ D₀), 1 / ((d : ℝ) * d))
        ≤ Q.M0 * ((N : ℝ) * Q.ε) := by
          apply mul_le_mul_of_nonneg_left _ hM0
          exact mul_le_mul_of_nonneg_left (hs.trans he) hN0
      _ = (N : ℝ) * (Q.M0 * Q.ε) := by ring
      _ ≤ (N : ℝ) * Q.Zq := mul_le_mul_of_nonneg_left hZ2 hN0
  -- step 3: `d ≤ D₀` by `per_d`
  have hmain : ∑ d ∈ fd.filter (fun d => d ≤ D₀), ‖T (d * d)‖ ≤
      (D₀ : ℝ) * (2 * (2 ^ vE * Q.M0)) + Hs D₀ * (t2 Q + 2 * t3 Q) := by
    have hsub : fd.filter (fun d => d ≤ D₀) ⊆ Icc 1 D₀ := by
      intro d hd
      obtain ⟨hd1, hd2⟩ := mem_filter.1 hd
      exact mem_Icc.2 ⟨(mem_Icc.1 (mem_filter.1 hd1).1).1, hd2⟩
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => norm_nonneg _)).trans ?_
    have hpd : ∀ d ∈ Icc 1 D₀, ‖T (d * d)‖ ≤
        2 * (2 ^ vE * Q.M0) + (1 / (d : ℝ)) * (t2 Q + 2 * t3 Q) := by
      intro d hd
      obtain ⟨hd1, hd2⟩ := mem_Icc.1 hd
      exact per_d Q L U uE vE d hu hv hI2 huv hu1 hd1 hd2
    refine (sum_le_sum hpd).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← sum_mul]
    unfold Hs; rfl
  -- step 4: numerics
  have hsmall : (D₀ : ℝ) * (2 * (2 ^ vE * Q.M0)) ≤ 2 * ((N : ℝ) * Q.Zq) := by
    have h2 := TauI.two_pow_le_eps Q (Q.P.W₀ + vE) (by omega)
    have e : (D₀ : ℝ) * (2 * (2 ^ vE * Q.M0)) = 2 * ((2 : ℝ) ^ (Q.P.W₀ + vE) * Q.M0) := by
      rw [hD₀, pow_add]; push_cast; ring
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc (2 : ℝ) ^ (Q.P.W₀ + vE) * Q.M0 ≤ 2 ^ Q.P.n * Q.ε * Q.M0 :=
          mul_le_mul_of_nonneg_right h2 hM0
      _ = (2 : ℝ) ^ Q.P.n * (Q.M0 * Q.ε) := by ring
      _ ≤ (2 : ℝ) ^ Q.P.n * Q.Zq := mul_le_mul_of_nonneg_left hZ2 (by positivity)
      _ = (N : ℝ) * Q.Zq := by rw [hN]; push_cast; ring
  have hNR : (N : ℝ) = 2 ^ Q.P.n := by rw [hN]; push_cast; ring
  have hcm := one_le_colMass Q.P.b Q.P.n Q.Km (by unfold ColSetting.Km; have := Q.hD; omega)
  have hcδ : (0 : ℝ) ≤ Q.cδ := by positivity
  have hcoll := collect_num (2 ^ Q.P.n) Q.Zq (A1 Q) (A2 Q) (4 ^ Q.P.b * Q.C1) Q.P.n hnR
    (by positivity) hZ (A1_nonneg Q) (by positivity)
    (by unfold A2
        have : (0 : ℝ) ≤ 2 * (colMass Q.P.b Q.P.n Q.Km * (1 + Q.cδ)) + 2 ^ (Q.P.F + 1) := by
          have : (0 : ℝ) ≤ colMass Q.P.b Q.P.n Q.Km := by linarith
          positivity
        linarith)
    (2 * 2 ^ Q.P.n * Q.Zq) (t2 Q) (t3 Q) le_rfl (by unfold t2; exact le_rfl)
    (by unfold t3; exact le_rfl)
  have hBrk : (Q.P.n : ℝ) + 2 * (((Q.P.n : ℝ) + 1) * (Q.P.n * Q.P.n * A1 Q)) +
      ((Q.P.n : ℝ) + 1) * (((Q.P.n : ℝ) + 2) ^ 3 * A2 Q) = Brk Q := by
    unfold Brk A1 A2; ring
  have hBr1 : (1 : ℝ) ≤ Brk Q := by
    rw [← hBrk]
    have := A1_nonneg Q; have := A2_nonneg Q
    have : (0 : ℝ) ≤ 2 * (((Q.P.n : ℝ) + 1) * (Q.P.n * Q.P.n * A1 Q)) := by positivity
    have : (0 : ℝ) ≤ ((Q.P.n : ℝ) + 1) * (((Q.P.n : ℝ) + 2) ^ 3 * A2 Q) := by positivity
    linarith
  set R : ℝ := 36 * ((Q.P.n : ℝ) + 3) * ((2 : ℝ) ^ Q.P.n * Brk Q * Q.Zq) with hR
  have hcoll' : 2 * ((N : ℝ) * Q.Zq) + t2 Q + t3 Q ≤ R := by
    rw [hR, hNR]
    refine (le_of_eq (by ring)).trans (hcoll.trans (le_of_eq ?_))
    rw [hBrk]; try ring
  have hH := Hs_le_n D₀ Q.P.W₀ le_rfl
  have hH1 := one_le_Hs hD₀1
  have ht2 := t2_nonneg Q
  have ht3 := t3_nonneg Q
  have hNZ : 0 ≤ (N : ℝ) * Q.Zq := by positivity
  have hcomb : (N : ℝ) * Q.Zq + (2 * ((N : ℝ) * Q.Zq) + Hs D₀ * (t2 Q + 2 * t3 Q)) ≤
      (N : ℝ) * Q.Zq + 2 * Hs D₀ * R := by
    have : 2 * ((N : ℝ) * Q.Zq) + Hs D₀ * (t2 Q + 2 * t3 Q) ≤
        2 * Hs D₀ * (2 * ((N : ℝ) * Q.Zq) + t2 Q + t3 Q) := by
      have a1 : (N : ℝ) * Q.Zq ≤ Hs D₀ * ((N : ℝ) * Q.Zq) := le_mul_of_one_le_left hNZ hH1
      have a2 : 0 ≤ Hs D₀ * t2 Q := mul_nonneg (by linarith) ht2
      have a3 : 0 ≤ Hs D₀ * t3 Q := mul_nonneg (by linarith) ht3
      linarith
    have h2 := mul_le_mul_of_nonneg_left hcoll' (by positivity : (0 : ℝ) ≤ 2 * Hs D₀)
    linarith
  have hX : (N : ℝ) * Q.Zq ≤ (2 : ℝ) ^ Q.P.n * Brk Q * Q.Zq := by
    rw [hNR]
    have := mul_le_mul_of_nonneg_left hBr1 (by positivity : (0 : ℝ) ≤ 2 ^ Q.P.n)
    nlinarith
  have hX0 : 0 ≤ (2 : ℝ) ^ Q.P.n * Brk Q * Q.Zq := by
    have : (0 : ℝ) ≤ Brk Q := by linarith
    positivity
  have hW : (2 * Q.P.W₀ + 2 : ℕ) ≤ Q.P.n := by omega
  have hWR : 2 * (Q.P.W₀ : ℝ) + 2 ≤ Q.P.n := by exact_mod_cast hW
  have hfin : (N : ℝ) * Q.Zq + 2 * Hs D₀ * R ≤
      36 * ((Q.P.n : ℝ) + 3) ^ 2 * ((2 : ℝ) ^ Q.P.n * Brk Q * Q.Zq) := by
    rw [hR]
    exact CollLiou.fin_num _ _ _ _ _ (by positivity) hWR hH hX0 hX
  calc ∑ d ∈ fd.filter (fun d => d ≤ D₀), ‖T (d * d)‖ +
        ∑ d ∈ fd.filter (fun d => ¬ d ≤ D₀), ‖T (d * d)‖
      ≤ ((D₀ : ℝ) * (2 * (2 ^ vE * Q.M0)) + Hs D₀ * (t2 Q + 2 * t3 Q)) + (N : ℝ) * Q.Zq :=
        add_le_add hmain htail
    _ ≤ (N : ℝ) * Q.Zq + (2 * ((N : ℝ) * Q.Zq) + Hs D₀ * (t2 Q + 2 * t3 Q)) := by linarith
    _ ≤ (N : ℝ) * Q.Zq + 2 * Hs D₀ * R := hcomb
    _ ≤ _ := hfin

end

end SignedE

#print axioms SignedE.collected_liou
