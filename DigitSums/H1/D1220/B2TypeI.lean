import Mathlib
import DigitSums.H1.D1220.B2Conv

/-!
# D1220.B2 — the Type I node of `thm:level-signed` made `ν`-free

Paper 1 v4.3, proof of `thm:level-signed` (ll.2021–2031): expanding `χ_W` in the Type I column
"gives rows `k = teu ≤ N^{4δ₀}` with `|α_k| ≤ τ₉(k)` and free columns", after which `ν^♭_I`
"reduces ... to Theorem `thm:typeI-level-one`".

Proved here:
* `alphaI_bound`: `|α(k)| ≤ τ₅(k)` (`SpecB1B5.tauK 5`) for the explicit rows of `B2Conv`;
* `delta_conv_eq_typeIDisc`: for `(a, q) = 1`, `Δ_{α*1,F}(I;q,a)` is exactly the Type I
  discrepancy `SpecB1B5.typeIDisc` of `thm:typeI-level-one` (rows `(u,q) > 1` vanish);
* `signedTypeI_of_conv`: the node `SignedTypeI s` (for `μ` and `λ`) follows from the
  `ν`-free node `TypeIConvLevel` below.
-/

namespace D1220.B2

open SpecB1B5 ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-! ## 1. Divisor bound for the rows -/

lemma tauK_one (m : ℕ) (hm : m ≠ 0) : tauK 1 m = 1 := by
  simp only [tauK]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro d _ hd; simp [hd]
  · intro h; exact absurd (Nat.one_mem_divisors.mpr hm) h

lemma conv_tauK_bound (f g : ArithmeticFunction ℤ) (j : ℕ)
    (hf : ∀ k, |(f k : ℝ)| ≤ (tauK j k : ℝ)) (hg : ∀ k, |(g k : ℝ)| ≤ 1) :
    ∀ k, |((f * g) k : ℝ)| ≤ (tauK (j + 1) k : ℝ) := by
  intro n
  rw [ArithmeticFunction.mul_apply]
  push_cast
  calc |∑ x ∈ n.divisorsAntidiagonal, (f x.1 : ℝ) * (g x.2 : ℝ)|
      ≤ ∑ x ∈ n.divisorsAntidiagonal, |(f x.1 : ℝ) * (g x.2 : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ n.divisorsAntidiagonal, (tauK j x.1 : ℝ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [abs_mul]
        calc |(f x.1 : ℝ)| * |(g x.2 : ℝ)| ≤ (tauK j x.1 : ℝ) * 1 :=
              mul_le_mul (hf _) (hg _) (abs_nonneg _) (by positivity)
          _ = _ := mul_one _
    _ = (tauK (j + 1) n : ℝ) := by
        rw [Nat.sum_divisorsAntidiagonal (fun a _ => (tauK j a : ℝ))]
        simp [tauK]

lemma one_bound_tauK1 (f : ArithmeticFunction ℤ) (hf : ∀ k, |(f k : ℝ)| ≤ 1) :
    ∀ k, |(f k : ℝ)| ≤ (tauK 1 k : ℝ) := by
  intro k
  by_cases hk : k = 0
  · simp [hk]
  · rw [tauK_one k hk]; exact_mod_cast hf k

lemma tauK_mono (j k : ℕ) (hk : k ≠ 0) : tauK j k ≤ tauK (j + 1) k := by
  show tauK j k ≤ ∑ d ∈ k.divisors, tauK j d
  exact Finset.single_le_sum (f := fun d => tauK j d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self k hk)

lemma abs_le_one_of_cases (x : ℤ) (h : x = 0 ∨ x = 1 ∨ x = -1) : |(x : ℝ)| ≤ 1 := by
  rcases h with h | h | h <;> simp [h]

lemma af_values (s : SW) (k : ℕ) : s.af k = 0 ∨ s.af k = 1 ∨ s.af k = -1 := by
  cases s
  · simp only [SW.af]
    by_cases hsq : Squarefree k
    · rw [moebius_apply_of_squarefree hsq]
      rcases neg_one_pow_eq_or ℤ (cardFactors k) with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · exact Or.inl (moebius_eq_zero_of_not_squarefree hsq)
  · simp only [SW.af]
    by_cases hk : k = 0
    · left; simp [hk]
    · right
      rw [liouville_apply hk]
      rcases neg_one_pow_eq_or ℤ (cardFactors k) with h | h
      · exact Or.inl h
      · exact Or.inr h

lemma gFlat_le (s : SW) (b r B n : ℕ) : ∀ k, |(gFlat s b r B n k : ℝ)| ≤ 1 := by
  classical
  intro k
  simp only [gFlat, coe_mk]
  split_ifs
  · exact abs_le_one_of_cases _ (af_values s k)
  · simp

lemma pmul_chiW_le (f : ArithmeticFunction ℤ) (W : ℕ) (hf : ∀ k, |(f k : ℝ)| ≤ 1) :
    ∀ k, |((f.pmul (chiW W)) k : ℝ)| ≤ 1 := by
  intro k
  rw [pmul_apply, chiW_apply]
  split_ifs
  · simpa using hf k
  · simp

lemma mU_le (U : ℕ) : ∀ k, |(mU U k : ℝ)| ≤ 1 := by
  intro k
  simp only [mU, trunc_apply]
  split_ifs
  · exact abs_le_one_of_cases _ (af_values .mu k)
  · simp

lemma SU_le (U : ℕ) : ∀ k, |(SU U k : ℝ)| ≤ 1 := by
  intro k
  simp only [SU, trunc_apply, sqInd_apply]
  split_ifs <;> simp

lemma muW_le (W : ℕ) : ∀ k, |(muW W k : ℝ)| ≤ 1 := by
  intro k
  simp only [muW, coe_mk]
  split_ifs
  · exact abs_le_one_of_cases _ (af_values .mu k)
  · simp

/-- **Proved.** `|α(k)| ≤ τ₅(k)` for the Type I rows (the paper allows `τ₉`). -/
theorem alphaI_bound (s : SW) (b r B n U : ℕ) :
    ∀ k, |(alphaI s b r B n U k : ℝ)| ≤ (tauK 5 k : ℝ) := by
  intro k
  cases s
  · have e : alphaI .mu b r B n U k = -((gFlat .mu b r B n * (mU U).pmul (chiW (Wof b r))
        * (mU U).pmul (chiW (Wof b r)) * muW (Wof b r)) k) := rfl
    rw [e]
    push_cast
    rw [abs_neg]
    have h4 := conv_tauK_bound _ _ 3
      (conv_tauK_bound _ _ 2
        (conv_tauK_bound _ _ 1 (one_bound_tauK1 _ (gFlat_le .mu b r B n))
          (pmul_chiW_le _ (Wof b r) (mU_le U)))
        (pmul_chiW_le _ (Wof b r) (mU_le U))) (muW_le (Wof b r)) k
    by_cases hk : k = 0
    · simp [hk]
    · exact h4.trans (by exact_mod_cast tauK_mono 4 k hk)
  · have e : alphaI .liou b r B n U k = -((gFlat .liou b r B n * (SU U).pmul (chiW (Wof b r))
        * (mU U).pmul (chiW (Wof b r)) * (mU U).pmul (chiW (Wof b r)) * muW (Wof b r)) k) := rfl
    rw [e]
    push_cast
    rw [abs_neg]
    exact conv_tauK_bound _ _ 4
      (conv_tauK_bound _ _ 3
        (conv_tauK_bound _ _ 2
          (conv_tauK_bound _ _ 1 (one_bound_tauK1 _ (gFlat_le .liou b r B n))
            (pmul_chiW_le _ (Wof b r) (SU_le U)))
          (pmul_chiW_le _ (Wof b r) (mU_le U)))
        (pmul_chiW_le _ (Wof b r) (mU_le U))) (muW_le (Wof b r)) k

/-! ## 2. `Δ_{α*1}` is the Type I discrepancy of `thm:typeI-level-one` -/

/-- **Proved.** For `(a, q) = 1` and rows supported on `[1, U₀]`,
`Δ_{α*1,F}(I; q, a) = typeIDisc F I U₀ α q a` (the rows with `(u, q) > 1` contribute nothing). -/
theorem delta_conv_eq_typeIDisc (α : ℕ → ℝ) (U0 : ℕ) (hα : ∀ k, U0 < k → α k = 0)
    (F : ℕ → ℂ) (I : Finset ℕ) (hI : 0 ∉ I) (q a : ℕ) (hq : 1 ≤ q) (ha : Nat.Coprime a q) :
    deltaDisc (fun m => ∑ k ∈ m.divisors, α k) F I q a
      = typeIDisc F I U0 (fun u => (α u : ℂ)) q a := by
  classical
  -- rewrite the weight as a sum over rows `u ∈ [1, U₀]`
  have hw : ∀ m ∈ I, (∑ k ∈ m.divisors, α k) = ∑ u ∈ Finset.Icc 1 U0, if u ∣ m then α u else 0 := by
    intro m hm
    have hm0 : m ≠ 0 := fun h => hI (h ▸ hm)
    rw [← Finset.sum_filter]
    have hsub : (Finset.Icc 1 U0).filter (· ∣ m) ⊆ m.divisors := by
      intro u hu
      simp only [Finset.mem_filter] at hu
      exact Nat.mem_divisors.mpr ⟨hu.2, hm0⟩
    rw [← Finset.sum_subset hsub]
    intro u hu hnot
    apply hα
    simp only [Finset.mem_filter, Finset.mem_Icc, not_and] at hnot
    have hu0 : 1 ≤ u := Nat.pos_of_mem_divisors hu
    by_contra hle
    exact hnot ⟨hu0, by omega⟩ (Nat.dvd_of_mem_divisors hu)
  -- generic interchange on a filter of `I`
  have swap : ∀ P : ℕ → Prop, [DecidablePred P] →
      (∑ m ∈ I.filter P, (((∑ k ∈ m.divisors, α k : ℝ)) : ℂ) * F m)
        = ∑ u ∈ Finset.Icc 1 U0, (α u : ℂ) * ∑ m ∈ I.filter (fun m => u ∣ m ∧ P m), F m := by
    intro P _
    rw [Finset.sum_congr rfl fun m hm => by
      rw [hw m (Finset.mem_filter.mp hm).1]]
    simp_rw [Complex.ofReal_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    have e : I.filter (fun m => u ∣ m ∧ P m) = (I.filter P).filter (fun m => u ∣ m) := by
      ext m; simp only [Finset.mem_filter]; tauto
    rw [e, Finset.sum_filter (p := fun m => u ∣ m), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp
  unfold deltaDisc typeIDisc
  rw [swap (fun m => m % q = a % q), swap (fun m => Nat.Coprime m q)]
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs with hu
  · ring
  · -- `(u, q) > 1`: both inner sums are empty
    have e1 : I.filter (fun m => u ∣ m ∧ m % q = a % q) = ∅ := by
      ext m
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ hum hmq
      apply hu
      have hmq' : Nat.Coprime m q := by
        unfold Nat.Coprime
        rw [Nat.gcd_comm, Nat.gcd_rec, hmq, ← Nat.gcd_rec, Nat.gcd_comm]; exact ha
      exact Nat.Coprime.coprime_dvd_left hum hmq'
    have e2 : I.filter (fun m => u ∣ m ∧ Nat.Coprime m q) = ∅ := by
      ext m
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ hum hmq
      exact hu (Nat.Coprime.coprime_dvd_left hum hmq)
    rw [e1, e2]
    simp

/-! ## 3. The `ν`-free Type I node and `SignedTypeI` -/

lemma levelHalfWFn_congr {f g : ℕ → ℕ → ℝ} {b r d C0 : ℕ} {ε A : ℝ}
    (h : ∀ n m, 1 ≤ m → m < b ^ n → f n m = g n m) (hg : LevelHalfWFn g b r d C0 ε A) :
    LevelHalfWFn f b r d C0 ε A :=
  levelHalfWFn_add (f2 := fun _ _ => 0) (fun n m h1 h2 => by rw [h n m h1 h2, add_zero]) hg
    ⟨1, one_pos, fun n _ t Q Qs vs _ _ L R _ _ _ a _ Q0 lam _ _ _ => by
      have : ∀ q, deltaDisc ((fun _ _ => (0 : ℝ)) n) (polyCellTest b r n t Q Qs vs)
          (discInterval L R) q (a.natAbs % q) = 0 := fun q => by simp [deltaDisc]
      simp only [this, mul_zero, Finset.sum_const_zero, norm_zero]
      positivity⟩

lemma levelThirdUnfn_congr {f g : ℕ → ℕ → ℝ} {b r d : ℕ} {ε A : ℝ}
    (h : ∀ n m, 1 ≤ m → m < b ^ n → f n m = g n m) (hg : LevelThirdUnfn g b r d ε A) :
    LevelThirdUnfn f b r d ε A :=
  levelThirdUnfn_add (f2 := fun _ _ => 0) (fun n m h1 h2 => by rw [h n m h1 h2, add_zero]) hg
    ⟨1, one_pos, fun n _ t Q Qs vs _ _ L R _ _ _ => by
      have : ∀ q, maxUnitNorm q (fun a => deltaDisc ((fun _ _ => (0 : ℝ)) n)
          (polyCellTest b r n t Q Qs vs) (discInterval L R) q a) = 0 := fun q => by
        simp [maxUnitNorm, deltaDisc]
      simp only [this, Finset.sum_const_zero]
      positivity⟩

/-- Rows of a Type I family at scale `n`: supported on `[1, K_n]`, `K_n = G² ⌊N^{δ₀}⌋³ W`
(`G = n^B`), bounded by `τ₅`. -/
def TypeIRows (b r B : ℕ) (δ0 : ℝ) (α : ℕ → ℕ → ℤ) : Prop :=
  ∀ n k, (n ^ B * n ^ B * Ucut b n δ0 * Ucut b n δ0 * Ucut b n δ0 * Wof b r < k → α n k = 0) ∧
    |(α n k : ℝ)| ≤ (tauK 5 k : ℝ)

/-- **Node N_I′ (`ν`-free Type I level).**  Type I weights `m ↦ Σ_{k | m} α_n(k)` with rows
`k ≤ G² N^{3δ₀} W` and `|α_n(k)| ≤ τ₅(k)` satisfy `eq:full-level-wf` and
`eq:full-level-unfactored` (at `δ₀ = ε/10`).  This is what the paper obtains from
`thm:typeI-level-one` (rows times moduli `≤ N^{1/2-ε+4δ₀} ≤ N^{1-ε}` for large `n`, after
truncating `|λ_q| > n^{B₁}`); see `delta_conv_eq_typeIDisc` for the exact match with
`SpecB1B5.typeIDisc`. -/
def TypeIConvLevel : Prop :=
  (∀ (b r d C0 : ℕ) (ε A : ℝ), 2 ≤ b → 2 ≤ r → 1 ≤ d → 1 ≤ C0 → 0 < ε → ε < 1 / 100 → 0 < A →
    ∀ (B : ℕ) (α : ℕ → ℕ → ℤ), TypeIRows b r B (ε / 10) α →
      LevelHalfWFn (fun n m => ∑ k ∈ m.divisors, (α n k : ℝ)) b r d C0 ε A) ∧
  (∀ (b r d : ℕ) (ε A : ℝ), 2 ≤ b → 2 ≤ r → 1 ≤ d → 0 < ε → ε < 1 / 100 → 0 < A →
    ∀ (B : ℕ) (α : ℕ → ℕ → ℤ), TypeIRows b r B (ε / 10) α →
      LevelThirdUnfn (fun n m => ∑ k ∈ m.divisors, (α n k : ℝ)) b r d ε A)

lemma alphaI_rows (s : SW) (b r B : ℕ) (δ0 : ℝ) :
    TypeIRows b r B δ0 (fun n => alphaI s b r B n (Ucut b n δ0)) :=
  fun n k => ⟨typeI_rows_support s b r B n (Ucut b n δ0) k, alphaI_bound s b r B n _ k⟩

/-- **Proved.** `SignedTypeI` (node N_I) for `μ` and `λ` from the `ν`-free node N_I′. -/
theorem signedTypeI_of_conv (h : TypeIConvLevel) (s : SW) : SignedTypeI s := by
  constructor
  · intro b r d C0 ε A hb hr hd hC0 hε hε' hA
    refine ⟨0, fun B _ => ?_⟩
    exact levelHalfWFn_congr
      (fun n m hm _ => typeI_free_column s (by omega) (by omega) B (ε / 10) n m hm)
      (h.1 b r d C0 ε A hb hr hd hC0 hε hε' hA B _ (alphaI_rows s b r B (ε / 10)))
  · intro b r d ε A hb hr hd hε hε' hA
    refine ⟨0, fun B _ => ?_⟩
    exact levelThirdUnfn_congr
      (fun n m hm _ => typeI_free_column s (by omega) (by omega) B (ε / 10) n m hm)
      (h.2 b r d ε A hb hr hd hε hε' hA B _ (alphaI_rows s b r B (ε / 10)))

end D1220.B2
