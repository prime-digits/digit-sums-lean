import Mathlib
import DigitSums.H1.D1220.B2Sharp

/-!
# D1220.B2 — node N_sm `SignedSmallTerms` (proved)

Paper 1 v4.3, proof of `thm:level-signed`, ll.2019–2021: "The isolated terms vanish on
`[N/b,N)`, and the square term `t k² u` has total mass `O(N^{1/2+δ₀} G² n^{2C₀})`."

On the flat range (`t = t_b t_♭ ≤ G²`) every small term is supported on `m = t k² u` with
`u ≤ U` (the isolated term `2m(m')` of `μ` is `k = 1`; for `λ` both `S*m` and `1_□*m` have
this shape), and `|ν^♭_sm(m)| ≤ 2 #{(t,k,u) : t k² u = m}`.  So the total mass on `[1,N)` is
`≤ 2 G² N^{1/2} U`, and the trivial bound `|Δ(q,a)| ≤ (1 + φ(q)⁻¹)·mass` summed over
`q ≤ Q ≤ N^{1/2-ε}` with `|λ_q| ≤ τ_{C₀}(q)` gives `O(N^{1-9ε/10} n^{O(1)}) = O(N n^{-A})`.
This uses the whole interval `[L,R) ⊆ [1,N)` (no shell reduction is needed).
-/

namespace D1220.B2

open SpecB1B5 Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- The parameter box `[1,G²] × [1,√N] × [1,U]` of the triples `(t, k, u)`. -/
def smallBox (G2 S U : ℕ) : Finset (ℕ × ℕ × ℕ) := Icc 1 G2 ×ˢ Icc 1 S ×ˢ Icc 1 U

lemma abs_cast_le_ite_sq (F : ArithmeticFunction ℤ)
    (hF : ∀ d, |(F d : ℝ)| ≤ if IsSquare d then 1 else 0) (U m : ℕ) :
    |((F * mU U) m : ℝ)| ≤
      (((Nat.divisorsAntidiagonal m).filter (fun y => IsSquare y.1 ∧ y.2 ≤ U)).card : ℝ) := by
  rw [ArithmeticFunction.mul_apply]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_le_sum fun y _ => ?_
  rw [abs_mul]
  have h2 : |(mU U y.2 : ℝ)| ≤ if y.2 ≤ U then 1 else 0 := by
    simp only [mU, trunc_apply]
    split_ifs
    · exact abs_le_one_of_cases _ (af_values .mu y.2)
    · simp
  have h1 := hF y.1
  split_ifs with h h' h''
  · calc |(F y.1 : ℝ)| * |(mU U y.2 : ℝ)| ≤ 1 * 1 := by
          refine mul_le_mul ?_ ?_ (abs_nonneg _) zero_le_one
          · simpa [h.1] using h1
          · simpa [h.2] using h2
      _ = 1 := one_mul 1
  · simp only [not_and_or] at h
    rcases h with h | h
    · have : |(F y.1 : ℝ)| ≤ 0 := by simpa [h] using h1
      have h0 : |(F y.1 : ℝ)| = 0 := le_antisymm this (abs_nonneg _)
      rw [h0, zero_mul]
    · have : |(mU U y.2 : ℝ)| ≤ 0 := by simpa [h] using h2
      have h0 : |(mU U y.2 : ℝ)| = 0 := le_antisymm this (abs_nonneg _)
      rw [h0, mul_zero]

lemma SU_le_sq (U d : ℕ) : |(SU U d : ℝ)| ≤ if IsSquare d then 1 else 0 := by
  simp only [SU, trunc_apply, sqInd_apply]
  split_ifs <;> simp_all

lemma sqInd_le_sq (d : ℕ) : |(sqInd d : ℝ)| ≤ if IsSquare d then 1 else 0 := by
  simp only [sqInd_apply]
  split_ifs <;> simp_all

/-- `|X_sm(m')| ≤ 2 #{(d,u) : d u = m', d = □, u ≤ U}` for both identities. -/
lemma pSm_le (s : SW) (U m : ℕ) (hm : m ≠ 0) :
    |(s.pSm U m : ℝ)| ≤
      2 * (((Nat.divisorsAntidiagonal m).filter (fun y => IsSquare y.1 ∧ y.2 ≤ U)).card : ℝ) := by
  cases s
  · simp only [SW.pSm]
    rw [two_mul, add_apply]
    push_cast
    have hmu : |(mU U m : ℝ)| ≤
        (((Nat.divisorsAntidiagonal m).filter (fun y => IsSquare y.1 ∧ y.2 ≤ U)).card : ℝ) := by
      simp only [mU, trunc_apply]
      split_ifs with hmU
      · refine (abs_le_one_of_cases _ (af_values .mu m)).trans ?_
        have hmem : ((1 : ℕ), m) ∈ (Nat.divisorsAntidiagonal m).filter
            (fun y => IsSquare y.1 ∧ y.2 ≤ U) :=
          Finset.mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul m, hm⟩,
            ⟨⟨1, rfl⟩, hmU⟩⟩
        exact_mod_cast Finset.card_pos.mpr ⟨_, hmem⟩
      · simp
    calc |(mU U m : ℝ) + (mU U m : ℝ)| ≤ |(mU U m : ℝ)| + |(mU U m : ℝ)| := abs_add_le _ _
      _ ≤ _ := by linarith
  · simp only [SW.pSm]
    rw [add_apply]
    push_cast
    calc |((SU U * mU U) m : ℝ) + ((sqInd * mU U) m : ℝ)|
        ≤ |((SU U * mU U) m : ℝ)| + |((sqInd * mU U) m : ℝ)| := abs_add_le _ _
      _ ≤ _ := by
          have h1 := abs_cast_le_ite_sq (SU U) (SU_le_sq U) U m
          have h2 := abs_cast_le_ite_sq sqInd sqInd_le_sq U m
          push_cast at h1 h2
          linarith

/-- The pairs `(d,u)` inject into the triples `(t, √d, u)` with `t k² u = m`. -/
lemma card_sq_pairs_le {m t m' G2 S U : ℕ} (hm : t * m' = m) (ht1 : 1 ≤ t) (ht : t ≤ G2)
    (hS : m' ≤ S * S + 2 * S) (hm' : m' ≠ 0) :
    ((Nat.divisorsAntidiagonal m').filter (fun y => IsSquare y.1 ∧ y.2 ≤ U)).card
      ≤ ((smallBox G2 S U).filter (fun x => x.1 * x.2.1 ^ 2 * x.2.2 = m)).card := by
  refine Finset.card_le_card_of_injOn (fun y => (t, Nat.sqrt y.1, y.2)) ?_ ?_
  · intro y hy
    simp only [coe_filter, Set.mem_ofPred_eq, Nat.mem_divisorsAntidiagonal] at hy
    obtain ⟨⟨hy1, -⟩, ⟨k, hk⟩, hyU⟩ := hy
    have hk' : Nat.sqrt y.1 = k := by rw [hk]; exact Nat.sqrt_eq k
    have hy10 : y.1 ≠ 0 := fun h => hm' (by rw [← hy1, h, zero_mul])
    have hy20 : y.2 ≠ 0 := fun h => hm' (by rw [← hy1, h, mul_zero])
    have hk0 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · exact absurd (by rw [hk, h]) hy10
      · exact h
    have hkS : k ≤ S := by
      have h1 : k * k ≤ m' := by
        rw [← hk, ← hy1]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hy20)
      by_contra hlt
      push_neg at hlt
      have : (S + 1) * (S + 1) ≤ k * k := Nat.mul_le_mul hlt hlt
      nlinarith
    simp only [coe_filter, smallBox, Set.mem_ofPred_eq, mem_product, mem_Icc, hk']
    refine ⟨⟨⟨ht1, ht⟩, ⟨hk0, hkS⟩, ⟨Nat.pos_of_ne_zero hy20, hyU⟩⟩, ?_⟩
    rw [← hm, ← hy1, hk]; ring
  · intro y hy y' hy' h
    simp only [coe_filter, Set.mem_ofPred_eq] at hy hy'
    simp only [Prod.mk.injEq] at h
    obtain ⟨k, hk⟩ := hy.2.1
    obtain ⟨k', hk'⟩ := hy'.2.1
    have e1 : y.1 = y'.1 := by
      have := h.2.1
      rw [hk, hk', Nat.sqrt_eq, Nat.sqrt_eq] at this
      rw [hk, hk', this]
    exact Prod.ext e1 h.2.2

/-- **Pointwise.** `|ν^♭_sm(m)| ≤ 2 #{(t,k,u) ∈ box : t k² u = m}` on `[1, N)`. -/
lemma small_pointwise (s : SW) {b r B n : ℕ} (hb : 2 ≤ b) (hr : 2 ≤ r) (δ0 : ℝ) (m : ℕ)
    (hm : 1 ≤ m) (hmN : m < b ^ n) :
    |pieceFn s .small b r B δ0 n m| ≤ 2 * ∑ x ∈ smallBox (n ^ B * n ^ B) (Nat.sqrt (b ^ n))
      (Ucut b n δ0), if x.1 * x.2.1 ^ 2 * x.2.2 = m then (1 : ℝ) else 0 := by
  classical
  have hsum0 : 0 ≤ ∑ x ∈ smallBox (n ^ B * n ^ B) (Nat.sqrt (b ^ n)) (Ucut b n δ0),
      if x.1 * x.2.1 ^ 2 * x.2.2 = m then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  simp only [pieceFn]
  split_ifs with hf
  · have hm0 : m ≠ 0 := by omega
    have htm : tW b r m * mCo b r m = m := partOn_mul_compl _ hm0
    have ht0 : tW b r m ≠ 0 := partOn_ne_zero _ m
    have hm'0 : mCo b r m ≠ 0 := partOn_ne_zero _ m
    -- `t = t_b t_♭ ≤ G²`
    have htG : tW b r m ≤ n ^ B * n ^ B := by
      have h := tB_mul_tFlat_of_wsmooth ht0 (tW_wsmooth b r m)
      rw [tB_tW (by omega) (by omega), tFlat_tW] at h
      rw [← h]; exact Nat.mul_le_mul hf.1 hf.2
    have hm'N : mCo b r m ≤ Nat.sqrt (b ^ n) * Nat.sqrt (b ^ n) + 2 * Nat.sqrt (b ^ n) := by
      have h1 : mCo b r m ≤ m := by
        calc mCo b r m ≤ tW b r m * mCo b r m := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ht0)
          _ = m := htm
      have h2 := Nat.lt_succ_sqrt (b ^ n)
      have : m < Nat.succ (Nat.sqrt (b ^ n)) * Nat.succ (Nat.sqrt (b ^ n)) := by omega
      rw [Nat.succ_eq_add_one] at this
      nlinarith
    have hcard := card_sq_pairs_le (U := Ucut b n δ0) htm (Nat.pos_of_ne_zero ht0) htG hm'N hm'0
    rw [Finset.sum_boole]
    push_cast
    rw [abs_mul]
    have hν : |(s.af (tW b r m) : ℝ)| ≤ 1 := abs_le_one_of_cases _ (af_values s _)
    have hX := pSm_le s (Ucut b n δ0) (mCo b r m) hm'0
    have hc : (((Nat.divisorsAntidiagonal (mCo b r m)).filter
        (fun y => IsSquare y.1 ∧ y.2 ≤ Ucut b n δ0)).card : ℝ)
        ≤ (((smallBox (n ^ B * n ^ B) (Nat.sqrt (b ^ n)) (Ucut b n δ0)).filter
          (fun x => x.1 * x.2.1 ^ 2 * x.2.2 = m)).card : ℝ) := by exact_mod_cast hcard
    calc |(s.af (tW b r m) : ℝ)| * |(s.pSm (Ucut b n δ0) (mCo b r m) : ℝ)|
        ≤ 1 * (2 * (((Nat.divisorsAntidiagonal (mCo b r m)).filter
            (fun y => IsSquare y.1 ∧ y.2 ≤ Ucut b n δ0)).card : ℝ)) :=
          mul_le_mul hν hX (abs_nonneg _) zero_le_one
      _ ≤ _ := by linarith
  · rw [abs_zero]; linarith

/-- **Mass.** `Σ_{m ∈ [L,R)} |ν^♭_sm(m)| ≤ 2 G² √N U`. -/
lemma small_mass (s : SW) {b r B n : ℕ} (hb : 2 ≤ b) (hr : 2 ≤ r) (δ0 : ℝ) (L R : ℕ)
    (hL : 1 ≤ L) (hR : R ≤ b ^ n) :
    ∑ m ∈ Ico L R, |pieceFn s .small b r B δ0 n m|
      ≤ 2 * (((n ^ B * n ^ B) * Nat.sqrt (b ^ n) * Ucut b n δ0 : ℕ) : ℝ) := by
  classical
  set T := smallBox (n ^ B * n ^ B) (Nat.sqrt (b ^ n)) (Ucut b n δ0)
  calc ∑ m ∈ Ico L R, |pieceFn s .small b r B δ0 n m|
      ≤ ∑ m ∈ Ico L R, 2 * ∑ x ∈ T, if x.1 * x.2.1 ^ 2 * x.2.2 = m then (1 : ℝ) else 0 :=
        Finset.sum_le_sum fun m hm => by
          have := Finset.mem_Ico.mp hm
          exact small_pointwise s hb hr δ0 m (by omega) (by omega)
    _ = 2 * ∑ x ∈ T, ∑ m ∈ Ico L R, if x.1 * x.2.1 ^ 2 * x.2.2 = m then (1 : ℝ) else 0 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 2 * ∑ x ∈ T, (1 : ℝ) := by
        gcongr with x _
        rw [Finset.sum_ite_eq]
        split_ifs <;> norm_num
    _ = 2 * ((n ^ B * n ^ B) * Nat.sqrt (b ^ n) * Ucut b n δ0 : ℕ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        simp only [T, smallBox, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]
        push_cast; ring

/-- The mass in powers: `2 G² √N U ≤ 2 n^{2B} N^{1/2 + δ₀}`. -/
lemma small_mass_le {b n B : ℕ} (hb : 2 ≤ b) (δ0 : ℝ) (hδ0 : 0 ≤ δ0) :
    2 * (((n ^ B * n ^ B) * Nat.sqrt (b ^ n) * Ucut b n δ0 : ℕ) : ℝ)
      ≤ 2 * (n : ℝ) ^ (2 * B) * ((b ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + δ0) := by
  set N : ℝ := ((b ^ n : ℕ) : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Nat.pos_of_ne_zero (by positivity)
  have hs : (Nat.sqrt (b ^ n) : ℝ) ≤ N ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]; exact Real.nat_sqrt_le_real_sqrt
  have hU : (Ucut b n δ0 : ℝ) ≤ N ^ δ0 := Nat.floor_le (by positivity)
  push_cast
  rw [Real.rpow_add hN0, show 2 * B = B + B by ring, pow_add]
  have h0 : (0 : ℝ) ≤ (n : ℝ) ^ B * (n : ℝ) ^ B := by positivity
  have h1 : (0 : ℝ) ≤ (Nat.sqrt (b ^ n) : ℝ) := Nat.cast_nonneg _
  calc _ = 2 * ((n : ℝ) ^ B * (n : ℝ) ^ B) * ((Nat.sqrt (b ^ n) : ℝ) * (Ucut b n δ0 : ℝ)) := by
        ring
    _ ≤ _ := by gcongr

/-- The `q`-sum for `ν^♭_sm`, `Q ≤ N^{1/2-ε}`. -/
lemma small_qsum {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1 / 100)
    (B C Q : ℕ) (hQ : (Q : ℝ) ≤ ((b ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - ε)) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : M ≤ 2 * (n : ℝ) ^ (2 * B) * ((b ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + ε / 10)) :
    ∑ q ∈ Icc 1 Q, (tauK C q : ℝ) * (0 / q + M / Nat.totient q + M)
      ≤ (4 * (1 + Real.log b) ^ (2 * C)) *
        ((n : ℝ) ^ (2 * B + 2 * C) * ((b ^ n : ℕ) : ℝ) ^ (1 - 9 * ε / 10)) := by
  set N : ℝ := ((b ^ n : ℕ) : ℝ) with hN
  have hN1 : 1 ≤ N := by rw [hN]; exact_mod_cast Nat.one_le_pow n b (by omega)
  have hN0 : 0 < N := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine (qsum_le Q C 0 M M le_rfl hM0 hM0).trans ?_
  have hQN : Q ≤ b ^ n := by
    have h1 : N ^ ((1 : ℝ) / 2 - ε) ≤ N := by
      calc N ^ ((1 : ℝ) / 2 - ε) ≤ N ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        _ = N := Real.rpow_one N
    have h2 : (Q : ℝ) ≤ ((b ^ n : ℕ) : ℝ) := hQ.trans h1
    exact_mod_cast h2
  have hL : Lg Q ^ (2 * C) ≤ (n : ℝ) ^ (2 * C) * (1 + Real.log b) ^ (2 * C) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Lg_nonneg Q) ((Lg_mono hQN).trans (Lg_pow_le hb hn)) _
  have hP1 : 1 ≤ N ^ ((1 : ℝ) / 2 - ε) := Real.one_le_rpow hN1 (by linarith)
  -- `M (1 + Q) ≤ 2 M N^{1/2-ε}`
  have hS : 0 + M + M * Q ≤ 2 * M * N ^ ((1 : ℝ) / 2 - ε) := by
    have := mul_le_mul_of_nonneg_left hQ hM0
    have h2 : M ≤ M * N ^ ((1 : ℝ) / 2 - ε) := le_mul_of_one_le_right hM0 hP1
    linarith
  have hexp : N ^ ((1 : ℝ) / 2 + ε / 10) * N ^ ((1 : ℝ) / 2 - ε) = N ^ (1 - 9 * ε / 10) := by
    rw [← Real.rpow_add hN0]; congr 1; ring
  have hlb : 0 ≤ (1 + Real.log b) ^ (2 * C) := by
    have : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b))
    positivity
  have hP0 : 0 ≤ N ^ ((1 : ℝ) / 2 - ε) := by positivity
  calc (0 + M + M * Q) * Lg Q ^ (2 * C)
      ≤ (2 * M * N ^ ((1 : ℝ) / 2 - ε)) * ((n : ℝ) ^ (2 * C) * (1 + Real.log b) ^ (2 * C)) :=
        mul_le_mul hS hL (pow_nonneg (Lg_nonneg Q) _) (by positivity)
    _ ≤ (2 * (2 * (n : ℝ) ^ (2 * B) * N ^ ((1 : ℝ) / 2 + ε / 10)) * N ^ ((1 : ℝ) / 2 - ε))
          * ((n : ℝ) ^ (2 * C) * (1 + Real.log b) ^ (2 * C)) := by gcongr
    _ = (4 * (1 + Real.log b) ^ (2 * C)) * ((n : ℝ) ^ (2 * B) * (n : ℝ) ^ (2 * C)
          * (N ^ ((1 : ℝ) / 2 + ε / 10) * N ^ ((1 : ℝ) / 2 - ε))) := by ring
    _ = _ := by rw [hexp, ← pow_add]

/-- **Node N_sm (proved).** `SignedSmallTerms s` for `s ∈ {μ, λ}`. -/
theorem signedSmallTerms (s : SW) : SignedSmallTerms s := by
  constructor
  · intro b r d C0 ε A hb hr _ _ hε hε1 hA
    refine ⟨0, fun B _ => ?_⟩
    obtain ⟨Cf, hCf, habs⟩ := absorb hb A hA (2 * B + 2 * C0) (2 * B + 2 * C0 + ⌈A⌉₊)
      (by have := Nat.le_ceil A; push_cast; linarith) (9 * ε / 10) (by positivity)
      (4 * (1 + Real.log b) ^ (2 * C0))
      (by have : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b))
          positivity)
    refine ⟨Cf, hCf, ?_⟩
    intro n hn t Q Qs vs _ _ L R hL hLR hR a _ Q0 lam hQ01 hQ0 hwf
    set N : ℝ := ((b ^ n : ℕ) : ℝ)
    set M := ∑ m ∈ Ico L R, |pieceFn s .small b r B (ε / 10) n m|
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hM : M ≤ 2 * (n : ℝ) ^ (2 * B) * N ^ ((1 : ℝ) / 2 + ε / 10) :=
      (small_mass s hb hr (ε / 10) L R hL hR).trans (small_mass_le hb _ (by positivity))
    have hQ : ((⌊Q0⌋₊ : ℕ) : ℝ) ≤ N ^ ((1 : ℝ) / 2 - ε) := (Nat.floor_le (by linarith)).trans hQ0
    calc ‖∑ q ∈ (Finset.Icc 1 ⌊Q0⌋₊).filter
          (fun q => Nat.Coprime q (radNat (b * r)) ∧ Nat.Coprime q a.natAbs),
          lam q * deltaDisc (pieceFn s .small b r B (ε / 10) n) (polyCellTest b r n t Q Qs vs)
            (discInterval L R) q (a.natAbs % q)‖
        ≤ ∑ q ∈ (Finset.Icc 1 ⌊Q0⌋₊).filter
          (fun q => Nat.Coprime q (radNat (b * r)) ∧ Nat.Coprime q a.natAbs),
          ‖lam q * deltaDisc (pieceFn s .small b r B (ε / 10) n) (polyCellTest b r n t Q Qs vs)
            (discInterval L R) q (a.natAbs % q)‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ (Finset.Icc 1 ⌊Q0⌋₊).filter
          (fun q => Nat.Coprime q (radNat (b * r)) ∧ Nat.Coprime q a.natAbs),
          (tauK C0 q : ℝ) * (0 / q + M / Nat.totient q + M) := by
          refine Finset.sum_le_sum fun q hq => ?_
          obtain ⟨hq1, _⟩ := Finset.mem_filter.mp hq
          have hq1' := (Finset.mem_Icc.mp hq1).1
          rw [norm_mul]
          exact mul_le_mul (wf_lam_le hQ01 hwf q hq1')
            (norm_deltaDisc_le_mass _ _ (norm_polyCellTest_le' b r n t Q Qs vs) _ q _ M le_rfl)
            (norm_nonneg _) (Nat.cast_nonneg _)
      _ ≤ ∑ q ∈ Finset.Icc 1 ⌊Q0⌋₊, (tauK C0 q : ℝ) * (0 / q + M / Nat.totient q + M) :=
          sum_filter_le_Icc _ _ _ fun q _ => by positivity
      _ ≤ _ := small_qsum hb hn ε hε hε1 B C0 _ hQ M hM0 hM
      _ ≤ (4 * (1 + Real.log b) ^ (2 * C0)) *
          (((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (2 * B + 2 * C0) / (n : ℝ) ^ (2 * B + 2 * C0 + ⌈A⌉₊)
            + (n : ℝ) ^ (2 * B + 2 * C0) * ((b ^ n : ℕ) : ℝ) ^ (1 - 9 * ε / 10)) := by
          have h0 : 0 ≤ (1 + Real.log b) ^ (2 * C0) := by
            have : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b))
            positivity
          have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact le_add_of_nonneg_left (by positivity)
      _ ≤ _ := habs n hn
  · intro b r d ε A hb hr _ hε hε1 hA
    refine ⟨0, fun B _ => ?_⟩
    obtain ⟨Cf, hCf, habs⟩ := absorb hb A hA (2 * B + 2 * 1) (2 * B + 2 * 1 + ⌈A⌉₊)
      (by have := Nat.le_ceil A; push_cast; linarith) (9 * ε / 10) (by positivity)
      (4 * (1 + Real.log b) ^ (2 * 1))
      (by have : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b))
          positivity)
    refine ⟨Cf, hCf, ?_⟩
    intro n hn t Q Qs vs _ _ L R hL hLR hR
    set N : ℝ := ((b ^ n : ℕ) : ℝ)
    have hN1 : 1 ≤ N := by simp only [N]; exact_mod_cast Nat.one_le_pow n b (by omega)
    set M := ∑ m ∈ Ico L R, |pieceFn s .small b r B (ε / 10) n m|
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hM : M ≤ 2 * (n : ℝ) ^ (2 * B) * N ^ ((1 : ℝ) / 2 + ε / 10) :=
      (small_mass s hb hr (ε / 10) L R hL hR).trans (small_mass_le hb _ (by positivity))
    have hQ : ((⌊N ^ ((1 : ℝ) / 3 - ε)⌋₊ : ℕ) : ℝ) ≤ N ^ ((1 : ℝ) / 2 - ε) :=
      (Nat.floor_le (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
    calc ∑ q ∈ (Finset.Icc 1 ⌊N ^ ((1 : ℝ) / 3 - ε)⌋₊).filter
          (fun q => Nat.Coprime q (radNat (b * r))),
          maxUnitNorm q (fun a => deltaDisc (pieceFn s .small b r B (ε / 10) n)
            (polyCellTest b r n t Q Qs vs) (discInterval L R) q a)
        ≤ ∑ q ∈ (Finset.Icc 1 ⌊N ^ ((1 : ℝ) / 3 - ε)⌋₊).filter
          (fun q => Nat.Coprime q (radNat (b * r))),
          (tauK 1 q : ℝ) * (0 / q + M / Nat.totient q + M) := by
          refine Finset.sum_le_sum fun q hq => ?_
          obtain ⟨hq1, _⟩ := Finset.mem_filter.mp hq
          have hq1' := (Finset.mem_Icc.mp hq1).1
          rw [dv_tauK_one (by omega), Nat.cast_one, one_mul]
          exact maxUnitNorm_le' (by positivity) fun a =>
            norm_deltaDisc_le_mass _ _ (norm_polyCellTest_le' b r n t Q Qs vs) _ q a M le_rfl
      _ ≤ ∑ q ∈ Finset.Icc 1 ⌊N ^ ((1 : ℝ) / 3 - ε)⌋₊, (tauK 1 q : ℝ) *
            (0 / q + M / Nat.totient q + M) :=
          sum_filter_le_Icc _ _ _ fun q _ => by positivity
      _ ≤ _ := small_qsum hb hn ε hε hε1 B 1 _ hQ M hM0 hM
      _ ≤ (4 * (1 + Real.log b) ^ (2 * 1)) *
          (((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (2 * B + 2 * 1) / (n : ℝ) ^ (2 * B + 2 * 1 + ⌈A⌉₊)
            + (n : ℝ) ^ (2 * B + 2 * 1) * ((b ^ n : ℕ) : ℝ) ^ (1 - 9 * ε / 10)) := by
          have h0 : 0 ≤ (1 + Real.log b) ^ (2 * 1) := by
            have : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b))
            positivity
          have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact le_add_of_nonneg_left (by positivity)
      _ ≤ _ := habs n hn

end D1220.B2
