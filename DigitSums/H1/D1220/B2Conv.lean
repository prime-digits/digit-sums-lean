import Mathlib
import DigitSums.H1.D1220.B2Assembly

/-!
# D1220.B2 — how the signed weight enters the Type I / Type II decomposition

Paper 1 v4.3, proof of `thm:level-signed` (ll.2014–2025): on the flat range,
`ν^♭(m) = ν(t) (ν χ_W)(m')` and, "multiplying `eq:mu-identity` by the completely multiplicative
`χ_W`", every piece is a convolution `g * (X · χ_W)` with `g(t) = ν(t) 1_{t | W^∞, flat}`;
"expanding `χ_W(v) = Σ_{e | (v,W)} μ(e)` in the Type I column gives rows `k = teu` ... and free
columns".

Proved here (no hypotheses):
* `piece_eq_conv`: for every identity term `X`, `1_flat(m) ν(t) X(m') = (g * X·χ_W)(m)`;
* `chiW_eq`: `χ_W = (μ 1_{·|W}) * 1`;
* `typeI_free_column`: the Type I piece is `Σ_{k | m} α(k)` with the explicit row weight
  `α = -g * (m χ_W) * (m χ_W) * μ1_{·|W}` (μ) resp. `-g * (Sχ_W) * (mχ_W) * (mχ_W) * μ1_{·|W}` (λ);
* `typeI_rows_support`: `α(k) = 0` for `k > G² · W · U³`.
-/

namespace D1220.B2

open SpecB1B5 ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-! ## 1. Factorisation of `partOn` -/

lemma partOn_ne_zero (P : ℕ → Prop) [DecidablePred P] (m : ℕ) : partOn P m ≠ 0 := by
  unfold partOn
  refine Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ ?_
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero

lemma partOn_eq_prod (P : ℕ → Prop) [DecidablePred P] (m : ℕ) :
    partOn P m = (m.factorization.filter P).prod (· ^ ·) := by
  unfold partOn Finsupp.prod
  rw [Finsupp.support_filter, Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Finsupp.filter_apply_pos _ _ (Finset.mem_filter.mp hp).2]

lemma partOn_factorization (P : ℕ → Prop) [DecidablePred P] (m : ℕ) :
    (partOn P m).factorization = m.factorization.filter P := by
  rw [partOn_eq_prod]
  apply Nat.prod_pow_factorization_eq_self
  intro p hp
  rw [Finsupp.support_filter, Nat.support_factorization] at hp
  exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1

/-- Two `partOn`s agree when their predicates agree on the primes. -/
lemma partOn_congr_primes (P P' : ℕ → Prop) [DecidablePred P] [DecidablePred P'] (m m' : ℕ)
    (h : ∀ p, p.Prime → (m.factorization.filter P) p = (m'.factorization.filter P') p) :
    partOn P m = partOn P' m' := by
  apply Nat.eq_of_factorization_eq (partOn_ne_zero P m) (partOn_ne_zero P' m')
  intro p
  rw [partOn_factorization, partOn_factorization]
  by_cases hp : p.Prime
  · exact h p hp
  · simp [Finsupp.filter_apply, Nat.factorization_eq_zero_of_not_prime _ hp]

/-! ## 2. `W`-smooth numbers and the uniqueness of `m = t m'` -/

lemma prime_dvd_W_of_dvd_b {b r p : ℕ} (hb : b ≠ 0) (hr : r ≠ 0) (hp : p.Prime) (hpb : p ∣ b) :
    p ∣ Wof b r := by
  unfold Wof radNat
  apply Finset.dvd_prod_of_mem
  exact Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_of_dvd_left hpb r, mul_ne_zero hb hr⟩

/-- `x` is `W`-smooth: every prime factor divides `W`. -/
def WSmooth (W x : ℕ) : Prop := ∀ p, p.Prime → p ∣ x → p ∣ W

lemma tW_wsmooth (b r m : ℕ) : WSmooth (Wof b r) (tW b r m) := by
  intro p hp hpx
  have h0 : (tW b r m).factorization p ≠ 0 :=
    (Nat.Prime.factorization_pos_of_dvd hp (partOn_ne_zero _ m) hpx).ne'
  unfold tW at h0
  rw [partOn_factorization, Finsupp.filter_apply] at h0
  by_contra hc
  simp [hc] at h0

lemma mCo_coprime (b r m : ℕ) : Nat.Coprime (mCo b r m) (Wof b r) := by
  rw [Nat.coprime_comm, Nat.Coprime]
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hpW : p ∣ Wof b r := hpd.trans (Nat.gcd_dvd_left _ _)
  have hpm : p ∣ mCo b r m := hpd.trans (Nat.gcd_dvd_right _ _)
  have h0 : (mCo b r m).factorization p ≠ 0 :=
    (Nat.Prime.factorization_pos_of_dvd hp (partOn_ne_zero _ m) hpm).ne'
  unfold mCo at h0
  rw [partOn_factorization, Finsupp.filter_apply] at h0
  simp [hpW] at h0

/-- If `m = x y` with `x` `W`-smooth and `(y, W) = 1`, then `x = t` and `y = m'`. -/
lemma eq_tW_of_mul {b r m x y : ℕ} (hm : m ≠ 0) (hxy : x * y = m)
    (hx : WSmooth (Wof b r) x) (hy : Nat.Coprime y (Wof b r)) : x = tW b r m := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hxy; exact hm hxy.symm
  have hy0 : y ≠ 0 := by rintro rfl; simp at hxy; exact hm hxy.symm
  apply Nat.eq_of_factorization_eq hx0 (partOn_ne_zero _ m)
  intro p
  rw [partOn_factorization, ← hxy, Nat.factorization_mul hx0 hy0, Finsupp.filter_apply]
  by_cases hp : p.Prime
  · by_cases hpW : p ∣ Wof b r
    · have : ¬ p ∣ y := by
        intro h
        have h' := Nat.dvd_gcd h hpW
        rw [hy.gcd_eq_one] at h'
        exact hp.one_lt.ne' (Nat.dvd_one.mp h')
      simp [hpW, Nat.factorization_eq_zero_of_not_dvd this]
    · have : ¬ p ∣ x := fun h => hpW (hx p hp h)
      simp [hpW, Nat.factorization_eq_zero_of_not_dvd this]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma tW_tW (b r m : ℕ) : tW b r (tW b r m) = tW b r m := by
  unfold tW
  apply partOn_congr_primes
  intro p _
  rw [partOn_factorization]
  simp only [Finsupp.filter_apply]
  split_ifs <;> rfl

lemma tB_tW {b r m : ℕ} (hb : b ≠ 0) (hr : r ≠ 0) : tB b (tW b r m) = tB b m := by
  unfold tB tW
  apply partOn_congr_primes
  intro p hp
  rw [partOn_factorization]
  simp only [Finsupp.filter_apply]
  by_cases h : p ∣ b
  · simp [h, prime_dvd_W_of_dvd_b hb hr hp h]
  · simp [h]

lemma tFlat_tW (b r m : ℕ) : tFlat b r (tW b r m) = tFlat b r m := by
  unfold tFlat tW
  apply partOn_congr_primes
  intro p _
  rw [partOn_factorization]
  simp only [Finsupp.filter_apply]
  by_cases h : p ∣ Wof b r <;> simp [h]

/-- A `W`-smooth number is `t_b t_♭`. -/
lemma tB_mul_tFlat_of_wsmooth {b r x : ℕ} (hx0 : x ≠ 0) (hx : WSmooth (Wof b r) x) :
    tB b x * tFlat b r x = x := by
  have h := partOn_mul_compl (fun p => p ∣ b) hx0
  have e : partOn (fun p => ¬ p ∣ b) x = tFlat b r x := by
    unfold tFlat
    apply partOn_congr_primes
    intro p hp
    simp only [Finsupp.filter_apply]
    by_cases hpb : p ∣ b
    · simp [hpb]
    · by_cases hpx : p ∣ x
      · simp [hpb, hx p hp hpx]
      · simp [hpb, Nat.factorization_eq_zero_of_not_dvd hpx]
  rw [e] at h
  exact h

/-! ## 3. `χ_W` and the convolution form of the pieces -/

/-- The principal character `χ_W` mod `W`. -/
def chiW (W : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun k => if k ≠ 0 ∧ Nat.Coprime k W then 1 else 0, by simp⟩

@[simp] lemma chiW_apply (W k : ℕ) : chiW W k = if k ≠ 0 ∧ Nat.Coprime k W then 1 else 0 := rfl

lemma chiW_mul (W x y : ℕ) : chiW W (x * y) = chiW W x * chiW W y := by
  simp only [chiW_apply, Nat.coprime_mul_iff_left, ne_eq, mul_eq_zero, not_or]
  split_ifs <;> simp_all

/-- Multiplying a convolution by the completely multiplicative `χ_W`. -/
lemma pmul_chiW_mul (W : ℕ) (f g : ArithmeticFunction ℤ) :
    (f * g).pmul (chiW W) = f.pmul (chiW W) * g.pmul (chiW W) := by
  ext n
  rw [pmul_apply, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1, chiW_mul, pmul_apply, pmul_apply]
  ring

lemma pmul_chiW_neg (W : ℕ) (f : ArithmeticFunction ℤ) :
    (-f).pmul (chiW W) = -(f.pmul (chiW W)) := by
  ext n; simp only [pmul_apply, neg_apply, chiW_apply]; split_ifs <;> simp

lemma zeta_pmul_chiW (W : ℕ) : (zetaZ).pmul (chiW W) = chiW W := by
  ext n
  by_cases hn : n = 0 <;> simp [hn]

/-- `μ 1_{· | W}`. -/
def muW (W : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun k => if k ∣ W then μ k else 0, by simp⟩

/-- `χ_W(v) = Σ_{e | (v, W)} μ(e)`, i.e. `χ_W = (μ 1_{·|W}) * 1` (for `W ≠ 0`). -/
theorem chiW_eq (W : ℕ) (_hW : W ≠ 0) : chiW W = muW W * zetaZ := by
  ext n
  rw [coe_mul_zeta_apply]
  by_cases hn : n = 0
  · simp [hn]
  have hg : Nat.gcd n W ≠ 0 := Nat.gcd_ne_zero_left hn
  have hset : (n.divisors.filter (· ∣ W)) = (Nat.gcd n W).divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    tauto
  have hs : (∑ i ∈ n.divisors, muW W i) = ∑ i ∈ (Nat.gcd n W).divisors, (μ i : ℤ) := by
    rw [← hset, Finset.sum_filter]
    rfl
  rw [hs, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply, chiW_apply]
  simp [hn, Nat.Coprime]

open Classical in
/-- `g(t) = ν(t) 1_{t | W^∞} 1_{max(t_b, t_♭) ≤ G}`. -/
noncomputable def gFlat (s : SW) (b r B n : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun t => if t ≠ 0 ∧ WSmooth (Wof b r) t ∧ isFlat b r B n t then s.af t else 0, by simp⟩

/-- **Proved.** `1_flat(m) ν(t) X(m') = (g * X χ_W)(m)` for every arithmetic function `X`. -/
theorem piece_eq_conv (s : SW) {b r : ℕ} (hb : b ≠ 0) (hr : r ≠ 0) (B n m : ℕ) (hm : m ≠ 0)
    (X : ArithmeticFunction ℤ) :
    (open Classical in if isFlat b r B n m then s.af (tW b r m) * X (mCo b r m) else 0)
      = (gFlat s b r B n * X.pmul (chiW (Wof b r))) m := by
  classical
  rw [ArithmeticFunction.mul_apply]
  have hmem : (tW b r m, mCo b r m) ∈ Nat.divisorsAntidiagonal m :=
    Nat.mem_divisorsAntidiagonal.mpr ⟨partOn_mul_compl _ hm, hm⟩
  rw [Finset.sum_eq_single (tW b r m, mCo b r m)]
  · have hflat : isFlat b r B n (tW b r m) ↔ isFlat b r B n m := by
      unfold isFlat; rw [tB_tW hb hr, tFlat_tW]
    have hg : gFlat s b r B n (tW b r m) = if isFlat b r B n m then s.af (tW b r m) else 0 := by
      simp only [gFlat, coe_mk]
      by_cases hf : isFlat b r B n m
      · rw [if_pos ⟨partOn_ne_zero _ m, tW_wsmooth b r m, hflat.mpr hf⟩, if_pos hf]
      · rw [if_neg (fun h => hf (hflat.mp h.2.2)), if_neg hf]
    have hc : chiW (Wof b r) (mCo b r m) = 1 := by
      rw [chiW_apply, if_pos ⟨partOn_ne_zero _ m, mCo_coprime b r m⟩]
    simp only [pmul_apply, hg, hc, mul_one]
    split_ifs <;> simp
  · rintro ⟨x, y⟩ hxy hne
    have hxy' := Nat.mem_divisorsAntidiagonal.mp hxy
    simp only at hxy'
    simp only [gFlat, coe_mk, pmul_apply, chiW_apply]
    by_cases hg : x ≠ 0 ∧ WSmooth (Wof b r) x ∧ isFlat b r B n x
    · by_cases hc : y ≠ 0 ∧ Nat.Coprime y (Wof b r)
      · exfalso
        have hx := eq_tW_of_mul hm hxy'.1 hg.2.1 hc.2
        apply hne
        have hy : y = mCo b r m := by
          have h1 := partOn_mul_compl (fun p => p ∣ Wof b r) hm
          have hx0 : tW b r m ≠ 0 := partOn_ne_zero _ m
          have : tW b r m * y = tW b r m * mCo b r m := by
            calc tW b r m * y = x * y := by rw [hx]
              _ = m := hxy'.1
              _ = tW b r m * mCo b r m := h1.symm
          exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hx0) this
        rw [hx, hy]
      · simp [hg, hc]
    · simp [hg]
  · intro h; exact absurd hmem h

/-! ## 4. The Type I piece has free columns -/

/-- Row weights of the Type I piece. -/
noncomputable def alphaI (s : SW) (b r B n U : ℕ) : ArithmeticFunction ℤ :=
  match s with
  | .mu => -(gFlat s b r B n * (mU U).pmul (chiW (Wof b r)) * (mU U).pmul (chiW (Wof b r))
      * muW (Wof b r))
  | .liou => -(gFlat s b r B n * (SU U).pmul (chiW (Wof b r)) * (mU U).pmul (chiW (Wof b r))
      * (mU U).pmul (chiW (Wof b r)) * muW (Wof b r))

lemma Wof_ne_zero' (b r : ℕ) : Wof b r ≠ 0 := by
  unfold Wof radNat
  refine Finset.prod_ne_zero_iff.mpr fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero

lemma Wof_ne_zero {b r : ℕ} (_hb : b ≠ 0) (_hr : r ≠ 0) : Wof b r ≠ 0 := by
  unfold Wof radNat
  refine Finset.prod_ne_zero_iff.mpr fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero

/-- `g * pI·χ_W = α * 1`. -/
theorem gFlat_mul_pI (s : SW) {b r : ℕ} (hb : b ≠ 0) (hr : r ≠ 0) (B n U : ℕ) :
    gFlat s b r B n * (s.pI U).pmul (chiW (Wof b r)) = alphaI s b r B n U * zetaZ := by
  have hW := chiW_eq (Wof b r) (Wof_ne_zero hb hr)
  cases s
  · simp only [SW.pI, alphaI, pmul_chiW_neg, pmul_chiW_mul, zeta_pmul_chiW]
    linear_combination (-(gFlat SW.mu b r B n * (mU U).pmul (chiW (Wof b r))
      * (mU U).pmul (chiW (Wof b r)))) * hW
  · simp only [SW.pI, alphaI, pmul_chiW_neg, pmul_chiW_mul, zeta_pmul_chiW]
    linear_combination (-(gFlat SW.liou b r B n * (SU U).pmul (chiW (Wof b r))
      * (mU U).pmul (chiW (Wof b r)) * (mU U).pmul (chiW (Wof b r)))) * hW

/-- **Proved.** The Type I piece of the proof of `thm:level-signed` is a Type I sum with free
columns: `ν^♭_I(m) = Σ_{k | m} α(k)` for `m ≥ 1`. -/
theorem typeI_free_column (s : SW) {b r : ℕ} (hb : b ≠ 0) (hr : r ≠ 0) (B : ℕ) (δ0 : ℝ)
    (n m : ℕ) (hm : 1 ≤ m) :
    pieceFn s .typeI b r B δ0 n m
      = ∑ k ∈ m.divisors, (alphaI s b r B n (Ucut b n δ0) k : ℝ) := by
  have h := piece_eq_conv s hb hr B n m (by omega) (s.pI (Ucut b n δ0))
  rw [gFlat_mul_pI s hb hr, coe_mul_zeta_apply] at h
  simp only [pieceFn]
  rw [← Int.cast_sum, ← h]
  split_ifs <;> simp

/-! ## 5. Support of the rows -/

lemma mul_support_le (f g : ArithmeticFunction ℤ) (F G : ℕ)
    (hf : ∀ k, F < k → f k = 0) (hg : ∀ k, G < k → g k = 0) :
    ∀ k, F * G < k → (f * g) k = 0 := by
  intro k hk
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' := (Nat.mem_divisorsAntidiagonal.mp hx).1
  by_cases h1 : F < x.1
  · rw [hf _ h1, zero_mul]
  · by_cases h2 : G < x.2
    · rw [hg _ h2, mul_zero]
    · exfalso
      have : x.1 * x.2 ≤ F * G := Nat.mul_le_mul (by omega) (by omega)
      omega

lemma pmul_support_le (f χ : ArithmeticFunction ℤ) (F : ℕ) (hf : ∀ k, F < k → f k = 0) :
    ∀ k, F < k → (f.pmul χ) k = 0 := by
  intro k hk; rw [pmul_apply, hf k hk, zero_mul]

lemma gFlat_support (s : SW) {b r : ℕ} (B n : ℕ) :
    ∀ k, n ^ B * n ^ B < k → gFlat s b r B n k = 0 := by
  classical
  intro k hk
  simp only [gFlat, coe_mk]
  rw [if_neg]
  rintro ⟨hk0, hks, h1, h2⟩
  have := tB_mul_tFlat_of_wsmooth hk0 hks
  have : k ≤ n ^ B * n ^ B := this ▸ Nat.mul_le_mul h1 h2
  omega

lemma muW_support (W : ℕ) (hW : 0 < W) : ∀ k, W < k → muW W k = 0 := by
  intro k hk
  simp only [muW, coe_mk]
  rw [if_neg]
  intro h
  exact absurd (Nat.le_of_dvd hW h) (by omega)

lemma mU_support' (U : ℕ) : ∀ k, U < k → mU U k = 0 := fun k hk => mU_support U k hk
lemma SU_support' (U : ℕ) : ∀ k, U < k → SU U k = 0 := fun k hk => SU_support U k hk

/-- **Proved.** The rows `k = teu` of the Type I piece satisfy `k ≤ G² U³ W` (`G = n^B`). -/
theorem typeI_rows_support (s : SW) (b r B n U : ℕ) :
    ∀ k, n ^ B * n ^ B * U * U * U * Wof b r < k → alphaI s b r B n U k = 0 := by
  intro k hk
  cases s
  · have e : alphaI .mu b r B n U k = -((gFlat .mu b r B n * (mU U).pmul (chiW (Wof b r))
        * (mU U).pmul (chiW (Wof b r)) * muW (Wof b r)) k) := rfl
    rw [e, neg_eq_zero]
    have hk' : n ^ B * n ^ B * U * U * Wof b r < k := by
      rcases Nat.eq_zero_or_pos U with hU | hU
      · subst hU; simp only [mul_zero, zero_mul] at hk ⊢; omega
      · calc n ^ B * n ^ B * U * U * Wof b r ≤ n ^ B * n ^ B * U * U * U * Wof b r := by
              apply Nat.mul_le_mul_right
              calc n ^ B * n ^ B * U * U = n ^ B * n ^ B * U * U * 1 := by ring
                _ ≤ n ^ B * n ^ B * U * U * U := Nat.mul_le_mul_left _ hU
          _ < k := hk
    exact mul_support_le _ _ _ _
      (mul_support_le _ _ _ _
        (mul_support_le _ _ _ _ (gFlat_support .mu B n)
          (pmul_support_le _ _ _ (mU_support' U)))
        (pmul_support_le _ _ _ (mU_support' U))) (muW_support (Wof b r) (Nat.pos_of_ne_zero (Wof_ne_zero' b r))) k hk'
  · have e : alphaI .liou b r B n U k = -((gFlat .liou b r B n * (SU U).pmul (chiW (Wof b r))
        * (mU U).pmul (chiW (Wof b r)) * (mU U).pmul (chiW (Wof b r)) * muW (Wof b r)) k) := rfl
    rw [e, neg_eq_zero]
    exact mul_support_le _ _ _ _
      (mul_support_le _ _ _ _
        (mul_support_le _ _ _ _
          (mul_support_le _ _ _ _ (gFlat_support .liou B n)
            (pmul_support_le _ _ _ (SU_support' U)))
          (pmul_support_le _ _ _ (mU_support' U)))
        (pmul_support_le _ _ _ (mU_support' U))) (muW_support (Wof b r) (Nat.pos_of_ne_zero (Wof_ne_zero' b r))) k hk

end D1220.B2
