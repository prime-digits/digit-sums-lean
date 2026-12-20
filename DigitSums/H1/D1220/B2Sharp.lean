import Mathlib
import DigitSums.H1.D1220.B2Trivial

/-!
# D1220.B2 — node N♯ `SignedSharpTrivial` (proved)

Paper 1 v4.3, proof of `thm:level-signed`, ll.2014–2016: "As `(q,W) = 1` and
`Σ_{t | W^∞, t > G} t⁻¹ ≪_W G^{-1/2}`, the part `ν^♯` with `max(t_b,t_♭) > G` costs
`O(N n^{C₀+2} G^{-1/2})` trivially."

Here the same trivial argument is run with a union bound over prime powers: if
`max(t_b,t_♭) > G = n^B` with `B ≥ B' W`, some prime `p | W` has `p^{v_p(m)} > n^{B'}`, and
`p^{v_p(m)} | m` with `v_p(m) ≤ bn`.  So `|ν^♯(m)| ≤ #{(p,e) ∈ D : p^e | m}` with
`#D ≤ W b n` and every element of `D` above `n^{B'}`; then `card_dvd_mod_le`, `qsum_le`
and `absorb` give `O(N n^{-A})` once `B' ≥ 2C₀ + 1 + A`.
-/

namespace D1220.B2

open SpecB1B5 Finset

lemma norm_polyCellTest_le' (b r n t : ℕ) (Q : MvPolynomial (Fin n) ℤ)
    (Qs : Fin t → MvPolynomial (Fin n) ℤ) (vs : Fin t → ℤ) (m : ℕ) :
    ‖polyCellTest b r n t Q Qs vs m‖ ≤ 1 := by
  unfold polyCellTest
  split_ifs
  · unfold ePhase; rw [Complex.norm_exp_ofReal_mul_I]
  · simp

lemma maxUnitNorm_le' {q : ℕ} {g : ℕ → ℂ} {x : ℝ} (hx : 0 ≤ x) (h : ∀ a, ‖g a‖ ≤ x) :
    maxUnitNorm q g ≤ x := by
  unfold maxUnitNorm
  have : ((Finset.range q).filter (fun a => Nat.Coprime a q)).sup (fun a => ‖g a‖₊)
      ≤ x.toNNReal :=
    Finset.sup_le fun a _ => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hx]; exact h a
  calc _ ≤ (x.toNNReal : ℝ) := NNReal.coe_le_coe.mpr this
    _ = x := Real.coe_toNNReal _ hx

lemma card_primeFactors_le_self (W : ℕ) : W.primeFactors.card ≤ W := by
  have : W.primeFactors ⊆ Finset.Icc 1 W := by
    intro p hp
    have h := Nat.mem_primeFactors.mp hp
    exact Finset.mem_Icc.mpr ⟨h.1.one_lt.le, Nat.le_of_dvd (Nat.pos_of_ne_zero h.2.2) h.2.1⟩
  simpa using Finset.card_le_card this

lemma SW.abs_real_le_one (s : SW) (m : ℕ) : |s.real m| ≤ 1 := by
  rw [SW.real_eq]; exact abs_le_one_of_cases _ (af_values s m)

/-! ## 1. Support of `ν^♯` -/

lemma partOn_le_pow (P : ℕ → Prop) [DecidablePred P] {m W X : ℕ} (hW : W ≠ 0) (hX : 1 ≤ X)
    (hP : ∀ p ∈ m.primeFactors, P p → p ∣ W)
    (hle : ∀ p ∈ m.primeFactors, p ∣ W → p ^ m.factorization p ≤ X) :
    partOn P m ≤ X ^ W := by
  unfold partOn
  have hsub : m.primeFactors.filter P ⊆ W.primeFactors := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors h1, hP p h1 h2, hW⟩
  calc ∏ p ∈ m.primeFactors.filter P, p ^ m.factorization p
      ≤ X ^ (m.primeFactors.filter P).card :=
        Finset.prod_le_pow_card _ _ _ fun p hp => by
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
          exact hle p h1 (hP p h1 h2)
    _ ≤ X ^ W := Nat.pow_le_pow_right hX
        ((Finset.card_le_card hsub).trans (card_primeFactors_le_self W))

/-- **Support of `ν^♯`.** Off the flat range some `p | W` has `n^{B'} < p^e | m`, `1 ≤ e ≤ bn`. -/
lemma sharp_support {b r B B' n m : ℕ} (hb : 2 ≤ b) (hr : 2 ≤ r) (hn : 1 ≤ n)
    (hB : B' * Wof b r ≤ B) (hm : 1 ≤ m) (hmN : m < b ^ n) (hnf : ¬ isFlat b r B n m) :
    ∃ x ∈ ((Wof b r).primeFactors ×ˢ Icc 1 (b * n)).filter (fun x => n ^ B' < x.1 ^ x.2),
      x.1 ^ x.2 ∣ m := by
  have hm0 : m ≠ 0 := by omega
  have hW0 : Wof b r ≠ 0 := Wof_ne_zero' b r
  by_contra hcon
  push_neg at hcon
  -- every `p | W` has `p^{v_p(m)} ≤ n^{B'}`
  have hle : ∀ p ∈ m.primeFactors, p ∣ Wof b r → p ^ m.factorization p ≤ n ^ B' := by
    intro p hp hpW
    by_contra hlt
    push_neg at hlt
    have hpp := Nat.prime_of_mem_primeFactors hp
    have he1 : 1 ≤ m.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by
        rw [Nat.support_factorization]; exact hp))
    have hpe : p ^ m.factorization p ≤ m := Nat.ordProj_le p hm0
    have he2 : m.factorization p ≤ b * n := by
      have h2 : 2 ^ m.factorization p ≤ p ^ m.factorization p :=
        Nat.pow_le_pow_left hpp.two_le _
      have h3 : b ^ n < 2 ^ (b * n) := by
        rw [pow_mul]
        exact Nat.pow_lt_pow_left (Nat.lt_two_pow_self) (by omega)
      have : 2 ^ m.factorization p < 2 ^ (b * n) := by omega
      exact ((Nat.pow_lt_pow_iff_right (by norm_num)).mp this).le
    exact hcon ⟨p, m.factorization p⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hpp, hpW, hW0⟩, Finset.mem_Icc.mpr ⟨he1, he2⟩⟩, hlt⟩)
      (Nat.ordProj_dvd m p)
  have hX : 1 ≤ n ^ B' := Nat.one_le_pow _ _ hn
  have hpow : (n ^ B') ^ Wof b r ≤ n ^ B := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right hn hB
  apply hnf
  constructor
  · exact (partOn_le_pow _ hW0 hX (fun p hp hpb =>
      prime_dvd_W_of_dvd_b (by omega) (by omega) (Nat.prime_of_mem_primeFactors hp) hpb) hle).trans hpow
  · exact (partOn_le_pow _ hW0 hX (fun p _ h => h.1) hle).trans hpow

/-- `|ν^♯(m)| ≤ #{(p,e) ∈ D : p^e | m}`. -/
lemma sharp_pointwise (s : SW) {b r B B' n : ℕ} (hb : 2 ≤ b) (hr : 2 ≤ r) (hn : 1 ≤ n)
    (hB : B' * Wof b r ≤ B) (δ0 : ℝ) (m : ℕ) (hm : 1 ≤ m) (hmN : m < b ^ n) :
    |pieceFn s .sharp b r B δ0 n m| ≤
      ∑ x ∈ ((Wof b r).primeFactors ×ˢ Icc 1 (b * n)).filter (fun x => n ^ B' < x.1 ^ x.2),
        if x.1 ^ x.2 ∣ m then (1 : ℝ) else 0 := by
  classical
  simp only [pieceFn]
  split_ifs with hf
  · rw [abs_zero]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  · obtain ⟨x, hx, hxm⟩ := sharp_support hb hr hn hB hm hmN hf
    calc |s.real m| ≤ 1 := s.abs_real_le_one m
      _ = if x.1 ^ x.2 ∣ m then (1 : ℝ) else 0 := by rw [if_pos hxm]
      _ ≤ _ := Finset.single_le_sum (f := fun x => if x.1 ^ x.2 ∣ m then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) hx

/-! ## 2. The bound for one modulus -/

/-- `|Δ_{ν^♯}(q,a)| ≤ X/q + Y/φ(q) + Z` with `D₀ = W b n`, `X = D₀ N/n^{B'}`, `Y = X + D₀`,
`Z = D₀`, for `(q, W) = 1`. -/
lemma sharp_delta (s : SW) {b r B B' n : ℕ} (hb : 2 ≤ b) (hr : 2 ≤ r) (hn : 1 ≤ n)
    (hB : B' * Wof b r ≤ B) (δ0 : ℝ) (t : ℕ) (Q : MvPolynomial (Fin n) ℤ)
    (Qs : Fin t → MvPolynomial (Fin n) ℤ) (vs : Fin t → ℤ) (L R : ℕ) (hL : 1 ≤ L)
    (hR : R ≤ b ^ n) (q a : ℕ) (hq : 1 ≤ q) (hqW : Nat.Coprime q (Wof b r)) :
    ‖deltaDisc (pieceFn s .sharp b r B δ0 n) (polyCellTest b r n t Q Qs vs) (discInterval L R) q a‖
      ≤ ((Wof b r * (b * n) : ℕ) * ((b ^ n : ℕ) : ℝ) / (n : ℝ) ^ B') / q
        + ((Wof b r * (b * n) : ℕ) * ((b ^ n : ℕ) : ℝ) / (n : ℝ) ^ B' + (Wof b r * (b * n) : ℕ))
          / Nat.totient q
        + (Wof b r * (b * n) : ℕ) := by
  classical
  set D := ((Wof b r).primeFactors ×ˢ Icc 1 (b * n)).filter (fun x => n ^ B' < x.1 ^ x.2)
  have hnB : (0 : ℝ) < (n : ℝ) ^ B' := by positivity
  have hD : ∀ x ∈ D, 1 ≤ x.1 ^ x.2 ∧ Nat.Coprime (x.1 ^ x.2) q := by
    intro x hx
    obtain ⟨hx1, _⟩ := Finset.mem_filter.mp hx
    obtain ⟨hp, _⟩ := Finset.mem_product.mp hx1
    have hpp := Nat.prime_of_mem_primeFactors hp
    refine ⟨Nat.one_le_pow _ _ hpp.pos, Nat.Coprime.pow_left _ ?_⟩
    exact (Nat.Coprime.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hp) hqW).symm
  have hcard : (D.card : ℝ) ≤ (Wof b r * (b * n) : ℕ) := by
    have h1 : D.card ≤ ((Wof b r).primeFactors ×ˢ Icc 1 (b * n)).card := Finset.card_filter_le _ _
    rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel] at h1
    exact_mod_cast h1.trans (Nat.mul_le_mul_right _ (card_primeFactors_le_self _))
  have hRd : ∀ x ∈ D, (R : ℝ) / (x.1 ^ x.2 : ℕ) ≤ ((b ^ n : ℕ) : ℝ) / (n : ℝ) ^ B' := by
    intro x hx
    have h := (Finset.mem_filter.mp hx).2
    have h' : (n : ℝ) ^ B' < ((x.1 ^ x.2 : ℕ) : ℝ) := by exact_mod_cast h
    exact div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast hR) hnB h'.le
  have hsum : ∑ x ∈ D, (R : ℝ) / (x.1 ^ x.2 : ℕ)
      ≤ (Wof b r * (b * n) : ℕ) * ((b ^ n : ℕ) : ℝ) / (n : ℝ) ^ B' := by
    calc ∑ x ∈ D, (R : ℝ) / (x.1 ^ x.2 : ℕ) ≤ ∑ x ∈ D, ((b ^ n : ℕ) : ℝ) / (n : ℝ) ^ B' :=
          Finset.sum_le_sum hRd
      _ = D.card * (((b ^ n : ℕ) : ℝ) / (n : ℝ) ^ B') := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Wof b r * (b * n) : ℕ) * (((b ^ n : ℕ) : ℝ) / (n : ℝ) ^ B') :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring
  have hmain := norm_deltaDisc_le_dvd D (fun x => x.1 ^ x.2) (pieceFn s .sharp b r B δ0 n)
    (polyCellTest b r n t Q Qs vs) (norm_polyCellTest_le' b r n t Q Qs vs) L R q a hq hD
    (fun m hm => by
      have hm' := Finset.mem_Ico.mp hm
      exact sharp_pointwise s hb hr hn hB δ0 m (by omega) (by omega))
  refine hmain.trans ?_
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hφ : (0 : ℝ) ≤ Nat.totient q := Nat.cast_nonneg _
  have hsum2 : ∑ x ∈ D, ((R : ℝ) / (x.1 ^ x.2 : ℕ) + 1)
      ≤ (Wof b r * (b * n) : ℕ) * ((b ^ n : ℕ) : ℝ) / (n : ℝ) ^ B' + (Wof b r * (b * n) : ℕ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    push_cast at hsum hcard ⊢
    linarith
  gcongr

/-! ## 3. The `q`-sum and the node -/

/-- `Lg(b^n) ≤ n (1 + log b)`. -/
lemma Lg_pow_le {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) : Lg (b ^ n) ≤ n * (1 + Real.log b) := by
  unfold Lg
  rw [Nat.cast_pow, Real.log_pow]
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b))
  nlinarith

/-- The `q`-sum for `ν^♯`: with `Q ≤ N^{1/2}`,
`Σ_{q ≤ Q} τ_C(q)(X/q + Y/φ(q) + Z) ≤ K (N n^{2C+1}/n^{B'} + n^{2C+1} N^{1/2})`. -/
lemma sharp_qsum {b r n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) (B' C Q : ℕ)
    (hQ : (Q : ℝ) ≤ ((b ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) :
    ∑ q ∈ Icc 1 Q, (tauK C q : ℝ) *
      (((Wof b r * (b * n) : ℕ) * ((b ^ n : ℕ) : ℝ) / (n : ℝ) ^ B') / q
        + ((Wof b r * (b * n) : ℕ) * ((b ^ n : ℕ) : ℝ) / (n : ℝ) ^ B' + (Wof b r * (b * n) : ℕ))
          / Nat.totient q
        + (Wof b r * (b * n) : ℕ))
      ≤ (2 * (Wof b r * b : ℕ) * (1 + Real.log b) ^ (2 * C)) *
        (((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (2 * C + 1) / (n : ℝ) ^ B'
          + (n : ℝ) ^ (2 * C + 1) * ((b ^ n : ℕ) : ℝ) ^ (1 - (1 : ℝ) / 2)) := by
  set N : ℝ := ((b ^ n : ℕ) : ℝ) with hN
  set Dc : ℝ := ((Wof b r * (b * n) : ℕ) : ℝ) with hDc
  have hN1 : 1 ≤ N := by rw [hN]; exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hDc0 : 0 ≤ Dc := Nat.cast_nonneg _
  have hX0 : 0 ≤ Dc * N / (n : ℝ) ^ B' := by positivity
  refine (qsum_le Q C _ _ _ hX0 (by positivity) hDc0).trans ?_
  -- `L(Q) ≤ n (1 + log b)`
  have hQN : Q ≤ b ^ n := by
    have h1 : N ^ ((1 : ℝ) / 2) ≤ N := by
      calc N ^ ((1 : ℝ) / 2) ≤ N ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        _ = N := Real.rpow_one N
    have h2 : (Q : ℝ) ≤ ((b ^ n : ℕ) : ℝ) := hQ.trans h1
    exact_mod_cast h2
  have hL : Lg Q ^ (2 * C) ≤ (n : ℝ) ^ (2 * C) * (1 + Real.log b) ^ (2 * C) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Lg_nonneg Q) ((Lg_mono hQN).trans (Lg_pow_le hb hn)) _
  have hsq : 1 ≤ N ^ ((1 : ℝ) / 2) := Real.one_le_rpow hN1 (by norm_num)
  have e12 : N ^ (1 - (1 : ℝ) / 2) = N ^ ((1 : ℝ) / 2) := by norm_num
  rw [e12]
  have hDc' : Dc = ((Wof b r * b : ℕ) : ℝ) * n := by rw [hDc]; push_cast; ring
  have hlb : 0 ≤ (1 + Real.log b) ^ (2 * C) := by
    have : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b))
    positivity
  have hS : Dc * N / (n : ℝ) ^ B' + (Dc * N / (n : ℝ) ^ B' + Dc) + Dc * Q
      ≤ 2 * ((Wof b r * b : ℕ) : ℝ) * n * (N / (n : ℝ) ^ B' + N ^ ((1 : ℝ) / 2)) := by
    rw [hDc']
    have hW0 : (0 : ℝ) ≤ ((Wof b r * b : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 : ((Wof b r * b : ℕ) : ℝ) * n * Q ≤ ((Wof b r * b : ℕ) : ℝ) * n * N ^ ((1 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hQ (by positivity)
    have h2 : ((Wof b r * b : ℕ) : ℝ) * n ≤ ((Wof b r * b : ℕ) : ℝ) * n * N ^ ((1 : ℝ) / 2) :=
      le_mul_of_one_le_right (by positivity) hsq
    have e : ((Wof b r * b : ℕ) : ℝ) * n * N / (n : ℝ) ^ B'
        = ((Wof b r * b : ℕ) : ℝ) * n * (N / (n : ℝ) ^ B') := by ring
    rw [e]
    nlinarith
  have hS0 : 0 ≤ Dc * N / (n : ℝ) ^ B' + (Dc * N / (n : ℝ) ^ B' + Dc) + Dc * Q := by positivity
  calc (Dc * N / (n : ℝ) ^ B' + (Dc * N / (n : ℝ) ^ B' + Dc) + Dc * Q) * Lg Q ^ (2 * C)
      ≤ (2 * ((Wof b r * b : ℕ) : ℝ) * n * (N / (n : ℝ) ^ B' + N ^ ((1 : ℝ) / 2)))
          * ((n : ℝ) ^ (2 * C) * (1 + Real.log b) ^ (2 * C)) :=
        mul_le_mul hS hL (pow_nonneg (Lg_nonneg Q) _) (by positivity)
    _ = _ := by rw [pow_succ]; ring

/-- **Node N♯ (proved).** `SignedSharpTrivial s` for `s ∈ {μ, λ}`. -/
theorem signedSharpTrivial (s : SW) : SignedSharpTrivial s := by
  constructor
  · intro b r d C0 ε A hb hr _ _ hε hε1 hA
    set B' : ℕ := 2 * C0 + 1 + ⌈A⌉₊
    have hB' : ((2 * C0 + 1 : ℕ) : ℝ) + A ≤ B' := by
      have := Nat.le_ceil A; simp only [B']; push_cast; linarith
    obtain ⟨Cf, hCf, habs⟩ := absorb hb A hA (2 * C0 + 1) B' hB' (1 / 2) (by norm_num)
      (2 * (Wof b r * b : ℕ) * (1 + Real.log b) ^ (2 * C0))
      (by have : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b))
          positivity)
    refine ⟨B' * Wof b r, fun B hB => ⟨Cf, hCf, ?_⟩⟩
    intro n hn t Q Qs vs _ _ L R hL hLR hR a _ Q0 lam hQ01 hQ0 hwf
    set N : ℝ := ((b ^ n : ℕ) : ℝ)
    have hN1 : 1 ≤ N := by simp only [N]; exact_mod_cast Nat.one_le_pow n b (by omega)
    have hQ : ((⌊Q0⌋₊ : ℕ) : ℝ) ≤ N ^ ((1 : ℝ) / 2) :=
      (Nat.floor_le (by linarith)).trans (hQ0.trans
        (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)))
    calc ‖∑ q ∈ (Finset.Icc 1 ⌊Q0⌋₊).filter
          (fun q => Nat.Coprime q (radNat (b * r)) ∧ Nat.Coprime q a.natAbs),
          lam q * deltaDisc (pieceFn s .sharp b r B (ε / 10) n) (polyCellTest b r n t Q Qs vs)
            (discInterval L R) q (a.natAbs % q)‖
        ≤ ∑ q ∈ (Finset.Icc 1 ⌊Q0⌋₊).filter
          (fun q => Nat.Coprime q (radNat (b * r)) ∧ Nat.Coprime q a.natAbs),
          ‖lam q * deltaDisc (pieceFn s .sharp b r B (ε / 10) n) (polyCellTest b r n t Q Qs vs)
            (discInterval L R) q (a.natAbs % q)‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ (Finset.Icc 1 ⌊Q0⌋₊).filter
          (fun q => Nat.Coprime q (radNat (b * r)) ∧ Nat.Coprime q a.natAbs),
          (tauK C0 q : ℝ) *
          (((Wof b r * (b * n) : ℕ) * N / (n : ℝ) ^ B') / q
            + ((Wof b r * (b * n) : ℕ) * N / (n : ℝ) ^ B' + (Wof b r * (b * n) : ℕ))
              / Nat.totient q
            + (Wof b r * (b * n) : ℕ)) := by
          refine Finset.sum_le_sum fun q hq => ?_
          obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
          have hq1' := (Finset.mem_Icc.mp hq1).1
          rw [norm_mul]
          exact mul_le_mul (wf_lam_le hQ01 hwf q hq1')
            (sharp_delta s hb hr hn hB (ε / 10) t Q Qs vs L R hL hR q _ hq1' hq2.1)
            (norm_nonneg _) (Nat.cast_nonneg _)
      _ ≤ ∑ q ∈ Finset.Icc 1 ⌊Q0⌋₊, (tauK C0 q : ℝ) *
          (((Wof b r * (b * n) : ℕ) * N / (n : ℝ) ^ B') / q
            + ((Wof b r * (b * n) : ℕ) * N / (n : ℝ) ^ B' + (Wof b r * (b * n) : ℕ))
              / Nat.totient q
            + (Wof b r * (b * n) : ℕ)) :=
          sum_filter_le_Icc _ _ _ fun q _ => by positivity
      _ ≤ _ := sharp_qsum hb hn B' C0 _ hQ
      _ ≤ _ := habs n hn
  · intro b r d ε A hb hr _ hε hε1 hA
    set B' : ℕ := 2 * 1 + 1 + ⌈A⌉₊
    have hB' : ((2 * 1 + 1 : ℕ) : ℝ) + A ≤ B' := by
      have := Nat.le_ceil A; simp only [B']; push_cast; linarith
    obtain ⟨Cf, hCf, habs⟩ := absorb hb A hA (2 * 1 + 1) B' hB' (1 / 2) (by norm_num)
      (2 * (Wof b r * b : ℕ) * (1 + Real.log b) ^ (2 * 1))
      (by have : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b))
          positivity)
    refine ⟨B' * Wof b r, fun B hB => ⟨Cf, hCf, ?_⟩⟩
    intro n hn t Q Qs vs _ _ L R hL hLR hR
    set N : ℝ := ((b ^ n : ℕ) : ℝ)
    have hN1 : 1 ≤ N := by simp only [N]; exact_mod_cast Nat.one_le_pow n b (by omega)
    have hQ : ((⌊N ^ ((1 : ℝ) / 3 - ε)⌋₊ : ℕ) : ℝ) ≤ N ^ ((1 : ℝ) / 2) :=
      (Nat.floor_le (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
    calc ∑ q ∈ (Finset.Icc 1 ⌊N ^ ((1 : ℝ) / 3 - ε)⌋₊).filter
          (fun q => Nat.Coprime q (radNat (b * r))),
          maxUnitNorm q (fun a => deltaDisc (pieceFn s .sharp b r B (ε / 10) n)
            (polyCellTest b r n t Q Qs vs) (discInterval L R) q a)
        ≤ ∑ q ∈ (Finset.Icc 1 ⌊N ^ ((1 : ℝ) / 3 - ε)⌋₊).filter
          (fun q => Nat.Coprime q (radNat (b * r))),
          (tauK 1 q : ℝ) *
          (((Wof b r * (b * n) : ℕ) * N / (n : ℝ) ^ B') / q
            + ((Wof b r * (b * n) : ℕ) * N / (n : ℝ) ^ B' + (Wof b r * (b * n) : ℕ))
              / Nat.totient q
            + (Wof b r * (b * n) : ℕ)) := by
          refine Finset.sum_le_sum fun q hq => ?_
          obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
          have hq1' := (Finset.mem_Icc.mp hq1).1
          rw [dv_tauK_one (by omega), Nat.cast_one, one_mul]
          exact maxUnitNorm_le' (by positivity) fun a =>
            sharp_delta s hb hr hn hB (ε / 10) t Q Qs vs L R hL hR q a hq1' hq2
      _ ≤ ∑ q ∈ Finset.Icc 1 ⌊N ^ ((1 : ℝ) / 3 - ε)⌋₊, (tauK 1 q : ℝ) *
          (((Wof b r * (b * n) : ℕ) * N / (n : ℝ) ^ B') / q
            + ((Wof b r * (b * n) : ℕ) * N / (n : ℝ) ^ B' + (Wof b r * (b * n) : ℕ))
              / Nat.totient q
            + (Wof b r * (b * n) : ℕ)) :=
          sum_filter_le_Icc _ _ _ fun q _ => by positivity
      _ ≤ _ := sharp_qsum hb hn B' 1 _ hQ
      _ ≤ _ := habs n hn

end D1220.B2
