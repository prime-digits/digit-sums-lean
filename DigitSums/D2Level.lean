import DigitSums.SquarefreeFourier
import DigitSums.PowerFree
import DigitSums.D2Explicit2

/-!
# Paper D2, Section 7 (`sec:levelsection`): Level of distribution and elementary reductions

Paper: `notes/round4-2026-11-25/papers-staging/D2-squarefree/two_summands_elementary.tex`,
Section 7 (`sec:levelsection`).

This module formalizes the published large-sieve input and the elementary/algebraic/combinatorial
theorems of Section 7 that are not already in `DivisorBound.lean` (`lem:divisor`) or
`D8RowB2o.lean` (`lem:gem3a2-layer`, L007):

1. `LargeSieveDavenport`: Davenport, *Multiplicative Number Theory*, 3rd ed., Ch. 27 (published
   input, stated as a named `Prop` quoting the source).
2. `prop_R_T` and `prop_R_F`: **Proposition `prop:R`** (Large moduli), proved from
   `LargeSieveDavenport` by splitting the carry chain at `k = ⌊L/2⌋`, Cauchy–Schwarz, and
   bijectivity of `h ↦ 2^k h` on `(ℤ/qℤ)ˣ` for odd `q`.
3. `lem_e6c_gauge_a` and `lem_e6c_gauge_b`: **Lemma `lem:e6c-gauge`** (a)–(b), expressing the
   discrete Fourier transform `ĝ_α(t)` on `ℤ/2^Lℤ` as a product of `2 × 2` complex matrices and
   reducing `|ĝ_α(t)|` via the diagonal gauge `G(τ) = diag(1, e(τ/2))` to real matrices `R_m(c, s)`.
4. `lem_e6c_lookahead`: **Lemma `lem:e6c-lookahead`**, the path-complete Lyapunov tree induction
   bounding `∑_{t < 2^L} |ĝ_α(t)| ≤ (ā / a) λ^L`.
5. `lem_gem3a2_vdc`: **Lemma `lem:gem3a2-vdc`**, the van der Corput inequality for `G : ℤ → ℂ`.
6. `truncation_T`: **Identity `(T)`** in the proof of Proposition `prop:gem3a2-large` (carry-free
   truncation of `s_{λ'}(X + W) - s_{λ'}(X)` to `s_λ(X + W) - s_λ(X)`).
7. `pairing_digit_diff`, `pairing_alt_sum`, `pairing_cos_contraction`: core carry-free block
   shift, alternating binomial sum, and cosine contraction of **Lemma `lem:gem3a2-pairing`**.

Zero `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `implemented_by`, or `unsafe`.
-/

namespace DigitSums.D2Level

open Finset Matrix

/-! ## 1. Published Input: The Large Sieve Inequality (Davenport, Ch. 27) -/

/-- **Large Sieve Inequality** (H. Davenport, *Multiplicative Number Theory*, 3rd ed., Springer
GTM 74, 2000, Chapter 27, as quoted in D2 §7.1 `sec:level`):
there is an absolute constant `C₃ ≥ 1` such that for every `N ≥ 1`, all complex `a_0, …, a_{N-1}`,
and every `Q ≥ 1`,
`∑_{q ≤ Q} ∑^*_{h mod q} |∑_{x < N} a_x e(h x / q)|² ≤ C₃ (N + Q²) ∑_{x < N} |a_x|²`. -/
def LargeSieveDavenport : Prop :=
  ∃ C₃ : ℝ, 1 ≤ C₃ ∧ ∀ (N Q : ℕ), 1 ≤ N → 1 ≤ Q → ∀ a : ℕ → ℂ,
    ∑ q ∈ Icc 1 Q, ∑ h ∈ (range q).filter (fun h => Nat.Coprime h q),
      ‖∑ x ∈ range N, a x * ee ((h : ℝ) * x / q)‖ ^ 2 ≤
    C₃ * ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ x ∈ range N, ‖a x‖ ^ 2

/-! ## 2. Proposition `prop:R` (Large moduli) -/

/-- Carry chain starting at bit position `k` with initial carry `c_init` and high bits `x₁`. -/
def carryFrom (M k c_init x₁ : ℕ) : ℕ → ℕ
  | 0 => c_init
  | j + 1 => stepC (bit M (k + j)) (carryFrom M k c_init x₁ j) (bit x₁ j)

/-- Stuck-bit sign sum starting at bit position `k` with initial carry `c_init` and high bits `x₁`. -/
def DstFrom (M k c_init x₁ : ℕ) : ℕ → ℤ
  | 0 => 0
  | j + 1 =>
    DstFrom M k c_init x₁ j +
      if carryFrom M k c_init x₁ j ≠ bit M (k + j) then 2 * (bit x₁ j : ℤ) - 1 else 0

theorem bit_add_two_pow_mul_ge {x₀ x₁ k j : ℕ} (hx₀ : x₀ < 2 ^ k) :
    bit (x₀ + 2 ^ k * x₁) (k + j) = bit x₁ j := by
  simp only [bit]
  have h1 : (x₀ + 2 ^ k * x₁) / 2 ^ (k + j) = x₁ / 2 ^ j := by
    rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ k),
      Nat.div_eq_of_lt hx₀, zero_add]
  rw [h1]

theorem carry_split {M x₀ x₁ k : ℕ} (hx₀ : x₀ < 2 ^ k) :
    ∀ j, carry M (x₀ + 2 ^ k * x₁) (k + j) = carryFrom M k (carry M x₀ k) x₁ j
  | 0 => by
    simp only [Nat.add_zero, carryFrom]
    exact carry_add_two_pow_mul hx₀ le_rfl
  | j + 1 => by
    rw [← Nat.add_assoc]
    change stepC (bit M (k + j)) (carry M (x₀ + 2 ^ k * x₁) (k + j))
        (bit (x₀ + 2 ^ k * x₁) (k + j)) =
      stepC (bit M (k + j)) (carryFrom M k (carry M x₀ k) x₁ j) (bit x₁ j)
    rw [carry_split hx₀ j, bit_add_two_pow_mul_ge hx₀]

theorem Dst_split {M x₀ x₁ k : ℕ} (hx₀ : x₀ < 2 ^ k) :
    ∀ j, Dst M (x₀ + 2 ^ k * x₁) (k + j) = Dst M x₀ k + DstFrom M k (carry M x₀ k) x₁ j
  | 0 => by
    simp only [DstFrom, add_zero, Dst]
    apply Finset.sum_congr rfl
    intro i hi
    have hik : i < k := Finset.mem_range.1 hi
    rw [carry_add_two_pow_mul hx₀ hik.le, bit_add_two_pow_mul_lt hx₀ hik]
  | j + 1 => by
    rw [← Nat.add_assoc]
    have ih := Dst_split (M := M) (x₁ := x₁) hx₀ j
    simp only [Dst, Finset.sum_range_succ, DstFrom] at ih ⊢
    rw [ih, carry_split hx₀ j, bit_add_two_pow_mul_ge hx₀]
    ring

/-- Bilinear factorization of `Ssum M α θ (k + m) 0` at split position `k`:
`Ssum M α θ (k + m) 0 = A₀(θ) B₀(2^k θ) + A₁(θ) B₁(2^k θ)`. -/
theorem Ssum_bilinear_split (M k m : ℕ) (α θ : ℝ) :
    Ssum M α θ (k + m) 0 =
      (∑ x₀ ∈ range (2 ^ k),
          (if carry M x₀ k = 0 then ee (α * (Dst M x₀ k : ℝ)) else 0) * ee (θ * x₀)) *
        (∑ x₁ ∈ range (2 ^ m),
          (if carryFrom M k 0 x₁ m = 0 then ee (α * (DstFrom M k 0 x₁ m : ℝ)) else 0) *
            ee (2 ^ k * θ * x₁)) +
      (∑ x₀ ∈ range (2 ^ k),
          (if carry M x₀ k = 1 then ee (α * (Dst M x₀ k : ℝ)) else 0) * ee (θ * x₀)) *
        (∑ x₁ ∈ range (2 ^ m),
          (if carryFrom M k 1 x₁ m = 0 then ee (α * (DstFrom M k 1 x₁ m : ℝ)) else 0) *
            ee (2 ^ k * θ * x₁)) := by
  unfold Ssum
  have hbij : ∑ x ∈ range (2 ^ (k + m)),
      (if carry M x (k + m) = 0 then ee (α * (Dst M x (k + m) : ℝ) + θ * x) else 0) =
    ∑ x₀ ∈ range (2 ^ k), ∑ x₁ ∈ range (2 ^ m),
      if carry M (x₀ + 2 ^ k * x₁) (k + m) = 0 then
        ee (α * (Dst M (x₀ + 2 ^ k * x₁) (k + m) : ℝ) + θ * (x₀ + 2 ^ k * x₁ : ℕ)) else 0 := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun x _ => (x % 2 ^ k, x / 2 ^ k)) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_range] at hx
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      refine ⟨Nat.mod_lt x (by positivity), ?_⟩
      rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← pow_add]
      exact hx
    · intro x₁ _ x₂ _ heq
      have h1 : x₁ % 2 ^ k = x₂ % 2 ^ k := congrArg Prod.fst heq
      have h2 : x₁ / 2 ^ k = x₂ / 2 ^ k := congrArg Prod.snd heq
      have e1 := Nat.mod_add_div x₁ (2 ^ k)
      have e2 := Nat.mod_add_div x₂ (2 ^ k)
      rw [← e1, ← e2, h1, h2]
    · intro ⟨x₀, x₁⟩ hp
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      refine ⟨x₀ + 2 ^ k * x₁, ?_, ?_⟩
      · rw [Finset.mem_range, pow_add]
        have hle : 2 ^ k * x₁ + 2 ^ k ≤ 2 ^ k * 2 ^ m := by
          have := Nat.mul_le_mul_left (2 ^ k) (Nat.succ_le_of_lt hp.2)
          simpa [Nat.mul_succ] using this
        calc x₀ + 2 ^ k * x₁ < 2 ^ k + 2 ^ k * x₁ := by omega
          _ = 2 ^ k * x₁ + 2 ^ k := add_comm _ _
          _ ≤ 2 ^ k * 2 ^ m := hle
      · ext
        · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1]
        · simp [Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ k), Nat.div_eq_of_lt hp.1]
    · intro x _
      have he : x % 2 ^ k + 2 ^ k * (x / 2 ^ k) = x := Nat.mod_add_div x (2 ^ k)
      simp only [he]
  rw [hbij]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x₀ hx₀ => ?_
  rw [Finset.mem_range] at hx₀
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [carry_split hx₀ m, Dst_split hx₀ m]
  have hcle : carry M x₀ k ≤ 1 := carry_le_one M x₀ k
  have hphase : ee (α * ((Dst M x₀ k + DstFrom M k (carry M x₀ k) x₁ m : ℤ) : ℝ) +
      θ * ((x₀ + 2 ^ k * x₁ : ℕ) : ℝ)) =
      (ee (α * (Dst M x₀ k : ℝ)) * ee (θ * x₀)) *
        (ee (α * (DstFrom M k (carry M x₀ k) x₁ m : ℝ)) * ee (2 ^ k * θ * x₁)) := by
    rw [← ee_add, ← ee_add, ← ee_add]
    congr 1; push_cast; ring
  interval_cases hc : carry M x₀ k <;>
    simp only [↓reduceIte, zero_mul, one_ne_zero, zero_ne_one, add_zero, zero_add] <;>
    split_ifs <;> first | exact hphase | simp

private theorem coprime_mod_left_iff (a q : ℕ) : Nat.Coprime (a % q) q ↔ Nat.Coprime a q := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]

/-- For odd `q`, `h ↦ (2^k * h) % q` is a bijection on the reduced residues `{h < q | Coprime h q}`. -/
theorem sum_coprime_mul_two_pow {q k : ℕ} (hq : Odd q) (f : ℕ → ℝ)
    (hper : ∀ h, f (h % q) = f h) :
    ∑ h ∈ (range q).filter (fun h => Nat.Coprime h q), f (2 ^ k * h) =
      ∑ h ∈ (range q).filter (fun h => Nat.Coprime h q), f h := by
  have hq0 : 0 < q := by obtain ⟨r, rfl⟩ := hq; omega
  have hcop2 : Nat.Coprime (2 ^ k) q :=
    Nat.Coprime.pow_left k (Nat.coprime_two_left.2 hq)
  refine Finset.sum_bij (fun h _ => (2 ^ k * h) % q) ?_ ?_ ?_ ?_
  · intro h hh
    rw [Finset.mem_filter, Finset.mem_range] at hh ⊢
    exact ⟨Nat.mod_lt _ hq0, (coprime_mod_left_iff _ q).2 (hcop2.mul_left hh.2)⟩
  · intro h₁ hh₁ h₂ hh₂ heq
    rw [Finset.mem_filter, Finset.mem_range] at hh₁ hh₂
    have hmod : 2 ^ k * h₁ ≡ 2 ^ k * h₂ [MOD q] := heq
    have hcanc : h₁ ≡ h₂ [MOD q] := Nat.ModEq.cancel_left_of_coprime hcop2.symm hmod
    rw [Nat.ModEq, Nat.mod_eq_of_lt hh₁.1, Nat.mod_eq_of_lt hh₂.1] at hcanc
    exact hcanc
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    let inv := (Nat.gcdA (2 ^ k) q % (q : ℤ) + q) % (q : ℤ)
    have hinv_nn : 0 ≤ inv := by
      have : (0 : ℤ) < q := by exact_mod_cast hq0
      exact Int.emod_nonneg _ (ne_of_gt this)
    let h := (inv.toNat * r) % q
    have hmod_inv : ((2 ^ k : ℕ) : ℤ) * inv ≡ 1 [ZMOD (q : ℤ)] := by
      have hbez := Nat.gcd_eq_gcd_ab (2 ^ k) q
      rw [hcop2.gcd_eq_one] at hbez
      have h1 : ((2 ^ k : ℕ) : ℤ) * Nat.gcdA (2 ^ k) q ≡ 1 [ZMOD (q : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨Nat.gcdB (2 ^ k) q, ?_⟩
        have hbez' : (1 : ℤ) = (2 ^ k : ℕ) * Nat.gcdA (2 ^ k) q + (q : ℕ) * Nat.gcdB (2 ^ k) q := by
          exact_mod_cast hbez
        linarith
      have h2 : inv ≡ Nat.gcdA (2 ^ k) q [ZMOD (q : ℤ)] := by
        simp only [inv, Int.ModEq, Int.emod_emod, Int.add_emod_right]
      exact (Int.ModEq.mul_left _ h2).trans h1
    have h2kh : (2 ^ k * h) % q = r := by
      have hz : (((2 ^ k * h) % q : ℕ) : ℤ) = (r : ℤ) := by
        have hstep : (((2 ^ k * h : ℕ) : ℤ)) ≡ (r : ℤ) [ZMOD (q : ℤ)] := by
          have hhZ : (h : ℤ) ≡ inv * (r : ℤ) [ZMOD (q : ℤ)] := by
            rw [Int.ModEq, Int.natCast_emod, Nat.cast_mul, Int.toNat_of_nonneg hinv_nn, Int.emod_emod]
          calc ((2 ^ k * h : ℕ) : ℤ) = (2 ^ k : ℕ) * (h : ℤ) := by push_cast; rfl
            _ ≡ (2 ^ k : ℕ) * (inv * (r : ℤ)) [ZMOD (q : ℤ)] := Int.ModEq.mul_left _ hhZ
            _ = ((2 ^ k : ℕ) * inv) * (r : ℤ) := by ring
            _ ≡ 1 * (r : ℤ) [ZMOD (q : ℤ)] := Int.ModEq.mul_right _ hmod_inv
            _ = (r : ℤ) := one_mul _
        rw [Int.natCast_emod]
        rw [Int.ModEq] at hstep
        rw [hstep, Int.emod_eq_of_lt (Int.natCast_nonneg r) (by exact_mod_cast hr.1)]
      exact_mod_cast hz
    refine ⟨h, ?_, h2kh⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ hq0, ?_⟩
    have hcop_prod : Nat.Coprime (2 ^ k * h) q := by
      rw [← coprime_mod_left_iff, h2kh]
      exact hr.2
    exact (Nat.coprime_mul_iff_left.1 hcop_prod).2
  · intro h _
    exact (hper _).symm

/-- `ee ((h % q) * x / q) = ee (h * x / q)` for natural `h, x, q`. -/
theorem ee_mod_div (h x q : ℕ) :
    ee (((h % q : ℕ) : ℝ) * x / q) = ee ((h : ℝ) * x / q) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · have hqR : (q : ℝ) ≠ 0 := by positivity
    have hdiv : (h : ℝ) = (h % q : ℕ) + (q : ℝ) * (h / q : ℕ) := by
      have := Nat.mod_add_div h q
      exact_mod_cast this.symm
    have harg : (h : ℝ) * x / q = ((h % q : ℕ) : ℝ) * x / q + ((h / q * x : ℕ) : ℝ) := by
      rw [hdiv]; push_cast; field_simp
    rw [harg, ee_add]
    have hint : ee (((h / q * x : ℕ) : ℝ)) = 1 := by
      unfold ee
      have harg2 : 2 * (Real.pi : ℂ) * Complex.I * (((h / q * x : ℕ) : ℝ) : ℂ) =
          ((h / q * x : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [harg2]
      exact Complex.exp_nat_mul_two_pi_mul_I _
    rw [hint, mul_one]

/-- The exponential sum `T(α, θ) = ∑_{0 ≤ x ≤ M} e(α (s(x) - s(M - x)) + θ x)` of D2 §7.1. -/
noncomputable def Tsum (M : ℕ) (α θ : ℝ) : ℂ :=
  ∑ x ∈ range (M + 1), ee (α * ((s x : ℝ) - s (M - x)) + θ * x)

/-- `Tsum M α θ` equals `Ssum M α θ M.size 0`. -/
theorem Tsum_eq_Ssum (M : ℕ) (α θ : ℝ) : Tsum M α θ = Ssum M α θ M.size 0 :=
  sum_le_M_eq_Ssum (Nat.lt_size_self M) α θ

set_option maxHeartbeats 400000 in
private theorem prop_R_T_step (C₃ : ℝ) (hC₃ : 1 ≤ C₃)
    (hbound : ∀ (N Q : ℕ), 1 ≤ N → 1 ≤ Q → ∀ a : ℕ → ℂ,
      ∑ q ∈ Icc 1 Q, ∑ h ∈ (range q).filter (fun h => Nat.Coprime h q),
        ‖∑ x ∈ range N, a x * ee ((h : ℝ) * x / q)‖ ^ 2 ≤
      C₃ * ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ x ∈ range N, ‖a x‖ ^ 2)
    (M Q : ℕ) (_hM : 1 ≤ M) (hQ : 1 ≤ Q) (α : ℝ) :
    ∑ q ∈ (Icc 1 Q).filter Odd, ∑ h ∈ (range q).filter (fun h => Nat.Coprime h q),
      ‖Tsum M α ((h : ℝ) / q)‖ ≤
    2 * C₃ * (2 : ℝ) ^ M.size + Real.sqrt 2 * C₃ * (Q : ℝ) ^ 2 * (2 : ℝ) ^ ((M.size : ℝ) / 2) := by
  set L := M.size
  set k := L / 2
  set m := L - k
  have hkm : k + m = L := by omega
  have hkle : k ≤ m := by omega
  set aA : ℕ → ℕ → ℂ := fun c x₀ =>
    if carry M x₀ k = c then ee (α * (Dst M x₀ k : ℝ)) else 0
  set aB : ℕ → ℕ → ℂ := fun c x₁ =>
    if carryFrom M k c x₁ m = 0 then ee (α * (DstFrom M k c x₁ m : ℝ)) else 0
  set Afun : ℕ → ℝ → ℂ := fun c θ => ∑ x₀ ∈ range (2 ^ k), aA c x₀ * ee (θ * x₀)
  set Bfun : ℕ → ℝ → ℂ := fun c φ => ∑ x₁ ∈ range (2 ^ m), aB c x₁ * ee (φ * x₁)
  set S := (Icc 1 Q).filter Odd
  set Rq : ℕ → Finset ℕ := fun q => (range q).filter (fun h => Nat.Coprime h q)
  have htri : ∑ q ∈ S, ∑ h ∈ Rq q, ‖Tsum M α ((h : ℝ) / q)‖ ≤
      (∑ q ∈ S, ∑ h ∈ Rq q, ‖Afun 0 ((h : ℝ) / q)‖ * ‖Bfun 0 (2 ^ k * ((h : ℝ) / q))‖) +
      (∑ q ∈ S, ∑ h ∈ Rq q, ‖Afun 1 ((h : ℝ) / q)‖ * ‖Bfun 1 (2 ^ k * ((h : ℝ) / q))‖) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun h _ => ?_
    rw [Tsum_eq_Ssum, show M.size = k + m from hkm.symm, Ssum_bilinear_split]
    exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
  set ν : ℕ → ℝ := fun c => ∑ x₀ ∈ range (2 ^ k), ‖aA c x₀‖ ^ 2
  have hν_sum : ν 0 + ν 1 = (2 : ℝ) ^ k := by
    simp only [ν, ← Finset.sum_add_distrib]
    have h1 : ∀ x₀ ∈ range (2 ^ k), ‖aA 0 x₀‖ ^ 2 + ‖aA 1 x₀‖ ^ 2 = 1 := by
      intro x₀ _
      have hcle := carry_le_one M x₀ k
      interval_cases hc : carry M x₀ k <;> simp [aA, hc, norm_ee]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast; rfl
  have hν_nn : ∀ c, 0 ≤ ν c := fun c => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB_l2 : ∀ c, ∑ x₁ ∈ range (2 ^ m), ‖aB c x₁‖ ^ 2 ≤ (2 : ℝ) ^ m := by
    intro c
    calc ∑ x₁ ∈ range (2 ^ m), ‖aB c x₁‖ ^ 2
        ≤ ∑ _x₁ ∈ range (2 ^ m), (1 : ℝ) := by
          refine Finset.sum_le_sum fun x₁ _ => ?_
          simp only [aB]; split_ifs <;> simp [norm_ee]
      _ = (2 : ℝ) ^ m := by simp
  have hLS_A : ∀ c, ∑ q ∈ S, ∑ h ∈ Rq q, ‖Afun c ((h : ℝ) / q)‖ ^ 2 ≤
      C₃ * ((2 : ℝ) ^ k + (Q : ℝ) ^ 2) * ν c := by
    intro c
    have hsub : S ⊆ Icc 1 Q := Finset.filter_subset _ _
    have hrew : ∑ q ∈ Icc 1 Q, ∑ h ∈ Rq q, ‖Afun c ((h : ℝ) / q)‖ ^ 2 =
        ∑ q ∈ Icc 1 Q, ∑ h ∈ Rq q, ‖∑ x₀ ∈ range (2 ^ k), aA c x₀ * ee ((h : ℝ) * x₀ / q)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun h _ => ?_
      have heq : Afun c ((h : ℝ) / q) = ∑ x₀ ∈ range (2 ^ k), aA c x₀ * ee ((h : ℝ) * x₀ / q) := by
        refine Finset.sum_congr rfl fun x₀ _ => ?_; rw [div_mul_eq_mul_div]
      rw [heq]
    calc ∑ q ∈ S, ∑ h ∈ Rq q, ‖Afun c ((h : ℝ) / q)‖ ^ 2
        ≤ ∑ q ∈ Icc 1 Q, ∑ h ∈ Rq q, ‖Afun c ((h : ℝ) / q)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => sq_nonneg _
      _ = ∑ q ∈ Icc 1 Q, ∑ h ∈ Rq q, ‖∑ x₀ ∈ range (2 ^ k), aA c x₀ * ee ((h : ℝ) * x₀ / q)‖ ^ 2 := hrew
      _ ≤ C₃ * (((2 ^ k : ℕ) : ℝ) + (Q : ℝ) ^ 2) * ν c := hbound (2 ^ k) Q Nat.one_le_two_pow hQ (aA c)
      _ = C₃ * ((2 : ℝ) ^ k + (Q : ℝ) ^ 2) * ν c := by push_cast; rfl
  have hLS_B : ∀ c, ∑ q ∈ S, ∑ h ∈ Rq q, ‖Bfun c (2 ^ k * ((h : ℝ) / q))‖ ^ 2 ≤
      C₃ * ((2 : ℝ) ^ m + (Q : ℝ) ^ 2) * (2 : ℝ) ^ m := by
    intro c
    have hperm : ∑ q ∈ S, ∑ h ∈ Rq q, ‖Bfun c (2 ^ k * ((h : ℝ) / q))‖ ^ 2 =
        ∑ q ∈ S, ∑ h ∈ Rq q, ‖Bfun c ((h : ℝ) / q)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have hqodd : Odd q := (Finset.mem_filter.1 hq).2
      have harg : ∀ h ∈ Rq q, ‖Bfun c (2 ^ k * ((h : ℝ) / q))‖ ^ 2 =
          ‖Bfun c ((((2 ^ k * h : ℕ) : ℝ)) / q)‖ ^ 2 := fun h _ => by
        have h1 : (2 : ℝ) ^ k * ((h : ℝ) / q) = (((2 ^ k * h : ℕ) : ℝ)) / q := by
          push_cast; ring
        rw [h1]
      rw [Finset.sum_congr rfl harg]
      exact sum_coprime_mul_two_pow hqodd (fun h => ‖Bfun c ((h : ℝ) / q)‖ ^ 2) fun h => by
        have heq : Bfun c (((h % q : ℕ) : ℝ) / q) = Bfun c ((h : ℝ) / q) := by
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          congr 1
          simpa [div_mul_eq_mul_div] using ee_mod_div h x₁ q
        rw [heq]
    rw [hperm]
    have hsub : S ⊆ Icc 1 Q := Finset.filter_subset _ _
    have hrew : ∑ q ∈ Icc 1 Q, ∑ h ∈ Rq q, ‖Bfun c ((h : ℝ) / q)‖ ^ 2 =
        ∑ q ∈ Icc 1 Q, ∑ h ∈ Rq q, ‖∑ x₁ ∈ range (2 ^ m), aB c x₁ * ee ((h : ℝ) * x₁ / q)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun h _ => ?_
      have heq : Bfun c ((h : ℝ) / q) = ∑ x₁ ∈ range (2 ^ m), aB c x₁ * ee ((h : ℝ) * x₁ / q) := by
        refine Finset.sum_congr rfl fun x₁ _ => ?_; rw [div_mul_eq_mul_div]
      rw [heq]
    calc ∑ q ∈ S, ∑ h ∈ Rq q, ‖Bfun c ((h : ℝ) / q)‖ ^ 2
        ≤ ∑ q ∈ Icc 1 Q, ∑ h ∈ Rq q, ‖Bfun c ((h : ℝ) / q)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => sq_nonneg _
      _ = ∑ q ∈ Icc 1 Q, ∑ h ∈ Rq q, ‖∑ x₁ ∈ range (2 ^ m), aB c x₁ * ee ((h : ℝ) * x₁ / q)‖ ^ 2 := hrew
      _ ≤ C₃ * (((2 ^ m : ℕ) : ℝ) + (Q : ℝ) ^ 2) * ∑ x₁ ∈ range (2 ^ m), ‖aB c x₁‖ ^ 2 :=
          hbound (2 ^ m) Q Nat.one_le_two_pow hQ (aB c)
      _ ≤ C₃ * ((2 : ℝ) ^ m + (Q : ℝ) ^ 2) * (2 : ℝ) ^ m := by
          push_cast
          exact mul_le_mul_of_nonneg_left (hB_l2 c) (by positivity)
  have hCS : ∀ c, ∑ q ∈ S, ∑ h ∈ Rq q,
      ‖Afun c ((h : ℝ) / q)‖ * ‖Bfun c (2 ^ k * ((h : ℝ) / q))‖ ≤
      C₃ * ((2 : ℝ) ^ m + (Q : ℝ) ^ 2) * Real.sqrt ((2 : ℝ) ^ m) * Real.sqrt (ν c) := by
    intro c
    set P := S.sigma Rq
    have hcs1 : ∑ p ∈ P, ‖Afun c ((p.2 : ℝ) / p.1)‖ * ‖Bfun c (2 ^ k * ((p.2 : ℝ) / p.1))‖ ≤
        Real.sqrt (∑ p ∈ P, ‖Afun c ((p.2 : ℝ) / p.1)‖ ^ 2) *
        Real.sqrt (∑ p ∈ P, ‖Bfun c (2 ^ k * ((p.2 : ℝ) / p.1))‖ ^ 2) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq P
        (fun p => ‖Afun c ((p.2 : ℝ) / p.1)‖)
        (fun p => ‖Bfun c (2 ^ k * ((p.2 : ℝ) / p.1))‖)
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact Real.le_sqrt_of_sq_le hsq
    simp only [P, Finset.sum_sigma] at hcs1
    have h2km : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hkle
    have hA_le : ∑ q ∈ S, ∑ h ∈ Rq q, ‖Afun c ((h : ℝ) / q)‖ ^ 2 ≤
        C₃ * ((2 : ℝ) ^ m + (Q : ℝ) ^ 2) * ν c :=
      (hLS_A c).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (hν_nn c))
    have hB_le := hLS_B c
    calc ∑ q ∈ S, ∑ h ∈ Rq q, ‖Afun c ((h : ℝ) / q)‖ * ‖Bfun c (2 ^ k * ((h : ℝ) / q))‖
        ≤ Real.sqrt (C₃ * ((2 : ℝ) ^ m + (Q : ℝ) ^ 2) * ν c) *
          Real.sqrt (C₃ * ((2 : ℝ) ^ m + (Q : ℝ) ^ 2) * (2 : ℝ) ^ m) :=
            hcs1.trans (mul_le_mul (Real.sqrt_le_sqrt hA_le) (Real.sqrt_le_sqrt hB_le)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = C₃ * ((2 : ℝ) ^ m + (Q : ℝ) ^ 2) * Real.sqrt ((2 : ℝ) ^ m) * Real.sqrt (ν c) := by
            have hcm : 0 ≤ C₃ * ((2 : ℝ) ^ m + (Q : ℝ) ^ 2) := by positivity
            rw [Real.sqrt_mul hcm (ν c), Real.sqrt_mul hcm ((2 : ℝ) ^ m)]
            have hsq : Real.sqrt (C₃ * ((2 : ℝ) ^ m + (Q : ℝ) ^ 2)) *
                Real.sqrt (C₃ * ((2 : ℝ) ^ m + (Q : ℝ) ^ 2)) =
                C₃ * ((2 : ℝ) ^ m + (Q : ℝ) ^ 2) :=
              Real.mul_self_sqrt (by positivity)
            calc Real.sqrt (C₃ * ((2 : ℝ) ^ m + (Q : ℝ) ^ 2)) * Real.sqrt (ν c) *
                  (Real.sqrt (C₃ * ((2 : ℝ) ^ m + (Q : ℝ) ^ 2)) * Real.sqrt ((2 : ℝ) ^ m))
                = (Real.sqrt (C₃ * ((2 : ℝ) ^ m + (Q : ℝ) ^ 2)) *
                    Real.sqrt (C₃ * ((2 : ℝ) ^ m + (Q : ℝ) ^ 2))) *
                    Real.sqrt ((2 : ℝ) ^ m) * Real.sqrt (ν c) := by ring
              _ = C₃ * ((2 : ℝ) ^ m + (Q : ℝ) ^ 2) * Real.sqrt ((2 : ℝ) ^ m) *
                    Real.sqrt (ν c) := by rw [hsq]
  have hν_sqrt : Real.sqrt (ν 0) + Real.sqrt (ν 1) ≤ Real.sqrt 2 * Real.sqrt ((2 : ℝ) ^ k) := by
    have hsq : (Real.sqrt (ν 0) + Real.sqrt (ν 1)) ^ 2 ≤ 2 * (ν 0 + ν 1) := by
      have h0 : 0 ≤ (Real.sqrt (ν 0) - Real.sqrt (ν 1)) ^ 2 := sq_nonneg _
      have s0 : Real.sqrt (ν 0) ^ 2 = ν 0 := Real.sq_sqrt (hν_nn 0)
      have s1 : Real.sqrt (ν 1) ^ 2 = ν 1 := Real.sq_sqrt (hν_nn 1)
      nlinarith
    rw [hν_sum] at hsq
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.le_sqrt_of_sq_le hsq
  have hsqrt_prod : Real.sqrt ((2 : ℝ) ^ m) * Real.sqrt ((2 : ℝ) ^ k) =
      (2 : ℝ) ^ ((L : ℝ) / 2) := by
    rw [← Real.sqrt_mul (by positivity), ← pow_add, add_comm m k, hkm, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
  have h2m_le : (2 : ℝ) ^ m ≤ Real.sqrt 2 * (2 : ℝ) ^ ((L : ℝ) / 2) := by
    have h2m_sq : ((2 : ℝ) ^ m) ^ 2 ≤ (Real.sqrt 2 * (2 : ℝ) ^ ((L : ℝ) / 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ ((L : ℝ) / 2)) 2,
        ← Real.rpow_mul (by norm_num)]
      have hL2 : (L : ℝ) / 2 * (2 : ℕ) = (L : ℝ) := by push_cast; ring
      rw [hL2, Real.rpow_natCast, ← pow_mul, ← pow_succ']
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith [sq_nonneg ((2 : ℝ) ^ m - Real.sqrt 2 * (2 : ℝ) ^ ((L : ℝ) / 2)),
      show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity,
      show (0 : ℝ) ≤ Real.sqrt 2 * (2 : ℝ) ^ ((L : ℝ) / 2) by positivity]
  have hmain : (∑ q ∈ S, ∑ h ∈ Rq q, ‖Afun 0 ((h : ℝ) / q)‖ * ‖Bfun 0 (2 ^ k * ((h : ℝ) / q))‖) +
      (∑ q ∈ S, ∑ h ∈ Rq q, ‖Afun 1 ((h : ℝ) / q)‖ * ‖Bfun 1 (2 ^ k * ((h : ℝ) / q))‖) ≤
      Real.sqrt 2 * C₃ * ((2 : ℝ) ^ m + (Q : ℝ) ^ 2) * (2 : ℝ) ^ ((L : ℝ) / 2) := by
    calc _ ≤ C₃ * ((2 : ℝ) ^ m + (Q : ℝ) ^ 2) * Real.sqrt ((2 : ℝ) ^ m) *
              (Real.sqrt (ν 0) + Real.sqrt (ν 1)) := by
            have h0 := hCS 0; have h1 := hCS 1; linarith
      _ ≤ C₃ * ((2 : ℝ) ^ m + (Q : ℝ) ^ 2) * Real.sqrt ((2 : ℝ) ^ m) *
              (Real.sqrt 2 * Real.sqrt ((2 : ℝ) ^ k)) := by gcongr
      _ = Real.sqrt 2 * C₃ * ((2 : ℝ) ^ m + (Q : ℝ) ^ 2) *
              (Real.sqrt ((2 : ℝ) ^ m) * Real.sqrt ((2 : ℝ) ^ k)) := by ring
      _ = Real.sqrt 2 * C₃ * ((2 : ℝ) ^ m + (Q : ℝ) ^ 2) * (2 : ℝ) ^ ((L : ℝ) / 2) := by
            rw [hsqrt_prod]
  have h2L : Real.sqrt 2 * C₃ * (2 : ℝ) ^ m * (2 : ℝ) ^ ((L : ℝ) / 2) ≤ 2 * C₃ * (2 : ℝ) ^ L := by
    have hrpow : (2 : ℝ) ^ ((L : ℝ) / 2) * (2 : ℝ) ^ ((L : ℝ) / 2) = (2 : ℝ) ^ L := by
      rw [← Real.rpow_add (by norm_num), add_halves, Real.rpow_natCast]
    calc Real.sqrt 2 * C₃ * (2 : ℝ) ^ m * (2 : ℝ) ^ ((L : ℝ) / 2)
        ≤ Real.sqrt 2 * C₃ * (Real.sqrt 2 * (2 : ℝ) ^ ((L : ℝ) / 2)) *
            (2 : ℝ) ^ ((L : ℝ) / 2) := by gcongr
      _ = (Real.sqrt 2 * Real.sqrt 2) * C₃ *
            ((2 : ℝ) ^ ((L : ℝ) / 2) * (2 : ℝ) ^ ((L : ℝ) / 2)) := by ring
      _ = 2 * C₃ * (2 : ℝ) ^ L := by rw [Real.mul_self_sqrt (by norm_num), hrpow]
  calc ∑ q ∈ S, ∑ h ∈ Rq q, ‖Tsum M α ((h : ℝ) / q)‖
      ≤ Real.sqrt 2 * C₃ * ((2 : ℝ) ^ m + (Q : ℝ) ^ 2) * (2 : ℝ) ^ ((L : ℝ) / 2) :=
        htri.trans hmain
    _ = Real.sqrt 2 * C₃ * (2 : ℝ) ^ m * (2 : ℝ) ^ ((L : ℝ) / 2) +
        Real.sqrt 2 * C₃ * (Q : ℝ) ^ 2 * (2 : ℝ) ^ ((L : ℝ) / 2) := by ring
    _ ≤ 2 * C₃ * (2 : ℝ) ^ L +
        Real.sqrt 2 * C₃ * (Q : ℝ) ^ 2 * (2 : ℝ) ^ ((L : ℝ) / 2) := by linarith

/-- **Proposition `prop:R` (part 1, for `T(α, h/q)`)**:
Assuming `LargeSieveDavenport` (with constant `C₃ ≥ 1`), for every `M ≥ 1` with `L = M.size`,
every `Q ≥ 1`, and every real `α`,
`∑_{q ≤ Q, q odd} ∑^*_{h mod q} |T(α, h/q)| ≤ 2 C₃ 2^L + √2 C₃ Q² 2^{L/2}`. -/
theorem prop_R_T (hLS : LargeSieveDavenport) :
    ∃ C₃ : ℝ, 1 ≤ C₃ ∧ ∀ (M Q : ℕ), 1 ≤ M → 1 ≤ Q → ∀ α : ℝ,
      ∑ q ∈ (Icc 1 Q).filter Odd, ∑ h ∈ (range q).filter (fun h => Nat.Coprime h q),
        ‖Tsum M α ((h : ℝ) / q)‖ ≤
      2 * C₃ * (2 : ℝ) ^ M.size + Real.sqrt 2 * C₃ * (Q : ℝ) ^ 2 * (2 : ℝ) ^ ((M.size : ℝ) / 2) := by
  obtain ⟨C₃, hC₃, hbound⟩ := hLS
  exact ⟨C₃, hC₃, fun M Q hM hQ α => prop_R_T_step C₃ hC₃ hbound M Q hM hQ α⟩

/-- The exponential sum `F(θ) = ∑_{x ∈ ℬ} e(θ x)` over `ℬ = {x ≤ M | s(x) - s(M - x) = d}`. -/
noncomputable def Fsum (M : ℕ) (d : ℤ) (θ : ℝ) : ℂ :=
  ∑ x ∈ (range (M + 1)).filter (fun x => (s x : ℤ) - s (M - x) = d), ee (θ * x)

theorem s_le_self (y : ℕ) : s y ≤ y := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · simp [s]
    · have h1 := ih (y / 2) (Nat.div_lt_self hy (by norm_num))
      have h2 : s y = s (y / 2) + y % 2 := by
        conv_lhs => rw [← Nat.div_add_mod y 2]
        rcases Nat.mod_two_eq_zero_or_one y with hm | hm <;> rw [hm]
        · simp [s_two_mul]
        · simp [s_two_mul_add_one]
      omega

/-- Finite-average orthogonality detecting `s(x) - s(M - x) = d`:
for `N = 2 M + 2 |d| + 3`, `(1/N) ∑_{j < N} T(j/N, θ) e(-d j / N) = F(θ)`. -/
theorem Fsum_eq_avg_Tsum (M : ℕ) (d : ℤ) (θ : ℝ) :
    let N := 2 * M + 2 * d.natAbs + 3
    Fsum M d θ = (1 / (N : ℂ)) * ∑ j ∈ range N, Tsum M ((j : ℝ) / N) θ * ee (-(d : ℝ) * j / N) := by
  intro N
  have hNpos : 0 < N := by omega
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  simp only [Tsum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  unfold Fsum
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mem_range] at hx
  have hrew : ∀ j : ℕ, ee ((j : ℝ) / N * ((s x : ℝ) - s (M - x)) + θ * x) *
      ee (-(d : ℝ) * j / N) =
      ee (θ * x) * (ee (((((s x : ℤ) - s (M - x) - d : ℤ) : ℝ)) / N)) ^ j := by
    intro j
    rw [← ee_add]
    have hpow : (ee (((((s x : ℤ) - s (M - x) - d : ℤ) : ℝ)) / N)) ^ j =
        ee ((j : ℝ) * ((((s x : ℤ) - s (M - x) - d : ℤ) : ℝ)) / N) := by
      unfold ee; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
    rw [hpow, ← ee_add]
    congr 1; push_cast; ring
  simp_rw [hrew, ← Finset.mul_sum]
  by_cases hdx : (s x : ℤ) - s (M - x) = d
  · simp only [hdx, sub_self, Int.cast_zero, zero_div, ee_zero, one_pow, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, ↓reduceIte]
    field_simp
  · simp only [hdx, ↓reduceIte]
    set Δ : ℤ := (s x : ℤ) - s (M - x) - d
    have hΔ0 : Δ ≠ 0 := sub_ne_zero.2 hdx
    have hΔlt : Δ.natAbs < N := by
      have h1 : s x ≤ M := (s_le_self x).trans (by omega)
      have h2 : s (M - x) ≤ M := (s_le_self (M - x)).trans (Nat.sub_le M x)
      omega
    set ζ : ℂ := ee ((Δ : ℝ) / N)
    have hζN : ζ ^ N = 1 := by
      simp only [ζ, ee]
      rw [← Complex.exp_natCast_mul]
      have harg : (N : ℂ) * (2 * Real.pi * Complex.I * (((Δ : ℝ) / N : ℝ) : ℂ)) =
          (Δ : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I Δ
    have hζne : ζ ≠ 1 := by
      intro h1
      rw [show ζ = Complex.exp (2 * Real.pi * Complex.I * (((Δ : ℝ) / N : ℝ) : ℂ)) from rfl] at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hfrac : (((Δ : ℝ) / N : ℝ) : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ h2piI
        rw [hk]; ring
      have hfracR : (Δ : ℝ) / N = (k : ℝ) := by exact_mod_cast hfrac
      have hNne : (N : ℝ) ≠ 0 := by positivity
      have hΔk : (Δ : ℝ) = (k : ℝ) * (N : ℝ) := (div_eq_iff hNne).1 hfracR
      have hΔkZ : Δ = k * (N : ℤ) := by exact_mod_cast hΔk
      have hdvd : (N : ℤ) ∣ Δ := ⟨k, by linarith⟩
      have hdvdN : N ∣ Δ.natAbs := Int.natCast_dvd.1 hdvd
      have hle := Nat.le_of_dvd (Int.natAbs_pos.2 hΔ0) hdvdN
      omega
    have hsum0 : ∑ j ∈ range N, ζ ^ j = 0 := by
      have hgeom := geom_sum_mul ζ N
      rw [hζN, sub_self] at hgeom
      exact (mul_eq_zero.1 hgeom).resolve_right (sub_ne_zero.2 hζne)
    rw [hsum0, mul_zero, mul_zero]

/-- **Proposition `prop:R` (part 2, for `F(h/q)`)**:
The exact same bound as `prop_R_T` holds with `F(h/q)` in place of `T(α, h/q)`. -/
theorem prop_R_F (hLS : LargeSieveDavenport) :
    ∃ C₃ : ℝ, 1 ≤ C₃ ∧ ∀ (M Q : ℕ), 1 ≤ M → 1 ≤ Q → ∀ d : ℤ,
      ∑ q ∈ (Icc 1 Q).filter Odd, ∑ h ∈ (range q).filter (fun h => Nat.Coprime h q),
        ‖Fsum M d ((h : ℝ) / q)‖ ≤
      2 * C₃ * (2 : ℝ) ^ M.size + Real.sqrt 2 * C₃ * (Q : ℝ) ^ 2 * (2 : ℝ) ^ ((M.size : ℝ) / 2) := by
  obtain ⟨C₃, hC₃, hT⟩ := prop_R_T hLS
  refine ⟨C₃, hC₃, fun M Q hM hQ d => ?_⟩
  set N := 2 * M + 2 * d.natAbs + 3
  have hNpos : (0 : ℝ) < N := by positivity
  set S := (Icc 1 Q).filter Odd
  set Rq : ℕ → Finset ℕ := fun q => (range q).filter (fun h => Nat.Coprime h q)
  have hpt : ∀ q h, ‖Fsum M d ((h : ℝ) / q)‖ ≤
      (1 / (N : ℝ)) * ∑ j ∈ range N, ‖Tsum M ((j : ℝ) / N) ((h : ℝ) / q)‖ := by
    intro q h
    rw [Fsum_eq_avg_Tsum M d ((h : ℝ) / q), norm_mul]
    have h1 : ‖(1 : ℂ) / (N : ℂ)‖ = 1 / (N : ℝ) := by simp
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_ee, mul_one]
  have hswap : ∑ q ∈ S, ∑ h ∈ Rq q,
        (1 / (N : ℝ)) * ∑ j ∈ range N, ‖Tsum M ((j : ℝ) / N) ((h : ℝ) / q)‖ =
      (1 / (N : ℝ)) * ∑ j ∈ range N,
        ∑ q ∈ S, ∑ h ∈ Rq q, ‖Tsum M ((j : ℝ) / N) ((h : ℝ) / q)‖ := by
    have h1 : ∀ q ∈ S, ∑ h ∈ Rq q,
        (1 / (N : ℝ)) * ∑ j ∈ range N, ‖Tsum M ((j : ℝ) / N) ((h : ℝ) / q)‖ =
        (1 / (N : ℝ)) * ∑ j ∈ range N, ∑ h ∈ Rq q, ‖Tsum M ((j : ℝ) / N) ((h : ℝ) / q)‖ := by
      intro q _
      rw [← Finset.mul_sum, Finset.sum_comm]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm]
  calc ∑ q ∈ S, ∑ h ∈ Rq q, ‖Fsum M d ((h : ℝ) / q)‖
      ≤ ∑ q ∈ S, ∑ h ∈ Rq q,
          (1 / (N : ℝ)) * ∑ j ∈ range N, ‖Tsum M ((j : ℝ) / N) ((h : ℝ) / q)‖ :=
        Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun h _ => hpt q h
    _ = (1 / (N : ℝ)) * ∑ j ∈ range N,
          ∑ q ∈ S, ∑ h ∈ Rq q, ‖Tsum M ((j : ℝ) / N) ((h : ℝ) / q)‖ := hswap
    _ ≤ (1 / (N : ℝ)) * ∑ _j ∈ range N,
          (2 * C₃ * (2 : ℝ) ^ M.size + Real.sqrt 2 * C₃ * (Q : ℝ) ^ 2 * (2 : ℝ) ^ ((M.size : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hT M Q hM hQ _) (by positivity)
    _ = 2 * C₃ * (2 : ℝ) ^ M.size + Real.sqrt 2 * C₃ * (Q : ℝ) ^ 2 * (2 : ℝ) ^ ((M.size : ℝ) / 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

/-! ## 3. Lemma `lem:e6c-gauge` and Lemma `lem:e6c-lookahead` (§7.3) -/

/-- Complex transfer matrix `A_m(α, φ)` of D2 §7.3 (twice the matrix `Amat` of §3.1). -/
noncomputable def A6c (m : ℕ) (α : ℝ) (φ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let ω := ee (-α) + ee α * φ
  if m = 0 then !![1, φ; 0, ω] else !![ω, 0; 1, φ]

/-- Real gauge-reduced matrix `R_m(c, s)` of D2 §7.3. -/
def R6c (m : ℕ) (c s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if m = 0 then !![1, s; 0, s * c] else !![c, 0; 1, s]

/-- Diagonal gauge matrix `G(τ) = diag(1, e(τ/2))` of D2 §7.3. -/
noncomputable def G6c (τ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, ee (τ / 2)]

/-- Discrete Fourier transform `ĝ_α(t) = ∑_{x ≤ M} e(α(s(x) - s(M - x)) - t x / 2^L)` on `ℤ/2^Lℤ`. -/
noncomputable def gHat (L M : ℕ) (α : ℝ) (t : ℕ) : ℂ :=
  ∑ x ∈ range (2 ^ L),
    if carry M x L = 0 then ee (α * (Dst M x L : ℝ) - (t : ℝ) * x / (2 : ℝ) ^ L) else 0

/-- Product `A_{m_0}(φ_0) ⋯ A_{m_{n-1}}(φ_{n-1})` with `φ_j = e(-t / 2^{L - j})`. -/
noncomputable def A6cProd (L M : ℕ) (α : ℝ) (t : ℕ) : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | n + 1 => A6cProd L M α t n * A6c (bit M n) α (ee (-(t : ℝ) / (2 : ℝ) ^ (L - n)))

/-- Matrix entry `(0, c)` of `A6cProd L M α t n` equals `Ssum M α (-t / 2^L) n c` for `n ≤ L`. -/
theorem A6cProd_zero_eq_Ssum (L M : ℕ) (α : ℝ) (t : ℕ) :
    ∀ n ≤ L, ∀ c : Fin 2,
      A6cProd L M α t n 0 c = Ssum M α (-(t : ℝ) / (2 : ℝ) ^ L) n c.val
  | 0, _, c => by
    fin_cases c <;> simp [A6cProd, Ssum_zero, Matrix.one_apply]
  | n + 1, hn, c => by
    have ih := A6cProd_zero_eq_Ssum L M α t n (by omega)
    rw [A6cProd, Matrix.mul_apply, Fin.sum_univ_two, ih 0, ih 1]
    rw [Ssum_succ M α (-(t : ℝ) / (2 : ℝ) ^ L) n c.val (Nat.le_of_lt_succ c.isLt)]
    have hφ : ee (-(t : ℝ) / (2 : ℝ) ^ L * (2 : ℝ) ^ n) =
        ee (-(t : ℝ) / (2 : ℝ) ^ (L - n)) := by
      congr 1
      have hpow : (2 : ℝ) ^ L = (2 : ℝ) ^ (L - n) * (2 : ℝ) ^ n := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hpow]; field_simp
    have hbit : bit M n = 0 ∨ bit M n = 1 := Nat.mod_two_eq_zero_or_one _
    have hφ' : ee (α + -(t : ℝ) / (2 : ℝ) ^ L * (2 : ℝ) ^ n) =
        ee α * ee (-(t : ℝ) / (2 : ℝ) ^ (L - n)) := by
      rw [ee_add, hφ]
    rcases hbit with hb | hb <;> fin_cases c
    · simp [A6c, hb, Matrix.of_apply]
    · simp [A6c, hb, hφ, hφ', Matrix.of_apply]; ring
    · simp [A6c, hb, hφ', Matrix.of_apply]
    · simp [A6c, hb, hφ, Matrix.of_apply]

/-- **Lemma `lem:e6c-gauge`, part (a)**:
`ĝ_α(t) = (A_{m_0}(φ_0) ⋯ A_{m_{L-1}}(φ_{L-1}))_{0,0}` with `φ_j = e(-t / 2^{L - j})`. -/
theorem lem_e6c_gauge_a (L M : ℕ) (α : ℝ) (t : ℕ) :
    gHat L M α t = A6cProd L M α t L 0 0 := by
  rw [A6cProd_zero_eq_Ssum L M α t L le_rfl 0]
  simp only [Fin.val_zero]
  unfold gHat Ssum
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · congr 1; ring
  · rfl

/-- Fundamental gauge-intertwining identity for `m = 0` and `m = 1` in Lemma `lem:e6c-gauge`(b). -/
theorem gauge_intertwine (m : ℕ) (α τ' : ℝ) (b : ℕ) (hb : b = 0 ∨ b = 1) :
    let τ := 2 * τ' - (b : ℝ)
    let c := 2 * Real.cos (Real.pi * (2 * α - τ'))
    let s : ℝ := if b = 0 then 1 else -1
    let z : ℂ := if m = 0 then 1 else ee (-τ' / 2)
    A6c m α (ee (-τ')) * G6c τ = z • (G6c τ' * (R6c m c s).map (Complex.ofReal)) := by
  intro τ c s z
  have hs_ee : ee (τ / 2) = (s : ℂ) * ee τ' := by
    rcases hb with rfl | rfl
    · simp only [τ, s, ↓reduceIte, Nat.cast_zero, sub_zero, Complex.ofReal_one, one_mul]
      congr 1; ring
    · simp only [τ, s, one_ne_zero, ↓reduceIte, Nat.cast_one, Complex.ofReal_neg,
        Complex.ofReal_one, neg_one_mul]
      have h1 : (2 * τ' - 1) / 2 = τ' + (-1 / 2 : ℝ) := by ring
      rw [h1, ee_add]
      have hhalf : ee (-1 / 2 : ℝ) = -1 := by
        unfold ee
        have : 2 * (Real.pi : ℂ) * Complex.I * ((-1 / 2 : ℝ) : ℂ) = -(Real.pi * Complex.I) := by
          push_cast; ring
        rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
      rw [hhalf]; ring
  have hω : ee (-α) + ee α * ee (-τ') = ee (-τ' / 2) * (c : ℂ) := by
    have hc1 : (c : ℂ) = 2 * Complex.cos ((Real.pi * (2 * α - τ') : ℝ) : ℂ) := by simp [c]
    have e1 : Complex.exp (((Real.pi * (2 * α - τ') : ℝ) : ℂ) * Complex.I) = ee (α - τ' / 2) := by
      unfold ee; congr 1; push_cast; ring
    have e2 : Complex.exp (-((Real.pi * (2 * α - τ') : ℝ) : ℂ) * Complex.I) = ee (-(α - τ' / 2)) := by
      unfold ee; congr 1; push_cast; ring
    rw [← ee_add, hc1, Complex.two_cos, e1, e2, mul_add, ← ee_add, ← ee_add, add_comm]
    have h1 : -τ' / 2 + -(α - τ' / 2) = -α := by ring
    have h2 : -τ' / 2 + (α - τ' / 2) = α + -τ' := by ring
    rw [h1, h2]
  have hprod_ee : ee (-τ') * ee (τ / 2) = (s : ℂ) := by
    rw [hs_ee, ← mul_assoc, mul_comm (ee (-τ')) (s : ℂ), mul_assoc, ← ee_add]
    simp
  have hprod_ee2 : ee (-τ' / 2) * ee (τ' / 2) = 1 := by
    rw [← ee_add, show -τ' / 2 + τ' / 2 = 0 by ring, ee_zero]
  have hprod_ee3 : ee (-τ' / 2) * ee τ' = ee (τ' / 2) := by
    rw [← ee_add]; congr 1; ring
  by_cases hm : m = 0
  · subst hm
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A6c, G6c, R6c, z, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        hω, hs_ee]
    · calc ee (-τ') * ((s : ℂ) * ee τ')
          = (ee (-τ') * ee τ') * (s : ℂ) := by ring
        _ = (s : ℂ) := by rw [← ee_add, neg_add_cancel, ee_zero, one_mul]
    · calc ee (-τ' / 2) * (c : ℂ) * ((s : ℂ) * ee τ')
          = (ee (-τ' / 2) * ee τ') * ((s : ℂ) * (c : ℂ)) := by ring
        _ = ee (τ' / 2) * ((s : ℂ) * (c : ℂ)) := by rw [hprod_ee3]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A6c, G6c, R6c, z, hm, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        hprod_ee, hω, hprod_ee2]
    calc (s : ℂ) = 1 * (s : ℂ) := (one_mul _).symm
      _ = (ee (-τ' / 2) * ee (τ' / 2)) * (s : ℂ) := by rw [hprod_ee2]
      _ = ee (-τ' / 2) * (ee (τ' / 2) * (s : ℂ)) := by ring

/-- The real state vector `u_l(α, t)` of Lemma `lem:e6c-gauge`(b). -/
noncomputable def uVec6c (L M : ℕ) (α : ℝ) (t : ℕ) : ℕ → Fin 2 → ℝ
  | 0 => ![1, 0]
  | l + 1 =>
    let τ' : ℝ := ((t % 2 ^ (l + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (l + 1)
    let b := bit t l
    let c := 2 * Real.cos (Real.pi * (2 * α - τ'))
    let s : ℝ := if b = 0 then 1 else -1
    R6c (bit M (L - (l + 1))) c s *ᵥ uVec6c L M α t l

/-- Suffix matrix product `A_{m_{L-l}}(φ_{L-l}) ⋯ A_{m_{L-1}}(φ_{L-1})`. -/
noncomputable def A6cSuffix (L M : ℕ) (α : ℝ) (t : ℕ) : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | l + 1 =>
    A6c (bit M (L - (l + 1))) α (ee (-(t : ℝ) / (2 : ℝ) ^ (l + 1))) * A6cSuffix L M α t l

theorem A6cProd_mul_suffix (L M : ℕ) (α : ℝ) (t : ℕ) :
    ∀ l ≤ L, A6cProd L M α t (L - l) * A6cSuffix L M α t l = A6cProd L M α t L
  | 0, _ => by simp [A6cSuffix]
  | l + 1, hl => by
    have hstep : L - l = (L - (l + 1)) + 1 := by omega
    have hsub : L - (L - (l + 1)) = l + 1 := by omega
    rw [A6cSuffix, ← Matrix.mul_assoc]
    have h1 : A6cProd L M α t (L - (l + 1)) *
        A6c (bit M (L - (l + 1))) α (ee (-(t : ℝ) / (2 : ℝ) ^ (l + 1))) =
        A6cProd L M α t (L - l) := by
      rw [hstep, A6cProd, hsub]
    rw [h1]
    exact A6cProd_mul_suffix L M α t l (by omega)

theorem ee_neg_div_two_pow_eq_mod (t l : ℕ) :
    ee (-(t : ℝ) / (2 : ℝ) ^ l) = ee (-(((t % 2 ^ l : ℕ) : ℝ) / (2 : ℝ) ^ l)) := by
  have hdiv : (t : ℝ) = (t % 2 ^ l : ℕ) + (2 : ℝ) ^ l * (t / 2 ^ l : ℕ) := by
    have := Nat.mod_add_div t (2 ^ l)
    exact_mod_cast this.symm
  have h2l : (2 : ℝ) ^ l ≠ 0 := by positivity
  have harg : -(t : ℝ) / (2 : ℝ) ^ l =
      -(((t % 2 ^ l : ℕ) : ℝ) / (2 : ℝ) ^ l) + (-((t / 2 ^ l : ℕ) : ℝ)) := by
    rw [hdiv]; field_simp; ring
  rw [harg, ee_add]
  have hint : ee (-((t / 2 ^ l : ℕ) : ℝ)) = 1 := by
    set q : ℕ := t / 2 ^ l
    unfold ee
    have harg2 : 2 * (Real.pi : ℂ) * Complex.I * ((-(q : ℝ) : ℝ) : ℂ) =
        ((-(q : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [harg2]
    exact Complex.exp_int_mul_two_pi_mul_I (-(q : ℤ))
  rw [hint, mul_one]

private theorem mod_two_pow_succ (t l : ℕ) :
    t % 2 ^ (l + 1) = t % 2 ^ l + 2 ^ l * bit t l := by
  simp only [bit]
  have h1 := Nat.mod_add_div t (2 ^ l)
  have h2 := Nat.mod_add_div (t / 2 ^ l) 2
  have hlt1 := Nat.mod_lt t (by positivity : 0 < 2 ^ l)
  have hlt2 := Nat.mod_lt (t / 2 ^ l) (by norm_num : 0 < 2)
  have h3 : 2 ^ l * (t / 2 ^ l) = 2 ^ l * ((t / 2 ^ l) % 2) + 2 ^ (l + 1) * (t / 2 ^ l / 2) := by
    rw [pow_succ, mul_assoc, ← mul_add, h2]
  have hlt : t % 2 ^ l + 2 ^ l * ((t / 2 ^ l) % 2) < 2 ^ (l + 1) := by
    have hle : 2 ^ l * ((t / 2 ^ l) % 2) ≤ 2 ^ l * 1 := Nat.mul_le_mul_left _ (by omega)
    rw [pow_succ]; omega
  have heq : t = (t % 2 ^ l + 2 ^ l * ((t / 2 ^ l) % 2)) + 2 ^ (l + 1) * (t / 2 ^ l / 2) := by
    omega
  conv_lhs => rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Induction step of Lemma `lem:e6c-gauge`(b):
`A_{m_{L-l}} ⋯ A_{m_{L-1}} e₀ = z_l • (G(τ_l) *ᵥ u_l)` with `‖z_l‖ = 1`. -/
theorem A6cSuffix_mulVec_e0 (L M : ℕ) (α : ℝ) (t : ℕ) :
    ∀ l ≤ L, ∃ z : ℂ, ‖z‖ = 1 ∧
      A6cSuffix L M α t l *ᵥ ![1, 0] =
        z • (G6c (((t % 2 ^ l : ℕ) : ℝ) / (2 : ℝ) ^ l) *ᵥ (fun i => (uVec6c L M α t l i : ℂ)))
  | 0, _ => by
    refine ⟨1, by simp, ?_⟩
    ext i; fin_cases i <;> simp [A6cSuffix, G6c, uVec6c, Matrix.mulVec, dotProduct, Matrix.one_apply]
  | l + 1, hl => by
    obtain ⟨z, hz, ih⟩ := A6cSuffix_mulVec_e0 L M α t l (by omega)
    set τ' : ℝ := ((t % 2 ^ (l + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (l + 1)
    set τ : ℝ := ((t % 2 ^ l : ℕ) : ℝ) / (2 : ℝ) ^ l
    set b := bit t l
    have hb : b = 0 ∨ b = 1 := Nat.mod_two_eq_zero_or_one _
    have hτrel : τ = 2 * τ' - (b : ℝ) := by
      have hmodR : ((t % 2 ^ (l + 1) : ℕ) : ℝ) = ((t % 2 ^ l : ℕ) : ℝ) + (2 : ℝ) ^ l * (b : ℝ) := by
        exact_mod_cast mod_two_pow_succ t l
      simp only [τ, τ']
      rw [hmodR, pow_succ]
      have h2l : (2 : ℝ) ^ l ≠ 0 := by positivity
      field_simp; ring
    have hint := gauge_intertwine (bit M (L - (l + 1))) α τ' b hb
    rw [← hτrel] at hint
    set z' : ℂ := if bit M (L - (l + 1)) = 0 then 1 else ee (-τ' / 2)
    have hz' : ‖z'‖ = 1 := by
      simp only [z']; split_ifs <;> simp [norm_ee]
    refine ⟨z * z', by rw [norm_mul, hz, hz', mul_one], ?_⟩
    rw [A6cSuffix, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, ee_neg_div_two_pow_eq_mod, hint,
      Matrix.smul_mulVec, smul_smul, ← Matrix.mulVec_mulVec]
    congr 1
    congr 1
    ext i
    simp only [uVec6c, Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_two,
      Complex.ofReal_add, Complex.ofReal_mul]; rfl

/-- **Lemma `lem:e6c-gauge`, part (b)**:
`|ĝ_α(t)| = |e₀ᵀ u_L| = |u_L(0)|`. -/
theorem lem_e6c_gauge_b (L M : ℕ) (α : ℝ) (t : ℕ) :
    ‖gHat L M α t‖ = |uVec6c L M α t L 0| := by
  rw [lem_e6c_gauge_a]
  have hprod : A6cProd L M α t L = A6cSuffix L M α t L := by
    have := A6cProd_mul_suffix L M α t L le_rfl
    simpa [Nat.sub_self, A6cProd] using this.symm
  rw [hprod]
  obtain ⟨z, hz, hvec⟩ := A6cSuffix_mulVec_e0 L M α t L le_rfl
  have h0 : A6cSuffix L M α t L 0 0 = (A6cSuffix L M α t L *ᵥ ![1, 0]) 0 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [h0, hvec]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, G6c,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul, zero_mul, add_zero, norm_mul, hz, Complex.norm_real, Real.norm_eq_abs]

private theorem uVec6c_eq_of_mod_eq (L M : ℕ) (α : ℝ) (t₁ t₂ : ℕ) :
    ∀ j, (∀ i < j, bit t₁ i = bit t₂ i) → (∀ i ≤ j, t₁ % 2 ^ i = t₂ % 2 ^ i) →
      uVec6c L M α t₁ j = uVec6c L M α t₂ j
  | 0, _, _ => rfl
  | j + 1, hbit, hmod => by
    simp only [uVec6c, hmod (j + 1) le_rfl, hbit j (Nat.lt_succ_self j)]
    rw [uVec6c_eq_of_mod_eq L M α t₁ t₂ j (fun i hi => hbit i (by omega))
      (fun i hi => hmod i (by omega))]

/-- **Lemma `lem:e6c-lookahead`** (§7.3):
Path-complete Lyapunov tree induction bounding `∑_{t < 2^L} |ĝ_α(t)| ≤ (ā / a) λ^L`. -/
theorem lem_e6c_lookahead (α : ℝ) (k : ℕ) (hk : 1 ≤ k) (lam a abar : ℝ)
    (hlam : 0 ≤ lam) (ha : 0 < a)
    (h : (Fin k → Fin 2) → (Fin 2 → ℝ) → ℝ → ℝ)
    (_h_nn : ∀ w u τ, 0 ≤ h w u τ)
    (h_lo : ∀ w u τ, a * |u 0| ≤ h w u τ)
    (h_hi : ∀ w, h w ![1, 0] 0 ≤ abar)
    (h_step : ∀ (w : Fin k → Fin 2) (mnext : Fin 2) (τ : ℝ) (u : Fin 2 → ℝ),
      0 ≤ τ → τ ≤ 1 →
      (∑ b : Fin 2,
        h (fun i => if hi : i.val + 1 < k then w ⟨i.val + 1, hi⟩ else mnext)
          (R6c (w ⟨0, by omega⟩).val (2 * Real.cos (Real.pi * (2 * α - (τ + (b.val : ℝ)) / 2)))
            (if b.val = 0 then 1 else -1) *ᵥ u)
          ((τ + (b.val : ℝ)) / 2)) ≤
      lam * h w u τ) :
    ∀ L M : ℕ, ∑ t ∈ range (2 ^ L), ‖gHat L M α t‖ ≤ (abar / a) * lam ^ L := by
  intro L M
  set μ : ℕ → Fin 2 := fun l =>
    if 1 ≤ l ∧ l ≤ L then ⟨bit M (L - l), Nat.mod_lt _ (by norm_num)⟩ else 0
  set wOf : ℕ → (Fin k → Fin 2) := fun l i => μ (l + 1 + i.val)
  set W : ℕ → ℝ := fun l =>
    ∑ t ∈ range (2 ^ l), h (wOf l) (uVec6c L M α t l) ((t : ℝ) / (2 : ℝ) ^ l)
  have hW_step : ∀ l < L, W (l + 1) ≤ lam * W l := by
    intro l hl
    simp only [W, Finset.mul_sum]
    have hsplit : ∑ t ∈ range (2 ^ (l + 1)),
        h (wOf (l + 1)) (uVec6c L M α t (l + 1)) ((t : ℝ) / (2 : ℝ) ^ (l + 1)) =
      ∑ t₀ ∈ range (2 ^ l), ∑ b : Fin 2,
        h (wOf (l + 1)) (uVec6c L M α (t₀ + 2 ^ l * b.val) (l + 1))
          (((t₀ + 2 ^ l * b.val : ℕ) : ℝ) / (2 : ℝ) ^ (l + 1)) := by
      rw [pow_succ', two_mul, Finset.sum_range_add]
      have h2 : ∑ t₀ ∈ range (2 ^ l), ∑ b : Fin 2,
          h (wOf (l + 1)) (uVec6c L M α (t₀ + 2 ^ l * b.val) (l + 1))
            (((t₀ + 2 ^ l * b.val : ℕ) : ℝ) / (2 : ℝ) ^ (l + 1)) =
          (∑ t₀ ∈ range (2 ^ l),
            h (wOf (l + 1)) (uVec6c L M α t₀ (l + 1)) ((t₀ : ℝ) / (2 : ℝ) ^ (l + 1))) +
          (∑ t₀ ∈ range (2 ^ l),
            h (wOf (l + 1)) (uVec6c L M α (2 ^ l + t₀) (l + 1))
              (((2 ^ l + t₀ : ℕ) : ℝ) / (2 : ℝ) ^ (l + 1))) := by
        simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, mul_zero, add_zero, mul_one]
        rw [Finset.sum_add_distrib]
        refine congrArg (_ + ·) (Finset.sum_congr rfl fun t₀ _ => by rw [add_comm t₀ (2 ^ l)])
      exact h2.symm
    rw [hsplit]
    refine Finset.sum_le_sum fun t₀ ht₀ => ?_
    rw [Finset.mem_range] at ht₀
    have hτ0 : (0 : ℝ) ≤ (t₀ : ℝ) / (2 : ℝ) ^ l := by positivity
    have hτ1 : (t₀ : ℝ) / (2 : ℝ) ^ l ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast ht₀.le
    have hst := h_step (wOf l) (μ (l + 1 + k)) ((t₀ : ℝ) / (2 : ℝ) ^ l) (uVec6c L M α t₀ l) hτ0 hτ1
    refine (le_of_eq ?_).trans hst
    refine Finset.sum_congr rfl fun b _ => ?_
    have hw_eq : wOf (l + 1) = (fun i : Fin k =>
        if hi : i.val + 1 < k then wOf l ⟨i.val + 1, hi⟩ else μ (l + 1 + k)) := by
      ext i
      simp only [wOf]
      split_ifs with hi
      · exact congrArg (fun n => (μ n).val) (show l + 1 + 1 + i.val = l + 1 + (i.val + 1) by omega)
      · exact congrArg (fun n => (μ n).val) (show l + 1 + 1 + i.val = l + 1 + k by omega)
    have hτ_eq : (((t₀ + 2 ^ l * b.val : ℕ) : ℝ)) / (2 : ℝ) ^ (l + 1) =
        ((t₀ : ℝ) / (2 : ℝ) ^ l + (b.val : ℝ)) / 2 := by
      rw [pow_succ]; push_cast
      have h2l : (2 : ℝ) ^ l ≠ 0 := by positivity
      field_simp
    have hlt_b : t₀ + 2 ^ l * b.val < 2 ^ (l + 1) := by
      have hb2 : b.val < 2 := b.isLt
      rw [pow_succ']; nlinarith
    have hbit_b : bit (t₀ + 2 ^ l * b.val) l = b.val := by
      simp only [bit, Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ l),
        Nat.div_eq_of_lt ht₀, zero_add, Nat.mod_eq_of_lt b.isLt]
    have hu_eq : uVec6c L M α (t₀ + 2 ^ l * b.val) l = uVec6c L M α t₀ l := by
      refine uVec6c_eq_of_mod_eq L M α _ _ l
        (fun i hi => bit_add_two_pow_mul_lt ht₀ hi)
        (fun i hi => ?_)
      obtain ⟨q, hq⟩ := pow_dvd_pow 2 hi
      rw [hq, mul_assoc, Nat.add_mul_mod_self_left]
    have hμ_eq : (wOf l ⟨0, by omega⟩).val = bit M (L - (l + 1)) := by
      simp only [wOf, μ, Nat.add_zero, show 1 ≤ l + 1 ∧ l + 1 ≤ L by omega, and_self, ↓reduceIte]
    have hu_next : uVec6c L M α (t₀ + 2 ^ l * b.val) (l + 1) =
        R6c (wOf l ⟨0, by omega⟩).val
          (2 * Real.cos (Real.pi * (2 * α - ((t₀ : ℝ) / (2 : ℝ) ^ l + (b.val : ℝ)) / 2)))
          (if b.val = 0 then 1 else -1) *ᵥ uVec6c L M α t₀ l := by
      simp only [uVec6c, Nat.mod_eq_of_lt hlt_b, hbit_b, hu_eq, hμ_eq, hτ_eq]
    rw [hw_eq, hτ_eq, hu_next]
  have hWL : W L ≤ lam ^ L * W 0 := by
    have hind : ∀ l ≤ L, W l ≤ lam ^ l * W 0 := by
      intro l hl
      induction l with
      | zero => simp
      | succ l ih =>
        calc W (l + 1) ≤ lam * W l := hW_step l (by omega)
          _ ≤ lam * (lam ^ l * W 0) := mul_le_mul_of_nonneg_left (ih (by omega)) hlam
          _ = lam ^ (l + 1) * W 0 := by rw [pow_succ']; ring
    exact hind L le_rfl
  have hW0 : W 0 ≤ abar := by
    simp only [W, pow_zero, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_div, uVec6c]
    exact h_hi (wOf 0)
  have hlo_sum : a * ∑ t ∈ range (2 ^ L), ‖gHat L M α t‖ ≤ W L := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [lem_e6c_gauge_b]
    exact h_lo (wOf L) (uVec6c L M α t L) ((t : ℝ) / (2 : ℝ) ^ L)
  have hfinal : a * ∑ t ∈ range (2 ^ L), ‖gHat L M α t‖ ≤ abar * lam ^ L := by
    calc a * ∑ t ∈ range (2 ^ L), ‖gHat L M α t‖
        ≤ W L := hlo_sum
      _ ≤ lam ^ L * W 0 := hWL
      _ ≤ lam ^ L * abar := mul_le_mul_of_nonneg_left hW0 (pow_nonneg hlam L)
      _ = abar * lam ^ L := mul_comm _ _
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  linarith

/-! ## 4. Lemma `lem:gem3a2-vdc` (Van der Corput inequality, §7.4) -/

/-- **Lemma `lem:gem3a2-vdc`** (§7.4):
For integers `N₁ ≤ M₁` and `K, R ≥ 1` with `R K ≤ M₁`, and `G : ℤ → ℂ` with `‖G(m)‖ = 1` for
`0 ≤ m < N₁` and `‖G(m)‖ ≤ 1` for `N₁ ≤ m < N₁ + R K`,
`|∑_{0 ≤ m < N₁} G(m)|² ≤ (4 M₁ / R) ∑_{0 ≤ r < R} |∑_{0 ≤ m < N₁} G(m + r K) conj(G(m))| + (2/3) M₁ R K`. -/
theorem lem_gem3a2_vdc {N₁ M₁ K R : ℕ} (hNM : N₁ ≤ M₁) (hK : 1 ≤ K) (hR : 1 ≤ R)
    (hRK : R * K ≤ M₁) (G : ℤ → ℂ)
    (hG1 : ∀ m : ℕ, m < N₁ → ‖G (m : ℤ)‖ = 1)
    (hG2 : ∀ m : ℕ, N₁ ≤ m → m < N₁ + R * K → ‖G (m : ℤ)‖ ≤ 1) :
    ‖∑ m ∈ range N₁, G (m : ℤ)‖ ^ 2 ≤
      (4 * (M₁ : ℝ) / (R : ℝ)) *
        ∑ r ∈ range R, ‖∑ m ∈ range N₁, G ((m + r * K : ℕ) : ℤ) * starRingEnd ℂ (G (m : ℤ))‖ +
      (2 : ℝ) / 3 * (M₁ : ℝ) * (R : ℝ) * (K : ℝ) := by
  let g : ℤ → ℂ := fun m => if 0 ≤ m ∧ m < (N₁ : ℤ) then G m else 0
  let I : Finset ℤ := Finset.Ico (-(((R - 1) * K : ℕ) : ℤ)) (N₁ : ℤ)
  have hcardI : (I.card : ℝ) ≤ 2 * (M₁ : ℝ) := by
    have h1 : I.card = N₁ + (R - 1) * K := by
      simp only [I, Int.card_Ico]; omega
    rw [h1]
    have h2 : (R - 1) * K ≤ R * K := Nat.mul_le_mul_right K (Nat.sub_le R 1)
    exact_mod_cast (by omega : N₁ + (R - 1) * K ≤ 2 * M₁)
  have hshift : (R : ℂ) * ∑ m ∈ range N₁, G (m : ℤ) =
      ∑ m ∈ I, ∑ t ∈ range R, g (m + ((t * K : ℕ) : ℤ)) := by
    rw [Finset.sum_comm]
    have heach : ∀ t ∈ range R, ∑ m ∈ I, g (m + ((t * K : ℕ) : ℤ)) = ∑ m ∈ range N₁, G (m : ℤ) := by
      intro t ht
      rw [Finset.mem_range] at ht
      have hsub : (range N₁).image (fun m : ℕ => (m : ℤ) - ((t * K : ℕ) : ℤ)) ⊆ I := by
        intro z hz
        rcases Finset.mem_image.1 hz with ⟨m, hm, rfl⟩
        rw [Finset.mem_range] at hm
        simp only [I, Finset.mem_Ico]
        have : t * K ≤ (R - 1) * K := Nat.mul_le_mul_right K (by omega)
        omega
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun a _ b _ hab => by omega)]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_range] at hm
        simp only [g, sub_add_cancel, Int.natCast_nonneg, Int.ofNat_lt.2 hm, and_self, ↓reduceIte]
      · intro z _ hnot
        simp only [g]
        split_ifs with hcond
        · exfalso; apply hnot
          rw [Finset.mem_image]
          refine ⟨(z + ((t * K : ℕ) : ℤ)).toNat, ?_, ?_⟩
          · rw [Finset.mem_range]; omega
          · omega
        · rfl
    rw [Finset.sum_congr rfl heach, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hRpos : (0 : ℝ) < (R : ℝ) := by positivity
  have hCS : ((R : ℝ) * ‖∑ m ∈ range N₁, G (m : ℤ)‖) ^ 2 ≤
      (2 * (M₁ : ℝ)) * ∑ m ∈ I, ‖∑ t ∈ range R, g (m + ((t * K : ℕ) : ℤ))‖ ^ 2 := by
    have hnorm : (R : ℝ) * ‖∑ m ∈ range N₁, G (m : ℤ)‖ =
        ‖∑ m ∈ I, ∑ t ∈ range R, g (m + ((t * K : ℕ) : ℤ))‖ := by
      rw [← hshift, norm_mul, Complex.norm_natCast]
    rw [hnorm]
    have htri : ‖∑ m ∈ I, ∑ t ∈ range R, g (m + ((t * K : ℕ) : ℤ))‖ ≤
        ∑ m ∈ I, ‖∑ t ∈ range R, g (m + ((t * K : ℕ) : ℤ))‖ := norm_sum_le _ _
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ))
      (fun m => ‖∑ t ∈ range R, g (m + ((t * K : ℕ) : ℤ))‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hsq
    calc ‖∑ m ∈ I, ∑ t ∈ range R, g (m + ((t * K : ℕ) : ℤ))‖ ^ 2
        ≤ (∑ m ∈ I, ‖∑ t ∈ range R, g (m + ((t * K : ℕ) : ℤ))‖) ^ 2 := by gcongr
      _ ≤ (I.card : ℝ) * ∑ m ∈ I, ‖∑ t ∈ range R, g (m + ((t * K : ℕ) : ℤ))‖ ^ 2 := hsq
      _ ≤ (2 * (M₁ : ℝ)) * ∑ m ∈ I, ‖∑ t ∈ range R, g (m + ((t * K : ℕ) : ℤ))‖ ^ 2 := by
          gcongr
  let c : ℕ → ℂ := fun r => ∑ m ∈ range N₁, g ((m + r * K : ℕ) : ℤ) * starRingEnd ℂ (g (m : ℤ))
  have hexpand : ∑ m ∈ I, ‖∑ t ∈ range R, g (m + ((t * K : ℕ) : ℤ))‖ ^ 2 =
      (R : ℝ) * (N₁ : ℝ) + 2 * ∑ r ∈ Ico 1 R, ((R - r : ℕ) : ℝ) * (c r).re := by
    have hinner : ∀ m ∈ I, ‖∑ t ∈ range R, g (m + ((t * K : ℕ) : ℤ))‖ ^ 2 =
        (∑ t₁ ∈ range R, ∑ t₂ ∈ range R,
          g (m + ((t₁ * K : ℕ) : ℤ)) * starRingEnd ℂ (g (m + ((t₂ * K : ℕ) : ℤ)))).re := by
      intro m _
      rw [← Complex.normSq_eq_norm_sq]
      have h1 := congrArg Complex.re (Complex.mul_conj (∑ t ∈ range R, g (m + ((t * K : ℕ) : ℤ))))
      simp only [Complex.ofReal_re] at h1
      rw [← h1, map_sum, Finset.sum_mul_sum]
    rw [Finset.sum_congr rfl hinner, ← Complex.re_sum, Finset.sum_comm]
    have hpair : ∀ t₁ ∈ range R, ∀ t₂ ∈ range R,
        (∑ m ∈ I, g (m + ((t₁ * K : ℕ) : ℤ)) * starRingEnd ℂ (g (m + ((t₂ * K : ℕ) : ℤ)))) =
        if t₁ = t₂ then (N₁ : ℂ)
        else if t₂ < t₁ then c (t₁ - t₂)
        else starRingEnd ℂ (c (t₂ - t₁)) := by
      intro t₁ ht₁ t₂ ht₂
      rw [Finset.mem_range] at ht₁ ht₂
      have hshift_sum : ∀ u v : ℕ, u < R → v < R → v ≤ u →
          ∑ m ∈ I, g (m + ((u * K : ℕ) : ℤ)) * starRingEnd ℂ (g (m + ((v * K : ℕ) : ℤ))) =
          c (u - v) := by
        intro u v hu hv hvu
        have hsub : (range N₁).image (fun m : ℕ => (m : ℤ) - ((v * K : ℕ) : ℤ)) ⊆ I := by
          intro z hz
          rcases Finset.mem_image.1 hz with ⟨m, hm, rfl⟩
          rw [Finset.mem_range] at hm
          simp only [I, Finset.mem_Ico]
          have : v * K ≤ (R - 1) * K := Nat.mul_le_mul_right K (by omega)
          omega
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_image (fun a _ b _ hab => by omega)]
          refine Finset.sum_congr rfl fun m _ => ?_
          have harg : ((m : ℤ) - ((v * K : ℕ) : ℤ)) + ((u * K : ℕ) : ℤ) =
              ((m + (u - v) * K : ℕ) : ℤ) := by
            have : (u - v) * K + v * K = u * K := by rw [← add_mul, Nat.sub_add_cancel hvu]
            omega
          rw [harg, sub_add_cancel]
        · intro z _ hnot
          have hgv : g (z + ((v * K : ℕ) : ℤ)) = 0 := by
            simp only [g]
            split_ifs with hcond
            · exfalso; apply hnot
              rw [Finset.mem_image]
              refine ⟨(z + ((v * K : ℕ) : ℤ)).toNat, ?_, ?_⟩
              · rw [Finset.mem_range]; omega
              · omega
            · rfl
          rw [hgv, map_zero, mul_zero]
      by_cases heq : t₁ = t₂
      · subst heq
        simp only [↓reduceIte]
        have h0 := hshift_sum t₁ t₁ ht₁ ht₁ le_rfl
        rw [Nat.sub_self] at h0
        rw [h0]
        simp only [c, zero_mul, add_zero]
        have hterm : ∀ m ∈ range N₁, g (m : ℤ) * starRingEnd ℂ (g (m : ℤ)) = 1 := by
          intro m hm
          rw [Finset.mem_range] at hm
          simp only [g, Int.natCast_nonneg, Int.ofNat_lt.2 hm, and_self, ↓reduceIte]
          rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hG1 m hm]
          norm_num
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      · simp only [heq, ↓reduceIte]
        by_cases hlt : t₂ < t₁
        · simp only [hlt, ↓reduceIte]
          exact hshift_sum t₁ t₂ ht₁ ht₂ hlt.le
        · simp only [hlt, ↓reduceIte]
          have hlt' : t₁ < t₂ := by omega
          have hconj : ∑ m ∈ I, g (m + ((t₁ * K : ℕ) : ℤ)) * starRingEnd ℂ (g (m + ((t₂ * K : ℕ) : ℤ))) =
              starRingEnd ℂ (∑ m ∈ I, g (m + ((t₂ * K : ℕ) : ℤ)) * starRingEnd ℂ (g (m + ((t₁ * K : ℕ) : ℤ)))) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [map_mul, Complex.conj_conj, mul_comm]
          rw [hconj, hshift_sum t₂ t₁ ht₂ ht₁ hlt'.le]
    have hre_sum : (∑ t₁ ∈ range R, ∑ m ∈ I, ∑ t₂ ∈ range R,
        g (m + ((t₁ * K : ℕ) : ℤ)) * starRingEnd ℂ (g (m + ((t₂ * K : ℕ) : ℤ)))).re =
        ∑ t₁ ∈ range R, ∑ t₂ ∈ range R,
          (if t₁ = t₂ then (N₁ : ℝ)
           else if t₂ < t₁ then (c (t₁ - t₂)).re
           else (c (t₂ - t₁)).re) := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun t₁ ht₁ => ?_
      rw [Finset.sum_comm, Complex.re_sum]
      refine Finset.sum_congr rfl fun t₂ ht₂ => ?_
      rw [hpair t₁ ht₁ t₂ ht₂]
      split_ifs <;> simp
    rw [hre_sum]
    have hdiag : ∑ t₁ ∈ range R, ∑ t₂ ∈ range R,
        (if t₁ = t₂ then (N₁ : ℝ) else if t₂ < t₁ then (c (t₁ - t₂)).re else (c (t₂ - t₁)).re) =
        (∑ t₁ ∈ range R, (N₁ : ℝ)) +
        (∑ t₁ ∈ range R, ∑ t₂ ∈ range R, if t₂ < t₁ then (c (t₁ - t₂)).re else 0) +
        (∑ t₁ ∈ range R, ∑ t₂ ∈ range R, if t₁ < t₂ then (c (t₂ - t₁)).re else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t₁ ht₁ => ?_
      have h1 : (N₁ : ℝ) = ∑ t₂ ∈ range R, if t₁ = t₂ then (N₁ : ℝ) else 0 := by
        simp [ht₁]
      conv_rhs => rw [h1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t₂ _ => ?_
      by_cases h12 : t₁ = t₂
      · simp [h12]
      · by_cases hlt : t₂ < t₁
        · have hnot : ¬ t₁ < t₂ := by omega
          simp [h12, hlt, hnot]
        · have hlt' : t₁ < t₂ := by omega
          simp [h12, hlt, hlt']
    rw [hdiag]
    have hsym : ∑ t₁ ∈ range R, ∑ t₂ ∈ range R, (if t₁ < t₂ then (c (t₂ - t₁)).re else 0) =
        ∑ t₁ ∈ range R, ∑ t₂ ∈ range R, (if t₂ < t₁ then (c (t₁ - t₂)).re else 0) := by
      rw [Finset.sum_comm]
    rw [hsym]
    have htri_sum : ∑ t₁ ∈ range R, ∑ t₂ ∈ range R, (if t₂ < t₁ then (c (t₁ - t₂)).re else 0) =
        ∑ r ∈ Ico 1 R, ((R - r : ℕ) : ℝ) * (c r).re := by
      have hrew : ∀ t₁ ∈ range R,
          ∑ t₂ ∈ range R, (if t₂ < t₁ then (c (t₁ - t₂)).re else 0) =
          ∑ r ∈ Ico 1 R, if r ≤ t₁ then (c r).re else 0 := by
        intro t₁ ht₁
        rw [Finset.mem_range] at ht₁
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_bij (fun t₂ _ => t₁ - t₂) ?_ ?_ ?_ ?_
        · intro t₂ ht₂; rw [Finset.mem_filter, Finset.mem_range] at ht₂
          rw [Finset.mem_filter, Finset.mem_Ico]; omega
        · intro a ha b hb hab
          rw [Finset.mem_filter, Finset.mem_range] at ha hb; omega
        · intro r hr; rw [Finset.mem_filter, Finset.mem_Ico] at hr
          refine ⟨t₁ - r, ?_, by omega⟩
          rw [Finset.mem_filter, Finset.mem_range]; omega
        · intro _ _; rfl
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_Ico] at hr
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard : ((range R).filter (fun t₁ => r ≤ t₁)).card = R - r := by
        have : (range R).filter (fun t₁ => r ≤ t₁) = Ico r R := by
          ext x; simp [Finset.mem_Ico, Finset.mem_range]; omega
        rw [this, Nat.card_Ico]
      rw [hcard]
    rw [htri_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  let ctilde : ℕ → ℂ := fun r =>
    ∑ m ∈ range N₁, G ((m + r * K : ℕ) : ℤ) * starRingEnd ℂ (G (m : ℤ))
  have hc_diff : ∀ r ∈ Ico 1 R, (c r).re ≤ ‖ctilde r‖ + (r * K : ℝ) := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    have hle1 : (c r).re ≤ ‖c r‖ := Complex.re_le_norm _
    have hle2 : ‖c r‖ ≤ ‖ctilde r‖ + ‖c r - ctilde r‖ := by
      have := norm_add_le (ctilde r) (c r - ctilde r)
      simpa using this
    have hdiff : ‖c r - ctilde r‖ ≤ (r * K : ℝ) := by
      have hsub_eq : c r - ctilde r =
          ∑ m ∈ range N₁, (g ((m + r * K : ℕ) : ℤ) - G ((m + r * K : ℕ) : ℤ)) *
            starRingEnd ℂ (G (m : ℤ)) := by
        simp only [c, ctilde, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_range] at hm
        have hgm : g (m : ℤ) = G (m : ℤ) := by simp [g, Int.ofNat_lt.2 hm]
        rw [hgm]; ring
      rw [hsub_eq]
      refine (norm_sum_le _ _).trans ?_
      have hbd : ∀ m ∈ range N₁,
          ‖(g ((m + r * K : ℕ) : ℤ) - G ((m + r * K : ℕ) : ℤ)) * starRingEnd ℂ (G (m : ℤ))‖ ≤
          if N₁ ≤ m + r * K then (1 : ℝ) else 0 := by
        intro m hm
        rw [Finset.mem_range] at hm
        rw [norm_mul, Complex.norm_conj, hG1 m hm, mul_one]
        by_cases hge : N₁ ≤ m + r * K
        · simp only [hge, ↓reduceIte]
          have hgz : g ((m + r * K : ℕ) : ℤ) = 0 := by
            simp only [g, ite_eq_right (by omega : ¬ (0 ≤ ((m + r * K : ℕ) : ℤ) ∧ ((m + r * K : ℕ) : ℤ) < (N₁ : ℤ)))]
          rw [hgz, zero_sub, norm_neg]
          have hltRK : m + r * K < N₁ + R * K := by
            have : r * K ≤ R * K := Nat.mul_le_mul_right K hr.2.le
            omega
          exact hG2 (m + r * K) hge hltRK
        · simp only [hge, ↓reduceIte]
          have hgz : g ((m + r * K : ℕ) : ℤ) = G ((m + r * K : ℕ) : ℤ) := by
            simp only [g, ite_eq_left (by omega : 0 ≤ ((m + r * K : ℕ) : ℤ) ∧ ((m + r * K : ℕ) : ℤ) < (N₁ : ℤ))]
          rw [hgz, sub_self, norm_zero]
      refine (Finset.sum_le_sum hbd).trans ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard_le : ((range N₁).filter (fun m => N₁ ≤ m + r * K)).card ≤ r * K := by
        have hsub : (range N₁).filter (fun m => N₁ ≤ m + r * K) ⊆ Ico (N₁ - r * K) N₁ := by
          intro m hm
          rw [Finset.mem_filter, Finset.mem_range] at hm
          rw [Finset.mem_Ico]; omega
        exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
      exact_mod_cast hcard_le
    linarith
  have hsum_err : ∑ r ∈ Ico 1 R, ((R - r : ℕ) : ℝ) * (r : ℝ) ≤ (R : ℝ) ^ 3 / 6 := by
    have hnat : 6 * ∑ r ∈ range R, (R - r) * r ≤ R ^ 3 := by
      clear * -
      induction R with
      | zero => simp
      | succ n ih =>
        have hstep : ∑ r ∈ range (n + 1), (n + 1 - r) * r =
            (∑ r ∈ range n, (n - r) * r) + ∑ r ∈ range (n + 1), r := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ, show n + 1 - n = 1 by omega, one_mul,
            ← add_assoc, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [Finset.mem_range] at hr
          have : n + 1 - r = (n - r) + 1 := by omega
          rw [this, add_mul, one_mul]
        have htri : 2 * ∑ r ∈ range (n + 1), r = n * (n + 1) := by
          clear * -
          induction n with
          | zero => simp
          | succ m ihm =>
            rw [Finset.sum_range_succ, mul_add, ihm]
            ring
        rw [hstep, mul_add]
        have h6 : 6 * ∑ r ∈ range (n + 1), r = 3 * (n * (n + 1)) := by omega
        rw [h6]
        nlinarith [ih]
    have hico : ∑ r ∈ Ico 1 R, ((R - r : ℕ) : ℝ) * (r : ℝ) =
        ((∑ r ∈ range R, (R - r) * r : ℕ) : ℝ) := by
      have h0 : ∑ r ∈ range R, (R - r) * r = ∑ r ∈ Ico 1 R, (R - r) * r := by
        cases R with
        | zero => simp
        | succ n =>
          rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 1)]
          simp
      rw [h0]; push_cast; rfl
    rw [hico]
    have hnatR : 6 * ((∑ r ∈ range R, (R - r) * r : ℕ) : ℝ) ≤ (R : ℝ) ^ 3 := by
      exact_mod_cast hnat
    linarith
  have hct0 : (N₁ : ℝ) = ‖ctilde 0‖ := by
    have h1 : ctilde 0 = (N₁ : ℂ) := by
      simp only [ctilde, zero_mul, add_zero]
      have hterm : ∀ m ∈ range N₁, G (m : ℤ) * starRingEnd ℂ (G (m : ℤ)) = 1 := by
        intro m hm
        rw [Finset.mem_range] at hm
        rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hG1 m hm]
        norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [h1, Complex.norm_natCast]
  have hRHS_bound : (R : ℝ) * (N₁ : ℝ) + 2 * ∑ r ∈ Ico 1 R, ((R - r : ℕ) : ℝ) * (c r).re ≤
      2 * (R : ℝ) * ∑ r ∈ range R, ‖ctilde r‖ + (1 : ℝ) / 3 * (R : ℝ) ^ 3 * (K : ℝ) := by
    have h1 : ∑ r ∈ Ico 1 R, ((R - r : ℕ) : ℝ) * (c r).re ≤
        ∑ r ∈ Ico 1 R, ((R - r : ℕ) : ℝ) * ‖ctilde r‖ +
        (K : ℝ) * ∑ r ∈ Ico 1 R, ((R - r : ℕ) : ℝ) * (r : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun r hr => ?_
      have hcr := hc_diff r hr
      have hnn : (0 : ℝ) ≤ ((R - r : ℕ) : ℝ) := by positivity
      nlinarith
    have h2 : ∑ r ∈ Ico 1 R, ((R - r : ℕ) : ℝ) * ‖ctilde r‖ ≤
        (R : ℝ) * ∑ r ∈ Ico 1 R, ‖ctilde r‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      have : ((R - r : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast Nat.sub_le R r
      exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
    have h3 : (R : ℝ) * (N₁ : ℝ) + 2 * ((R : ℝ) * ∑ r ∈ Ico 1 R, ‖ctilde r‖) ≤
        2 * (R : ℝ) * ∑ r ∈ range R, ‖ctilde r‖ := by
      have hsplitR : ∑ r ∈ range R, ‖ctilde r‖ = ‖ctilde 0‖ + ∑ r ∈ Ico 1 R, ‖ctilde r‖ := by
        rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hR]
      rw [hsplitR, ← hct0]
      nlinarith [show (0 : ℝ) ≤ (R : ℝ) * (N₁ : ℝ) by positivity]
    have h4 : (K : ℝ) * ∑ r ∈ Ico 1 R, ((R - r : ℕ) : ℝ) * (r : ℝ) ≤
        (K : ℝ) * ((R : ℝ) ^ 3 / 6) :=
      mul_le_mul_of_nonneg_left hsum_err (by positivity)
    linarith
  have hcombined : (R : ℝ) ^ 2 * ‖∑ m ∈ range N₁, G (m : ℤ)‖ ^ 2 ≤
      (2 * (M₁ : ℝ)) * (2 * (R : ℝ) * ∑ r ∈ range R, ‖ctilde r‖ +
        (1 : ℝ) / 3 * (R : ℝ) ^ 3 * (K : ℝ)) := by
    calc (R : ℝ) ^ 2 * ‖∑ m ∈ range N₁, G (m : ℤ)‖ ^ 2
        = ((R : ℝ) * ‖∑ m ∈ range N₁, G (m : ℤ)‖) ^ 2 := by ring
      _ ≤ (2 * (M₁ : ℝ)) * ∑ m ∈ I, ‖∑ t ∈ range R, g (m + ((t * K : ℕ) : ℤ))‖ ^ 2 := hCS
      _ = (2 * (M₁ : ℝ)) * ((R : ℝ) * (N₁ : ℝ) +
            2 * ∑ r ∈ Ico 1 R, ((R - r : ℕ) : ℝ) * (c r).re) := by rw [hexpand]
      _ ≤ (2 * (M₁ : ℝ)) * (2 * (R : ℝ) * ∑ r ∈ range R, ‖ctilde r‖ +
            (1 : ℝ) / 3 * (R : ℝ) ^ 3 * (K : ℝ)) :=
          mul_le_mul_of_nonneg_left hRHS_bound (by positivity)
  have hRsq : 0 < (R : ℝ) ^ 2 := by positivity
  rw [show (4 * (M₁ : ℝ) / (R : ℝ)) * ∑ r ∈ range R, ‖ctilde r‖ +
      2 / 3 * (M₁ : ℝ) * (R : ℝ) * (K : ℝ) =
      ((2 * (M₁ : ℝ)) * (2 * (R : ℝ) * ∑ r ∈ range R, ‖ctilde r‖ +
        1 / 3 * (R : ℝ) ^ 3 * (K : ℝ))) / (R : ℝ) ^ 2 by field_simp; ring]
  exact (le_div_iff₀' hRsq).2 hcombined

/-! ## 5. Truncation Identity `(T)` of Proposition `prop:gem3a2-large` (§7.4) -/

/-- `s_λ(n) = s(n mod 2^λ)` for `n : ℤ`. -/
def sMod (lam : ℕ) (n : ℤ) : ℕ := s ((n % ((2 ^ lam : ℕ) : ℤ)).toNat)

/-- **Identity `(T)`** of Proposition `prop:gem3a2-large` (§7.4):
Let `1 ≤ τ < λ < λ'`, `X ≥ 0`, `W : ℤ` with `W ≡ w [ZMOD 2^{λ'}]` and `|w| < 2^{λ - τ}`.
If `‖X / 2^λ‖ > 2^{-τ}`, then
`(s_{λ'}(X + W) : ℤ) - s_{λ'}(X) = (s_λ(X + W) : ℤ) - s_λ(X)`. -/
theorem truncation_T {τ lam lam' : ℕ} (_hτ : 1 ≤ τ) (hτl : τ < lam) (hll' : lam < lam')
    {X : ℕ} {W w : ℤ} (hmod : W ≡ w [ZMOD ((2 ^ lam' : ℕ) : ℤ)])
    (hw : |w| < ((2 ^ (lam - τ) : ℕ) : ℤ))
    (hX : (2 : ℝ) ^ (-(τ : ℤ)) < dnorm ((X : ℝ) / (2 : ℝ) ^ lam)) :
    (sMod lam' ((X : ℤ) + W) : ℤ) - (sMod lam' (X : ℤ) : ℤ) =
      (sMod lam ((X : ℤ) + W) : ℤ) - (sMod lam (X : ℤ) : ℤ) := by
  set P : ℕ := 2 ^ lam
  set P' : ℕ := 2 ^ lam'
  have hPpos : 0 < P := by positivity
  have hP'pos : 0 < P' := by positivity
  have hPdvd : P ∣ P' := pow_dvd_pow 2 hll'.le
  set qX : ℕ := X / P
  set Y₀ : ℕ := X % P
  set Y₁ : ℕ := (X % P') / P
  have hXdiv : X = qX * P + Y₀ := by
    have := Nat.div_add_mod X P
    rw [mul_comm] at this
    exact this.symm
  have hXmodP' : X % P' = Y₁ * P + Y₀ := by
    have h1 := Nat.div_add_mod (X % P') P
    have h2 : (X % P') % P = X % P := Nat.mod_mod_of_dvd X hPdvd
    rw [h2, mul_comm] at h1
    exact h1.symm
  have hpow_eq : ((2 ^ (lam - τ) : ℕ) : ℝ) / (2 : ℝ) ^ lam = (2 : ℝ) ^ (-(τ : ℤ)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, _root_.zpow_neg, zpow_natCast]
    have h1 : (2 : ℝ) ^ lam = (2 : ℝ) ^ (lam - τ) * (2 : ℝ) ^ τ := by
      rw [← pow_add, Nat.sub_add_cancel hτl.le]
    rw [h1]; field_simp
  have hY₀_lo : 2 ^ (lam - τ) < Y₀ := by
    by_contra hle
    push Not at hle
    have hdn : dnorm ((X : ℝ) / (2 : ℝ) ^ lam) ≤ (Y₀ : ℝ) / (2 : ℝ) ^ lam := by
      have h1 := dnorm_le_int ((X : ℝ) / (2 : ℝ) ^ lam) (qX : ℤ)
      have hdiv : (X : ℝ) = (qX : ℝ) * (2 : ℝ) ^ lam + (Y₀ : ℝ) := by exact_mod_cast hXdiv
      have hsub : (X : ℝ) / (2 : ℝ) ^ lam - (qX : ℝ) = (Y₀ : ℝ) / (2 : ℝ) ^ lam := by
        have h2l : (2 : ℝ) ^ lam ≠ 0 := by positivity
        rw [hdiv]; field_simp; ring
      have hsub' : |(X : ℝ) / (2 : ℝ) ^ lam - ((qX : ℤ) : ℝ)| = (Y₀ : ℝ) / (2 : ℝ) ^ lam := by
        rw [Int.cast_natCast, hsub, abs_of_nonneg (by positivity)]
      linarith
    have hleR : (Y₀ : ℝ) / (2 : ℝ) ^ lam ≤ (2 : ℝ) ^ (-(τ : ℤ)) := by
      rw [← hpow_eq]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (by positivity)
    linarith
  have hY₀_hi : Y₀ < P - 2 ^ (lam - τ) := by
    by_contra hge
    push Not at hge
    have hY₀_lt : Y₀ < P := Nat.mod_lt X hPpos
    have hdn : dnorm ((X : ℝ) / (2 : ℝ) ^ lam) ≤ ((P - Y₀ : ℕ) : ℝ) / (2 : ℝ) ^ lam := by
      have h1 := dnorm_le_int ((X : ℝ) / (2 : ℝ) ^ lam) ((qX + 1 : ℕ) : ℤ)
      have hdiv : (X : ℝ) = (qX : ℝ) * (2 : ℝ) ^ lam + (Y₀ : ℝ) := by exact_mod_cast hXdiv
      have hsub : (X : ℝ) / (2 : ℝ) ^ lam - ((qX + 1 : ℕ) : ℝ) =
          -(((P - Y₀ : ℕ) : ℝ) / (2 : ℝ) ^ lam) := by
        rw [hdiv, Nat.cast_sub hY₀_lt.le]
        have hPeq : (P : ℝ) = (2 : ℝ) ^ lam := by simp [P]
        rw [hPeq]; push_cast
        have : (2 : ℝ) ^ lam ≠ 0 := by positivity
        field_simp; ring
      have hsub' : |(X : ℝ) / (2 : ℝ) ^ lam - (((qX + 1 : ℕ) : ℤ) : ℝ)| =
          ((P - Y₀ : ℕ) : ℝ) / (2 : ℝ) ^ lam := by
        rw [Int.cast_natCast, hsub, abs_neg, abs_of_nonneg (by positivity)]
      linarith
    have hleR : ((P - Y₀ : ℕ) : ℝ) / (2 : ℝ) ^ lam ≤ (2 : ℝ) ^ (-(τ : ℤ)) := by
      rw [← hpow_eq]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : P - Y₀ ≤ 2 ^ (lam - τ)))
        (by positivity)
    linarith
  have hsum_pos : 0 < (Y₀ : ℤ) + w := by
    have := abs_lt.1 hw; omega
  have hsum_lt : (Y₀ : ℤ) + w < (P : ℤ) := by
    have := abs_lt.1 hw; omega
  set Z₀ : ℕ := ((Y₀ : ℤ) + w).toNat
  have hZ₀_eq : (Z₀ : ℤ) = (Y₀ : ℤ) + w := Int.toNat_of_nonneg hsum_pos.le
  have hZ₀_lt : Z₀ < P := by omega
  have hY₀_lt : Y₀ < P := Nat.mod_lt X hPpos
  have hs_lam'_X : sMod lam' (X : ℤ) = s Y₁ + s Y₀ := by
    simp only [sMod]
    have h1 : ((X : ℤ) % (P' : ℤ)).toNat = X % P' := by
      rw [← Int.natCast_emod, Int.toNat_natCast]
    rw [h1, hXmodP', add_comm, mul_comm Y₁ P]
    rw [s_add_two_pow_mul hY₀_lt, add_comm]
  have hs_lam_X : sMod lam (X : ℤ) = s Y₀ := by
    simp only [sMod]
    have h1 : ((X : ℤ) % (P : ℤ)).toNat = Y₀ := by
      rw [← Int.natCast_emod, Int.toNat_natCast]
    rw [h1]
  have hmod_P : W ≡ w [ZMOD (P : ℤ)] :=
    Int.ModEq.of_dvd (Int.ofNat_dvd.2 hPdvd) hmod
  have hs_lam_XW : sMod lam ((X : ℤ) + W) = s Z₀ := by
    simp only [sMod]
    have h1 : ((X : ℤ) + W) % (P : ℤ) = (Z₀ : ℤ) := by
      have h2 : (X : ℤ) + W ≡ (Y₀ : ℤ) + w [ZMOD (P : ℤ)] := by
        have hXmod : (X : ℤ) ≡ (Y₀ : ℤ) [ZMOD (P : ℤ)] := by
          rw [Int.ModEq, ← Int.natCast_emod, ← Int.natCast_emod, Nat.mod_mod]
        exact hXmod.add hmod_P
      rw [Int.ModEq] at h2
      rw [h2, ← hZ₀_eq, Int.emod_eq_of_lt (Int.natCast_nonneg Z₀) (by exact_mod_cast hZ₀_lt)]
    rw [h1, Int.toNat_natCast]
  have hs_lam'_XW : sMod lam' ((X : ℤ) + W) = s Y₁ + s Z₀ := by
    simp only [sMod]
    have hY₁Z₀_lt : Y₁ * P + Z₀ < P' := by
      have hP'eq : P' = (P' / P) * P := (Nat.div_mul_cancel hPdvd).symm
      have hlt : X % P' < P * (P' / P) := by
        have := Nat.mod_lt X hP'pos
        linarith [mul_comm (P' / P) P]
      have hY₁_lt : Y₁ < P' / P := Nat.div_lt_of_lt_mul hlt
      have : (Y₁ + 1) * P ≤ (P' / P) * P := Nat.mul_le_mul_right P hY₁_lt
      nlinarith
    have h1 : ((X : ℤ) + W) % (P' : ℤ) = ((Y₁ * P + Z₀ : ℕ) : ℤ) := by
      have h2 : (X : ℤ) + W ≡ ((Y₁ * P + Z₀ : ℕ) : ℤ) [ZMOD (P' : ℤ)] := by
        have hXmod : (X : ℤ) ≡ ((X % P' : ℕ) : ℤ) [ZMOD (P' : ℤ)] := by
          rw [Int.ModEq, ← Int.natCast_emod, ← Int.natCast_emod, Nat.mod_mod]
        have h3 := hXmod.add hmod
        rw [hXmodP'] at h3
        simpa [hZ₀_eq, add_assoc] using h3
      rw [Int.ModEq] at h2
      rw [h2, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hY₁Z₀_lt)]
    rw [h1, Int.toNat_natCast, add_comm, mul_comm Y₁ P, s_add_two_pow_mul hZ₀_lt, add_comm]
  rw [hs_lam'_XW, hs_lam'_X, hs_lam_XW, hs_lam_X]
  push_cast; ring

/-! ## 6. Lemma `lem:gem3a2-pairing` (§7.4): Carry-free block shift & cosine contraction -/

/-- The core carry-free block shift identity of Lemma `lem:gem3a2-pairing` (§7.4):
for `2^r > m₀`, `a₁ = 2^r - m₀`, `a₂ = 2^{r+1} - m₀`, and `0 ≤ ℓ ≤ m₀`,
`s(a₂ + ℓ) - s(a₁ + ℓ)` equals `1` for `ℓ < m₀` and `0` for `ℓ = m₀`. -/
theorem pairing_digit_diff {m₀ r ℓ : ℕ} (hr : m₀ < 2 ^ r) (hℓ : ℓ ≤ m₀) :
    (s (2 ^ (r + 1) - m₀ + ℓ) : ℤ) - (s (2 ^ r - m₀ + ℓ) : ℤ) =
      if ℓ < m₀ then 1 else 0 := by
  by_cases hlt : ℓ < m₀
  · simp only [hlt, ↓reduceIte]
    have hlt1 : 2 ^ r - m₀ + ℓ < 2 ^ r := by omega
    have h2 : 2 ^ (r + 1) - m₀ + ℓ = (2 ^ r - m₀ + ℓ) + 2 ^ r * 1 := by
      rw [pow_succ]; omega
    rw [h2, s_add_two_pow_mul hlt1, s_one]
    push_cast; ring
  · have heq : ℓ = m₀ := by omega
    rw [heq]
    simp only [lt_self_iff_false, ↓reduceIte]
    have h1 : 2 ^ r - m₀ + m₀ = 2 ^ r := by omega
    have h2 : 2 ^ (r + 1) - m₀ + m₀ = 2 ^ (r + 1) := by
      have : m₀ ≤ 2 ^ (r + 1) := by rw [pow_succ]; omega
      omega
    rw [h1, h2]
    have hs_pow : ∀ k, s (2 ^ k) = 1 := fun k => by
      induction k with
      | zero => simp [s_one]
      | succ k ih => rw [pow_succ', s_two_mul, ih]
    rw [hs_pow, hs_pow, sub_self]

/-- Alternating binomial sum identity in Lemma `lem:gem3a2-pairing`:
`∑_{0 ≤ ℓ ≤ m₀} (-1)^ℓ C(m₀, ℓ) (s(a₂ + ℓ) - s(a₁ + ℓ)) = (-1)^{m₀ + 1}` for `m₀ ≥ 1`, `2^r > m₀`. -/
theorem pairing_alt_sum {m₀ r : ℕ} (hm₀ : 1 ≤ m₀) (hr : m₀ < 2 ^ r) :
    ∑ ℓ ∈ range (m₀ + 1),
      ((-1 : ℤ) ^ ℓ) * (m₀.choose ℓ : ℤ) *
        ((s (2 ^ (r + 1) - m₀ + ℓ) : ℤ) - (s (2 ^ r - m₀ + ℓ) : ℤ)) =
      (-1 : ℤ) ^ (m₀ + 1) := by
  have hrew : ∀ ℓ ∈ range (m₀ + 1),
      ((-1 : ℤ) ^ ℓ) * (m₀.choose ℓ : ℤ) *
        ((s (2 ^ (r + 1) - m₀ + ℓ) : ℤ) - (s (2 ^ r - m₀ + ℓ) : ℤ)) =
      if ℓ < m₀ then ((-1 : ℤ) ^ ℓ) * (m₀.choose ℓ : ℤ) else 0 := by
    intro ℓ hℓ
    rw [Finset.mem_range] at hℓ
    rw [pairing_digit_diff hr (by omega)]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hrew, Finset.sum_range_succ]
  simp only [lt_self_iff_false, ↓reduceIte, add_zero]
  have hlt : ∀ ℓ ∈ range m₀,
      (if ℓ < m₀ then ((-1 : ℤ) ^ ℓ) * (m₀.choose ℓ : ℤ) else 0) =
      ((-1 : ℤ) ^ ℓ) * (m₀.choose ℓ : ℤ) := by
    intro ℓ hℓ; rw [Finset.mem_range] at hℓ; simp [hℓ]
  rw [Finset.sum_congr rfl hlt]
  have hbin : ∑ ℓ ∈ range (m₀ + 1), ((-1 : ℤ) ^ ℓ) * (m₀.choose ℓ : ℤ) = 0 := by
    have := Int.alternating_sum_range_choose_of_ne (by omega : m₀ ≠ 0)
    simpa [mul_comm] using this
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one] at hbin
  rw [pow_succ]
  linarith

/-- Cosine contraction inequality used at the end of Lemma `lem:gem3a2-pairing`:
`1 - |cos(π β)| ≥ 2 ‖β‖²`, hence `1 - 2^{1-B}(1 - |cos(π β)|) ≤ 1 - 2^{-2r} ‖β‖²` for `B = 2r + 2`. -/
theorem pairing_cos_contraction (β : ℝ) (r : ℕ) :
    1 - (2 : ℝ) ^ (-(2 * (r : ℤ) + 1)) * (1 - |Real.cos (Real.pi * β)|) ≤
      1 - (2 : ℝ) ^ (-(2 * (r : ℤ))) * dnorm β ^ 2 := by
  have hcos : 2 * dnorm β ^ 2 ≤ 1 - |Real.cos (Real.pi * β)| := by
    set u := dnorm β
    have hu0 : 0 ≤ u := dnorm_nonneg β
    have hu_half : u ≤ 1 / 2 := by
      simp only [u, dnorm]
      exact abs_sub_round β
    have hcos_eq : |Real.cos (Real.pi * β)| = Real.cos (Real.pi * u) := by
      have hshift : β = (round β : ℝ) + (β - round β) := by ring
      rw [hshift, mul_add, Real.cos_add]
      have hsin : Real.sin (Real.pi * (round β : ℝ)) = 0 := by
        rw [mul_comm]; exact Real.sin_int_mul_pi (round β)
      have hcos_int : |Real.cos (Real.pi * (round β : ℝ))| = 1 := by
        rw [mul_comm, Real.cos_int_mul_pi]
        rcases Int.even_or_odd (round β) with ⟨k, hk⟩ | ⟨k, hk⟩
        · rw [hk, ← two_mul, _root_.zpow_mul]; norm_num
        · rw [hk, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), _root_.zpow_mul]; norm_num
      rw [hsin, zero_mul, sub_zero, abs_mul, hcos_int, one_mul]
      have harg : Real.cos (Real.pi * (β - round β)) = Real.cos (Real.pi * u) := by
        simp only [u, dnorm]
        rcases le_total 0 (β - round β) with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]
      rw [harg, abs_of_nonneg]
      exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    rw [hcos_eq]
    have hsin_ge : u ≤ Real.sin (Real.pi * u / 2) := by
      have hx0 : 0 ≤ Real.pi * u / 2 := by nlinarith [Real.pi_pos]
      have hx1 : Real.pi * u / 2 ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
      have hjordan := Real.mul_le_sin hx0 hx1
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have heq : 2 / Real.pi * (Real.pi * u / 2) = u := by field_simp
      linarith
    have hhalf_angle : 1 - Real.cos (Real.pi * u) = 2 * Real.sin (Real.pi * u / 2) ^ 2 := by
      have := Real.cos_two_mul (Real.pi * u / 2)
      have h2 : 2 * (Real.pi * u / 2) = Real.pi * u := by ring
      rw [h2] at this
      have hsc := Real.sin_sq_add_cos_sq (Real.pi * u / 2)
      nlinarith
    rw [hhalf_angle]
    nlinarith
  have hpow : (2 : ℝ) ^ (-(2 * (r : ℤ) + 1)) * 2 = (2 : ℝ) ^ (-(2 * (r : ℤ))) := by
    rw [show -(2 * (r : ℤ) + 1) = -(2 * (r : ℤ)) + (-1) by ring, zpow_add₀ (by norm_num)]
    norm_num; ring
  have hpos : 0 ≤ (2 : ℝ) ^ (-(2 * (r : ℤ) + 1)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hcos hpos]

end DigitSums.D2Level

#print axioms DigitSums.D2Level.prop_R_T
#print axioms DigitSums.D2Level.prop_R_F
#print axioms DigitSums.D2Level.lem_e6c_gauge_a
#print axioms DigitSums.D2Level.lem_e6c_gauge_b
#print axioms DigitSums.D2Level.lem_e6c_lookahead
#print axioms DigitSums.D2Level.lem_gem3a2_vdc
#print axioms DigitSums.D2Level.truncation_T
#print axioms DigitSums.D2Level.pairing_alt_sum
#print axioms DigitSums.D2Level.pairing_cos_contraction
