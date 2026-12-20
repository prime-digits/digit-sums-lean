import DigitSums.H4.IntUniform
import DigitSums.H4.IntervalAll
import DigitSums.H4P.HL.UR.CubeBox.MultiCorner

/-!
# G3 (App. G plan): the difference basis with a finite corner family (`d ≥ 3`, single sums)

Written check: `notes/duet/lean-E-1219/G3-CORNERS.md`.

Two layers.

**Top layer (PROVED here, no open input besides `MCIntU`).** The corner-family INT bound on
radix shells `MCIntU b d γ D q` (savings `c` and offset exponent `η` before `P`; uniformly in a
shell multiplier `1 ≤ m < b`, injective offsets `ρ` with `|ρ| ≤ X^η`, conjugation pattern `ε` and
twists of degree `≤ D`) gives `MCSingle` for every `P` of degree `d`, with `u₀, c, η` before `P`:
* `mcRange_of_mcInt`: shells (`H4.glbound_of_shells` pattern) — every `[N, 2N]`;
* `mcSingle_of_range`: the dilate `k ≤ X^{u₀}` removed by additive characters
  (`H4.single_of_bound` pattern); the corners `k(x + ω·s)` become `n + kω·s`;
* `mcSingle_of_mcInt`, and `mcSingle_of_claims` (with the middle layer).

**Middle layer.** The corner-family INT model on top of `H4.Int.Ctx` and the three INT-level claims
`SamplingMC`, `HighMC`, `LowMC` (closed `Prop`s, `RegimeU`/`ForPU` form, savings before `P`);
`mcIntU_of_claims` (PROVED, the `H4.IntU.integers_uniform_of_claims` pattern).
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner

/-! ## The corner-family summand and the target -/

/-- `e(R(x)) ∏_ω conj^{ε ω} e(γ s_b(P(m x + ρ ω)))`. -/
noncomputable def famF (b : ℕ) (P : ℤ[X]) (γ : ℝ) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ)
    (ε : (Fin q → Bool) → ℕ) (R : ℝ[X]) (x : ℕ) : ℂ :=
  e (R.eval (x : ℝ)) *
    ∏ ω : Fin q → Bool, conjPow (ε ω) (e (γ * (sb b (P.eval ((m : ℤ) * x + ρ ω)) : ℝ)))

/-- **The corner-family INT bound on radix shells** (savings `c` and offset exponent `η` chosen
before `P`): the target of the middle layer, the input of the top layer. -/
def MCIntU (b d : ℕ) (γ : ℝ) (D q : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧ ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
    ∃ C : ℝ, ∃ ν₀ : ℕ, ∀ ν : ℕ, ν₀ ≤ ν → ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
    ∀ R : ℝ[X], R.natDegree ≤ D → ∀ m : ℕ, 1 ≤ m → m < b →
    ∀ ρ : (Fin q → Bool) → ℤ, Function.Injective ρ →
    (∀ ω, ((|ρ ω| : ℤ) : ℝ) ≤ ((b : ℝ) ^ ν) ^ η) → ∀ ε : (Fin q → Bool) → ℕ,
      ‖∑ x ∈ Ico a a', famF b P γ m ρ ε R x‖ ≤ C * ((b : ℝ) ^ ν) ^ (1 - c)

/-- the corner-family bound on every `[N, 2N]` (one polynomial, multiplier `1`). -/
def MCRange (b : ℕ) (P : ℤ[X]) (γ : ℝ) (D q : ℕ) (c η : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ A A' : ℕ, N ≤ A → A' ≤ 2 * N →
    ∀ R : ℝ[X], R.natDegree ≤ D → ∀ ρ : (Fin q → Bool) → ℤ, Function.Injective ρ →
    (∀ ω, ((|ρ ω| : ℤ) : ℝ) ≤ (N : ℝ) ^ η) → ∀ ε : (Fin q → Bool) → ℕ,
      ‖∑ n ∈ Ico A A', famF b P γ 1 ρ ε R n‖ ≤ C * (N : ℝ) ^ (1 - c)

/-! ## Shells -/

lemma famF_shell (b : ℕ) (P : ℤ[X]) (γ : ℝ) {q : ℕ} (ρ : (Fin q → Bool) → ℤ)
    (ε : (Fin q → Bool) → ℕ) (R : ℝ[X]) (m r x : ℕ) :
    famF b P γ 1 ρ ε R (m * x + r) =
      famF b P γ m (fun ω => (r : ℤ) + ρ ω) ε (R.comp (Polynomial.C (m : ℝ) * X + Polynomial.C (r : ℝ))) x := by
  have h1 : (R.comp (Polynomial.C (m : ℝ) * X + Polynomial.C (r : ℝ))).eval (x : ℝ)
      = R.eval (((m * x + r : ℕ) : ℕ) : ℝ) := by
    rw [eval_comp]; simp
  have h2 : ∀ ω, ((1 : ℕ) : ℤ) * (((m * x + r : ℕ) : ℕ) : ℤ) + ρ ω
      = (m : ℤ) * (x : ℤ) + ((r : ℤ) + ρ ω) := by
    intro ω; push_cast; ring
  unfold famF
  rw [h1]
  simp only [h2]

lemma comp_lin_deg (R : ℝ[X]) (D : ℕ) (hR : R.natDegree ≤ D) (m r : ℝ) :
    (R.comp (Polynomial.C m * X + Polynomial.C r)).natDegree ≤ D := by
  refine (natDegree_comp_le).trans ?_
  have : (Polynomial.C m * X + Polynomial.C r).natDegree ≤ 1 := natDegree_linear_le
  calc R.natDegree * (Polynomial.C m * X + Polynomial.C r).natDegree ≤ R.natDegree * 1 := Nat.mul_le_mul_left _ this
    _ ≤ D := by omega

/-- `X^s → ∞` along `X = b^ν`. -/
lemma tend_pow (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 < s) (K : ℝ) :
    ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → K ≤ ((b : ℝ) ^ ν) ^ s := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have ht : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ s) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hs).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  exact Filter.eventually_atTop.1 (ht.eventually_ge_atTop K)

/-- **Shells**: `MCIntU` gives the corner-family bound on every `[N, 2N]`, with saving
`min c 1` and offset exponent `η/4` (both before `P`). -/
theorem mcRange_of_mcInt (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (γ : ℝ) (D q : ℕ)
    (h : MCIntU b d γ D q) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧ ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
      MCRange b P γ D q c η := by
  obtain ⟨c, hc, η, hη, hP⟩ := h
  refine ⟨min c 1, lt_min hc one_pos, η / 4, by positivity, ?_⟩
  intro P hPd hlead
  obtain ⟨C₀, ν₀, hint⟩ := hP P hPd hlead
  set C : ℝ := max C₀ 0 with hCdef
  have hC0 : 0 ≤ C := le_max_right _ _
  set c' : ℝ := min c 1 with hc'
  have hc'0 : 0 < c' := lt_min hc one_pos
  have hc'1 : c' ≤ 1 := min_le_right _ _
  have hcc' : c' ≤ c := min_le_left _ _
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hb0 : (0 : ℝ) < b := by linarith
  -- the offset threshold
  obtain ⟨ν₁, hν₁⟩ := tend_pow b hb (η / 2) (by positivity) ((b : ℝ) + 1)
  -- one block `[m b^ν, (m+1) b^ν)`, all residues
  have hblock : ∀ ν : ℕ, max ν₀ ν₁ ≤ ν → ∀ R : ℝ[X], R.natDegree ≤ D →
      ∀ ρ : (Fin q → Bool) → ℤ, Function.Injective ρ →
      (∀ ω, ((|ρ ω| : ℤ) : ℝ) + b ≤ ((b : ℝ) ^ ν) ^ η) → ∀ ε : (Fin q → Bool) → ℕ,
      ∀ m : ℕ, 1 ≤ m → m ≤ b - 1 → ∀ a a' : ℕ, m * b ^ ν ≤ a → a' ≤ (m + 1) * b ^ ν →
        ‖∑ n ∈ Ico a a', famF b P γ 1 ρ ε R n‖ ≤ (b : ℝ) * C * ((b : ℝ) ^ ν) ^ (1 - c) := by
    intro ν hν R hR ρ hρ hρb ε m hm1 hm2 a a' ha ha'
    have hν0 : ν₀ ≤ ν := le_trans (le_max_left _ _) hν
    have hbν : 1 ≤ b ^ ν := Nat.one_le_pow _ _ (by omega)
    rw [H4.IV.sum_residues _ _ m hm1]
    refine (norm_sum_le _ _).trans ?_
    have hr : ∀ r ∈ range m, ‖∑ n ∈ (Ico a a').filter (fun n => n % m = r),
          famF b P γ 1 ρ ε R n‖ ≤ C * ((b : ℝ) ^ ν) ^ (1 - c) := by
      intro r hr
      rw [mem_range] at hr
      have hra : r ≤ a := by nlinarith
      rw [H4.IV.prog_reindex _ m r a a' hm1 hr hra]
      simp only [famF_shell]
      have hA : b ^ ν ≤ H4.PA.cdiv (a - r) m := by
        by_contra hcon
        push Not at hcon
        have h1 := (H4.PA.le_cdiv_iff hm1).1 (show H4.PA.cdiv (a - r) m ≤ b ^ ν - 1 by omega)
        have : m * (b ^ ν - 1) + m = m * b ^ ν := by
          rw [Nat.mul_sub, mul_one]
          have : m ≤ m * b ^ ν := Nat.le_mul_of_pos_right _ hbν
          omega
        omega
      have hA' : H4.PA.cdiv (a' - r) m ≤ 2 * b ^ ν := by
        rw [H4.PA.le_cdiv_iff hm1]
        have : (m + 1) * b ^ ν ≤ m * (2 * b ^ ν) := by nlinarith
        omega
      have hρ' : Function.Injective (fun ω => (r : ℤ) + ρ ω) := fun ω ω' h =>
        hρ (by simpa using h)
      have hρb' : ∀ ω, ((|(r : ℤ) + ρ ω| : ℤ) : ℝ) ≤ ((b : ℝ) ^ ν) ^ η := by
        intro ω
        have h1 : |(r : ℤ) + ρ ω| ≤ (r : ℤ) + |ρ ω| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ r)]
        have h2 : ((|(r : ℤ) + ρ ω| : ℤ) : ℝ) ≤ (r : ℝ) + ((|ρ ω| : ℤ) : ℝ) := by
          exact_mod_cast h1
        have h3 : (r : ℝ) ≤ b := by exact_mod_cast (by omega : r ≤ b)
        linarith [hρb ω]
      have key := hint ν hν0 (H4.PA.cdiv (a - r) m) (H4.PA.cdiv (a' - r) m) hA hA'
        (R.comp (Polynomial.C (m : ℝ) * X + Polynomial.C (r : ℝ))) (comp_lin_deg R D hR _ _) m hm1 (by omega)
        (fun ω => (r : ℤ) + ρ ω) hρ' hρb' ε
      exact key.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    refine (sum_le_sum hr).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    have : (m : ℝ) ≤ b := by exact_mod_cast (by omega : m ≤ b)
    have h0 : 0 ≤ C * ((b : ℝ) ^ ν) ^ (1 - c) := by positivity
    nlinarith
  -- one decade `[b^ν, b^{ν+1})`
  have hdec : ∀ ν : ℕ, max ν₀ ν₁ ≤ ν → ∀ R : ℝ[X], R.natDegree ≤ D →
      ∀ ρ : (Fin q → Bool) → ℤ, Function.Injective ρ →
      (∀ ω, ((|ρ ω| : ℤ) : ℝ) + b ≤ ((b : ℝ) ^ ν) ^ η) → ∀ ε : (Fin q → Bool) → ℕ,
      ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ b ^ (ν + 1) →
        ‖∑ n ∈ Ico a a', famF b P γ 1 ρ ε R n‖
          ≤ (b : ℝ) * ((b : ℝ) * C * ((b : ℝ) ^ ν) ^ (1 - c)) := by
    intro ν hν R hR ρ hρ hρb ε a a' ha ha'
    have hE : 0 ≤ (b : ℝ) * C * ((b : ℝ) ^ ν) ^ (1 - c) := by positivity
    have hb1 : 1 ≤ b - 1 := by omega
    have := H4.IV.split_blocks _ (b ^ ν) (b - 1) _ hE
      (hblock ν hν R hR ρ hρ hρb ε) (b - 1) hb1 le_rfl a a' ha
      (by rw [show b - 1 + 1 = b by omega, ← pow_succ']; exact ha')
    refine this.trans ?_
    have : ((b - 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast (by omega : b - 1 ≤ b)
    exact mul_le_mul_of_nonneg_right this hE
  refine ⟨2 * (b : ℝ) ^ 3 * C, by positivity, b ^ (max ν₀ ν₁ + 1), ?_⟩
  intro N hN A A' hA hA' R hR ρ hρ hρN ε
  have hN0 : N ≠ 0 := by
    have : 0 < b ^ (max ν₀ ν₁ + 1) := by positivity
    omega
  set μ := Nat.log b N with hμ
  have hlo : b ^ μ ≤ N := Nat.pow_log_le_self b hN0
  have hhi : N < b ^ (μ + 1) := Nat.lt_pow_succ_log_self (by omega) N
  have hμ0 : max ν₀ ν₁ + 1 ≤ μ := Nat.le_log_of_pow_le (by omega) hN
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNc : 0 ≤ (N : ℝ) ^ (1 - c') := by positivity
  -- offsets: `|ρ| + b ≤ (b^μ)^η`
  have hoff : ∀ ν, μ ≤ ν → ∀ ω, ((|ρ ω| : ℤ) : ℝ) + b ≤ ((b : ℝ) ^ ν) ^ η := by
    intro ν hν ω
    have hZ1 : (1 : ℝ) ≤ (b : ℝ) ^ μ := one_le_pow₀ hbR
    have hNμ : (N : ℝ) ≤ ((b : ℝ) ^ μ) ^ (2 : ℝ) := by
      have : N ≤ b ^ (2 * μ) := by
        have : b ^ (μ + 1) ≤ b ^ (2 * μ) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [Real.rpow_two, ← pow_mul, mul_comm]; exact_mod_cast this
    have h1 : (N : ℝ) ^ (η / 4) ≤ ((b : ℝ) ^ μ) ^ (η / 2) := by
      calc (N : ℝ) ^ (η / 4) ≤ (((b : ℝ) ^ μ) ^ (2 : ℝ)) ^ (η / 4) :=
            Real.rpow_le_rpow (by positivity) hNμ (by positivity)
        _ = ((b : ℝ) ^ μ) ^ (η / 2) := by rw [← Real.rpow_mul (by positivity)]; ring_nf
    have hZ := hν₁ μ (by omega)
    have hsq : ((b : ℝ) ^ μ) ^ η = ((b : ℝ) ^ μ) ^ (η / 2) * ((b : ℝ) ^ μ) ^ (η / 2) := by
      rw [← Real.rpow_add (by positivity)]; ring_nf
    have hmono : ((b : ℝ) ^ μ) ^ η ≤ ((b : ℝ) ^ ν) ^ η := by
      apply Real.rpow_le_rpow (by positivity) _ hη.le
      exact pow_le_pow_right₀ hbR hν
    have hW : 0 ≤ ((b : ℝ) ^ μ) ^ (η / 2) := by positivity
    nlinarith [hρN ω]
  have hpow1 : ((b : ℝ) ^ μ) ^ (1 - c) ≤ (N : ℝ) ^ (1 - c') := by
    have h1 : (1 : ℝ) ≤ (b : ℝ) ^ μ := one_le_pow₀ hbR
    calc ((b : ℝ) ^ μ) ^ (1 - c) ≤ ((b : ℝ) ^ μ) ^ (1 - c') :=
          Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      _ ≤ (N : ℝ) ^ (1 - c') :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hlo) (by linarith)
  have hpow2 : ((b : ℝ) ^ (μ + 1)) ^ (1 - c) ≤ (b : ℝ) * (N : ℝ) ^ (1 - c') := by
    have h1 : (1 : ℝ) ≤ (b : ℝ) ^ (μ + 1) := one_le_pow₀ hbR
    have hbN : (b : ℝ) ^ (μ + 1) ≤ (b : ℝ) * N := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hlo) (by positivity)
    calc ((b : ℝ) ^ (μ + 1)) ^ (1 - c) ≤ ((b : ℝ) ^ (μ + 1)) ^ (1 - c') :=
          Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      _ ≤ ((b : ℝ) * N) ^ (1 - c') := Real.rpow_le_rpow (by positivity) hbN (by linarith)
      _ = (b : ℝ) ^ (1 - c') * (N : ℝ) ^ (1 - c') := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ (b : ℝ) * (N : ℝ) ^ (1 - c') := by
          apply mul_le_mul_of_nonneg_right _ hNc
          calc (b : ℝ) ^ (1 - c') ≤ (b : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hbR (by linarith)
            _ = b := Real.rpow_one _
  have hsum := H4.IV.two_ranges (famF b P γ 1 ρ ε R)
    (b ^ μ) (b ^ (μ + 1)) (b ^ (μ + 2)) _ _ (by positivity) (by positivity)
    (fun a a' h h' => hdec μ (by omega) R hR ρ hρ (hoff μ le_rfl) ε a a' h h')
    (fun a a' h h' => hdec (μ + 1) (by omega) R hR ρ hρ (hoff (μ + 1) (by omega)) ε a a' h h')
    A A' (by omega)
    (by
      have : 2 * N ≤ b ^ (μ + 2) := by
        rw [pow_succ]; have : 2 * N < 2 * b ^ (μ + 1) := by omega
        nlinarith
      omega)
  refine hsum.trans ?_
  have e1 : (b : ℝ) * ((b : ℝ) * C * ((b : ℝ) ^ μ) ^ (1 - c))
      ≤ (b : ℝ) ^ 3 * C * (N : ℝ) ^ (1 - c') := by
    have : (b : ℝ) * ((b : ℝ) * C * ((b : ℝ) ^ μ) ^ (1 - c))
        = (b : ℝ) ^ 2 * C * ((b : ℝ) ^ μ) ^ (1 - c) := by ring
    rw [this]
    have hb2 : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 3 := pow_le_pow_right₀ hbR (by norm_num)
    have := mul_le_mul hb2 (le_refl C) hC0 (by positivity)
    calc (b : ℝ) ^ 2 * C * ((b : ℝ) ^ μ) ^ (1 - c) ≤ (b : ℝ) ^ 2 * C * (N : ℝ) ^ (1 - c') :=
          mul_le_mul_of_nonneg_left hpow1 (by positivity)
      _ ≤ (b : ℝ) ^ 3 * C * (N : ℝ) ^ (1 - c') := mul_le_mul_of_nonneg_right this hNc
  have e2 : (b : ℝ) * ((b : ℝ) * C * ((b : ℝ) ^ (μ + 1)) ^ (1 - c))
      ≤ (b : ℝ) ^ 3 * C * (N : ℝ) ^ (1 - c') := by
    calc (b : ℝ) * ((b : ℝ) * C * ((b : ℝ) ^ (μ + 1)) ^ (1 - c))
        ≤ (b : ℝ) * ((b : ℝ) * C * ((b : ℝ) * (N : ℝ) ^ (1 - c'))) := by gcongr
      _ = (b : ℝ) ^ 3 * C * (N : ℝ) ^ (1 - c') := by ring
  linarith

/-! ## The dilate, by additive characters -/

lemma e_eq_spec (t : ℝ) : e t = H4.Spec.e t := by
  unfold e H4.Spec.e; push_cast; ring_nf

lemma cornerOff_abs_le {q : ℕ} (s : Fin q → ℤ) (ω : Fin q → Bool) (B : ℝ)
    (hs : ∀ j, ((|s j| : ℤ) : ℝ) ≤ B) : ((|cornerOff s ω| : ℤ) : ℝ) ≤ q * B := by
  unfold cornerOff
  have h1 : |∑ j : Fin q, (if ω j then s j else 0)| ≤ ∑ j : Fin q, |s j| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    split_ifs <;> simp
  have h2 : ((|∑ j : Fin q, (if ω j then s j else 0)| : ℤ) : ℝ) ≤ ∑ j : Fin q, ((|s j| : ℤ) : ℝ) := by
    exact_mod_cast h1
  refine h2.trans ?_
  calc ∑ j : Fin q, ((|s j| : ℤ) : ℝ) ≤ ∑ _j : Fin q, B := Finset.sum_le_sum fun j _ => hs j
    _ = q * B := by simp

/-- the signed corner sum as a sum over the base `x = a + y`. -/
lemma cornerSum_eq (b : ℕ) (P : ℤ[X]) (γ : ℝ) (k : ℕ) {q : ℕ} (a Y : ℕ) (s : Fin q → ℤ) :
    cornerSum (digF b P γ k) a s (shiftLow s) ((Y : ℤ) - shiftHigh s) =
      ∑ x ∈ Ico ((a : ℤ) + shiftLow s).toNat ((a : ℤ) + Y - shiftHigh s).toNat,
        ∏ ω : Fin q → Bool, conjPow (cubeWeight ω)
          (e (γ * (sb b (P.eval ((k : ℤ) * (x : ℤ) + k * cornerOff s ω)) : ℝ))) := by
  have h0 := shiftLow_nonneg s
  unfold cornerSum
  apply Finset.sum_nbij' (fun y => ((a : ℤ) + y).toNat) (fun x => (x : ℤ) - a)
  · intro y hy
    simp only [Finset.mem_Ico] at hy ⊢
    omega
  · intro x hx
    simp only [Finset.mem_Ico] at hx ⊢
    omega
  · intro y hy
    simp only [Finset.mem_Ico] at hy
    omega
  · intro x hx
    simp only [Finset.mem_Ico] at hx
    omega
  · intro y hy
    simp only [Finset.mem_Ico] at hy
    refine Finset.prod_congr rfl fun ω _ => ?_
    have hb : -shiftLow s ≤ cornerOff s ω := (shift_bounds s ω).1
    have e1 : (((y + cornerOff s ω).toNat : ℕ) : ℤ) = y + cornerOff s ω :=
      Int.toNat_of_nonneg (by omega)
    have e2 : ((((a : ℤ) + y).toNat : ℕ) : ℤ) = a + y := Int.toNat_of_nonneg (by omega)
    unfold digF
    have e3 : (((k * (a + (y + cornerOff s ω).toNat) : ℕ) : ℕ) : ℤ)
        = (k : ℤ) * ((((a : ℤ) + y).toNat : ℕ) : ℤ) + k * cornerOff s ω := by
      push_cast; rw [e1, e2]; ring
    rw [e3]

lemma dil_sum (F : ℕ → ℂ) (k A A' : ℕ) (hk : 1 ≤ k) :
    ∑ x ∈ Ico A A', F (k * x) = ∑ n ∈ (Ico (k * A) (k * A')).filter (fun n => k ∣ n), F n := by
  apply Finset.sum_nbij' (fun x => k * x) (fun n => n / k)
  · intro x hx
    simp only [Finset.mem_Ico] at hx
    simp only [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨Nat.mul_le_mul_left _ hx.1, Nat.mul_lt_mul_of_pos_left hx.2 (by omega)⟩,
      dvd_mul_right _ _⟩
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn
    simp only [Finset.mem_Ico]
    obtain ⟨⟨h1, h2⟩, ⟨q, rfl⟩⟩ := hn
    rw [Nat.mul_div_cancel_left _ (by omega)]
    exact ⟨Nat.le_of_mul_le_mul_left h1 (by omega), Nat.lt_of_mul_lt_mul_left h2⟩
  · intro x _; rw [Nat.mul_div_cancel_left _ (by omega)]
  · intro n hn
    simp only [Finset.mem_filter] at hn
    exact Nat.mul_div_cancel' hn.2
  · intro x _; rfl

lemma char_sum (G : ℕ → ℂ) (k : ℕ) (hk : 1 ≤ k) (S : Finset ℕ) :
    ∑ n ∈ S.filter (fun n => k ∣ n), G n
      = (1 / (k : ℂ)) * ∑ j ∈ range k, ∑ n ∈ S, H4.Spec.e ((j : ℝ) * (n : ℝ) / k) * G n := by
  rw [Finset.sum_filter, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  have hind := H4.indicator_modEq_eq_sum k hk (n : ℤ) 0
  have hiff : ((n : ℤ) ≡ 0 [ZMOD (k : ℤ)]) ↔ k ∣ n := by
    rw [Int.modEq_zero_iff_dvd]; exact Int.natCast_dvd_natCast
  have h1 : (if k ∣ n then G n else 0)
      = (if (n : ℤ) ≡ 0 [ZMOD (k : ℤ)] then (1 : ℂ) else 0) * G n := by
    by_cases hk' : k ∣ n <;> simp [hk', hiff]
  rw [h1, hind, mul_assoc, Finset.sum_mul]
  congr 1

/-- **The dilate**: the corner-family bound on every `[N, 2N]` (twists of degree `≤ 1`) gives
`MCSingle` with `u₀ = min (c'/2) (η/4)`, saving `c'/2`, offset exponent `η/4`, `c' = min c 1`. -/
theorem mcSingle_of_range (b : ℕ) (P : ℤ[X]) (γ : ℝ) (q : ℕ) (c η : ℝ) (hc : 0 < c)
    (hη : 0 < η) (h : MCRange b P γ 1 q c η) :
    MCSingle b P γ q (min (min c 1 / 2) (η / 4)) (min c 1 / 2) (η / 4) := by
  obtain ⟨C₁, hC₁, N₀, hB⟩ := h
  set c' : ℝ := min c 1 with hc'
  have hc'0 : 0 < c' := lt_min hc one_pos
  have hc'1 : c' ≤ 1 := min_le_right _ _
  have hcc' : c' ≤ c := min_le_left _ _
  set u₀ : ℝ := min (c' / 2) (η / 4) with hu₀
  have hu₀c : u₀ ≤ c' / 2 := min_le_left _ _
  have hu₀η : u₀ ≤ η / 4 := min_le_right _ _
  refine ⟨C₁, max N₀ (max 1 ⌈(q : ℝ) ^ (2 / η)⌉₊), ?_⟩
  intro X hX k hk1 hkX a Y haX haY s hs hsj
  have hX1 : 1 ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX)
  have hXN : N₀ ≤ X := le_trans (le_max_left _ _) hX
  have hXq : (q : ℝ) ^ (2 / η) ≤ X := by
    have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX)
    exact (Nat.le_ceil _).trans (by exact_mod_cast this)
  have hXR : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hX0 : (0 : ℝ) < X := by linarith
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk0 : (0 : ℝ) < k := by linarith
  have hqX : (q : ℝ) ≤ (X : ℝ) ^ (η / 2) := by
    calc (q : ℝ) = ((q : ℝ) ^ (2 / η)) ^ (η / 2) := by
          rw [← Real.rpow_mul (by positivity)]
          rw [show 2 / η * (η / 2) = 1 by field_simp]; simp
      _ ≤ (X : ℝ) ^ (η / 2) := Real.rpow_le_rpow (by positivity) hXq (by positivity)
  rw [cornerSum_eq]
  set A := ((a : ℤ) + shiftLow s).toNat with hA
  set A' := ((a : ℤ) + Y - shiftHigh s).toNat with hA'
  have h0 := shiftLow_nonneg s
  have h1 := shiftHigh_nonneg s
  have hXA : X ≤ A := by omega
  have hA'X : A' ≤ 2 * X := by omega
  set G : ℕ → ℂ := fun n => ∏ ω : Fin q → Bool, conjPow (cubeWeight ω)
      (e (γ * (sb b (P.eval ((n : ℤ) + k * cornerOff s ω)) : ℝ))) with hG
  have s1 : ∑ x ∈ Ico A A', ∏ ω : Fin q → Bool, conjPow (cubeWeight ω)
      (e (γ * (sb b (P.eval ((k : ℤ) * (x : ℤ) + k * cornerOff s ω)) : ℝ)))
      = ∑ x ∈ Ico A A', G (k * x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hG]; push_cast; rfl
  rw [s1, dil_sum G k A A' hk1, char_sum G k hk1]
  set ρ : (Fin q → Bool) → ℤ := fun ω => (k : ℤ) * cornerOff s ω with hρ
  set Rj : ℕ → ℝ[X] := fun j => Polynomial.C ((j : ℝ) / k) * Polynomial.X with hRj
  have hterm : ∀ j n : ℕ, H4.Spec.e ((j : ℝ) * (n : ℝ) / k) * G n
      = famF b P γ 1 ρ (fun ω => cubeWeight ω) (Rj j) n := by
    intro j n
    have hR : (Rj j).eval (n : ℝ) = (j : ℝ) * n / k := by
      simp only [hRj, eval_mul, eval_C, eval_X]; ring
    have h1 : ∀ ω, (n : ℤ) + k * cornerOff s ω = ((1 : ℕ) : ℤ) * (n : ℤ) + ρ ω := by
      intro ω; rw [hρ]; push_cast; ring
    have hGn : G n = ∏ ω : Fin q → Bool, conjPow (cubeWeight ω)
        (e (γ * (sb b (P.eval (((1 : ℕ) : ℤ) * (n : ℤ) + ρ ω)) : ℝ))) := by
      rw [hG]
      dsimp only
      refine Finset.prod_congr rfl fun ω _ => ?_
      rw [h1 ω]
    unfold famF
    rw [hR, e_eq_spec ((j : ℝ) * n / k), hGn]
  simp only [hterm]
  -- the bound for each character
  have hρinj : Function.Injective ρ := by
    intro ω ω' hω
    have hk0' : (k : ℤ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    exact hs (mul_left_cancel₀ hk0' hω)
  have hkX1 : (1 : ℝ) ≤ ((k * X : ℕ) : ℝ) := by push_cast; nlinarith
  have hρb : ∀ ω, ((|ρ ω| : ℤ) : ℝ) ≤ ((k * X : ℕ) : ℝ) ^ η := by
    intro ω
    have hoff := cornerOff_abs_le s ω _ hsj
    have e1 : ((|ρ ω| : ℤ) : ℝ) = (k : ℝ) * ((|cornerOff s ω| : ℤ) : ℝ) := by
      simp only [hρ, abs_mul]; push_cast
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ k)]
    have hku : (k : ℝ) ≤ (X : ℝ) ^ (η / 4) :=
      hkX.trans (Real.rpow_le_rpow_of_exponent_le hXR hu₀η)
    rw [e1]
    calc (k : ℝ) * ((|cornerOff s ω| : ℤ) : ℝ) ≤ (X : ℝ) ^ (η / 4) * ((q : ℝ) * (X : ℝ) ^ (η / 4)) :=
          mul_le_mul hku hoff (by positivity) (by positivity)
      _ ≤ (X : ℝ) ^ (η / 4) * ((X : ℝ) ^ (η / 2) * (X : ℝ) ^ (η / 4)) := by gcongr
      _ = (X : ℝ) ^ η := by
          rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]; ring_nf
      _ ≤ ((k * X : ℕ) : ℝ) ^ η := by
          apply Real.rpow_le_rpow (by positivity) _ hη.le
          push_cast; nlinarith
  have hRjd : ∀ j, (Rj j).natDegree ≤ 1 := fun j =>
    (natDegree_C_mul_le _ _).trans natDegree_X_le
  have hbound : ∀ j ∈ range k, ‖∑ n ∈ Ico (k * A) (k * A'),
      famF b P γ 1 ρ (fun ω => cubeWeight ω) (Rj j) n‖ ≤ C₁ * ((k * X : ℕ) : ℝ) ^ (1 - c) := by
    intro j _
    exact hB (k * X) (le_trans hXN (Nat.le_mul_of_pos_left _ (by omega))) (k * A) (k * A')
      (Nat.mul_le_mul_left _ hXA) (by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ hA'X)
      (Rj j) (hRjd j) ρ hρinj hρb _
  calc ‖(1 / (k : ℂ)) * ∑ j ∈ range k, ∑ n ∈ Ico (k * A) (k * A'),
          famF b P γ 1 ρ (fun ω => cubeWeight ω) (Rj j) n‖
      ≤ (1 / (k : ℝ)) * ∑ j ∈ range k, C₁ * ((k * X : ℕ) : ℝ) ^ (1 - c) := by
        rw [norm_mul]
        have : ‖(1 / (k : ℂ))‖ = 1 / (k : ℝ) := by simp
        rw [this]
        exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum hbound))
          (by positivity)
    _ = C₁ * ((k * X : ℕ) : ℝ) ^ (1 - c) := by
        rw [sum_const, card_range, nsmul_eq_mul]; field_simp
    _ ≤ C₁ * (X : ℝ) ^ (1 - c' / 2) := by
        apply mul_le_mul_of_nonneg_left _ hC₁
        have h1 : ((k * X : ℕ) : ℝ) ^ (1 - c) ≤ ((k * X : ℕ) : ℝ) ^ (1 - c') :=
          Real.rpow_le_rpow_of_exponent_le hkX1 (by linarith)
        refine h1.trans ?_
        rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
        have hkX' : (k : ℝ) ≤ (X : ℝ) ^ (c' / 2) :=
          hkX.trans (Real.rpow_le_rpow_of_exponent_le hXR hu₀c)
        have h2 : (k : ℝ) ^ (1 - c') ≤ (X : ℝ) ^ (c' / 2) := by
          calc (k : ℝ) ^ (1 - c') ≤ ((X : ℝ) ^ (c' / 2)) ^ (1 - c') :=
                Real.rpow_le_rpow (by positivity) hkX' (by linarith)
            _ = (X : ℝ) ^ (c' / 2 * (1 - c')) := by rw [← Real.rpow_mul (by positivity)]
            _ ≤ (X : ℝ) ^ (c' / 2) :=
                Real.rpow_le_rpow_of_exponent_le hXR (by nlinarith)
        calc (k : ℝ) ^ (1 - c') * (X : ℝ) ^ (1 - c') ≤ (X : ℝ) ^ (c' / 2) * (X : ℝ) ^ (1 - c') :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = (X : ℝ) ^ (c' / 2 + (1 - c')) := by rw [← Real.rpow_add (by positivity)]
          _ = (X : ℝ) ^ (1 - c' / 2) := by ring_nf

/-- **Top layer**: the corner-family INT bound on radix shells gives `MCSingle` for every `P` of
degree `d` with positive leading coefficient, with `u₀`, the saving and the offset exponent
chosen before `P`. -/
theorem mcSingle_of_mcInt (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (γ : ℝ) (q : ℕ)
    (h : MCIntU b d γ 1 q) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → MCSingle b P γ q u₀ c η := by
  obtain ⟨c, hc, η, hη, hR⟩ := mcRange_of_mcInt b hb d γ 1 q h
  refine ⟨min (min c 1 / 2) (η / 4), lt_min (by positivity) (by positivity),
    min c 1 / 2, by positivity, η / 4, by positivity, fun P hPd hlead => ?_⟩
  exact mcSingle_of_range b P γ q c η hc hη (hR P hPd hlead)

/-! ## Middle layer: the corner-family INT model (on top of `H4.Int.Ctx`) -/

section model

open H4.Int H4.IntU
open scoped Classical

/-- admissible families at scale `ν`: shell multiplier `1 ≤ m < b`, injective offsets
`|ρ| ≤ X^η`. -/
def FamOK (b ν : ℕ) (η : ℝ) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ) : Prop :=
  1 ≤ m ∧ m < b ∧ Function.Injective ρ ∧ ∀ ω, ((|ρ ω| : ℤ) : ℝ) ≤ ((b : ℝ) ^ ν) ^ η

/-- the distinguished label (the corner `ω = 0` of the cube). -/
def lab0 (q : ℕ) : Fin q → Bool := fun _ => false

/-- a differencing schedule whose steps also carry a label (INT's formal corners become
(path, label)). -/
structure MSched (H N q : ℕ) where
  s : Sched H N
  lab : Fin N → (Fin q → Bool)

namespace MC

variable (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ)

/-- **`S⁺`**: `(r, j, j', D)` with `(r, j, D)` a slot (2) and `j ≤ j'`, `r + j' ≤ d`
(G3-CORNERS §4; `j' = j` is INT's slot set). -/
noncomputable def slotsP : Finset (ℕ × ℕ × ℕ × ℤ) :=
  ((ct.slots ×ˢ Finset.range (ct.d + 1)).filter
      (fun p => p.1.2.1 ≤ p.2 ∧ p.1.1 + p.2 ≤ ct.d)).image
    (fun p => (p.1.1, p.1.2.1, p.2, p.1.2.2))

/-- active: `0 < D < (d - r - j' + rμ)ν`. -/
noncomputable def activeP : Finset (ℕ × ℕ × ℕ × ℤ) :=
  (slotsP ct).filter fun τ =>
    0 < τ.2.2.2 ∧ (τ.2.2.2 : ℝ) < ((ct.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu ct.d) * ct.ν

/-- `φ⁺ = M^r m^{r+j} P_{r+j'}(m x + ρ₀) / b^D`. -/
noncomputable def phiP (τ : ℕ × ℕ × ℕ × ℤ) (x : ℤ) (M : ℕ) : ℝ :=
  (M : ℝ) ^ τ.1 * (m : ℝ) ^ (τ.1 + τ.2.1) *
    (((hasseDeriv (τ.1 + τ.2.2.1) ct.P).eval ((m : ℤ) * x + ρ (lab0 q)) : ℤ) : ℝ) /
      (ct.b : ℝ) ^ τ.2.2.2

/-- `σ_{r j'} = X^{-10(r+j')Δ}`. -/
noncomputable def sigP (τ : ℕ × ℕ × ℕ × ℤ) : ℝ := ct.Xr ^ (-(10 * ((τ.1 : ℝ) + τ.2.2.1) * ct.Δ))

/-- the `S⁺` weight (`w = 1`) and its widened form (`w = 4`). -/
noncomputable def WP (w : ℝ) (x : ℤ) (M : ℕ) : ℝ :=
  ∏ τ ∈ activeP ct, H4.ptent (w * sigP ct τ) (phiP ct m ρ τ x M)

noncomputable def WextP (w : ℝ) (x : ℤ) (M : ℕ) : ℝ :=
  if 0 ≤ x ∧ x < 4 * (ct.Xn : ℤ) then WP ct m ρ w x M else 0

/-- zero modes: the grouped coefficient `Σ n m^{-(j'-j)} b^{-D}` vanishes for every `(r, j')`. -/
def zeroModeP (n : activeP ct → ℤ) : Prop :=
  ∀ r j' : ℕ, (∑ τ : activeP ct, if τ.1.1 = r ∧ τ.1.2.2.1 = j' then
      (n τ : ℝ) * (m : ℝ) ^ (-((τ.1.2.2.1 : ℤ) - τ.1.2.1)) * (ct.b : ℝ) ^ (-τ.1.2.2.2) else 0) = 0

noncomputable def ZP (w : ℝ) : ℝ :=
  ∑' n : activeP ct → ℤ, if zeroModeP ct m n then
    ∏ τ : activeP ct, H4.ptentCoeff (w * sigP ct τ.1) (n τ) else 0

/-- the joint law of `(x, M)`: density `W⁺/Z⁺` against uniform `x ∈ [0, 4X)`, uniform `M`. -/
noncomputable def jwP (x : ℤ) (M : ℕ) : ℝ :=
  WextP ct m ρ 1 x M / ZP ct m 1 / (4 * (ct.Xn : ℝ) * ct.Mset.card)

/-- the sampling model (INT §6 ¶2) with the corner-family summand. -/
noncomputable def modelMC (ε : (Fin q → Bool) → ℕ) (γ : ℝ) (Rp : ℝ[X]) (a a' : ℕ) : ℝ :=
  ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
    jwP ct m ρ x M * (if (a : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ x ∧ (x : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ a'
      then 1 else 0) *
      ‖((∏ h : Fin ct.H, (ct.R h : ℂ)) * ct.Y)⁻¹ *
        ∑ u ∈ ct.ubox, ∑ y ∈ Finset.range ct.Y,
          famF ct.b ct.P γ m ρ ε Rp (ct.pos x M u y).toNat‖

/-- the INT context of the label `ω`: polynomial `P(m x + ρ ω)`, same bands. -/
noncomputable def labCtx (ω : Fin q → Bool) : Ctx :=
  ⟨ct.b, ct.P.comp (Polynomial.C (m : ℤ) * Polynomial.X + Polynomial.C (ρ ω)), ct.pr, ct.ν, ct.bd⟩

/-- the sampling law: `(x, M)` from `W⁺/Z⁺`, `u` uniform, two draws (8) per step, computed for
the step's label at its formal corner. -/
noncomputable def lawWP {N : ℕ} (ms : MSched ct.H N q) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ)
    (t t' : Fin N → ℕ) : ℝ :=
  jwP ct m ρ x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) *
    ∏ i, ((labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
            (ct.cornerPos ms.s x M u t t' i) (t i) *
          (labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
            (ct.cornerPos ms.s x M u t t' i) (t' i))

/-- low part of the family summand at `z`: digits below `2A` of every label, twist once. -/
noncomputable def flowFam (ε : (Fin q → Bool) → ℕ) (γ : ℝ) (Rp : ℝ[X]) (z : ℤ) : ℂ :=
  e (Rp.eval (z : ℝ)) * ∏ ι : Fin q → Bool, conjPow (ε ι)
    (e (γ * (sb ct.b (ct.P.eval ((m : ℤ) * z + ρ ι) % (ct.b : ℤ) ^ (2 * ct.A)) : ℝ)))

/-- absolute `y`-mean of the product over terminal corners (paths) of the family low part. -/
noncomputable def tmeanP {N : ℕ} (ms : MSched ct.H N q) (ε : (Fin q → Bool) → ℕ) (γ : ℝ)
    (Rp : ℝ[X]) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) : ℝ :=
  ‖((ct.Y : ℂ))⁻¹ * ∑ y ∈ Finset.range ct.Y,
      ∏ ω : Fin N → Bool, H4.cpow ω (flowFam ct m ρ ε γ Rp (ct.zc ms.s x M u t t' ω + (ct.Q : ℤ) * y))‖

noncomputable def termP {N : ℕ} (ms : MSched ct.H N q) (ε : (Fin q → Bool) → ℕ) (γ : ℝ)
    (Rp : ℝ[X]) : ℝ :=
  ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s,
    ∑ t' ∈ ct.tbox ms.s, lawWP ct m ρ ms x M u t t' * tmeanP ct m ρ ms ε γ Rp x M u t t'

noncomputable def lawMassP {N : ℕ} (ms : MSched ct.H N q) : ℝ :=
  ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s,
    ∑ t' ∈ ct.tbox ms.s, lawWP ct m ρ ms x M u t t'

/-- tests (9) over the corners `(path ω, label ι)`; distinguished `(0, lab0)`; the mixed test is
excluded only for the distinguished corner with `l/U + n/V = 0` (the same-path, other-label case
is the NEW test of G3-CORNERS §7). -/
def pass9P {N : ℕ} (ms : MSched ct.H N q) (ℓ : ℝ) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ)
    (t t' : Fin N → ℕ) : Prop :=
  let a : (Fin N → Bool) → (Fin q → Bool) → ℝ := fun ω ι =>
    (((derivative (labCtx ct m ρ ι).P).eval (ct.zc ms.s x M u t t' ω) : ℤ) : ℝ)
  let U : ℝ := (ct.b : ℝ) ^ ct.B
  let V0 : ℝ := (ct.b : ℝ) ^ ct.v0 ℓ
  let Lc : ℤ := (ct.L ℓ : ℤ) ^ 100
  let Yq : ℝ := (ct.Y : ℝ) ^ (-(1 / 4 : ℝ))
  ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ Lc → 1 ≤ |n| → |n| ≤ Lc →
    ∀ v ∈ ct.endpts ℓ, ∀ ω : Fin N → Bool, ∀ ι : Fin q → Bool,
      Yq ≤ H4.dist1 (n * a ω ι / (ct.b : ℝ) ^ v) ∧
      Yq ≤ H4.dist1 (l * V0 * a (fun _ => false) (lab0 q) / U) ∧
      (((ω = fun _ => false) ∧ ι = lab0 q) ∧ (l : ℝ) / U + n / (ct.b : ℝ) ^ v = 0 ∨
        Yq ≤ H4.dist1 (l * a (fun _ => false) (lab0 q) / U + n * a ω ι / (ct.b : ℝ) ^ v))

noncomputable def failMassP {N : ℕ} (ms : MSched ct.H N q) (ℓ : ℝ) : ℝ :=
  ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s,
    ∑ t' ∈ ct.tbox ms.s, if pass9P ct m ρ ms ℓ x M u t t' then 0 else lawWP ct m ρ ms x M u t t'

end MC

/-! ### The INT-level claims for the corner family (closed `Prop`s, savings before `P`) -/

/-- INT §6 ¶2 for the family (sum → model). OPEN. -/
def SamplingMC (b d : ℕ) (γ : ℝ) (D q : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧ ForPU b d pr (fun P cts =>
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
      ∀ Rp : ℝ[X], Rp.natDegree ≤ D → ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
      ∀ ε : (Fin q → Bool) → ℕ,
        ‖∑ x ∈ Ico a a', famF b P γ m ρ ε Rp x‖
          ≤ 4 * (b : ℝ) ^ ν * MC.modelMC (cts ν) m ρ ε γ Rp a a' + C * ((b : ℝ) ^ ν) ^ (1 - c)))

/-- INT §6 for the family (high bands deleted; schedule over path × label). OPEN. -/
def HighMC (b d : ℕ) (γ : ℝ) (D q : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ p : ℕ, 1 ≤ p ∧ ∃ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν → ∀ Rp : ℝ[X], Rp.natDegree ≤ D →
      ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ → ∀ ε : (Fin q → Bool) → ℕ,
        ∃ N ≤ Nmax, ∃ ms : MSched (cts ν).H N q, (cts ν).SchedOK ms.s ∧
          (MC.modelMC (cts ν) m ρ ε γ Rp a a') ^ p
            ≤ C * MC.termP (cts ν) m ρ ms ε γ Rp + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- INT §7–§8 for the family (the terminal quantity is power-small). OPEN. -/
def LowMC (b d : ℕ) (γ : ℝ) (D q : ℕ) : Prop :=
  RegimeU d (fun pr => ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ Rp : ℝ[X], Rp.natDegree ≤ D → ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
      ∀ ε : (Fin q → Bool) → ℕ, ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q,
        (cts ν).SchedOK ms.s → MC.termP (cts ν) m ρ ms ε γ Rp ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

lemma famOK_mono {b ν : ℕ} (hb : 1 ≤ b) {η η' : ℝ} (h : η' ≤ η) {q : ℕ} {m : ℕ}
    {ρ : (Fin q → Bool) → ℤ} (hf : FamOK b ν η' m ρ) : FamOK b ν η m ρ := by
  obtain ⟨h1, h2, h3, h4⟩ := hf
  have hX : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ (by exact_mod_cast hb)
  exact ⟨h1, h2, h3, fun ω => (h4 ω).trans (Real.rpow_le_rpow_of_exponent_le hX h)⟩

/-- **Middle-layer assembly** (the `integers_uniform_of_claims` pattern): the three family claims
give `MCIntU`. Everything else it uses is proved in `IntAll` (Haight, separation, `C_P`, bands,
`final_bound`). -/
theorem mcIntU_of_claims (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ) (D q : ℕ)
    (hS : SamplingMC b d γ D q) (hH : HighMC b d γ D q) (hL : LowMC b d γ D q) :
    MCIntU b d γ D q := by
  obtain ⟨m, E, hE⟩ := claim_haight_exists d (by omega)
  obtain ⟨a0, ha1, ha2, c0, hc0, l', hs⟩ := claim_separation_exists d hd m E hE
  obtain ⟨pr, ⟨⟨c1, hc1, ηS, hηS, FS⟩, ⟨p, hp, Nmax, c2, hc2, ηH, hηH, FH⟩, FL⟩, hm, hEE, ha0, hk⟩ :=
    regimeU_pick (regimeU_and hS (regimeU_and hH hL)) m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨c3, hc3, ηL, hηL, FL'⟩ := FL Nmax
  have hc' : 0 < min c2 c3 := lt_min hc2 hc3
  set η := min ηS (min ηH ηL) with hηdef
  have hη : 0 < η := lt_min hηS (lt_min hηH hηL)
  refine ⟨min c1 (min c2 c3 / p), lt_min hc1 (div_pos hc' (by exact_mod_cast hp)), η, hη, ?_⟩
  intro P hPd hlead
  obtain ⟨CP, hCP⟩ := claim_CP_exists b hb P
  have hd' : 3 ≤ P.natDegree := hPd ▸ hd
  have hE' : HaightOK P.natDegree (withCP pr CP).m (withCP pr CP).E := by
    show HaightOK P.natDegree pr.m pr.E
    rw [hm, hEE, hPd]; exact hE
  have ha1' : lam P.natDegree ≤ (withCP pr CP).a0 := by
    show lam P.natDegree ≤ pr.a0
    rw [ha0, hPd]; exact ha1
  have ha2' : (withCP pr CP).a0 ≤ 2 * lam P.natDegree := by
    show pr.a0 ≤ 2 * lam P.natDegree
    rw [ha0, hPd]; exact ha2
  obtain ⟨ν1, bands, hbands⟩ := claim_bands_exist b hb P hd' (withCP pr CP) hE' ha1' ha2' hk
  obtain ⟨C1, hC1, ν01, hS'⟩ := FS P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C2, hC2, ν02, hH'⟩ := FH P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C3, hC3, ν03, hL'⟩ := FL' P hPd hlead CP hCP ν1 bands hbands
  refine ⟨4 * (C2 * C3 + C2) ^ ((p : ℝ)⁻¹) + C1, max ν01 (max ν02 ν03), ?_⟩
  intro ν hν a a' ha ha' R hR mm hm1 hm2 ρ hρ hρb ε
  have hν1 : ν01 ≤ ν := le_trans (le_max_left _ _) hν
  have hν2 : ν02 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν3 : ν03 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  have hX : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hF : FamOK b ν η mm ρ := ⟨hm1, hm2, hρ, hρb⟩
  have hFS : FamOK b ν ηS mm ρ := famOK_mono (by omega) (min_le_left _ _) hF
  have hFH : FamOK b ν ηH mm ρ :=
    famOK_mono (by omega) ((min_le_right _ _).trans (min_le_left _ _)) hF
  have hFL : FamOK b ν ηL mm ρ :=
    famOK_mono (by omega) ((min_le_right _ _).trans (min_le_right _ _)) hF
  have h1 := hS' ν hν1 a a' ha ha' R hR mm ρ hFS ε
  obtain ⟨N, hN, ms, hms, h2⟩ := hH' ν hν2 a a' ha ha' R hR mm ρ hFH ε
  have h3 := hL' ν hν3 R hR mm ρ hFL ε N hN ms hms
  have h2' : (MC.modelMC (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) mm ρ ε γ R a a') ^ p
      ≤ (C2 * C3 + C2) * ((b : ℝ) ^ ν) ^ (-(min c2 c3)) := by
    have e3 : ((b : ℝ) ^ ν) ^ (-c3) ≤ ((b : ℝ) ^ ν) ^ (-(min c2 c3)) :=
      Real.rpow_le_rpow_of_exponent_le hX (by have := min_le_right c2 c3; linarith)
    have e2 : ((b : ℝ) ^ ν) ^ (-c2) ≤ ((b : ℝ) ^ ν) ^ (-(min c2 c3)) :=
      Real.rpow_le_rpow_of_exponent_le hX (by have := min_le_left c2 c3; linarith)
    have := mul_le_mul_of_nonneg_left h3 hC2
    have := mul_le_mul_of_nonneg_left e3 (mul_nonneg hC2 hC3)
    have := mul_le_mul_of_nonneg_left e2 hC2
    nlinarith
  exact final_bound _ _ _ C1 c1 _ _ p hX hp hC1 (by positivity) h1 h2'

end model

/-- **G3 assembly**: the three corner-family INT claims (with twists of degree `≤ 1`) give
`MCSingle` for every `P` of degree `d ≥ 3`, with `u₀`, the saving and the offset exponent before
`P` (the `d ≥ 3` single part of `PureDigitCubeRestMC`). -/
theorem mcSingle_of_claims (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ) (q : ℕ)
    (hS : SamplingMC b d γ 1 q) (hH : HighMC b d γ 1 q) (hL : LowMC b d γ 1 q) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → MCSingle b P γ q u₀ c η :=
  mcSingle_of_mcInt b hb d γ q (mcIntU_of_claims b hb d hd γ 1 q hS hH hL)

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.mcRange_of_mcInt
#print axioms H4P.HL.UR.DC.IntMC.mcSingle_of_range
#print axioms H4P.HL.UR.DC.IntMC.mcSingle_of_mcInt
#print axioms H4P.HL.UR.DC.IntMC.famOK_mono
#print axioms H4P.HL.UR.DC.IntMC.mcIntU_of_claims
#print axioms H4P.HL.UR.DC.IntMC.mcSingle_of_claims
