import DigitSums.D11Tuples
import DigitSums.D11Section6

/-!
# L038: D12 Proposition `prop:baseg_coupled_sharp` and D11 Corollary `cor:gp_numbers` (base 10)

Papers:
* `notes/round4-2026-11-25/papers-staging/D12-block-functions/block_functions.tex`
  (Section `sec:coupled_baseg`, Proposition `prop:baseg_coupled_sharp`,
  "Sharpness of `gcd(m, 2(g - 1)) = 1`").
* `notes/round4-2026-11-25/papers-staging/D11-level-half/level_half.tex`
  (Section `sec:gp_numbers`, Corollary `cor:gp_numbers`(2), base-10 admissible 154-tuple of
  diameter `8478` with `s_{10}(h) = 18`).

All proofs in this file are completely unconditional (zero paper or literature hypotheses,
zero `sorry`, zero `axiom`, zero `native_decide`).

Main results:
* `sg_add_complement_pow`: for `g ≥ 2` and `1 ≤ n < g^M`,
  `sg g n + sg g (g^M - n) + (g - 1) * baseVal g n = (g - 1) * M + 1`.
* `prop_baseg_coupled_sharp_i`: D12 `prop:baseg_coupled_sharp`(i) (even `g`, `2 ∣ m`), including
  `R_{g,m}(g^M; a₀) ≤ 1`, `= 0` for even `g ≥ 4`, `= 0` for `g = 2` with `M - 1` composite, and
  the explicit families `M = 6k + 4` (even `a₀`) and `M = 6k + 7` (odd `a₀`), `k ≥ 1`.
* `prop_baseg_coupled_sharp_ii`: D12 `prop:baseg_coupled_sharp`(ii) (odd `g`, `2 ∣ m`, odd `a₀`).
* `prop_baseg_coupled_sharp_iii`: D12 `prop:baseg_coupled_sharp`(iii) (odd prime `q ∣ gcd(m, g - 1)`),
  both `R_{g,m}(N; a₀) ≤ 1` and `= 0` under `N ≡ q (mod r₁ r₂ r₃)`.
* `prop_baseg_coupled_sharp_infinitely_many`: concluding sentence of `prop:baseg_coupled_sharp`,
  producing arbitrarily large even `N` with `R_{g,m}(N; a₀) = 0` whenever `gcd(m, 2(g - 1)) > 1`.
* `cor_gp_numbers_base10_cert`: D11 `cor:gp_numbers`(2) base-10 154-tuple certificate, re-exporting
  the kernel-decided `D11Tuples.d11Base10_spec`.
-/

namespace DigitSums
namespace D12CoupledSharp

open DigitSums.D11Tuples (sg IsAdmTuple Admissible d11Base10 d11Base10_spec)
open DigitSums.D11Section6 (InP2)

/-! ## Definitions -/

/-- The count `R_{g,m}(N; a₀) := #{p < N prime : s_g(p) - s_g(N - p) ≡ a₀ (mod m), N - p ∈ P₂}`
from D12 Proposition `prop:baseg_coupled_sharp`. -/
noncomputable def R_coupled (g m N : ℕ) (a₀ : ℤ) : ℕ := by
  classical
  exact ((Finset.range N).filter fun p =>
    p.Prime ∧ ((sg g p : ℤ) - (sg g (N - p) : ℤ)) ≡ a₀ [ZMOD m] ∧ InP2 (N - p)).card

/-- The base-`g` valuation `v_g(n) = max {e ≥ 0 : g^e ∣ n}` for `g ≥ 2`, `n ≥ 1`
(defined recursively; returns `0` for `n = 0` or `g < 2`). -/
def baseVal (g : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if _ : 2 ≤ g then
      if (n + 1) % g = 0 then
        1 + baseVal g ((n + 1) / g)
      else 0
    else 0
termination_by n => n
decreasing_by
  exact Nat.div_lt_self (Nat.succ_pos n) (by omega)

theorem baseVal_eq_zero_of_mod_ne_zero {g n : ℕ} (hg : 2 ≤ g) (hn : n % g ≠ 0) :
    baseVal g n = 0 := by
  cases n with
  | zero => simp [baseVal]
  | succ m =>
    rw [baseVal]
    simp only [hg, ↓reduceDIte, hn, ↓reduceIte]

theorem baseVal_mul_left {g k : ℕ} (hg : 2 ≤ g) (hk : 1 ≤ k) :
    baseVal g (g * k) = 1 + baseVal g k := by
  have hne : g * k ≠ 0 := by nlinarith
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hm1 : m + 1 = g * k := hm.symm
  rw [← hm1, baseVal]
  simp only [hg, ↓reduceDIte, hm1, Nat.mul_mod_right, ↓reduceIte,
    Nat.mul_div_cancel_left _ (by omega : 0 < g)]

/-! ## Elementary digit-sum identities -/

theorem sg_zero (g : ℕ) : sg g 0 = 0 := by
  simp [sg]

/-- Digit-sum step: for `g ≥ 2` and `d < g`, `s_g(d + g * q) = d + s_g(q)`. -/
theorem sg_add_mul {g : ℕ} (hg : 2 ≤ g) {d : ℕ} (hd : d < g) (q : ℕ) :
    sg g (d + g * q) = d + sg g q := by
  rcases Nat.eq_zero_or_pos (d + g * q) with h0 | hpos
  · have hd0 : d = 0 := by omega
    have hq0 : q = 0 := by nlinarith
    subst hd0; subst hq0; simp [sg]
  · unfold sg
    rw [Nat.digits_def' (by omega) hpos, List.sum_cons]
    have hmod : (d + g * q) % g = d := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
    have hdiv : (d + g * q) / g = q := by
      rw [Nat.add_mul_div_left _ _ (by omega : 0 < g), Nat.div_eq_of_lt hd, zero_add]
    rw [hmod, hdiv]

/-- `s_g(n) ≡ n (mod g - 1)` for every `g ≥ 2` and `n : ℕ`. -/
theorem sg_modEq_self {g : ℕ} (hg : 2 ≤ g) (n : ℕ) : sg g n ≡ n [MOD (g - 1)] := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [sg_zero]
    · have hdiv : n / g < n := Nat.div_lt_self hpos (by omega)
      have hdecomp : n = n % g + g * (n / g) := (Nat.mod_add_div n g).symm
      have hsg : sg g n = n % g + sg g (n / g) := by
        conv_lhs => rw [hdecomp]
        exact sg_add_mul hg (Nat.mod_lt n (by omega)) (n / g)
      rw [hsg]
      have hg1 : g ≡ 1 [MOD (g - 1)] :=
        ((Nat.modEq_iff_dvd' (by omega : 1 ≤ g)).mpr (dvd_refl _)).symm
      have h1 : g * (n / g) ≡ 1 * (n / g) [MOD (g - 1)] := hg1.mul_right (n / g)
      rw [one_mul] at h1
      have h2 : n % g + sg g (n / g) ≡ n % g + n / g [MOD (g - 1)] :=
        Nat.ModEq.add_left (n % g) (ih (n / g) hdiv)
      have h3 : n % g + n / g ≡ n % g + g * (n / g) [MOD (g - 1)] :=
        Nat.ModEq.add_left (n % g) h1.symm
      rw [← hdecomp] at h3
      exact h2.trans h3

/-- Integer version: `(s_g(n) : ℤ) ≡ (n : ℤ) [ZMOD (g - 1)]`. -/
theorem sg_zmodEq_self {g : ℕ} (hg : 2 ≤ g) (n : ℕ) :
    (sg g n : ℤ) ≡ (n : ℤ) [ZMOD ((g - 1 : ℕ) : ℤ)] :=
  Int.natCast_modEq_iff.mpr (sg_modEq_self hg n)

/-- Complement identity without borrows: `s_g(n) + s_g(g^M - 1 - n) = (g - 1) M` for `n < g^M`. -/
theorem sg_add_complement_sub_one {g : ℕ} (hg : 2 ≤ g) :
    ∀ M n : ℕ, n < g ^ M → sg g n + sg g (g ^ M - 1 - n) = (g - 1) * M
  | 0, n, hn => by
    have hn0 : n = 0 := by simpa using hn
    subst hn0; simp [sg]
  | M + 1, n, hn => by
    have hq_lt : n / g < g ^ M := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      simpa [pow_succ, mul_comm] using hn
    have hr_lt : n % g < g := Nat.mod_lt n (by omega)
    have h1 : n = n % g + g * (n / g) := (Nat.mod_add_div n g).symm
    have h2 : g ^ (M + 1) - 1 - n = (g - 1 - n % g) + g * (g ^ M - 1 - n / g) := by
      have hpow : g ^ (M + 1) = g * g ^ M := by rw [pow_succ, mul_comm]
      have hgm : 1 ≤ g ^ M := Nat.one_le_pow M g (by omega)
      have hmul : g * (g ^ M - 1 - n / g) + g * (n / g) + g = g * g ^ M := by
        have : (g ^ M - 1 - n / g) + (n / g) + 1 = g ^ M := by omega
        calc g * (g ^ M - 1 - n / g) + g * (n / g) + g
            = g * ((g ^ M - 1 - n / g) + (n / g) + 1) := by ring
          _ = g * g ^ M := by rw [this]
      omega
    have hsg1 : sg g n = n % g + sg g (n / g) := by
      conv_lhs => rw [h1]
      exact sg_add_mul hg hr_lt (n / g)
    have hsg2 : sg g (g ^ (M + 1) - 1 - n) = (g - 1 - n % g) + sg g (g ^ M - 1 - n / g) := by
      rw [h2]
      exact sg_add_mul hg (by omega) (g ^ M - 1 - n / g)
    have ih := sg_add_complement_sub_one hg M (n / g) hq_lt
    rw [hsg1, hsg2]
    have hmul : (g - 1) * (M + 1) = (g - 1) + (g - 1) * M := by ring
    omega

/-- Adding `1` to `m` when `m % g < g - 1` increases `s_g(m)` by `1`. -/
theorem sg_succ_of_mod_lt {g m : ℕ} (hg : 2 ≤ g) (hm : m % g < g - 1) :
    sg g (m + 1) = sg g m + 1 := by
  have h1 : m = m % g + g * (m / g) := (Nat.mod_add_div m g).symm
  have h2 : m + 1 = (m % g + 1) + g * (m / g) := by omega
  have hsg1 : sg g m = m % g + sg g (m / g) := by
    conv_lhs => rw [h1]
    exact sg_add_mul hg (by omega) (m / g)
  have hsg2 : sg g (m + 1) = (m % g + 1) + sg g (m / g) := by
    rw [h2]
    exact sg_add_mul hg (by omega) (m / g)
  omega

/-- Displayed identity in the proof of D12 `prop:baseg_coupled_sharp`(i):
for `g ≥ 2` and `1 ≤ n < g^M`,
`s_g(n) + s_g(g^M - n) + (g - 1) * v_g(n) = (g - 1) * M + 1`. -/
theorem sg_add_complement_pow {g : ℕ} (hg : 2 ≤ g) :
    ∀ M n : ℕ, 1 ≤ n → n < g ^ M →
      sg g n + sg g (g ^ M - n) + (g - 1) * baseVal g n = (g - 1) * M + 1
  | 0, n, hn1, hn2 => by simp at hn2; omega
  | M + 1, n, hn1, hn2 => by
    by_cases hdvd : n % g = 0
    · obtain ⟨k, rfl⟩ : ∃ k, n = g * k := ⟨n / g, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdvd)).symm⟩
      have hk1 : 1 ≤ k := by nlinarith
      have hk2 : k < g ^ M := by
        rw [pow_succ'] at hn2
        exact Nat.lt_of_mul_lt_mul_left hn2
      have hbv := baseVal_mul_left hg hk1
      have hsg_gk : sg g (g * k) = sg g k := by
        have := sg_add_mul hg (d := 0) (by omega) k
        simpa using this
      have hsub : g ^ (M + 1) - g * k = g * (g ^ M - k) := by
        rw [pow_succ, mul_comm, Nat.mul_sub]
      have hsg_sub : sg g (g ^ (M + 1) - g * k) = sg g (g ^ M - k) := by
        rw [hsub]
        have := sg_add_mul hg (d := 0) (by omega) (g ^ M - k)
        simpa using this
      have ih := sg_add_complement_pow hg M k hk1 hk2
      rw [hsg_gk, hsg_sub, hbv]
      have hmul1 : (g - 1) * (1 + baseVal g k) = (g - 1) + (g - 1) * baseVal g k := by ring
      have hmul2 : (g - 1) * (M + 1) = (g - 1) + (g - 1) * M := by ring
      omega
    · have hbv := baseVal_eq_zero_of_mod_ne_zero hg hdvd
      have hmod_lt : (g ^ (M + 1) - 1 - n) % g < g - 1 := by
        have hq_lt : n / g < g ^ M := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]
          simpa [pow_succ, mul_comm] using hn2
        have hr_lt : n % g < g := Nat.mod_lt n (by omega)
        have hgm : 1 ≤ g ^ M := Nat.one_le_pow M g (by omega)
        have hpow : g ^ (M + 1) = g * g ^ M := by rw [pow_succ, mul_comm]
        have h2 : g ^ (M + 1) - 1 - n = (g - 1 - n % g) + g * (g ^ M - 1 - n / g) := by
          have := Nat.mod_add_div n g
          have hmul : g * (g ^ M - 1 - n / g) + g * (n / g) + g = g * g ^ M := by
            have hsum : (g ^ M - 1 - n / g) + (n / g) + 1 = g ^ M := by omega
            calc g * (g ^ M - 1 - n / g) + g * (n / g) + g
                = g * ((g ^ M - 1 - n / g) + (n / g) + 1) := by ring
              _ = g * g ^ M := by rw [hsum]
          omega
        rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        omega
      have hsucc : g ^ (M + 1) - n = (g ^ (M + 1) - 1 - n) + 1 := by omega
      rw [hsucc, sg_succ_of_mod_lt hg hmod_lt, hbv, mul_zero, add_zero]
      have hcomp := sg_add_complement_sub_one hg (M + 1) n hn2
      omega

/-- Corollary when `g ∤ n`: `baseVal g n = 0` and `s_g(n) + s_g(g^M - n) = (g - 1)M + 1`. -/
theorem sg_add_complement_pow_of_not_dvd {g M n : ℕ} (hg : 2 ≤ g) (hn1 : 1 ≤ n)
    (hn2 : n < g ^ M) (hndvd : ¬ g ∣ n) :
    sg g n + sg g (g ^ M - n) = (g - 1) * M + 1 := by
  have hmod : n % g ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
  have hbv := baseVal_eq_zero_of_mod_ne_zero hg hmod
  have h := sg_add_complement_pow hg M n hn1 hn2
  rw [hbv, mul_zero, add_zero] at h
  exact h

/-! ## `P₂` exclusion lemmas -/

/-- If `n > 0` is divisible by three distinct primes `r₁, r₂, r₃`, then `n ∉ P₂`. -/
theorem not_inP2_of_three_distinct_primes_dvd {n r₁ r₂ r₃ : ℕ} (hn : 0 < n)
    (hr₁ : r₁.Prime) (hr₂ : r₂.Prime) (hr₃ : r₃.Prime)
    (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃)
    (hdvd : r₁ * r₂ * r₃ ∣ n) : ¬ InP2 n := by
  intro ⟨_, hlen⟩
  have h1 : r₁ ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hr₁, dvd_trans (dvd_trans (dvd_mul_right r₁ r₂) (dvd_mul_right _ r₃)) hdvd, hn.ne'⟩
  have h2 : r₂ ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hr₂, dvd_trans (dvd_trans (dvd_mul_left r₂ r₁) (dvd_mul_right _ r₃)) hdvd, hn.ne'⟩
  have h3 : r₃ ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hr₃, dvd_trans (dvd_mul_left r₃ (r₁ * r₂)) hdvd, hn.ne'⟩
  have hsub : ({r₁, r₂, r₃} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard3 : ({r₁, r₂, r₃} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h23]
    · simp [h12, h13]
  have hle : 3 ≤ n.primeFactors.card := by
    rw [← hcard3]
    exact Finset.card_le_card hsub
  have hcard_le : n.primeFactors.card ≤ n.primeFactorsList.length := by
    rw [Nat.primeFactors]
    exact List.toFinset_card_le n.primeFactorsList
  omega

/-- If `a, b ≥ 2`, then `2 * (a * b) ∉ P₂` (since `Ω(2ab) ≥ 3`). -/
theorem not_inP2_two_mul_mul {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ¬ InP2 (2 * (a * b)) := by
  intro ⟨_, hlen⟩
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
  have hperm1 := Nat.perm_primeFactorsList_mul (by norm_num : (2 : ℕ) ≠ 0) hab0
  have hperm2 := Nat.perm_primeFactorsList_mul ha0 hb0
  have hlen1 : (2 * (a * b)).primeFactorsList.length =
      (2 : ℕ).primeFactorsList.length + (a * b).primeFactorsList.length := by
    rw [hperm1.length_eq, List.length_append]
  have hlen2 : (a * b).primeFactorsList.length =
      a.primeFactorsList.length + b.primeFactorsList.length := by
    rw [hperm2.length_eq, List.length_append]
  have h2 : 1 ≤ (2 : ℕ).primeFactorsList.length := by
    have hne : (2 : ℕ).primeFactorsList ≠ [] := by
      intro h
      have := Nat.prod_primeFactorsList (by norm_num : (2 : ℕ) ≠ 0)
      rw [h, List.prod_nil] at this
      omega
    exact List.length_pos_iff.mpr hne
  have ha_pos : 1 ≤ a.primeFactorsList.length := by
    have hne : a.primeFactorsList ≠ [] := by
      intro h
      have := Nat.prod_primeFactorsList ha0
      rw [h, List.prod_nil] at this
      omega
    exact List.length_pos_iff.mpr hne
  have hb_pos : 1 ≤ b.primeFactorsList.length := by
    have hne : b.primeFactorsList ≠ [] := by
      intro h
      have := Nat.prod_primeFactorsList hb0
      rw [h, List.prod_nil] at this
      omega
    exact List.length_pos_iff.mpr hne
  omega

/-- Divisibility of Mersenne-like numbers: `2^a - 1 ∣ 2^(a * b) - 1`. -/
theorem two_pow_sub_one_dvd {a b : ℕ} : (2 ^ a - 1) ∣ (2 ^ (a * b) - 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, pow_add]
    have h1 : 1 ≤ 2 ^ (a * b) := Nat.one_le_pow _ 2 (by norm_num)
    have h2 : 1 ≤ 2 ^ a := Nat.one_le_pow _ 2 (by norm_num)
    have h12 : 1 ≤ 2 ^ (a * b) * 2 ^ a := Nat.mul_pos h1 h2
    have hident : 2 ^ (a * b) * 2 ^ a - 1 = (2 ^ (a * b) - 1) * 2 ^ a + (2 ^ a - 1) := by
      zify [h1, h2, h12]
      ring
    rw [hident]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_refl _)

/-- If `M - 1 = a * b` with `a, b ≥ 2`, then `2^M - 2 ∉ P₂`. -/
theorem not_inP2_two_pow_sub_two {M a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hM : M - 1 = a * b) :
    ¬ InP2 (2 ^ M - 2) := by
  have hab4 : 4 ≤ a * b := by nlinarith
  have hM1 : 1 ≤ M := by omega
  have hsub : 2 ^ M - 2 = 2 * (2 ^ (M - 1) - 1) := by
    have : 2 ^ M = 2 * 2 ^ (M - 1) := by
      conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ, mul_comm]
    omega
  rw [hsub, hM]
  obtain ⟨q, hq⟩ := two_pow_sub_one_dvd (a := a) (b := b)
  rw [hq]
  have ha2 : 2 ≤ 2 ^ a - 1 := by
    have : 4 ≤ 2 ^ a := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    omega
  have hq2 : 2 ≤ q := by
    have hlt : 2 ^ a - 1 < 2 ^ (a * b) - 1 := by
      have h1 : a < a * b := lt_mul_of_one_lt_right (by omega) (by omega)
      have h2 : 2 ^ a < 2 ^ (a * b) := Nat.pow_lt_pow_right (by norm_num) h1
      have h3 : 1 ≤ 2 ^ a := Nat.one_le_pow _ 2 (by norm_num)
      omega
    nlinarith
  exact not_inP2_two_mul_mul ha2 hq2

/-! ## D12 Proposition `prop:baseg_coupled_sharp` -/

/-- **D12 Proposition `prop:baseg_coupled_sharp`(i)**:
If `2 ∣ m` and `g ≥ 2` is even, then for every `a₀ : ℤ` and every `M ≥ 1` with
`(M : ℤ) ≡ a₀ [ZMOD 2]`, the even integer `N = g^M` satisfies:
1. `R_{g,m}(g^M; a₀) ≤ 1`;
2. `R_{g,m}(g^M; a₀) = 0` whenever `g ≥ 4` is even;
3. when `g = 2`, `R_{2,m}(2^M; a₀) = 0` whenever `M ≥ 4` has `M - 1 = a * b` composite (`a, b ≥ 2`);
4. in particular, for `g = 2` and every `k ≥ 1`, `R_{2,m}(2^(6k+4); a₀) = 0` for even `a₀` and
   `R_{2,m}(2^(6k+7); a₀) = 0` for odd `a₀`. -/
theorem prop_baseg_coupled_sharp_i {g m : ℕ} (hg : 2 ≤ g) (hge : Even g) (hm2 : 2 ∣ m)
    (a₀ : ℤ) {M : ℕ} (hM : 1 ≤ M) (hMa : (M : ℤ) ≡ a₀ [ZMOD 2]) :
    Even (g ^ M) ∧
    R_coupled g m (g ^ M) a₀ ≤ 1 ∧
    (4 ≤ g → R_coupled g m (g ^ M) a₀ = 0) ∧
    (g = 2 → ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → M - 1 = a * b → R_coupled 2 m (2 ^ M) a₀ = 0) := by
  classical
  have hNeven : Even (g ^ M) := hge.pow_of_ne_zero (by omega)
  have hmem_dvd : ∀ p ∈ (Finset.range (g ^ M)).filter (fun p =>
      p.Prime ∧ ((sg g p : ℤ) - (sg g (g ^ M - p) : ℤ)) ≡ a₀ [ZMOD m] ∧ InP2 (g ^ M - p)),
      g ∣ p := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨hlt, hprime, hcong, _⟩ := hp
    by_contra hndvd
    have hsum := sg_add_complement_pow_of_not_dvd hg hprime.one_le hlt hndvd
    have hcong2 : ((sg g p : ℤ) - (sg g (g ^ M - p) : ℤ)) ≡ a₀ [ZMOD 2] :=
      hcong.of_dvd (Int.natCast_dvd_natCast.mpr hm2)
    have hdiff_sum : ((sg g p : ℤ) - (sg g (g ^ M - p) : ℤ)) ≡
        ((sg g p : ℤ) + (sg g (g ^ M - p) : ℤ)) [ZMOD 2] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨(sg g (g ^ M - p) : ℤ), by ring⟩
    have hsum_z : ((sg g p : ℤ) + (sg g (g ^ M - p) : ℤ)) = ((g - 1 : ℕ) : ℤ) * M + 1 := by
      exact_mod_cast hsum
    have hg1_odd : ((g - 1 : ℕ) : ℤ) ≡ 1 [ZMOD 2] := by
      obtain ⟨r, hr⟩ := hge
      rw [Int.modEq_iff_dvd]
      refine ⟨(1 - (r : ℤ)), ?_⟩
      omega
    have hsum_mod : ((sg g p : ℤ) + (sg g (g ^ M - p) : ℤ)) ≡ (M : ℤ) + 1 [ZMOD 2] := by
      rw [hsum_z]
      have := hg1_odd.mul_right (M : ℤ)
      rw [one_mul] at this
      exact this.add_right 1
    have hcontr : (M : ℤ) + 1 ≡ a₀ [ZMOD 2] :=
      hsum_mod.symm.trans (hdiff_sum.symm.trans hcong2)
    have h10 : (1 : ℤ) ≡ 0 [ZMOD 2] := by
      have h := hcontr.trans hMa.symm
      rw [Int.modEq_iff_dvd] at h ⊢
      obtain ⟨k, hk⟩ := h
      exact ⟨k, by linarith⟩
    norm_num [Int.ModEq] at h10
  refine ⟨hNeven, ?_, ?_, ?_⟩
  · unfold R_coupled
    apply Finset.card_le_one.mpr
    intro p hp q hq
    have hgp := hmem_dvd p hp
    have hgq := hmem_dvd q hq
    have hpp := (Finset.mem_filter.mp hp).2.1
    have hqp := (Finset.mem_filter.mp hq).2.1
    have hp_eq : g = p := ((Nat.dvd_prime hpp).mp hgp).resolve_left (by omega)
    have hq_eq : g = q := ((Nat.dvd_prime hqp).mp hgq).resolve_left (by omega)
    omega
  · intro hg4
    unfold R_coupled
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp ⟨hprime, hcong, hp2⟩
    have hgp := hmem_dvd p (Finset.mem_filter.mpr ⟨hp, hprime, hcong, hp2⟩)
    have hp_eq : g = p := ((Nat.dvd_prime hprime).mp hgp).resolve_left (by omega)
    subst hp_eq
    obtain ⟨r, rfl⟩ := hge
    have h2dvd : 2 ∣ (r + r) := ⟨r, by omega⟩
    rcases (Nat.dvd_prime hprime).mp h2dvd with h | h <;> omega
  · rintro rfl a b ha hb hMab
    unfold R_coupled
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp ⟨hprime, hcong, hp2⟩
    have h2p := hmem_dvd p (Finset.mem_filter.mpr ⟨hp, hprime, hcong, hp2⟩)
    have hp_eq : 2 = p := ((Nat.dvd_prime hprime).mp h2p).resolve_left (by norm_num)
    rw [← hp_eq] at hp2
    exact not_inP2_two_pow_sub_two ha hb hMab hp2

/-- Explicit infinite families in D12 `prop:baseg_coupled_sharp`(i) for `g = 2`:
`M = 6k + 4` for even `a₀` and `M = 6k + 7` for odd `a₀` (`k ≥ 1`). -/
theorem prop_baseg_coupled_sharp_i_families {m : ℕ} (hm2 : 2 ∣ m) (a₀ : ℤ) (k : ℕ) (hk : 1 ≤ k) :
    (Even a₀ → R_coupled 2 m (2 ^ (6 * k + 4)) a₀ = 0) ∧
    (Odd a₀ → R_coupled 2 m (2 ^ (6 * k + 7)) a₀ = 0) := by
  constructor
  · intro hae
    have hMa : ((6 * k + 4 : ℕ) : ℤ) ≡ a₀ [ZMOD 2] := by
      obtain ⟨t, rfl⟩ := hae
      rw [Int.modEq_iff_dvd]
      refine ⟨t - (3 * (k : ℤ) + 2), ?_⟩
      push_cast; ring
    exact (prop_baseg_coupled_sharp_i (g := 2) le_rfl ⟨1, rfl⟩ hm2 a₀ (M := 6 * k + 4)
      (by omega) hMa).2.2.2 rfl 3 (2 * k + 1) (by omega) (by omega) (by omega)
  · intro hao
    have hMa : ((6 * k + 7 : ℕ) : ℤ) ≡ a₀ [ZMOD 2] := by
      obtain ⟨t, rfl⟩ := hao
      rw [Int.modEq_iff_dvd]
      refine ⟨t - (3 * (k : ℤ) + 3), ?_⟩
      push_cast; ring
    exact (prop_baseg_coupled_sharp_i (g := 2) le_rfl ⟨1, rfl⟩ hm2 a₀ (M := 6 * k + 7)
      (by omega) hMa).2.2.2 rfl 2 (3 * k + 3) (by omega) (by omega) (by omega)

/-- **D12 Proposition `prop:baseg_coupled_sharp`(ii)**:
If `2 ∣ m` and `g ≥ 2` is odd, then `R_{g,m}(N; a₀) = 0` for every odd `a₀ : ℤ` and every
even integer `N ≥ 2`. -/
theorem prop_baseg_coupled_sharp_ii {g m : ℕ} (hg : 2 ≤ g) (hgo : Odd g) (hm2 : 2 ∣ m)
    {a₀ : ℤ} (hao : Odd a₀) {N : ℕ} (hNe : Even N) :
    R_coupled g m N a₀ = 0 := by
  classical
  unfold R_coupled
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp ⟨_, hcong, _⟩
  have hlt : p < N := Finset.mem_range.mp hp
  have h2dvd : (2 : ℤ) ∣ ((g - 1 : ℕ) : ℤ) := by
    obtain ⟨r, rfl⟩ := hgo
    refine ⟨r, ?_⟩
    omega
  have hp_mod : (sg g p : ℤ) ≡ (p : ℤ) [ZMOD 2] :=
    (sg_zmodEq_self hg p).of_dvd h2dvd
  have hNp_mod : (sg g (N - p) : ℤ) ≡ ((N - p : ℕ) : ℤ) [ZMOD 2] :=
    (sg_zmodEq_self hg (N - p)).of_dvd h2dvd
  have hdiff : ((sg g p : ℤ) - (sg g (N - p) : ℤ)) ≡ (p : ℤ) - ((N - p : ℕ) : ℤ) [ZMOD 2] :=
    hp_mod.sub hNp_mod
  have hcong2 : ((sg g p : ℤ) - (sg g (N - p) : ℤ)) ≡ a₀ [ZMOD 2] :=
    hcong.of_dvd (Int.natCast_dvd_natCast.mpr hm2)
  have h2pN : (p : ℤ) - ((N - p : ℕ) : ℤ) ≡ 0 [ZMOD 2] := by
    obtain ⟨t, rfl⟩ := hNe
    rw [Int.modEq_iff_dvd]
    refine ⟨(t : ℤ) - (p : ℤ), ?_⟩
    omega
  have ha0_even : a₀ ≡ 0 [ZMOD 2] := hcong2.symm.trans (hdiff.trans h2pN)
  obtain ⟨k, rfl⟩ := hao
  rw [Int.modEq_iff_dvd] at ha0_even
  omega

/-- **D12 Proposition `prop:baseg_coupled_sharp`(iii)**:
If an odd prime `q` divides `gcd(m, g - 1)`, then for every `a₀ : ℤ` and every even `N` with
`(N : ℤ) ≡ -a₀ [ZMOD q]`:
1. `R_{g,m}(N; a₀) ≤ 1`;
2. `R_{g,m}(N; a₀) = 0` for every such even `N > q + r₁ * r₂ * r₃` satisfying
   `N ≡ q [MOD r₁ * r₂ * r₃]`, where `r₁, r₂, r₃` are any three distinct odd primes different
   from `q`. -/
theorem prop_baseg_coupled_sharp_iii {g m q : ℕ} (hg : 2 ≤ g) (hq : q.Prime) (hq_odd : Odd q)
    (hq_dvd : q ∣ Nat.gcd m (g - 1)) (a₀ : ℤ) {N : ℕ} (hNq : (N : ℤ) ≡ -a₀ [ZMOD q]) :
    R_coupled g m N a₀ ≤ 1 ∧
    (∀ r₁ r₂ r₃ : ℕ, r₁.Prime → r₂.Prime → r₃.Prime →
      r₁ ≠ r₂ → r₁ ≠ r₃ → r₂ ≠ r₃ →
      q + r₁ * r₂ * r₃ < N → N ≡ q [MOD r₁ * r₂ * r₃] →
      R_coupled g m N a₀ = 0) := by
  classical
  have hqm : q ∣ m := dvd_trans hq_dvd (Nat.gcd_dvd_left m (g - 1))
  have hqg1 : q ∣ (g - 1) := dvd_trans hq_dvd (Nat.gcd_dvd_right m (g - 1))
  have hmem_eq : ∀ p ∈ (Finset.range N).filter (fun p =>
      p.Prime ∧ ((sg g p : ℤ) - (sg g (N - p) : ℤ)) ≡ a₀ [ZMOD m] ∧ InP2 (N - p)),
      p = q := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨hlt, hprime, hcong, _⟩ := hp
    have hp_mod : (sg g p : ℤ) ≡ (p : ℤ) [ZMOD q] :=
      (sg_zmodEq_self hg p).of_dvd (Int.natCast_dvd_natCast.mpr hqg1)
    have hNp_mod : (sg g (N - p) : ℤ) ≡ ((N - p : ℕ) : ℤ) [ZMOD q] :=
      (sg_zmodEq_self hg (N - p)).of_dvd (Int.natCast_dvd_natCast.mpr hqg1)
    have hcongq : ((sg g p : ℤ) - (sg g (N - p) : ℤ)) ≡ a₀ [ZMOD q] :=
      hcong.of_dvd (Int.natCast_dvd_natCast.mpr hqm)
    have h2pN : (p : ℤ) - ((N - p : ℕ) : ℤ) ≡ a₀ [ZMOD q] :=
      (hp_mod.sub hNp_mod).symm.trans hcongq
    have h2p0 : (2 : ℤ) * (p : ℤ) ≡ 0 [ZMOD q] := by
      have hadd := h2pN.add hNq
      have hlhs : ((p : ℤ) - ((N - p : ℕ) : ℤ)) + (N : ℤ) = 2 * (p : ℤ) := by omega
      have hrhs : a₀ + -a₀ = 0 := by ring
      rwa [hlhs, hrhs] at hadd
    have hqdvd2p : (q : ℤ) ∣ 2 * (p : ℤ) := by
      rw [Int.modEq_zero_iff_dvd] at h2p0; exact h2p0
    have hqdvd2p_nat : q ∣ 2 * p := Int.natCast_dvd_natCast.mp (by exact_mod_cast hqdvd2p)
    have hq_not_2 : ¬ q ∣ 2 := by
      intro h2
      rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h1 | h2'
      · exact hq.ne_one h1
      · subst h2'; obtain ⟨t, ht⟩ := hq_odd; omega
    have hqp : q ∣ p := (hq.dvd_mul.mp hqdvd2p_nat).resolve_left hq_not_2
    exact (((Nat.dvd_prime hprime).mp hqp).resolve_left hq.ne_one).symm
  constructor
  · unfold R_coupled
    apply Finset.card_le_one.mpr
    intro p hp q' hq'
    rw [hmem_eq p hp, hmem_eq q' hq']
  · intro r₁ r₂ r₃ hr₁ hr₂ hr₃ h12 h13 h23 hNgt hNmod
    unfold R_coupled
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp ⟨hprime, hcong, hp2⟩
    have hpq : p = q := hmem_eq p (Finset.mem_filter.mpr ⟨hp, hprime, hcong, hp2⟩)
    rw [hpq] at hp2
    have hdvd : r₁ * r₂ * r₃ ∣ (N - q) := by
      have hle : q ≤ N := by omega
      exact (Nat.modEq_iff_dvd' hle).mp hNmod.symm
    exact not_inP2_of_three_distinct_primes_dvd (by omega) hr₁ hr₂ hr₃ h12 h13 h23 hdvd hp2

/-- Helper for CRT in case (iii): pick three distinct odd primes different from `q`. -/
private theorem exists_three_odd_primes_ne (q : ℕ) :
    ∃ r₁ r₂ r₃ : ℕ, r₁.Prime ∧ r₂.Prime ∧ r₃.Prime ∧
      Odd r₁ ∧ Odd r₂ ∧ Odd r₃ ∧
      r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧
      r₁ ≠ q ∧ r₂ ≠ q ∧ r₃ ≠ q := by
  by_cases h3 : q = 3
  · exact ⟨5, 7, 11, by decide, by decide, by decide, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨5, rfl⟩,
      by omega, by omega, by omega, by omega, by omega, by omega⟩
  · by_cases h5 : q = 5
    · exact ⟨3, 7, 11, by decide, by decide, by decide, ⟨1, rfl⟩, ⟨3, rfl⟩, ⟨5, rfl⟩,
        by omega, by omega, by omega, by omega, by omega, by omega⟩
    · by_cases h7 : q = 7
      · exact ⟨3, 5, 11, by decide, by decide, by decide, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨5, rfl⟩,
          by omega, by omega, by omega, by omega, by omega, by omega⟩
      · exact ⟨3, 5, 7, by decide, by decide, by decide, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩,
          by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- **Concluding sentence of D12 Proposition `prop:baseg_coupled_sharp`**:
Whenever `g ≥ 2`, `m ≥ 2`, and `gcd(m, 2(g - 1)) > 1`, there exists `a₀ : ℤ` such that
there are infinitely many even integers `N` (i.e. for every bound `B : ℕ`, there exists an even
`N ≥ B`) with `R_{g,m}(N; a₀) = 0`. -/
theorem prop_baseg_coupled_sharp_infinitely_many {g m : ℕ} (hg : 2 ≤ g)
    (hgcd : 1 < Nat.gcd m (2 * (g - 1))) :
    ∃ a₀ : ℤ, ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧ Even N ∧ R_coupled g m N a₀ = 0 := by
  by_cases hm2 : 2 ∣ m
  · rcases Nat.even_or_odd g with hge | hgo
    · refine ⟨0, fun B => ?_⟩
      by_cases hg4 : 4 ≤ g
      · set M := 2 * (B + 1)
        refine ⟨g ^ M, ?_, hge.pow_of_ne_zero (by omega), ?_⟩
        · exact le_of_lt (calc B < 2 * (B + 1) := by omega
            _ < 2 ^ M := Nat.lt_pow_self (by norm_num)
            _ ≤ g ^ M := Nat.pow_le_pow_left hg M)
        · have hMa : (M : ℤ) ≡ (0 : ℤ) [ZMOD 2] := by
            rw [Int.modEq_zero_iff_dvd]; refine ⟨(B + 1 : ℕ), ?_⟩; push_cast [M]; ring
          exact (prop_baseg_coupled_sharp_i hg hge hm2 0 (by omega) hMa).2.2.1 hg4
      · have hg2 : g = 2 := by obtain ⟨r, rfl⟩ := hge; omega
        subst hg2
        set k := B + 1
        refine ⟨2 ^ (6 * k + 4), ?_, ⟨2 ^ (6 * k + 3), by rw [pow_succ]; ring⟩, ?_⟩
        · exact le_of_lt (calc B < 6 * k + 4 := by omega
            _ < 2 ^ (6 * k + 4) := Nat.lt_pow_self (by norm_num))
        · exact (prop_baseg_coupled_sharp_i_families hm2 0 k (by omega)).1 ⟨0, rfl⟩
    · refine ⟨1, fun B => ⟨2 * (B + 1), by omega, ⟨B + 1, by omega⟩, ?_⟩⟩
      exact prop_baseg_coupled_sharp_ii hg hgo hm2 ⟨0, rfl⟩ ⟨B + 1, by omega⟩
  · set G := Nat.gcd m (2 * (g - 1))
    set q := Nat.minFac G
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hqG : q ∣ G := Nat.minFac_dvd G
    have hqm : q ∣ m := dvd_trans hqG (Nat.gcd_dvd_left m _)
    have hq_ne2 : q ≠ 2 := fun h => hm2 (h ▸ hqm)
    have hq_odd : Odd q := hq.odd_of_ne_two hq_ne2
    have hq2g1 : q ∣ 2 * (g - 1) := dvd_trans hqG (Nat.gcd_dvd_right m _)
    have hq_not_2 : ¬ q ∣ 2 := fun h =>
      hq_ne2 (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hq.ne_one)
    have hqg1 : q ∣ (g - 1) := (hq.dvd_mul.mp hq2g1).resolve_left hq_not_2
    have hq_gcd : q ∣ Nat.gcd m (g - 1) := Nat.dvd_gcd hqm hqg1
    obtain ⟨r₁, r₂, r₃, hr₁, hr₂, hr₃, ho₁, ho₂, ho₃, h12, h13, h23, h1q, h2q, h3q⟩ :=
      exists_three_odd_primes_ne q
    set R := r₁ * r₂ * r₃
    have hR_pos : 0 < R := Nat.mul_pos (Nat.mul_pos hr₁.pos hr₂.pos) hr₃.pos
    have hcop_qR : Nat.Coprime q R := by
      have c1 : Nat.Coprime q r₁ := (hq.coprime_iff_not_dvd).mpr fun h =>
        h1q (((Nat.dvd_prime hr₁).mp h).resolve_left hq.ne_one).symm
      have c2 : Nat.Coprime q r₂ := (hq.coprime_iff_not_dvd).mpr fun h =>
        h2q (((Nat.dvd_prime hr₂).mp h).resolve_left hq.ne_one).symm
      have c3 : Nat.Coprime q r₃ := (hq.coprime_iff_not_dvd).mpr fun h =>
        h3q (((Nat.dvd_prime hr₃).mp h).resolve_left hq.ne_one).symm
      exact (c1.mul_right c2).mul_right c3
    have hcop_2R : Nat.Coprime 2 R := by
      have c1 : Nat.Coprime 2 r₁ := Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by
        obtain ⟨t, ht⟩ := ho₁; omega
      have c2 : Nat.Coprime 2 r₂ := Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by
        obtain ⟨t, ht⟩ := ho₂; omega
      have c3 : Nat.Coprime 2 r₃ := Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by
        obtain ⟨t, ht⟩ := ho₃; omega
      exact (c1.mul_right c2).mul_right c3
    have hcop_2q_R : Nat.Coprime (2 * q) R := hcop_2R.mul_left hcop_qR
    let sol := Nat.chineseRemainder hcop_2q_R 0 q
    set N₀ := sol.1
    have hN₀_2q : N₀ ≡ 0 [MOD 2 * q] := sol.2.1
    have hN₀_R : N₀ ≡ q [MOD R] := sol.2.2
    refine ⟨0, fun B => ?_⟩
    set M := 2 * q * R
    have hM_pos : 0 < M := Nat.mul_pos (Nat.mul_pos (by norm_num) hq.pos) hR_pos
    set t := B + q + R + 1
    set N := N₀ + t * M
    have htM : t ≤ t * M := Nat.le_mul_of_pos_right t hM_pos
    have hNB : B ≤ N := by omega
    have hNgt : q + R < N := by omega
    have hN_2q : N ≡ 0 [MOD 2 * q] := by
      have h1 : t * M ≡ 0 [MOD 2 * q] := by
        rw [Nat.modEq_zero_iff_dvd]
        exact ⟨t * R, by dsimp [M]; ring⟩
      simpa using hN₀_2q.add h1
    have hN_even : Even N := by
      have h2 : 2 ∣ N := dvd_trans (dvd_mul_right 2 q) (Nat.modEq_zero_iff_dvd.mp hN_2q)
      obtain ⟨u, hu⟩ := h2; exact ⟨u, by omega⟩
    have hN_q : (N : ℤ) ≡ -(0 : ℤ) [ZMOD q] := by
      have hqN : q ∣ N := dvd_trans (dvd_mul_left q 2) (Nat.modEq_zero_iff_dvd.mp hN_2q)
      rw [neg_zero, Int.modEq_zero_iff_dvd]
      exact Int.natCast_dvd_natCast.mpr hqN
    have hN_R : N ≡ q [MOD R] := by
      have h1 : t * M ≡ 0 [MOD R] := by
        rw [Nat.modEq_zero_iff_dvd]
        exact ⟨t * (2 * q), by dsimp [M]; ring⟩
      simpa using hN₀_R.add h1
    refine ⟨N, hNB, hN_even, ?_⟩
    exact (prop_baseg_coupled_sharp_iii hg hq hq_odd hq_gcd 0 hN_q).2
      r₁ r₂ r₃ hr₁ hr₂ hr₃ h12 h13 h23 hNgt hN_R

/-! ## D11 Corollary `cor:gp_numbers`(2): Base-10 admissible 154-tuple certificate -/

/-- **D11 Section `sec:gp_numbers` / Corollary `cor:gp_numbers`(2), base-10 certificate**:
The 154 strictly increasing integers `d11Base10` in `[783, 9261]` are coprime to `10`, admissible
modulo every prime (checked modulo every prime `p ≤ 154` by `D11Tuples.d11Base10Cert` and
automatic for `p > 154` by pigeonhole), have diameter `9261 - 783 = 8478`, and satisfy
`s_{10}(h) = 18` for every `h ∈ d11Base10`. Directly re-exports `D11Tuples.d11Base10_spec`. -/
theorem cor_gp_numbers_base10_cert :
    IsAdmTuple d11Base10 154 783 9261 ∧ 9261 - 783 = 8478 ∧
      ∀ h ∈ d11Base10, Nat.Coprime h 10 ∧ sg 10 h = 18 :=
  d11Base10_spec

#print axioms sg_add_complement_pow
#print axioms prop_baseg_coupled_sharp_i
#print axioms prop_baseg_coupled_sharp_i_families
#print axioms prop_baseg_coupled_sharp_ii
#print axioms prop_baseg_coupled_sharp_iii
#print axioms prop_baseg_coupled_sharp_infinitely_many
#print axioms cor_gp_numbers_base10_cert

end D12CoupledSharp
end DigitSums
