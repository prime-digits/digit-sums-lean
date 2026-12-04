import Mathlib
import DigitSums.D13Parseval
import DigitSums.D13W02Appendix

/-!
# L050: D13 Lemma `lem:bilinear_halfscale_u4` (Bilinear-Phase Composite-Safe Half-Scale `U^4`-Decoupling)

Formalizes **Lemma `lem:bilinear_halfscale_u4`** (eq. `eq:bilinear_halfscale_u4`) and its
prerequisite **Lemma `lem:smooth_and_vgstar` (3)–(4)** from
`notes/round4-2026-11-25/papers-staging/D13-multibase/multibase_level_bv_and_chen.tex`.

Reuses `D13Parseval` (`e`, `eZMod`, `norm_e`, `e_add`, `e_neg`, `e_int`) and
`D13W02Appendix` (`dft`, `lem_app_dft_l1_phase`, `lem_app_dft_l1_interval`).
Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/

set_option autoImplicit false

namespace DigitSums.D13HalfscaleU4

open scoped BigOperators
open Finset Real Complex
open DigitSums.D13Parseval (e eZMod norm_e e_add e_neg e_int)
open DigitSums.D13W02Appendix (dft lem_app_dft_l1_phase lem_app_dft_l1_interval)

/-! ## Section 1: Core Definitions (`s_{g, K}`, `ψ_K`, `v_g^*`, `U^4` Norm) -/

/-- Sum of the bottom `K` base-`g` digits of `z : ZMod (g ^ K)`. -/
def s_gK (g K : ℕ) (z : ZMod (g ^ K)) : ℕ :=
  (Nat.digits g z.val).sum

/-- Additive digital character `ψ_K(z) = e(γ * s_{g, K}(z))` on `ℤ / g^K ℤ`. -/
noncomputable def psiK (g : ℕ) (γ : ℝ) (K : ℕ) (z : ZMod (g ^ K)) : ℂ :=
  e (γ * (s_gK g K z : ℝ))

lemma norm_psiK (g : ℕ) (γ : ℝ) (K : ℕ) (z : ZMod (g ^ K)) :
    ‖psiK g γ K z‖ = 1 :=
  norm_e _

/-- Complex conjugation iterated `n` times: `C^n(z) = z` if `n` even, `conj z` if `n` odd. -/
def conjPow (n : ℕ) (z : ℂ) : ℂ :=
  if n % 2 = 0 then z else star z

lemma norm_conjPow (n : ℕ) (z : ℂ) : ‖conjPow n z‖ = ‖z‖ := by
  unfold conjPow; split_ifs <;> simp

/-- Multiplicative difference operator `(Δ_h f)(x) = f(x) * conj(f(x + h))` on `ZMod N`. -/
def gowerDelta {N : ℕ} (h : ZMod N) (f : ZMod N → ℂ) (x : ZMod N) : ℂ :=
  f x * star (f (x + h))

/-- `U^4(ℤ/Nℤ)` 16th-power sum (unnormalized):
`∑_{x, h1, h2, h3, h4 : ZMod N} Δ_{h4} Δ_{h3} Δ_{h2} Δ_{h1} f x`. -/
def u4Sum {N : ℕ} [NeZero N] (f : ZMod N → ℂ) : ℂ :=
  ∑ x : ZMod N, ∑ h1 : ZMod N, ∑ h2 : ZMod N, ∑ h3 : ZMod N, ∑ h4 : ZMod N,
    gowerDelta h4 (gowerDelta h3 (gowerDelta h2 (gowerDelta h1 f))) x

/-- Normalized `‖f‖_{U^4(ℤ/Nℤ)}^{16}` as a real number. -/
noncomputable def u4Pow16 {N : ℕ} [NeZero N] (f : ZMod N → ℂ) : ℝ :=
  ((u4Sum f).re) / ((N : ℝ) ^ 5)

/-- Composite-safe `g`-adic valuation `v_g^*(n) = max_{p ∣ g} ⌈v_p(n) / v_p(g)⌉` using `Nat.factorization`. -/
def vgStarNat (g n : ℕ) : ℕ :=
  g.primeFactors.sup (fun p => (n.factorization p + g.factorization p - 1) / g.factorization p)

/-- Predicate `v_g^*(x) ≤ V` on `x : ℤ` (false when `x = 0`, matching `v_g^*(0) = +∞`). -/
def vgStarLe (g : ℕ) (x : ℤ) (V : ℕ) : Prop :=
  x ≠ 0 ∧ vgStarNat g x.natAbs ≤ V

/-- Predicate `v_g^*(x) > V` on `x : ℤ` (true when `x = 0`, matching `v_g^*(0) = +∞`). -/
def vgStarGt (g : ℕ) (x : ℤ) (V : ℕ) : Prop :=
  x = 0 ∨ V < vgStarNat g x.natAbs

instance (g : ℕ) (x : ℤ) (V : ℕ) : Decidable (vgStarGt g x V) :=
  inferInstanceAs (Decidable (x = 0 ∨ V < vgStarNat g x.natAbs))

lemma vgStarLe_iff_not_gt (g : ℕ) (x : ℤ) (V : ℕ) :
    vgStarLe g x V ↔ ¬ vgStarGt g x V := by
  unfold vgStarLe vgStarGt
  push Not
  rfl

/-! ## Section 2: `lem:smooth_and_vgstar` (3) and (4) -/

/-- Exact divisibility characterization of `v_g^*(x) > V` for `g ≥ 2`:
`vgStarGt g x V` iff there exists a prime `p ∣ g` such that `p ^ (V * v_p(g) + 1) ∣ x.natAbs`. -/
lemma vgStarGt_iff_exists_prime_dvd {g : ℕ} (hg : 2 ≤ g) (x : ℤ) (V : ℕ) :
    vgStarGt g x V ↔ ∃ p ∈ g.primeFactors, p ^ (V * g.factorization p + 1) ∣ x.natAbs := by
  have hg0 : g ≠ 0 := by omega
  have hne : g.primeFactors.Nonempty := by
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : g ≠ 1)
    exact ⟨p, Nat.mem_primeFactors.2 ⟨hp, hpdvd, hg0⟩⟩
  constructor
  · rintro (rfl | hlt)
    · obtain ⟨p, hp⟩ := hne
      exact ⟨p, hp, dvd_zero _⟩
    · unfold vgStarNat at hlt
      have hx0 : x.natAbs ≠ 0 := by
        intro h0
        rw [h0] at hlt
        have hsup0 : g.primeFactors.sup
            (fun p => ((0 : ℕ).factorization p + g.factorization p - 1) / g.factorization p) = 0 := by
          apply Nat.eq_zero_of_le_zero
          refine Finset.sup_le fun p hp => ?_
          have hp' := Nat.mem_primeFactors.1 hp
          have hvp : 1 ≤ g.factorization p := Nat.Prime.factorization_pos_of_dvd hp'.1 hg0 hp'.2.1
          simp only [Nat.factorization_zero, Finsupp.zero_apply, zero_add]
          exact Nat.le_of_eq (Nat.div_eq_of_lt (by omega))
        omega
      obtain ⟨p, hp, hmax⟩ := Finset.exists_mem_eq_sup g.primeFactors hne
        (fun p => (x.natAbs.factorization p + g.factorization p - 1) / g.factorization p)
      rw [hmax] at hlt
      have hp' := Nat.mem_primeFactors.1 hp
      have hvpg : 1 ≤ g.factorization p := Nat.Prime.factorization_pos_of_dvd hp'.1 hg0 hp'.2.1
      have hvpx : V * g.factorization p + 1 ≤ x.natAbs.factorization p := by
        have h1 : V + 1 ≤ (x.natAbs.factorization p + g.factorization p - 1) / g.factorization p := by omega
        have h2 := Nat.mul_le_mul_right (g.factorization p) h1
        have h3 := Nat.div_mul_le_self (x.natAbs.factorization p + g.factorization p - 1) (g.factorization p)
        have h4 : (V + 1) * g.factorization p = V * g.factorization p + g.factorization p := by ring
        omega
      exact ⟨p, hp, dvd_trans (Nat.pow_dvd_pow p hvpx) (Nat.ordProj_dvd x.natAbs p)⟩
  · rintro ⟨p, hp, hdvd⟩
    by_cases hx : x = 0
    · exact Or.inl hx
    · right
      have hx0 : x.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hx
      have hp' := Nat.mem_primeFactors.1 hp
      have hvpg : 1 ≤ g.factorization p := Nat.Prime.factorization_pos_of_dvd hp'.1 hg0 hp'.2.1
      have hvpx : V * g.factorization p + 1 ≤ x.natAbs.factorization p :=
        (hp'.1.pow_dvd_iff_le_factorization hx0).1 hdvd
      have hdiv : V < (x.natAbs.factorization p + g.factorization p - 1) / g.factorization p := by
        have h1 : (V + 1) * g.factorization p ≤ x.natAbs.factorization p + g.factorization p - 1 := by
          have : (V + 1) * g.factorization p = V * g.factorization p + g.factorization p := by ring
          omega
        have h2 : V + 1 ≤ (x.natAbs.factorization p + g.factorization p - 1) / g.factorization p :=
          (Nat.le_div_iff_mul_le (by omega)).2 h1
        omega
      exact lt_of_lt_of_le hdiv (Finset.le_sup (f := fun q =>
        (x.natAbs.factorization q + g.factorization q - 1) / g.factorization q) hp)

/-- **`lem:smooth_and_vgstar` (4)**: if `v_g^*(x) ≤ V` and `V ≤ K`, then
`gcd(x.natAbs, g ^ K) ∣ g ^ V`. -/
theorem lem_smooth_and_vgstar_4 {g K V : ℕ} {x : ℤ} (hg : 2 ≤ g) (_hVK : V ≤ K)
    (hx : vgStarLe g x V) :
    Nat.gcd x.natAbs (g ^ K) ∣ g ^ V := by
  have hg0 : g ≠ 0 := by omega
  have hx0 : x.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hx.1
  have hgcd0 : Nat.gcd x.natAbs (g ^ K) ≠ 0 := Nat.gcd_ne_zero_left hx0
  have hgV0 : g ^ V ≠ 0 := pow_ne_zero V hg0
  rw [← Nat.factorization_le_iff_dvd hgcd0 hgV0]
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_gcd hx0 (pow_ne_zero K hg0), Finsupp.inf_apply, Nat.factorization_pow,
      Finsupp.smul_apply, smul_eq_mul, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases hpg : p ∣ g
    · have hpmem : p ∈ g.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpg, hg0⟩
      have hvle : (x.natAbs.factorization p + g.factorization p - 1) / g.factorization p ≤ V :=
        le_trans (Finset.le_sup (f := fun q =>
          (x.natAbs.factorization q + g.factorization q - 1) / g.factorization q) hpmem) hx.2
      have hvpg : 1 ≤ g.factorization p := Nat.Prime.factorization_pos_of_dvd hp hg0 hpg
      have hvpx : x.natAbs.factorization p ≤ V * g.factorization p := by
        by_contra hgt
        push Not at hgt
        have h1 : (V + 1) * g.factorization p ≤ x.natAbs.factorization p + g.factorization p - 1 := by
          have : (V + 1) * g.factorization p = V * g.factorization p + g.factorization p := by ring
          omega
        have h2 := (Nat.le_div_iff_mul_le (by omega)).2 h1
        omega
      exact le_trans (min_le_left _ _) hvpx
    · have h0 : g.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpg
      rw [h0, mul_zero, mul_zero, min_eq_right (Nat.zero_le _)]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Helper: count of `x ∈ range N` solving `q1 * x + a0 ≡ 0 (mod m)` when `m ∣ N`
and `gcd(q1.natAbs, m) = 1` equals `N / m`. -/
lemma card_linear_cong_range {N m : ℕ} {q1 a0 : ℤ} (hm : 0 < m) (hmN : m ∣ N)
    (hcop : Nat.Coprime q1.natAbs m) :
    ((Finset.range N).filter (fun x : ℕ => (m : ℤ) ∣ q1 * (x : ℤ) + a0)).card = N / m := by
  rcases hmN with ⟨Q, rfl⟩
  rw [Nat.mul_div_cancel_left Q hm]
  have : NeZero m := ⟨hm.ne'⟩
  -- Construct inverse of (q1 : ZMod m) via Bézout identity
  have hbez : (1 : ℤ) = q1 * Int.gcdA q1 (m : ℤ) + (m : ℤ) * Int.gcdB q1 (m : ℤ) := by
    have h1 := Int.gcd_eq_gcd_ab q1 (m : ℤ)
    have h2 : Int.gcd q1 (m : ℤ) = 1 := by
      have : Int.gcd q1 (m : ℤ) = Nat.gcd q1.natAbs m := by simp [Int.gcd]
      rw [this]; exact hcop.gcd_eq_one
    rw [h2] at h1
    simpa using h1
  set invq : ZMod m := (Int.gcdA q1 (m : ℤ) : ZMod m)
  have hqinv : (q1 : ZMod m) * invq = 1 := by
    have hcast := congrArg (Int.cast : ℤ → ZMod m) hbez
    simp only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self, zero_mul, add_zero] at hcast
    exact hcast.symm
  set r0 : ℕ := ((-(a0 : ZMod m) * invq) : ZMod m).val
  have hr0_lt : r0 < m := ZMod.val_lt _
  have hr0_iff : ∀ x : ℕ, (m : ℤ) ∣ q1 * (x : ℤ) + a0 ↔ x % m = r0 := by
    intro x
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    constructor
    · intro h0
      have hx : ((x : ℕ) : ZMod m) = -(a0 : ZMod m) * invq := by
        have h1 : (q1 : ZMod m) * (x : ZMod m) = -(a0 : ZMod m) := eq_neg_of_add_eq_zero_left h0
        calc (x : ZMod m) = 1 * (x : ZMod m) := (one_mul _).symm
          _ = (invq * (q1 : ZMod m)) * (x : ZMod m) := by rw [mul_comm invq, hqinv]
          _ = invq * ((q1 : ZMod m) * (x : ZMod m)) := mul_assoc _ _ _
          _ = invq * (-(a0 : ZMod m)) := by rw [h1]
          _ = -(a0 : ZMod m) * invq := mul_comm _ _
      have hval := congrArg ZMod.val hx
      rwa [ZMod.val_natCast] at hval
    · intro hmod
      have hx : (x : ZMod m) = -(a0 : ZMod m) * invq := by
        rw [← ZMod.natCast_mod x m, hmod]
        exact ZMod.natCast_zmod_val _
      rw [hx]
      have : (q1 : ZMod m) * (-(a0 : ZMod m) * invq) = -(a0 : ZMod m) := by
        rw [mul_comm (-(a0 : ZMod m)), ← mul_assoc, hqinv, one_mul]
      rw [this, neg_add_cancel]
  have hbij : (Finset.range (m * Q)).filter (fun x : ℕ => (m : ℤ) ∣ q1 * (x : ℤ) + a0) =
      (Finset.range Q).image (fun q : ℕ => r0 + m * q) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, hr0_iff]
    constructor
    · rintro ⟨hxlt, hxmod⟩
      refine ⟨x / m, ?_, ?_⟩
      · exact (Nat.div_lt_iff_lt_mul hm).2 (by rw [mul_comm]; exact hxlt)
      · rw [← hxmod, add_comm]; exact Nat.div_add_mod x m
    · rintro ⟨q, hqlt, rfl⟩
      refine ⟨?_, ?_⟩
      · have h1 : m * (q + 1) ≤ m * Q := Nat.mul_le_mul_left m hqlt
        have h2 : m * (q + 1) = m * q + m := by ring
        omega
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr0_lt]
  rw [hbij, Finset.card_image_of_injective]
  · exact Finset.card_range Q
  · intro q1' q2' heq
    exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel heq)

/-- **`lem:smooth_and_vgstar` (3)**: For `g ≥ 2`, `V < K`, `gcd(q1.natAbs, g) = 1`, and `a0 : ℤ`,
`# {x ∈ range (g ^ K) | vgStarGt g (q1 * x + a0) V} ≤ ω(g) * (g ^ K) / 2 ^ V`. -/
theorem lem_smooth_and_vgstar_3 {g K V : ℕ} {q1 a0 : ℤ} (hg : 2 ≤ g) (hVK : V < K)
    (hcop : Nat.Coprime q1.natAbs g) :
    (((Finset.range (g ^ K)).filter (fun x : ℕ => vgStarGt g (q1 * (x : ℤ) + a0) V)).card : ℝ) ≤
      (g.primeFactors.card : ℝ) * ((g ^ K : ℕ) : ℝ) / (2 : ℝ) ^ V := by
  have hg0 : g ≠ 0 := by omega
  have hsub : (Finset.range (g ^ K)).filter (fun x : ℕ => vgStarGt g (q1 * (x : ℤ) + a0) V) ⊆
      g.primeFactors.biUnion (fun p =>
        (Finset.range (g ^ K)).filter (fun x : ℕ => ((p ^ (V * g.factorization p + 1) : ℕ) : ℤ) ∣ q1 * (x : ℤ) + a0)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_biUnion] at hx ⊢
    obtain ⟨p, hp, hdvd⟩ := (vgStarGt_iff_exists_prime_dvd hg _ V).1 hx.2
    exact ⟨p, hp, hx.1, Int.natCast_dvd.2 hdvd⟩
  have hcard_le : ((Finset.range (g ^ K)).filter (fun x : ℕ => vgStarGt g (q1 * (x : ℤ) + a0) V)).card ≤
      ∑ p ∈ g.primeFactors,
        ((Finset.range (g ^ K)).filter (fun x : ℕ =>
          ((p ^ (V * g.factorization p + 1) : ℕ) : ℤ) ∣ q1 * (x : ℤ) + a0)).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hcast : (((Finset.range (g ^ K)).filter (fun x : ℕ => vgStarGt g (q1 * (x : ℤ) + a0) V)).card : ℝ) ≤
      ∑ p ∈ g.primeFactors,
        ((((Finset.range (g ^ K)).filter (fun x : ℕ =>
          ((p ^ (V * g.factorization p + 1) : ℕ) : ℤ) ∣ q1 * (x : ℤ) + a0)).card : ℕ) : ℝ) := by
    exact_mod_cast hcard_le
  refine le_trans hcast ?_
  have hterm : ∀ p ∈ g.primeFactors,
      ((((Finset.range (g ^ K)).filter (fun x : ℕ =>
        ((p ^ (V * g.factorization p + 1) : ℕ) : ℤ) ∣ q1 * (x : ℤ) + a0)).card : ℕ) : ℝ) ≤
      ((g ^ K : ℕ) : ℝ) / (2 : ℝ) ^ V := by
    intro p hp
    have hp' := Nat.mem_primeFactors.1 hp
    have hvpg : 1 ≤ g.factorization p := Nat.Prime.factorization_pos_of_dvd hp'.1 hg0 hp'.2.1
    set m := p ^ (V * g.factorization p + 1)
    have hm_pos : 0 < m := Nat.pow_pos hp'.1.pos
    have hm_dvd : m ∣ g ^ K := by
      have h1 : V * g.factorization p + 1 ≤ K * g.factorization p := by
        have : (V + 1) * g.factorization p ≤ K * g.factorization p := Nat.mul_le_mul_right _ (by omega)
        have : (V + 1) * g.factorization p = V * g.factorization p + g.factorization p := by ring
        omega
      have h2 : p ^ (K * g.factorization p) ∣ g ^ K := by
        rw [mul_comm, pow_mul]
        exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd g p) K
      exact dvd_trans (Nat.pow_dvd_pow p h1) h2
    have hm_cop : Nat.Coprime q1.natAbs m :=
      (Nat.Coprime.coprime_dvd_right hp'.2.1 hcop).pow_right _
    rw [card_linear_cong_range hm_pos hm_dvd hm_cop]
    have hdiv_le : ((g ^ K / m : ℕ) : ℝ) ≤ ((g ^ K : ℕ) : ℝ) / (m : ℝ) :=
      Nat.cast_div_le
    have h2V_le : (2 : ℝ) ^ V ≤ (m : ℝ) := by
      have hnat : 2 ^ V ≤ m := by
        calc 2 ^ V ≤ p ^ V := Nat.pow_le_pow_left hp'.1.two_le V
          _ ≤ p ^ (V * g.factorization p + 1) := Nat.pow_le_pow_right hp'.1.pos (by nlinarith)
      exact_mod_cast hnat
    exact le_trans hdiv_le (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) h2V_le)
  calc ∑ p ∈ g.primeFactors, _
      ≤ ∑ _p ∈ g.primeFactors, ((g ^ K : ℕ) : ℝ) / (2 : ℝ) ^ V := Finset.sum_le_sum hterm
    _ = (g.primeFactors.card : ℝ) * ((g ^ K : ℕ) : ℝ) / (2 : ℝ) ^ V := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]

/-! ## Section 3: General Cauchy–Schwarz Helper -/

/-- General Cauchy–Schwarz for a finite complex sum:
`‖∑ i ∈ s, f i‖ ^ 2 ≤ s.card * ∑ i ∈ s, ‖f i‖ ^ 2`. -/
lemma norm_sum_sq_le_card_mul_sum_norm_sq {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  calc ‖∑ i ∈ s, f i‖ ^ 2
      ≤ (∑ i ∈ s, ‖f i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) 2
    _ ≤ (∑ _i ∈ s, (1 : ℝ) ^ 2) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖f i‖)
    _ = (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by simp

/-! ## Section 4: 4-Axis Gowers–Cauchy–Schwarz Inequality on `ZMod N` -/

/-- Shifted-product factorization on `ZMod N`:
`∑ x, ∑ h, A x * star (B (x + h)) = (∑ x, A x) * star (∑ y, B y)`. -/
lemma sum_shift_mul_star {N : ℕ} [NeZero N] (A B : ZMod N → ℂ) :
    ∑ x : ZMod N, ∑ h : ZMod N, A x * star (B (x + h)) =
      (∑ x : ZMod N, A x) * star (∑ y : ZMod N, B y) := by
  have hinner : ∀ x : ZMod N,
      ∑ h : ZMod N, A x * star (B (x + h)) = A x * star (∑ y : ZMod N, B y) := by
    intro x
    rw [← Finset.mul_sum, ← star_sum]
    congr 2
    exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
  simp_rw [hinner]
  rw [← Finset.sum_mul]

/-- 3-axis product used to define the 4-axis Gowers cube. -/
def u3Prod {N : ℕ} (g : Bool → Bool → Bool → ZMod N → ℂ) (x h1 h2 h3 : ZMod N) : ℂ :=
  g false false false x *
  star (g true false false (x + h1)) *
  star (g false true false (x + h2)) *
  g true true false (x + h1 + h2) *
  star (g false false true (x + h3)) *
  g true false true (x + h1 + h3) *
  g false true true (x + h2 + h3) *
  star (g true true true (x + h1 + h2 + h3))

/-- 4-axis Gowers inner product `⟨f⟩_{U^4}` on `ZMod N` (unnormalized). -/
def u4Cube {N : ℕ} [NeZero N] (f : Bool → Bool → Bool → Bool → ZMod N → ℂ) : ℂ :=
  ∑ x : ZMod N, ∑ h1 : ZMod N, ∑ h2 : ZMod N, ∑ h3 : ZMod N, ∑ h4 : ZMod N,
    u3Prod (fun b1 b2 b3 => f b1 b2 b3 false) x h1 h2 h3 *
    star (u3Prod (fun b1 b2 b3 => f b1 b2 b3 true) (x + h4) h1 h2 h3)

/-- When all 16 functions equal `g`, `u4Cube` coincides with `u4Sum g`. -/
lemma u4Cube_const_eq_u4Sum {N : ℕ} [NeZero N] (g : ZMod N → ℂ) :
    u4Cube (fun _ _ _ _ => g) = u4Sum g := by
  unfold u4Cube u4Sum
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h1 _ =>
    Finset.sum_congr rfl fun h2 _ => Finset.sum_congr rfl fun h3 _ =>
    Finset.sum_congr rfl fun h4 _ => ?_
  simp only [u3Prod, gowerDelta, star_mul, star_star]
  have h12 : x + h2 + h1 = x + h1 + h2 := by ring
  have h13 : x + h3 + h1 = x + h1 + h3 := by ring
  have h23 : x + h3 + h2 = x + h2 + h3 := by ring
  have h123 : x + h3 + h2 + h1 = x + h1 + h2 + h3 := by ring
  have h124 : x + h4 + h2 + h1 = x + h4 + h1 + h2 := by ring
  have h134 : x + h4 + h3 + h1 = x + h4 + h1 + h3 := by ring
  have h234 : x + h4 + h3 + h2 = x + h4 + h2 + h3 := by ring
  have h1234 : x + h4 + h3 + h2 + h1 = x + h4 + h1 + h2 + h3 := by ring
  rw [h1234, h123, h124, h134, h234, h12, h13, h23]
  ring

/-- Helper to move the outermost sum to the 4th position in a 5-fold finite sum. -/
lemma sum5_move_first_to_fourth {α : Type*} [Fintype α] (F : α → α → α → α → α → ℂ) :
    (∑ x : α, ∑ h1 : α, ∑ h2 : α, ∑ h3 : α, ∑ h4 : α, F x h1 h2 h3 h4) =
    ∑ h1 : α, ∑ h2 : α, ∑ h3 : α, ∑ x : α, ∑ h4 : α, F x h1 h2 h3 h4 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h1 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h2 _ => ?_
  rw [Finset.sum_comm]

/-- `u4Cube` factored along the 4th axis `h4`. -/
lemma u4Cube_eq_sum_h123 {N : ℕ} [NeZero N]
    (f : Bool → Bool → Bool → Bool → ZMod N → ℂ) :
    u4Cube f = ∑ h1 : ZMod N, ∑ h2 : ZMod N, ∑ h3 : ZMod N,
      (∑ x : ZMod N, u3Prod (fun b1 b2 b3 => f b1 b2 b3 false) x h1 h2 h3) *
      star (∑ y : ZMod N, u3Prod (fun b1 b2 b3 => f b1 b2 b3 true) y h1 h2 h3) := by
  unfold u4Cube
  refine (sum5_move_first_to_fourth (fun x h1 h2 h3 h4 =>
    u3Prod (fun b1 b2 b3 => f b1 b2 b3 false) x h1 h2 h3 *
    star (u3Prod (fun b1 b2 b3 => f b1 b2 b3 true) (x + h4) h1 h2 h3))).trans ?_
  refine Finset.sum_congr rfl fun h1 _ => Finset.sum_congr rfl fun h2 _ =>
    Finset.sum_congr rfl fun h3 _ =>
      sum_shift_mul_star (fun x => u3Prod (fun b1 b2 b3 => f b1 b2 b3 false) x h1 h2 h3)
        (fun y => u3Prod (fun b1 b2 b3 => f b1 b2 b3 true) y h1 h2 h3)

/-- When `f` is independent of the 4th boolean coordinate, `u4Cube f` is real and nonnegative. -/
lemma u4Cube_dup4_eq_sum_norm_sq {N : ℕ} [NeZero N]
    (g : Bool → Bool → Bool → ZMod N → ℂ) :
    u4Cube (fun b1 b2 b3 _ => g b1 b2 b3) =
      ((∑ h1 : ZMod N, ∑ h2 : ZMod N, ∑ h3 : ZMod N,
        ‖∑ x : ZMod N, u3Prod g x h1 h2 h3‖ ^ 2 : ℝ) : ℂ) := by
  rw [u4Cube_eq_sum_h123]
  push_cast
  refine Finset.sum_congr rfl fun h1 _ => Finset.sum_congr rfl fun h2 _ =>
    Finset.sum_congr rfl fun h3 _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; rfl

lemma u4Sum_eq_sum_norm_sq {N : ℕ} [NeZero N] (g : ZMod N → ℂ) :
    u4Sum g = ((∑ h1 : ZMod N, ∑ h2 : ZMod N, ∑ h3 : ZMod N,
      ‖∑ x : ZMod N, u3Prod (fun _ _ _ => g) x h1 h2 h3‖ ^ 2 : ℝ) : ℂ) := by
  rw [← u4Cube_const_eq_u4Sum]
  exact u4Cube_dup4_eq_sum_norm_sq (fun _ _ _ => g)

lemma u4Sum_re_nonneg {N : ℕ} [NeZero N] (g : ZMod N → ℂ) :
    0 ≤ (u4Sum g).re := by
  rw [u4Sum_eq_sum_norm_sq, Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma norm_u4Sum_eq_re {N : ℕ} [NeZero N] (g : ZMod N → ℂ) :
    ‖u4Sum g‖ = (u4Sum g).re := by
  rw [u4Sum_eq_sum_norm_sq, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma u4Pow16_nonneg {N : ℕ} [NeZero N] (g : ZMod N → ℂ) :
    0 ≤ u4Pow16 g := by
  unfold u4Pow16
  exact div_nonneg (u4Sum_re_nonneg g) (pow_nonneg (Nat.cast_nonneg N) 5)

/-- Translation and unit-modulus scalar invariance of `u4Sum`. -/
lemma u4Sum_mul_translate {N : ℕ} [NeZero N] (c : ℂ) (hc : ‖c‖ = 1) (a : ZMod N)
    (g : ZMod N → ℂ) :
    u4Sum (fun x => c * g (x + a)) = u4Sum g := by
  have hc2 : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    norm_num
  have hdelta : ∀ (h : ZMod N) (f : ZMod N → ℂ) (x : ZMod N),
      gowerDelta h (fun y => c * f y) x = gowerDelta h f x := by
    intro h f x
    unfold gowerDelta
    simp only [star_mul]
    calc c * f x * (star (f (x + h)) * star c)
        = (c * star c) * (f x * star (f (x + h))) := by ring
      _ = f x * star (f (x + h)) := by rw [hc2, one_mul]
  unfold u4Sum
  have h1 : ∀ x h1 h2 h3 h4 : ZMod N,
      gowerDelta h4 (gowerDelta h3 (gowerDelta h2 (gowerDelta h1 (fun y => c * g (y + a))))) x =
      gowerDelta h4 (gowerDelta h3 (gowerDelta h2 (gowerDelta h1 g))) (x + a) := by
    intro x h1 h2 h3 h4
    have hstep1 : gowerDelta h1 (fun y => c * g (y + a)) =
        fun y => gowerDelta h1 g (y + a) := by
      ext y
      rw [hdelta h1 (fun z => g (z + a)) y]
      unfold gowerDelta; dsimp only
      have : y + h1 + a = y + a + h1 := by ring
      rw [this]
    rw [hstep1]
    have htr : ∀ (h : ZMod N) (f : ZMod N → ℂ),
        gowerDelta h (fun y => f (y + a)) = fun y => gowerDelta h f (y + a) := by
      intro h f; ext y; unfold gowerDelta; dsimp only
      have : y + h + a = y + a + h := by ring
      rw [this]
    rw [htr h2, htr h3, htr h4]
  simp_rw [h1]
  exact Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

/-- Cauchy–Schwarz on axis 4 of `u4Cube`. -/
lemma u4Cube_cs_axis4 {N : ℕ} [NeZero N]
    (f : Bool → Bool → Bool → Bool → ZMod N → ℂ) :
    ‖u4Cube f‖ ^ 2 ≤
      ‖u4Cube (fun b1 b2 b3 _ => f b1 b2 b3 false)‖ *
      ‖u4Cube (fun b1 b2 b3 _ => f b1 b2 b3 true)‖ := by
  set A : ZMod N × ZMod N × ZMod N → ℂ := fun p =>
    ∑ x : ZMod N, u3Prod (fun b1 b2 b3 => f b1 b2 b3 false) x p.1 p.2.1 p.2.2
  set B : ZMod N × ZMod N × ZMod N → ℂ := fun p =>
    ∑ y : ZMod N, u3Prod (fun b1 b2 b3 => f b1 b2 b3 true) y p.1 p.2.1 p.2.2
  have hcube : u4Cube f = ∑ p : ZMod N × ZMod N × ZMod N, A p * star (B p) := by
    rw [u4Cube_eq_sum_h123]
    simp only [Fintype.sum_prod_type, A, B]
  have hA : ‖u4Cube (fun b1 b2 b3 _ => f b1 b2 b3 false)‖ =
      ∑ p : ZMod N × ZMod N × ZMod N, ‖A p‖ ^ 2 := by
    rw [u4Cube_dup4_eq_sum_norm_sq, Complex.norm_real, Real.norm_of_nonneg]
    · simp only [Fintype.sum_prod_type, A]
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : ‖u4Cube (fun b1 b2 b3 _ => f b1 b2 b3 true)‖ =
      ∑ p : ZMod N × ZMod N × ZMod N, ‖B p‖ ^ 2 := by
    rw [u4Cube_dup4_eq_sum_norm_sq, Complex.norm_real, Real.norm_of_nonneg]
    · simp only [Fintype.sum_prod_type, B]
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hcube, hA, hB]
  calc ‖∑ p : ZMod N × ZMod N × ZMod N, A p * star (B p)‖ ^ 2
      ≤ (∑ p : ZMod N × ZMod N × ZMod N, ‖A p * star (B p)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ = (∑ p : ZMod N × ZMod N × ZMod N, ‖A p‖ * ‖B p‖) ^ 2 := by
        simp only [norm_mul, norm_star]
    _ ≤ (∑ p : ZMod N × ZMod N × ZMod N, ‖A p‖ ^ 2) *
        (∑ p : ZMod N × ZMod N × ZMod N, ‖B p‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- Cyclic rotation `(b1, b2, b3, b4) ↦ (b4, b1, b2, b3)` preserves `u4Cube`. -/
lemma u4Cube_rot {N : ℕ} [NeZero N]
    (f : Bool → Bool → Bool → Bool → ZMod N → ℂ) :
    u4Cube (fun b1 b2 b3 b4 => f b4 b1 b2 b3) = u4Cube f := by
  unfold u4Cube
  refine Finset.sum_congr rfl fun x _ => ?_
  calc ∑ h1, ∑ h2, ∑ h3, ∑ h4,
        u3Prod (fun b1 b2 b3 => f false b1 b2 b3) x h1 h2 h3 *
        star (u3Prod (fun b1 b2 b3 => f true b1 b2 b3) (x + h4) h1 h2 h3)
      = ∑ h4, ∑ h1, ∑ h2, ∑ h3,
        u3Prod (fun b1 b2 b3 => f false b1 b2 b3) x h1 h2 h3 *
        star (u3Prod (fun b1 b2 b3 => f true b1 b2 b3) (x + h4) h1 h2 h3) := by
        have hstep : ∀ h1 h2 : ZMod N,
            (∑ h3 : ZMod N, ∑ h4 : ZMod N,
              u3Prod (fun b1 b2 b3 => f false b1 b2 b3) x h1 h2 h3 *
              star (u3Prod (fun b1 b2 b3 => f true b1 b2 b3) (x + h4) h1 h2 h3)) =
            (∑ h4 : ZMod N, ∑ h3 : ZMod N,
              u3Prod (fun b1 b2 b3 => f false b1 b2 b3) x h1 h2 h3 *
              star (u3Prod (fun b1 b2 b3 => f true b1 b2 b3) (x + h4) h1 h2 h3)) :=
          fun _ _ => Finset.sum_comm
        simp_rw [hstep]
        have hstep2 : ∀ h1 : ZMod N,
            (∑ h2 : ZMod N, ∑ h4 : ZMod N, ∑ h3 : ZMod N,
              u3Prod (fun b1 b2 b3 => f false b1 b2 b3) x h1 h2 h3 *
              star (u3Prod (fun b1 b2 b3 => f true b1 b2 b3) (x + h4) h1 h2 h3)) =
            (∑ h4 : ZMod N, ∑ h2 : ZMod N, ∑ h3 : ZMod N,
              u3Prod (fun b1 b2 b3 => f false b1 b2 b3) x h1 h2 h3 *
              star (u3Prod (fun b1 b2 b3 => f true b1 b2 b3) (x + h4) h1 h2 h3)) :=
          fun _ => Finset.sum_comm
        simp_rw [hstep2]
        exact Finset.sum_comm
    _ = ∑ k1, ∑ k2, ∑ k3, ∑ k4,
        u3Prod (fun b1 b2 b3 => f b1 b2 b3 false) x k1 k2 k3 *
        star (u3Prod (fun b1 b2 b3 => f b1 b2 b3 true) (x + k4) k1 k2 k3) := by
        refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ =>
          Finset.sum_congr rfl fun k3 _ => Finset.sum_congr rfl fun k4 _ => ?_
        simp only [u3Prod, star_mul, star_star]
        have e2 : x + k2 + k4 = x + k4 + k2 := by ring
        have e3 : x + k3 + k4 = x + k4 + k3 := by ring
        have e4 : x + k2 + k3 + k4 = x + k4 + k2 + k3 := by ring
        have e8 : x + k1 + k4 = x + k4 + k1 := by ring
        have e9 : x + k1 + k2 + k4 = x + k4 + k1 + k2 := by ring
        have e10 : x + k1 + k3 + k4 = x + k4 + k1 + k3 := by ring
        have e11 : x + k1 + k2 + k3 + k4 = x + k4 + k1 + k2 + k3 := by ring
        rw [e2, e3, e4, e8, e9, e10, e11]
        ring

/-- **4-Axis Gowers–Cauchy–Schwarz Inequality** (uniform-bound form):
If every corner function `f b1 b2 b3 b4` satisfies `‖u4Sum (f b1 b2 b3 b4)‖ ≤ M` (with `0 ≤ M`),
then `‖u4Cube f‖ ≤ M`. -/
theorem gowers_cauchy_schwarz_u4_le {N : ℕ} [NeZero N]
    (f : Bool → Bool → Bool → Bool → ZMod N → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ b1 b2 b3 b4, ‖u4Sum (f b1 b2 b3 b4)‖ ≤ M) :
    ‖u4Cube f‖ ≤ M := by
  have hstep : ∀ (a b c : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c → a ^ 2 ≤ b * c → b ≤ M → c ≤ M → a ≤ M := by
    intro a b c ha hb hc hle hbM hcM
    have h1 : a ^ 2 ≤ M ^ 2 := by
      calc a ^ 2 ≤ b * c := hle
        _ ≤ M * M := mul_le_mul hbM hcM hc hM
        _ = M ^ 2 := (sq M).symm
    nlinarith
  have h4 : ∀ c4 c1 c2 c3,
      ‖u4Cube (fun _ _ _ _ => f c1 c2 c3 c4)‖ ≤ M := by
    intro c4 c1 c2 c3
    rw [u4Cube_const_eq_u4Sum]
    exact hbound c1 c2 c3 c4
  have h3 : ∀ c4 c1 c2,
      ‖u4Cube (fun b1 _ _ _ => f c1 c2 b1 c4)‖ ≤ M := by
    intro c4 c1 c2
    have hrot : u4Cube (fun _ _ _ b4 => f c1 c2 b4 c4) =
        u4Cube (fun b1 _ _ _ => f c1 c2 b1 c4) :=
      u4Cube_rot (fun b1 _ _ _ => f c1 c2 b1 c4)
    rw [← hrot]
    exact hstep _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (u4Cube_cs_axis4 (fun _ _ _ b4 => f c1 c2 b4 c4))
      (h4 c4 c1 c2 false) (h4 c4 c1 c2 true)
  have h2 : ∀ c4 c1,
      ‖u4Cube (fun b1 b2 _ _ => f c1 b1 b2 c4)‖ ≤ M := by
    intro c4 c1
    have hrot : u4Cube (fun b1 _ _ b4 => f c1 b4 b1 c4) =
        u4Cube (fun b1 b2 _ _ => f c1 b1 b2 c4) :=
      u4Cube_rot (fun b1 b2 _ _ => f c1 b1 b2 c4)
    rw [← hrot]
    exact hstep _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (u4Cube_cs_axis4 (fun b1 _ _ b4 => f c1 b4 b1 c4))
      (h3 c4 c1 false) (h3 c4 c1 true)
  have h1 : ∀ c4,
      ‖u4Cube (fun b1 b2 b3 _ => f b1 b2 b3 c4)‖ ≤ M := by
    intro c4
    have hrot : u4Cube (fun b1 b2 _ b4 => f b4 b1 b2 c4) =
        u4Cube (fun b1 b2 b3 _ => f b1 b2 b3 c4) :=
      u4Cube_rot (fun b1 b2 b3 _ => f b1 b2 b3 c4)
    rw [← hrot]
    exact hstep _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (u4Cube_cs_axis4 (fun b1 b2 _ b4 => f b4 b1 b2 c4))
      (h2 c4 false) (h2 c4 true)
  exact hstep _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (u4Cube_cs_axis4 f) (h1 false) (h1 true)

/-! ## Section 5: Subgroup-to-Quotient `U^4` Reduction on `ZMod (g ^ K)` -/

/-- Exact base-`g` digit-sum split: for `g ≥ 2` and `r < g ^ V`,
`s_g(r + g^V * q) = s_g(r) + s_g(q)`. -/
lemma digits_sum_add_pow_mul {g : ℕ} (hg : 2 ≤ g) :
    ∀ (V r q : ℕ), r < g ^ V →
      (Nat.digits g (r + g ^ V * q)).sum = (Nat.digits g r).sum + (Nat.digits g q).sum := by
  intro V
  induction V with
  | zero =>
    intro r q hr
    have hr0 : r = 0 := by simp at hr; omega
    subst hr0; simp
  | succ V ih =>
    intro r q hr
    have hg1 : 1 < g := by omega
    have hg0 : 0 < g := by omega
    by_cases hzero : r + g ^ (V + 1) * q = 0
    · have hr0 : r = 0 := by omega
      have hq0 : q = 0 := by
        have hgp : 0 < g ^ (V + 1) := pow_pos hg0 _
        nlinarith
      subst hr0; subst hq0; simp
    · have hpos : 0 < r + g ^ (V + 1) * q := Nat.pos_of_ne_zero hzero
      rw [Nat.digits_def' hg1 hpos, List.sum_cons]
      have hpow : g ^ (V + 1) = g * g ^ V := by rw [pow_succ']
      have hmod : (r + g ^ (V + 1) * q) % g = r % g := by
        rw [hpow, mul_assoc, Nat.add_mul_mod_self_left]
      have hdiv : (r + g ^ (V + 1) * q) / g = r / g + g ^ V * q := by
        rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ hg0]
      have hrdiv : r / g < g ^ V := (Nat.div_lt_iff_lt_mul hg0).2 (by rw [mul_comm, ← hpow]; exact hr)
      rw [hmod, hdiv, ih (r / g) q hrdiv]
      by_cases hr0 : r = 0
      · subst hr0; simp
      · rw [Nat.digits_def' hg1 (Nat.pos_of_ne_zero hr0), List.sum_cons, add_assoc]

/-- Remainder identity `(r + M * m) % (M * N) = r + M * (m % N)` for `r < M`. -/
lemma add_mul_mod_mul {r M m N : ℕ} (hr : r < M) (hN : 0 < N) :
    (r + M * m) % (M * N) = r + M * (m % N) := by
  have hdecomp : r + M * m = (r + M * (m % N)) + (M * N) * (m / N) := by
    have h1 := Nat.div_add_mod m N
    nlinarith
  rw [hdecomp, Nat.add_mul_mod_self_left]
  apply Nat.mod_eq_of_lt
  have hlt : m % N + 1 ≤ N := Nat.mod_lt m hN
  nlinarith

/-- Multiplicative splitting of `ψ_K` under `g^V`-shifts on `ZMod (g ^ K)`:
`ψ_K(a + g^V * t) = c(a) * ψ_{K-V}(a_hi + t)` where `‖c(a)‖ = 1`. -/
lemma psiK_add_pow_mul {g K V : ℕ} (hg : 2 ≤ g) (hVK : V ≤ K) (γ : ℝ)
    (a : ZMod (g ^ K)) (t : ZMod (g ^ (K - V))) :
    psiK g γ K (a + ((g ^ V : ℕ) : ZMod (g ^ K)) * ((t.val : ℕ) : ZMod (g ^ K))) =
      e (γ * ((Nat.digits g (a.val % g ^ V)).sum : ℝ)) *
      psiK g γ (K - V) (((a.val / g ^ V : ℕ) : ZMod (g ^ (K - V))) + t) := by
  have hg0 : 0 < g := by omega
  have hM : 0 < g ^ V := pow_pos hg0 V
  have hN : 0 < g ^ (K - V) := pow_pos hg0 (K - V)
  have hK : g ^ K = g ^ V * g ^ (K - V) := by
    rw [← pow_add, Nat.add_sub_of_le hVK]
  have : NeZero (g ^ K) := ⟨(pow_pos hg0 K).ne'⟩
  have : NeZero (g ^ (K - V)) := ⟨hN.ne'⟩
  have hval : (a + ((g ^ V : ℕ) : ZMod (g ^ K)) * ((t.val : ℕ) : ZMod (g ^ K))).val =
      a.val % g ^ V + g ^ V * (((a.val / g ^ V : ℕ) : ZMod (g ^ (K - V))) + t).val := by
    have h1 : (a + ((g ^ V : ℕ) : ZMod (g ^ K)) * ((t.val : ℕ) : ZMod (g ^ K))).val =
        (a.val + g ^ V * t.val) % g ^ K := by
      rw [ZMod.val_add, ZMod.val_mul, ZMod.val_natCast, ZMod.val_natCast]
      simp only [Nat.add_mod_mod, Nat.mod_mul_mod, Nat.mul_mod_mod]
    have h2 : a.val + g ^ V * t.val = a.val % g ^ V + g ^ V * (a.val / g ^ V + t.val) := by
      have := Nat.div_add_mod a.val (g ^ V)
      linarith
    have h3 : (((a.val / g ^ V : ℕ) : ZMod (g ^ (K - V))) + t).val =
        (a.val / g ^ V + t.val) % g ^ (K - V) := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_add_mod]
    rw [h1, h2, h3]
    have hmod_eq : (a.val % g ^ V + g ^ V * (a.val / g ^ V + t.val)) % g ^ K =
        (a.val % g ^ V + g ^ V * (a.val / g ^ V + t.val)) % (g ^ V * g ^ (K - V)) :=
      congrArg (fun m => (a.val % g ^ V + g ^ V * (a.val / g ^ V + t.val)) % m) hK
    rw [hmod_eq]
    exact add_mul_mod_mul (Nat.mod_lt a.val hM) hN
  unfold psiK s_gK
  rw [hval, digits_sum_add_pow_mul hg V (a.val % g ^ V) _ (Nat.mod_lt a.val hM)]
  push_cast
  rw [mul_add, e_add]

/-- Bézout witness: if `gcd(d.natAbs, g ^ K) ∣ g ^ V`, then `∃ e, d * e = g ^ V` in `ZMod (g ^ K)`. -/
lemma exists_mul_eq_pow_of_gcd_dvd {g K V : ℕ} {d : ℤ}
    (hdvd : Nat.gcd d.natAbs (g ^ K) ∣ g ^ V) :
    ∃ e : ZMod (g ^ K), (d : ZMod (g ^ K)) * e = ((g ^ V : ℕ) : ZMod (g ^ K)) := by
  rcases hdvd with ⟨m, hm⟩
  have hbez := Int.gcd_eq_gcd_ab d ((g ^ K : ℕ) : ℤ)
  have hgcd : Int.gcd d ((g ^ K : ℕ) : ℤ) = Nat.gcd d.natAbs (g ^ K) := by simp [Int.gcd]
  rw [hgcd] at hbez
  refine ⟨((m : ℤ) * Int.gcdA d ((g ^ K : ℕ) : ℤ) : ZMod (g ^ K)), ?_⟩
  have hcast := congrArg (fun z : ℤ => ((m : ℤ) * z : ZMod (g ^ K))) hbez
  have hL : ((m : ℤ) * ((Nat.gcd d.natAbs (g ^ K) : ℕ) : ℤ) : ZMod (g ^ K)) =
      ((g ^ V : ℕ) : ZMod (g ^ K)) := by
    rw [hm]; push_cast; ring
  have h0 : ((g ^ K : ℕ) : ZMod (g ^ K)) = 0 := ZMod.natCast_self (g ^ K)
  rw [hL] at hcast
  rw [hcast]
  simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, h0, zero_mul, add_zero]
  ring

/-- **Subgroup-to-Quotient `U^4` Reduction on `ZMod (g ^ K)`**:
If `g ≥ 2`, `V ≤ K`, and `gcd(d_i.natAbs, g ^ K) ∣ g ^ V` for `i = 1, 2, 3, 4`, then the
4-fold Gowers difference sum of `ψ_K` with scaled shifts `d_i * h_i` is bounded by
`(g ^ K)^5 * ‖ψ_{K-V}‖_{U^4(ℤ/g^{K-V}ℤ)}^{16}`. -/
theorem norm_u4_scaled_shifts_le_u4Pow16 {g K V : ℕ} (hg : 2 ≤ g) (hVK : V ≤ K) (γ : ℝ)
    {d1 d2 d3 d4 : ℤ}
    (hd1 : Nat.gcd d1.natAbs (g ^ K) ∣ g ^ V)
    (hd2 : Nat.gcd d2.natAbs (g ^ K) ∣ g ^ V)
    (hd3 : Nat.gcd d3.natAbs (g ^ K) ∣ g ^ V)
    (hd4 : Nat.gcd d4.natAbs (g ^ K) ∣ g ^ V) :
    haveI : NeZero (g ^ K) := ⟨(pow_pos (by omega : 0 < g) K).ne'⟩
    haveI : NeZero (g ^ (K - V)) := ⟨(pow_pos (by omega : 0 < g) (K - V)).ne'⟩
    ‖∑ x : ZMod (g ^ K), ∑ h1 : ZMod (g ^ K), ∑ h2 : ZMod (g ^ K),
        ∑ h3 : ZMod (g ^ K), ∑ h4 : ZMod (g ^ K),
      gowerDelta ((d4 : ZMod (g ^ K)) * h4)
        (gowerDelta ((d3 : ZMod (g ^ K)) * h3)
          (gowerDelta ((d2 : ZMod (g ^ K)) * h2)
            (gowerDelta ((d1 : ZMod (g ^ K)) * h1) (psiK g γ K)))) x‖
      ≤ ((g ^ K : ℕ) : ℝ) ^ 5 * u4Pow16 (psiK g γ (K - V)) := by
  set B := g ^ K
  set B' := g ^ (K - V)
  have : NeZero B := ⟨(pow_pos (by omega : 0 < g) K).ne'⟩
  have : NeZero B' := ⟨(pow_pos (by omega : 0 < g) (K - V)).ne'⟩
  set gV : ZMod B := ((g ^ V : ℕ) : ZMod B)
  obtain ⟨e1, he1⟩ := exists_mul_eq_pow_of_gcd_dvd hd1
  obtain ⟨e2, he2⟩ := exists_mul_eq_pow_of_gcd_dvd hd2
  obtain ⟨e3, he3⟩ := exists_mul_eq_pow_of_gcd_dvd hd3
  obtain ⟨e4, he4⟩ := exists_mul_eq_pow_of_gcd_dvd hd4
  set S : ℂ := ∑ x : ZMod B, ∑ h1 : ZMod B, ∑ h2 : ZMod B, ∑ h3 : ZMod B, ∑ h4 : ZMod B,
    u3Prod (fun _ _ _ => psiK g γ K) x ((d1 : ZMod B) * h1) ((d2 : ZMod B) * h2) ((d3 : ZMod B) * h3) *
    star (u3Prod (fun _ _ _ => psiK g γ K) (x + (d4 : ZMod B) * h4)
      ((d1 : ZMod B) * h1) ((d2 : ZMod B) * h2) ((d3 : ZMod B) * h3))
  have hS_eq : (∑ x : ZMod B, ∑ h1 : ZMod B, ∑ h2 : ZMod B, ∑ h3 : ZMod B, ∑ h4 : ZMod B,
      gowerDelta ((d4 : ZMod B) * h4) (gowerDelta ((d3 : ZMod B) * h3)
        (gowerDelta ((d2 : ZMod B) * h2) (gowerDelta ((d1 : ZMod B) * h1) (psiK g γ K)))) x) = S := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h1 _ =>
      Finset.sum_congr rfl fun h2 _ => Finset.sum_congr rfl fun h3 _ =>
      Finset.sum_congr rfl fun h4 _ => ?_
    set y1 := (d1 : ZMod B) * h1; set y2 := (d2 : ZMod B) * h2
    set y3 := (d3 : ZMod B) * h3; set y4 := (d4 : ZMod B) * h4
    simp only [u3Prod, gowerDelta, star_mul, star_star]
    have h12 : x + y2 + y1 = x + y1 + y2 := by ring
    have h13 : x + y3 + y1 = x + y1 + y3 := by ring
    have h23 : x + y3 + y2 = x + y2 + y3 := by ring
    have h123 : x + y3 + y2 + y1 = x + y1 + y2 + y3 := by ring
    have h124 : x + y4 + y2 + y1 = x + y4 + y1 + y2 := by ring
    have h134 : x + y4 + y3 + y1 = x + y4 + y1 + y3 := by ring
    have h234 : x + y4 + y3 + y2 = x + y4 + y2 + y3 := by ring
    have h1234 : x + y4 + y3 + y2 + y1 = x + y4 + y1 + y2 + y3 := by ring
    rw [h1234, h123, h124, h134, h234, h12, h13, h23]
    ring
  rw [hS_eq]
  -- Shift invariance: for any (w, u1, u2, u3, u4) : (ZMod B')^5, S equals the shifted 5-fold sum
  have hshift : ∀ w u1 u2 u3 u4 : ZMod B',
      S = ∑ x : ZMod B, ∑ h1 : ZMod B, ∑ h2 : ZMod B, ∑ h3 : ZMod B, ∑ h4 : ZMod B,
        u3Prod (fun _ _ _ => psiK g γ K) (x + gV * (w.val : ZMod B))
          ((d1 : ZMod B) * h1 + gV * (u1.val : ZMod B))
          ((d2 : ZMod B) * h2 + gV * (u2.val : ZMod B))
          ((d3 : ZMod B) * h3 + gV * (u3.val : ZMod B)) *
        star (u3Prod (fun _ _ _ => psiK g γ K)
          (x + gV * (w.val : ZMod B) + ((d4 : ZMod B) * h4 + gV * (u4.val : ZMod B)))
          ((d1 : ZMod B) * h1 + gV * (u1.val : ZMod B))
          ((d2 : ZMod B) * h2 + gV * (u2.val : ZMod B))
          ((d3 : ZMod B) * h3 + gV * (u3.val : ZMod B))) := by
    intro w u1 u2 u3 u4
    dsimp only [S]
    rw [← Fintype.sum_equiv (Equiv.addRight (gV * (w.val : ZMod B))) _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Fintype.sum_equiv (Equiv.addRight (e1 * (u1.val : ZMod B))) _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun h1 _ => ?_
    rw [← Fintype.sum_equiv (Equiv.addRight (e2 * (u2.val : ZMod B))) _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun h2 _ => ?_
    rw [← Fintype.sum_equiv (Equiv.addRight (e3 * (u3.val : ZMod B))) _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun h3 _ => ?_
    rw [← Fintype.sum_equiv (Equiv.addRight (e4 * (u4.val : ZMod B))) _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun h4 _ => ?_
    have hd1' : (d1 : ZMod B) * (h1 + e1 * (u1.val : ZMod B)) = (d1 : ZMod B) * h1 + gV * (u1.val : ZMod B) := by
      rw [mul_add, ← mul_assoc, he1]
    have hd2' : (d2 : ZMod B) * (h2 + e2 * (u2.val : ZMod B)) = (d2 : ZMod B) * h2 + gV * (u2.val : ZMod B) := by
      rw [mul_add, ← mul_assoc, he2]
    have hd3' : (d3 : ZMod B) * (h3 + e3 * (u3.val : ZMod B)) = (d3 : ZMod B) * h3 + gV * (u3.val : ZMod B) := by
      rw [mul_add, ← mul_assoc, he3]
    have hd4' : (d4 : ZMod B) * (h4 + e4 * (u4.val : ZMod B)) = (d4 : ZMod B) * h4 + gV * (u4.val : ZMod B) := by
      rw [mul_add, ← mul_assoc, he4]
    simp only [Equiv.coe_addRight, hd1', hd2', hd3', hd4']
  -- Define the corner family f_{x,h1,h2,h3,h4} on ZMod B'
  let corner : ZMod B → ZMod B → ZMod B → ZMod B → ZMod B →
      Bool → Bool → Bool → Bool → ZMod B' → ℂ :=
    fun x h1 h2 h3 h4 b1 b2 b3 b4 t =>
      let a : ZMod B := x + (if b1 then (d1 : ZMod B) * h1 else 0) +
        (if b2 then (d2 : ZMod B) * h2 else 0) +
        (if b3 then (d3 : ZMod B) * h3 else 0) +
        (if b4 then (d4 : ZMod B) * h4 else 0)
      e (γ * ((Nat.digits g (a.val % g ^ V)).sum : ℝ)) *
      psiK g γ (K - V) (((a.val / g ^ V : ℕ) : ZMod B') + t)
  have hpsi_corner : ∀ x h1 h2 h3 h4 (b1 b2 b3 b4 : Bool) (t : ZMod B'),
      psiK g γ K (x + (if b1 then (d1 : ZMod B) * h1 else 0) +
        (if b2 then (d2 : ZMod B) * h2 else 0) +
        (if b3 then (d3 : ZMod B) * h3 else 0) +
        (if b4 then (d4 : ZMod B) * h4 else 0) + gV * (t.val : ZMod B)) =
      corner x h1 h2 h3 h4 b1 b2 b3 b4 t := by
    intro x h1 h2 h3 h4 b1 b2 b3 b4 t
    exact psiK_add_pow_mul hg hVK γ _ t
  -- Helper: gV * (t1 + t2).val = gV * t1.val + gV * t2.val in ZMod B
  have hgV_add : ∀ t1 t2 : ZMod B',
      gV * ((t1 + t2).val : ZMod B) = gV * (t1.val : ZMod B) + gV * (t2.val : ZMod B) := by
    intro t1 t2
    have hK : g ^ K = g ^ V * g ^ (K - V) := by rw [← pow_add, Nat.add_sub_of_le hVK]
    have hmod : (t1 + t2).val = (t1.val + t2.val) % B' := ZMod.val_add t1 t2
    have hdiv : ∃ q : ℕ, t1.val + t2.val = B' * q + (t1.val + t2.val) % B' := by
      exact ⟨(t1.val + t2.val) / B', (Nat.div_add_mod _ _).symm⟩
    rcases hdiv with ⟨q, hq⟩
    have hcast : ((g ^ V * (t1.val + t2.val) : ℕ) : ZMod B) =
        ((g ^ V * ((t1.val + t2.val) % B') : ℕ) : ZMod B) := by
      conv_lhs => rw [hq]
      rw [mul_add, ← mul_assoc]
      have hB : ((g ^ V * B' : ℕ) : ZMod B) = 0 := by
        have : g ^ V * B' = B := hK.symm
        rw [this]; exact ZMod.natCast_self B
      push_cast
      rw [show (g ^ V : ZMod B) * (B' : ZMod B) = ((g ^ V * B' : ℕ) : ZMod B) by push_cast; rfl, hB]
      ring
    rw [hmod]
    calc gV * (((t1.val + t2.val) % B' : ℕ) : ZMod B)
        = ((g ^ V * ((t1.val + t2.val) % B') : ℕ) : ZMod B) := by dsimp only [gV]; push_cast; rfl
      _ = ((g ^ V * (t1.val + t2.val) : ℕ) : ZMod B) := hcast.symm
      _ = gV * (t1.val : ZMod B) + gV * (t2.val : ZMod B) := by dsimp only [gV]; push_cast; ring
  -- Averaging S over (ZMod B')^5 yields ∑_{x,h1,h2,h3,h4} u4Cube (corner x h1 h2 h3 h4)
  have havg : ((B' : ℂ) ^ 5) * S =
      ∑ x : ZMod B, ∑ h1 : ZMod B, ∑ h2 : ZMod B, ∑ h3 : ZMod B, ∑ h4 : ZMod B,
        u4Cube (corner x h1 h2 h3 h4) := by
    have hL : ((B' : ℂ) ^ 5) * S =
        ∑ w : ZMod B', ∑ u1 : ZMod B', ∑ u2 : ZMod B', ∑ u3 : ZMod B', ∑ u4 : ZMod B', S := by
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      ring
    rw [hL]
    trans (∑ w : ZMod B', ∑ u1 : ZMod B', ∑ u2 : ZMod B', ∑ u3 : ZMod B', ∑ u4 : ZMod B',
      ∑ x : ZMod B, ∑ h1 : ZMod B, ∑ h2 : ZMod B, ∑ h3 : ZMod B, ∑ h4 : ZMod B,
        u3Prod (fun _ _ _ => psiK g γ K) (x + gV * (w.val : ZMod B))
          ((d1 : ZMod B) * h1 + gV * (u1.val : ZMod B))
          ((d2 : ZMod B) * h2 + gV * (u2.val : ZMod B))
          ((d3 : ZMod B) * h3 + gV * (u3.val : ZMod B)) *
        star (u3Prod (fun _ _ _ => psiK g γ K)
          (x + gV * (w.val : ZMod B) + ((d4 : ZMod B) * h4 + gV * (u4.val : ZMod B)))
          ((d1 : ZMod B) * h1 + gV * (u1.val : ZMod B))
          ((d2 : ZMod B) * h2 + gV * (u2.val : ZMod B))
          ((d3 : ZMod B) * h3 + gV * (u3.val : ZMod B))))
    · refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u1 _ =>
        Finset.sum_congr rfl fun u2 _ => Finset.sum_congr rfl fun u3 _ =>
        Finset.sum_congr rfl fun u4 _ => hshift w u1 u2 u3 u4
    -- Swap the 5 outer sums (w, u1, u2, u3, u4) inside (x, h1, h2, h3, h4)
    let G : ZMod B' × ZMod B' × ZMod B' × ZMod B' × ZMod B' →
            ZMod B × ZMod B × ZMod B × ZMod B × ZMod B → ℂ := fun u p =>
      u3Prod (fun _ _ _ => psiK g γ K) (p.1 + gV * (u.1.val : ZMod B))
        ((d1 : ZMod B) * p.2.1 + gV * (u.2.1.val : ZMod B))
        ((d2 : ZMod B) * p.2.2.1 + gV * (u.2.2.1.val : ZMod B))
        ((d3 : ZMod B) * p.2.2.2.1 + gV * (u.2.2.2.1.val : ZMod B)) *
      star (u3Prod (fun _ _ _ => psiK g γ K)
        (p.1 + gV * (u.1.val : ZMod B) + ((d4 : ZMod B) * p.2.2.2.2 + gV * (u.2.2.2.2.val : ZMod B)))
        ((d1 : ZMod B) * p.2.1 + gV * (u.2.1.val : ZMod B))
        ((d2 : ZMod B) * p.2.2.1 + gV * (u.2.2.1.val : ZMod B))
        ((d3 : ZMod B) * p.2.2.2.1 + gV * (u.2.2.2.1.val : ZMod B)))
    have hswap : (∑ u : ZMod B' × ZMod B' × ZMod B' × ZMod B' × ZMod B',
          ∑ p : ZMod B × ZMod B × ZMod B × ZMod B × ZMod B, G u p) =
        ∑ p : ZMod B × ZMod B × ZMod B × ZMod B × ZMod B,
          ∑ u : ZMod B' × ZMod B' × ZMod B' × ZMod B' × ZMod B', G u p := Finset.sum_comm
    simp only [Fintype.sum_prod_type, G] at hswap
    rw [hswap]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h1 _ =>
      Finset.sum_congr rfl fun h2 _ => Finset.sum_congr rfl fun h3 _ =>
      Finset.sum_congr rfl fun h4 _ => ?_
    unfold u4Cube
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u1 _ =>
      Finset.sum_congr rfl fun u2 _ => Finset.sum_congr rfl fun u3 _ =>
      Finset.sum_congr rfl fun u4 _ => ?_
    have hc : ∀ (b1 b2 b3 b4 : Bool) (t : ZMod B'),
        corner x h1 h2 h3 h4 b1 b2 b3 b4 t =
        psiK g γ K (x + (if b1 then (d1 : ZMod B) * h1 else 0) +
          (if b2 then (d2 : ZMod B) * h2 else 0) +
          (if b3 then (d3 : ZMod B) * h3 else 0) +
          (if b4 then (d4 : ZMod B) * h4 else 0) + gV * (t.val : ZMod B)) :=
      fun b1 b2 b3 b4 t => (hpsi_corner x h1 h2 h3 h4 b1 b2 b3 b4 t).symm
    have hface : ∀ (b4 : Bool) (w' : ZMod B'),
        u3Prod (fun b1 b2 b3 => corner x h1 h2 h3 h4 b1 b2 b3 b4) w' u1 u2 u3 =
        u3Prod (fun _ _ _ => psiK g γ K)
          (x + (if b4 then (d4 : ZMod B) * h4 else 0) + gV * (w'.val : ZMod B))
          ((d1 : ZMod B) * h1 + gV * (u1.val : ZMod B))
          ((d2 : ZMod B) * h2 + gV * (u2.val : ZMod B))
          ((d3 : ZMod B) * h3 + gV * (u3.val : ZMod B)) := by
      intro b4 w'
      unfold u3Prod
      simp only [hc, Bool.false_eq_true, ite_false, ite_true, add_zero, hgV_add]
      have a1 : x + (d1 : ZMod B) * h1 + (if b4 = true then (d4 : ZMod B) * h4 else 0) +
          (gV * (w'.val : ZMod B) + gV * (u1.val : ZMod B)) =
          x + (if b4 = true then (d4 : ZMod B) * h4 else 0) + gV * (w'.val : ZMod B) +
          ((d1 : ZMod B) * h1 + gV * (u1.val : ZMod B)) := by ring
      have a2 : x + (d2 : ZMod B) * h2 + (if b4 = true then (d4 : ZMod B) * h4 else 0) +
          (gV * (w'.val : ZMod B) + gV * (u2.val : ZMod B)) =
          x + (if b4 = true then (d4 : ZMod B) * h4 else 0) + gV * (w'.val : ZMod B) +
          ((d2 : ZMod B) * h2 + gV * (u2.val : ZMod B)) := by ring
      have a12 : x + (d1 : ZMod B) * h1 + (d2 : ZMod B) * h2 + (if b4 = true then (d4 : ZMod B) * h4 else 0) +
          (gV * (w'.val : ZMod B) + gV * (u1.val : ZMod B) + gV * (u2.val : ZMod B)) =
          x + (if b4 = true then (d4 : ZMod B) * h4 else 0) + gV * (w'.val : ZMod B) +
          ((d1 : ZMod B) * h1 + gV * (u1.val : ZMod B)) + ((d2 : ZMod B) * h2 + gV * (u2.val : ZMod B)) := by ring
      have a3 : x + (d3 : ZMod B) * h3 + (if b4 = true then (d4 : ZMod B) * h4 else 0) +
          (gV * (w'.val : ZMod B) + gV * (u3.val : ZMod B)) =
          x + (if b4 = true then (d4 : ZMod B) * h4 else 0) + gV * (w'.val : ZMod B) +
          ((d3 : ZMod B) * h3 + gV * (u3.val : ZMod B)) := by ring
      have a13 : x + (d1 : ZMod B) * h1 + (d3 : ZMod B) * h3 + (if b4 = true then (d4 : ZMod B) * h4 else 0) +
          (gV * (w'.val : ZMod B) + gV * (u1.val : ZMod B) + gV * (u3.val : ZMod B)) =
          x + (if b4 = true then (d4 : ZMod B) * h4 else 0) + gV * (w'.val : ZMod B) +
          ((d1 : ZMod B) * h1 + gV * (u1.val : ZMod B)) + ((d3 : ZMod B) * h3 + gV * (u3.val : ZMod B)) := by ring
      have a23 : x + (d2 : ZMod B) * h2 + (d3 : ZMod B) * h3 + (if b4 = true then (d4 : ZMod B) * h4 else 0) +
          (gV * (w'.val : ZMod B) + gV * (u2.val : ZMod B) + gV * (u3.val : ZMod B)) =
          x + (if b4 = true then (d4 : ZMod B) * h4 else 0) + gV * (w'.val : ZMod B) +
          ((d2 : ZMod B) * h2 + gV * (u2.val : ZMod B)) + ((d3 : ZMod B) * h3 + gV * (u3.val : ZMod B)) := by ring
      have a123 : x + (d1 : ZMod B) * h1 + (d2 : ZMod B) * h2 + (d3 : ZMod B) * h3 +
          (if b4 = true then (d4 : ZMod B) * h4 else 0) +
          (gV * (w'.val : ZMod B) + gV * (u1.val : ZMod B) + gV * (u2.val : ZMod B) + gV * (u3.val : ZMod B)) =
          x + (if b4 = true then (d4 : ZMod B) * h4 else 0) + gV * (w'.val : ZMod B) +
          ((d1 : ZMod B) * h1 + gV * (u1.val : ZMod B)) +
          ((d2 : ZMod B) * h2 + gV * (u2.val : ZMod B)) + ((d3 : ZMod B) * h3 + gV * (u3.val : ZMod B)) := by ring
      rw [a1, a2, a12, a3, a13, a23, a123]
    rw [hface false w, hface true (w + u4)]
    simp only [Bool.false_eq_true, ite_false, ite_true, add_zero, hgV_add]
    have h4eq : x + (d4 : ZMod B) * h4 + (gV * (w.val : ZMod B) + gV * (u4.val : ZMod B)) =
        x + gV * (w.val : ZMod B) + ((d4 : ZMod B) * h4 + gV * (u4.val : ZMod B)) := by ring
    rw [h4eq]
  -- Bound each u4Cube (corner x h1 h2 h3 h4) by (u4Sum (psiK g γ (K - V))).re via GCS
  have hcube_le : ∀ x h1 h2 h3 h4 : ZMod B,
      ‖u4Cube (corner x h1 h2 h3 h4)‖ ≤ (u4Sum (psiK g γ (K - V))).re := by
    intro x h1 h2 h3 h4
    refine gowers_cauchy_schwarz_u4_le (corner x h1 h2 h3 h4) (u4Sum_re_nonneg _) ?_
    intro b1 b2 b3 b4
    have htr : u4Sum (corner x h1 h2 h3 h4 b1 b2 b3 b4) = u4Sum (psiK g γ (K - V)) := by
      let a : ZMod B := x + (if b1 then (d1 : ZMod B) * h1 else 0) +
        (if b2 then (d2 : ZMod B) * h2 else 0) +
        (if b3 then (d3 : ZMod B) * h3 else 0) +
        (if b4 then (d4 : ZMod B) * h4 else 0)
      have hfun : corner x h1 h2 h3 h4 b1 b2 b3 b4 =
          (fun t : ZMod B' => e (γ * ((Nat.digits g (a.val % g ^ V)).sum : ℝ)) *
          psiK g γ (K - V) (t + ((a.val / g ^ V : ℕ) : ZMod B'))) := by
        ext t; dsimp only [corner]; rw [add_comm _ t]
      rw [hfun]
      exact u4Sum_mul_translate _ (norm_e _) _ _
    rw [htr, norm_u4Sum_eq_re]
  have hnorm_avg : ((B' : ℝ) ^ 5) * ‖S‖ ≤ ((B : ℝ) ^ 5) * (u4Sum (psiK g γ (K - V))).re := by
    have h1 : ‖((B' : ℂ) ^ 5) * S‖ = ((B' : ℝ) ^ 5) * ‖S‖ := by
      rw [norm_mul, norm_pow, Complex.norm_natCast]
    rw [← h1, havg]
    calc ‖∑ x : ZMod B, ∑ h1 : ZMod B, ∑ h2 : ZMod B, ∑ h3 : ZMod B, ∑ h4 : ZMod B,
          u4Cube (corner x h1 h2 h3 h4)‖
        ≤ ∑ x : ZMod B, ‖∑ h1 : ZMod B, ∑ h2 : ZMod B, ∑ h3 : ZMod B, ∑ h4 : ZMod B,
          u4Cube (corner x h1 h2 h3 h4)‖ := norm_sum_le _ _
      _ ≤ ∑ x : ZMod B, ∑ h1 : ZMod B, ∑ h2 : ZMod B, ∑ h3 : ZMod B, ∑ h4 : ZMod B,
          ‖u4Cube (corner x h1 h2 h3 h4)‖ := by
          refine Finset.sum_le_sum fun x _ => le_trans (norm_sum_le _ _) ?_
          refine Finset.sum_le_sum fun h1 _ => le_trans (norm_sum_le _ _) ?_
          refine Finset.sum_le_sum fun h2 _ => le_trans (norm_sum_le _ _) ?_
          refine Finset.sum_le_sum fun h3 _ => norm_sum_le _ _
      _ ≤ ∑ _x : ZMod B, ∑ _h1 : ZMod B, ∑ _h2 : ZMod B, ∑ _h3 : ZMod B, ∑ _h4 : ZMod B,
          (u4Sum (psiK g γ (K - V))).re := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun h1 _ =>
            Finset.sum_le_sum fun h2 _ => Finset.sum_le_sum fun h3 _ =>
            Finset.sum_le_sum fun h4 _ => hcube_le x h1 h2 h3 h4
      _ = ((B : ℝ) ^ 5) * (u4Sum (psiK g γ (K - V))).re := by
          simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
          ring
  have hB'pos : (0 : ℝ) < (B' : ℝ) ^ 5 := by positivity
  unfold u4Pow16
  rw [mul_div_assoc', le_div_iff₀ hB'pos, mul_comm]
  exact hnorm_avg

/-! ## Section 6A: DFT Inversion, Weighted 8th-Power Jensen, `c_3`-Density, and 3-Step CS -/

/-- Exact discrete Fourier inversion on `Finset.range N` for `D13W02Appendix.dft`. -/
lemma dft_inversion {N : ℕ} (hN : 0 < N) (φ : ℕ → ℂ) {x : ℕ} (hx : x < N) :
    φ x = ∑ r ∈ Finset.range N, dft N φ r * e (((r * x : ℕ) : ℝ) / (N : ℝ)) := by
  have : NeZero N := ⟨hN.ne'⟩
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  unfold dft
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ y ∈ Finset.range N,
      (∑ r ∈ Finset.range N,
        1 / (N : ℂ) * (φ y * e (-((r * y : ℕ) : ℝ) / (N : ℝ))) * e (((r * x : ℕ) : ℝ) / (N : ℝ))) =
      if y = x then φ y else 0 := by
    intro y hy
    have hyN : y < N := Finset.mem_range.1 hy
    have hpull : (∑ r ∈ Finset.range N,
        1 / (N : ℂ) * (φ y * e (-((r * y : ℕ) : ℝ) / (N : ℝ))) * e (((r * x : ℕ) : ℝ) / (N : ℝ))) =
        (φ y / (N : ℂ)) * ∑ r ∈ Finset.range N, e (((x : ℝ) - (y : ℝ)) / (N : ℝ) * (r : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hexp : e (-((r * y : ℕ) : ℝ) / (N : ℝ)) * e (((r * x : ℕ) : ℝ) / (N : ℝ)) =
          e (((x : ℝ) - (y : ℝ)) / (N : ℝ) * (r : ℝ)) := by
        rw [← e_add]; congr 1; push_cast; ring
      calc 1 / (N : ℂ) * (φ y * e (-((r * y : ℕ) : ℝ) / (N : ℝ))) * e (((r * x : ℕ) : ℝ) / (N : ℝ))
          = (φ y / (N : ℂ)) * (e (-((r * y : ℕ) : ℝ) / (N : ℝ)) * e (((r * x : ℕ) : ℝ) / (N : ℝ))) := by ring
        _ = (φ y / (N : ℂ)) * e (((x : ℝ) - (y : ℝ)) / (N : ℝ) * (r : ℝ)) := by rw [hexp]
    rw [hpull]
    by_cases hyx : y = x
    · subst hyx
      simp only [sub_self, zero_div, zero_mul, ↓reduceIte]
      have he0 : e 0 = 1 := by simp [e]
      simp_rw [he0]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      field_simp [hN0]
    · simp only [hyx, ↓reduceIte]
      set ξ : ℝ := ((x : ℝ) - (y : ℝ)) / (N : ℝ)
      have hpow : ∀ r : ℕ, e (ξ * (r : ℝ)) = (e ξ) ^ r := by
        intro r
        induction r with
        | zero => simp [e]
        | succ k ih => rw [pow_succ, ← ih, ← e_add]; congr 1; push_cast; ring
      have hne : e ξ ≠ 1 := by
        intro h1
        have hge := DigitSums.D13W02Appendix.norm_e_sub_one_ge ξ
        rw [h1, sub_self, norm_zero] at hge
        have hdist : 0 < DigitSums.D13W02Appendix.distInt ξ := by
          unfold DigitSums.D13W02Appendix.distInt
          have hξ_ne : ξ ≠ (round ξ : ℝ) := by
            intro hEq
            have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
            have hmul : (x : ℝ) - (y : ℝ) = (round ξ : ℝ) * (N : ℝ) := by
              dsimp [ξ] at hEq; exact (div_eq_iff hNpos.ne').1 hEq
            have hint : (x : ℤ) - (y : ℤ) = round ξ * (N : ℤ) := by exact_mod_cast hmul
            have h1lt : |(x : ℤ) - (y : ℤ)| < (N : ℤ) := by
              rw [abs_lt]; omega
            have h2ge : (N : ℤ) ≤ |round ξ * (N : ℤ)| := by
              have hrne : round ξ ≠ 0 := by
                intro h0; rw [h0, zero_mul] at hint; omega
              rw [abs_mul, abs_of_pos (show (0 : ℤ) < (N : ℤ) by omega)]
              have : 1 ≤ |round ξ| := Int.one_le_abs hrne
              nlinarith
            rw [hint] at h1lt; linarith
          exact abs_pos.2 (sub_ne_zero.2 hξ_ne)
        linarith
      have hNpow : (e ξ) ^ N = 1 := by
        rw [← hpow N]
        have : ξ * (N : ℝ) = (((x : ℤ) - (y : ℤ) : ℤ) : ℝ) := by
          dsimp [ξ]; push_cast; field_simp [Nat.cast_ne_zero.2 hN.ne']
        rw [this, e_int]
      simp_rw [hpow]
      rw [geom_sum_eq hne, hNpow, sub_self, zero_div, mul_zero]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.range N) x φ]
  simp [Finset.mem_range.2 hx]

/-- DFT `L^1` bound for linear phases valid for all `N ≥ 1` (wrapping `lem_app_dft_l1_phase`). -/
lemma dft_l1_phase_le {N : ℕ} (hN : 1 ≤ N) (β : ℝ) :
    ∑ r ∈ Finset.range N, ‖dft N (fun x => e (β * (x : ℝ))) r‖ ≤ 3 + Real.log (N : ℝ) := by
  by_cases h2 : 2 ≤ N
  · exact lem_app_dft_l1_phase N h2 β
  · have hN1 : N = 1 := by omega
    subst hN1
    simp [dft, norm_e]

/-- DFT `L^1` bound for interval indicators valid for all `N ≥ 1` (wrapping `lem_app_dft_l1_interval`). -/
lemma dft_l1_interval_le {N a b : ℕ} (hN : 1 ≤ N) (hab : a ≤ b) (hb : b ≤ N) :
    ∑ r ∈ Finset.range N, ‖dft N (fun x => if a ≤ x ∧ x < b then (1 : ℂ) else 0) r‖ ≤
      3 + Real.log (N : ℝ) := by
  by_cases h2 : 2 ≤ N
  · exact lem_app_dft_l1_interval N a b h2 hab hb
  · have hN1 : N = 1 := by omega
    subst hN1
    simp only [Finset.range_one, Finset.sum_singleton, dft, Nat.cast_one, div_one, one_mul,
      mul_zero, CharP.cast_eq_zero, neg_zero]
    have he0 : e 0 = 1 := by simp [e]
    rw [he0, mul_one]
    split_ifs <;> norm_num

/-- Weighted 8th-power Jensen/Hölder inequality via 3 applications of Cauchy–Schwarz:
`(∑ i ∈ s, w i * a i) ^ 8 ≤ (∑ i ∈ s, w i) ^ 7 * ∑ i ∈ s, w i * (a i) ^ 8`. -/
lemma pow_eight_weighted_sum_le {ι : Type*} (s : Finset ι) (w a : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, w i * a i) ^ 8 ≤ (∑ i ∈ s, w i) ^ 7 * ∑ i ∈ s, w i * (a i) ^ 8 := by
  have hwcs : ∀ f : ι → ℝ, (∀ i ∈ s, 0 ≤ f i) →
      (∑ i ∈ s, w i * f i) ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * (f i) ^ 2 := by
    intro f _
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i))
      (fun i => Real.sqrt (w i) * f i)
    have hL : ∑ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * f i) = ∑ i ∈ s, w i * f i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
    have hR1 : ∑ i ∈ s, Real.sqrt (w i) ^ 2 = ∑ i ∈ s, w i :=
      Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hw i hi)
    have hR2 : ∑ i ∈ s, (Real.sqrt (w i) * f i) ^ 2 = ∑ i ∈ s, w i * (f i) ^ 2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mul_pow, Real.sq_sqrt (hw i hi)]
    rwa [hL, hR1, hR2] at h1
  set W := ∑ i ∈ s, w i
  have hW : 0 ≤ W := Finset.sum_nonneg hw
  have h1 : (∑ i ∈ s, w i * a i) ^ 2 ≤ W * ∑ i ∈ s, w i * (a i) ^ 2 := hwcs a ha
  have h2 : (∑ i ∈ s, w i * (a i) ^ 2) ^ 2 ≤ W * ∑ i ∈ s, w i * (a i) ^ 4 := by
    have hsq2 : ∀ i, ((a i) ^ 2) ^ 2 = (a i) ^ 4 := fun i => by ring
    have h2' := hwcs (fun i => (a i) ^ 2) (fun i _ => sq_nonneg (a i))
    simpa only [hsq2] using h2'
  have h3 : (∑ i ∈ s, w i * (a i) ^ 4) ^ 2 ≤ W * ∑ i ∈ s, w i * (a i) ^ 8 := by
    have hsq4 : ∀ i, ((a i) ^ 4) ^ 2 = (a i) ^ 8 := fun i => by ring
    have h4nn : ∀ i ∈ s, 0 ≤ (a i) ^ 4 := fun i hi => pow_nonneg (ha i hi) 4
    have h3' := hwcs (fun i => (a i) ^ 4) h4nn
    simpa only [hsq4] using h3'
  have hS1 : 0 ≤ ∑ i ∈ s, w i * a i := Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (ha i hi)
  have hS2 : 0 ≤ ∑ i ∈ s, w i * (a i) ^ 2 := Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hS4 : 0 ≤ ∑ i ∈ s, w i * (a i) ^ 4 := Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (by positivity)
  have h4 : (∑ i ∈ s, w i * a i) ^ 4 ≤ W ^ 3 * ∑ i ∈ s, w i * (a i) ^ 4 := by
    calc (∑ i ∈ s, w i * a i) ^ 4
        = ((∑ i ∈ s, w i * a i) ^ 2) ^ 2 := by ring
      _ ≤ (W * ∑ i ∈ s, w i * (a i) ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
      _ = W ^ 2 * (∑ i ∈ s, w i * (a i) ^ 2) ^ 2 := by ring
      _ ≤ W ^ 2 * (W * ∑ i ∈ s, w i * (a i) ^ 4) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = W ^ 3 * ∑ i ∈ s, w i * (a i) ^ 4 := by ring
  calc (∑ i ∈ s, w i * a i) ^ 8
      = ((∑ i ∈ s, w i * a i) ^ 4) ^ 2 := by ring
    _ ≤ (W ^ 3 * ∑ i ∈ s, w i * (a i) ^ 4) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
    _ = W ^ 6 * (∑ i ∈ s, w i * (a i) ^ 4) ^ 2 := by ring
    _ ≤ W ^ 6 * (W * ∑ i ∈ s, w i * (a i) ^ 8) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = W ^ 7 * ∑ i ∈ s, w i * (a i) ^ 8 := by ring

/-- `c_3`-density bound for `lem:bilinear_halfscale_u4`:
If `g ≥ 2`, `d0 ∣ g ^ e0`, `e0 ≤ V < K`, `gcd(q0.natAbs, g) = 1`, then the number of
`u ∈ range (g ^ K)` with `v_g^*(q0 * (d0 * u + r0)) > V` is at most
`ω(g) * (g ^ K) / 2 ^ (V - e0)`. -/
theorem card_vgStarGt_c3_le {g K V e0 d0 r0 : ℕ} {q0 : ℤ}
    (hg : 2 ≤ g) (hd0 : d0 ∣ g ^ e0) (he0V : e0 ≤ V) (hVK : V < K)
    (hcop : Nat.Coprime q0.natAbs g) :
    (((Finset.range (g ^ K)).filter
      (fun u : ℕ => vgStarGt g (q0 * ((d0 : ℤ) * (u : ℤ) + (r0 : ℤ))) V)).card : ℝ) ≤
      (g.primeFactors.card : ℝ) * ((g ^ K : ℕ) : ℝ) / (2 : ℝ) ^ (V - e0) := by
  have hg0 : g ≠ 0 := by omega
  have hd0_pos : 0 < d0 := Nat.pos_of_dvd_of_pos hd0 (pow_pos (by omega : 0 < g) e0)
  have hsub : (Finset.range (g ^ K)).filter
      (fun u : ℕ => vgStarGt g (q0 * ((d0 : ℤ) * (u : ℤ) + (r0 : ℤ))) V) ⊆
      g.primeFactors.biUnion (fun p =>
        (Finset.range (g ^ K)).filter (fun u : ℕ =>
          ((p ^ (V * g.factorization p + 1) : ℕ) : ℤ) ∣ (d0 : ℤ) * (u : ℤ) + (r0 : ℤ))) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_biUnion] at hu ⊢
    obtain ⟨p, hp, hdvd⟩ := (vgStarGt_iff_exists_prime_dvd hg _ V).1 hu.2
    have hp' := Nat.mem_primeFactors.1 hp
    have hcop_m : Nat.Coprime (p ^ (V * g.factorization p + 1)) q0.natAbs :=
      ((Nat.Coprime.coprime_dvd_right hp'.2.1 hcop).symm).pow_left _
    rw [Int.natAbs_mul] at hdvd
    have hdvd' : p ^ (V * g.factorization p + 1) ∣ ((d0 : ℤ) * (u : ℤ) + (r0 : ℤ)).natAbs :=
      hcop_m.dvd_of_dvd_mul_left hdvd
    exact ⟨p, hp, hu.1, Int.natCast_dvd.2 hdvd'⟩
  have hcard_le : ((Finset.range (g ^ K)).filter
      (fun u : ℕ => vgStarGt g (q0 * ((d0 : ℤ) * (u : ℤ) + (r0 : ℤ))) V)).card ≤
      ∑ p ∈ g.primeFactors,
        ((Finset.range (g ^ K)).filter (fun u : ℕ =>
          ((p ^ (V * g.factorization p + 1) : ℕ) : ℤ) ∣ (d0 : ℤ) * (u : ℤ) + (r0 : ℤ))).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hcast : (((Finset.range (g ^ K)).filter
      (fun u : ℕ => vgStarGt g (q0 * ((d0 : ℤ) * (u : ℤ) + (r0 : ℤ))) V)).card : ℝ) ≤
      ∑ p ∈ g.primeFactors,
        ((((Finset.range (g ^ K)).filter (fun u : ℕ =>
          ((p ^ (V * g.factorization p + 1) : ℕ) : ℤ) ∣ (d0 : ℤ) * (u : ℤ) + (r0 : ℤ))).card : ℕ) : ℝ) := by
    exact_mod_cast hcard_le
  refine le_trans hcast ?_
  have hterm : ∀ p ∈ g.primeFactors,
      ((((Finset.range (g ^ K)).filter (fun u : ℕ =>
        ((p ^ (V * g.factorization p + 1) : ℕ) : ℤ) ∣ (d0 : ℤ) * (u : ℤ) + (r0 : ℤ))).card : ℕ) : ℝ) ≤
      ((g ^ K : ℕ) : ℝ) / (2 : ℝ) ^ (V - e0) := by
    intro p hp
    have hp' := Nat.mem_primeFactors.1 hp
    have hvpg : 1 ≤ g.factorization p := Nat.Prime.factorization_pos_of_dvd hp'.1 hg0 hp'.2.1
    set a := d0.factorization p
    have ha_le : a ≤ e0 * g.factorization p := by
      have hfac := (Nat.factorization_le_iff_dvd hd0_pos.ne' (pow_ne_zero e0 hg0)).2 hd0 p
      simpa [Nat.factorization_pow] using hfac
    have ha_leV : a ≤ V * g.factorization p := le_trans ha_le (Nat.mul_le_mul_right _ he0V)
    set dp := p ^ a
    set m := p ^ (V * g.factorization p + 1)
    set m' := p ^ (V * g.factorization p + 1 - a)
    have hdp_pos : 0 < dp := pow_pos hp'.1.pos a
    have hm'_pos : 0 < m' := pow_pos hp'.1.pos _
    have hdp_dvd_d0 : dp ∣ d0 := Nat.ordProj_dvd d0 p
    have hm_eq : m = dp * m' := by
      dsimp [m, dp, m']; rw [← pow_add, Nat.add_sub_of_le (by omega)]
    by_cases hdp_r0 : dp ∣ r0
    · set d0' := d0 / dp
      set r0' := r0 / dp
      have hd0_eq : d0 = dp * d0' := (Nat.mul_div_cancel' hdp_dvd_d0).symm
      have hr0_eq : r0 = dp * r0' := (Nat.mul_div_cancel' hdp_r0).symm
      have hcop_d0' : Nat.Coprime ((d0' : ℤ).natAbs) m' := by
        simp only [Int.natAbs_natCast]
        refine Nat.Coprime.pow_right _ ?_
        rw [Nat.coprime_comm, hp'.1.coprime_iff_not_dvd]
        intro hpd
        have hpow_dvd : p ^ (a + 1) ∣ d0 := by
          rcases hpd with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          calc d0 = dp * d0' := hd0_eq
            _ = p ^ a * (p * k) := by rw [hk]
            _ = p ^ (a + 1) * k := by rw [pow_succ]; ring
        have hle := (hp'.1.pow_dvd_iff_le_factorization hd0_pos.ne').1 hpow_dvd
        omega
      have hm'_dvd : m' ∣ g ^ K := by
        have hm_dvd : m ∣ g ^ K := by
          have h1 : V * g.factorization p + 1 ≤ K * g.factorization p := by
            have : (V + 1) * g.factorization p ≤ K * g.factorization p := Nat.mul_le_mul_right _ (by omega)
            have : (V + 1) * g.factorization p = V * g.factorization p + g.factorization p := by ring
            omega
          have h2 : p ^ (K * g.factorization p) ∣ g ^ K := by
            rw [mul_comm, pow_mul]
            exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd g p) K
          exact dvd_trans (Nat.pow_dvd_pow p h1) h2
        exact dvd_trans ⟨dp, by rw [mul_comm]; exact hm_eq⟩ hm_dvd
      have hfilt_eq : (Finset.range (g ^ K)).filter (fun u : ℕ =>
            (m : ℤ) ∣ (d0 : ℤ) * (u : ℤ) + (r0 : ℤ)) =
          (Finset.range (g ^ K)).filter (fun u : ℕ =>
            (m' : ℤ) ∣ (d0' : ℤ) * (u : ℤ) + (r0' : ℤ)) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_range]
        refine and_congr_right fun _ => ?_
        have hL : (m : ℤ) = (dp : ℤ) * (m' : ℤ) := by exact_mod_cast hm_eq
        have hR : (d0 : ℤ) * (u : ℤ) + (r0 : ℤ) = (dp : ℤ) * ((d0' : ℤ) * (u : ℤ) + (r0' : ℤ)) := by
          have h1 : (d0 : ℤ) = (dp : ℤ) * (d0' : ℤ) := by exact_mod_cast hd0_eq
          have h2 : (r0 : ℤ) = (dp : ℤ) * (r0' : ℤ) := by exact_mod_cast hr0_eq
          rw [h1, h2]; ring
        rw [hL, hR]
        exact mul_dvd_mul_iff_left (Nat.cast_ne_zero.2 hdp_pos.ne')
      rw [hfilt_eq, card_linear_cong_range hm'_pos hm'_dvd hcop_d0']
      have hdiv_le : ((g ^ K / m' : ℕ) : ℝ) ≤ ((g ^ K : ℕ) : ℝ) / (m' : ℝ) := Nat.cast_div_le
      have h2_le : (2 : ℝ) ^ (V - e0) ≤ (m' : ℝ) := by
        have hnat : 2 ^ (V - e0) ≤ m' := by
          have hexp : V - e0 ≤ V * g.factorization p + 1 - a := by
            have h1 : (V - e0) * g.factorization p = V * g.factorization p - e0 * g.factorization p :=
              Nat.sub_mul V e0 (g.factorization p)
            have h2 : V - e0 ≤ (V - e0) * g.factorization p := Nat.le_mul_of_pos_right _ hvpg
            omega
          calc 2 ^ (V - e0) ≤ p ^ (V - e0) := Nat.pow_le_pow_left hp'.1.two_le _
            _ ≤ m' := Nat.pow_le_pow_right hp'.1.pos hexp
        exact_mod_cast hnat
      exact le_trans hdiv_le (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) h2_le)
    · have hempty : (Finset.range (g ^ K)).filter (fun u : ℕ =>
          (m : ℤ) ∣ (d0 : ℤ) * (u : ℤ) + (r0 : ℤ)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro u _ hdvd
        have hdp_dvd_sum : (dp : ℤ) ∣ (d0 : ℤ) * (u : ℤ) + (r0 : ℤ) :=
          dvd_trans (by exact_mod_cast (⟨m', hm_eq⟩ : dp ∣ m)) hdvd
        have hdp_dvd_first : (dp : ℤ) ∣ (d0 : ℤ) * (u : ℤ) :=
          dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 hdp_dvd_d0) _
        have hdp_dvd_r0Z : (dp : ℤ) ∣ (r0 : ℤ) := (dvd_add_right hdp_dvd_first).1 hdp_dvd_sum
        exact hdp_r0 (Int.natCast_dvd_natCast.1 hdp_dvd_r0Z)
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
  calc ∑ p ∈ g.primeFactors, _
      ≤ ∑ _p ∈ g.primeFactors, ((g ^ K : ℕ) : ℝ) / (2 : ℝ) ^ (V - e0) := Finset.sum_le_sum hterm
    _ = (g.primeFactors.card : ℝ) * ((g ^ K : ℕ) : ℝ) / (2 : ℝ) ^ (V - e0) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]

/-- Additive group homomorphism `m1 : ZMod B' ↦ ((d : ℤ) * (m1.val : ℤ) : ZMod B)`
whenever `B = d0 * B'` and `d0 ∣ d`. -/
lemma mul_val_add_of_dvd {B d0 B' : ℕ} {d : ℤ} [NeZero B']
    (hB : B = d0 * B') (hd : (d0 : ℤ) ∣ d) (m1 m2 : ZMod B') :
    (d : ZMod B) * (((m1 + m2).val : ℕ) : ZMod B) =
      (d : ZMod B) * ((m1.val : ℕ) : ZMod B) + (d : ZMod B) * ((m2.val : ℕ) : ZMod B) := by
  rcases hd with ⟨k, rfl⟩
  have hmod : (m1 + m2).val = (m1.val + m2.val) % B' := ZMod.val_add m1 m2
  have hdiv : (m1.val + m2.val : ℕ) = B' * ((m1.val + m2.val) / B') + (m1.val + m2.val) % B' :=
    (Nat.div_add_mod _ _).symm
  have hB0 : ((d0 : ℤ) : ZMod B) * ((B' : ℕ) : ZMod B) = 0 := by
    have : ((d0 * B' : ℕ) : ZMod B) = 0 := by rw [← hB]; exact ZMod.natCast_self B
    simpa [Nat.cast_mul, Int.cast_natCast] using this
  have hcast : (((m1.val + m2.val : ℕ) : ZMod B)) =
      ((B' : ℕ) : ZMod B) * ((((m1.val + m2.val) / B' : ℕ) : ZMod B)) +
      (((m1.val + m2.val) % B' : ℕ) : ZMod B) := by
    have h := congrArg (Nat.cast : ℕ → ZMod B) hdiv
    conv_rhs at h => rw [Nat.cast_add, Nat.cast_mul]
    exact h
  rw [hmod]
  calc (((d0 : ℤ) * k : ℤ) : ZMod B) * (((m1.val + m2.val) % B' : ℕ) : ZMod B)
      = ((d0 : ℤ) : ZMod B) * (k : ZMod B) * (((m1.val + m2.val) % B' : ℕ) : ZMod B) := by push_cast; rfl
    _ = ((d0 : ℤ) : ZMod B) * (k : ZMod B) *
        (((B' : ℕ) : ZMod B) * (((m1.val + m2.val) / B' : ℕ) : ZMod B) +
          (((m1.val + m2.val) % B' : ℕ) : ZMod B)) := by
        have hzero : ((d0 : ℤ) : ZMod B) * (k : ZMod B) *
            (((B' : ℕ) : ZMod B) * (((m1.val + m2.val) / B' : ℕ) : ZMod B)) = 0 := by
          calc _ = (((d0 : ℤ) : ZMod B) * ((B' : ℕ) : ZMod B)) *
                ((k : ZMod B) * (((m1.val + m2.val) / B' : ℕ) : ZMod B)) := by ring
            _ = 0 := by rw [hB0, zero_mul]
        rw [mul_add, hzero, zero_add]
    _ = (((d0 : ℤ) * k : ℤ) : ZMod B) * ((m1.val : ℕ) : ZMod B) +
        (((d0 : ℤ) * k : ℤ) : ZMod B) * ((m2.val : ℕ) : ZMod B) := by
        rw [← hcast]; push_cast; ring

/-- Exact shift-expansion of the squared average on `ZMod N`:
`‖(1/N) ∑_m F m‖^2 = (1/N^2) ∑_h ∑_m F m * star (F (m + h))`. -/
lemma cs_avg_norm_sq_expand {N : ℕ} [NeZero N] (F : ZMod N → ℂ) :
    (‖(1 / (N : ℂ)) * ∑ m : ZMod N, F m‖ ^ 2 : ℂ) =
      (1 / ((N : ℂ) * (N : ℂ))) * ∑ h : ZMod N, ∑ m : ZMod N, F m * star (F (m + h)) := by
  have hnormsq : (‖(1 / (N : ℂ)) * ∑ m : ZMod N, F m‖ ^ 2 : ℂ) =
      ((1 / (N : ℂ)) * ∑ m : ZMod N, F m) * star ((1 / (N : ℂ)) * ∑ m2 : ZMod N, F m2) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  rw [hnormsq, star_mul, star_sum, show star (1 / (N : ℂ)) = 1 / (N : ℂ) by
    simp only [one_div, star_inv₀, Complex.star_def, Complex.conj_natCast]]
  have hprod : (1 / (N : ℂ)) * (∑ m : ZMod N, F m) * ((∑ m2 : ZMod N, star (F m2)) * (1 / (N : ℂ))) =
      (1 / ((N : ℂ) * (N : ℂ))) * ∑ m : ZMod N, ∑ m2 : ZMod N, F m * star (F m2) := by
    calc (1 / (N : ℂ)) * (∑ m : ZMod N, F m) * ((∑ m2 : ZMod N, star (F m2)) * (1 / (N : ℂ)))
        = (1 / ((N : ℂ) * (N : ℂ))) * ((∑ m : ZMod N, F m) * (∑ m2 : ZMod N, star (F m2))) := by ring
      _ = (1 / ((N : ℂ) * (N : ℂ))) * ∑ m : ZMod N, ∑ m2 : ZMod N, F m * star (F m2) := by
          congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => Finset.mul_sum _ _ _
  rw [hprod]
  congr 1
  have hsh : (∑ m : ZMod N, ∑ m2 : ZMod N, F m * star (F m2)) =
      ∑ m : ZMod N, ∑ h : ZMod N, F m * star (F (m + h)) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    exact (Fintype.sum_equiv (Equiv.addLeft m) _ _ (fun _ => rfl)).symm
  rw [hsh, Finset.sum_comm]

/-- Single Cauchy–Schwarz step eliminating a `1`-bounded factor `G : ZMod B → ℂ`. -/
lemma cs_elim_first_factor {B : ℕ} [NeZero B] (G : ZMod B → ℂ) (hG : ∀ z, ‖G z‖ ≤ 1)
    (W : ZMod B → ℂ) :
    ‖(1 / (B : ℂ)) * ∑ x : ZMod B, G x * W x‖ ^ 2 ≤
      (1 / (B : ℝ)) * ∑ x : ZMod B, ‖W x‖ ^ 2 := by
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 (NeZero.pos B)
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast, mul_pow]
  have hcs := norm_sum_sq_le_card_mul_sum_norm_sq (Finset.univ : Finset (ZMod B))
    (fun x => G x * W x)
  simp only [Finset.card_univ, ZMod.card] at hcs
  calc (1 / (B : ℝ)) ^ 2 * ‖∑ x : ZMod B, G x * W x‖ ^ 2
      ≤ (1 / (B : ℝ)) ^ 2 * ((B : ℝ) * ∑ x : ZMod B, ‖G x * W x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ ≤ (1 / (B : ℝ)) ^ 2 * ((B : ℝ) * ∑ x : ZMod B, ‖W x‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (Nat.cast_nonneg B)) (sq_nonneg _)
        rw [norm_mul, mul_pow]
        have : ‖G x‖ ^ 2 ≤ 1 := by nlinarith [hG x, norm_nonneg (G x)]
        nlinarith [sq_nonneg ‖W x‖]
    _ = (1 / (B : ℝ)) * ∑ x : ZMod B, ‖W x‖ ^ 2 := by field_simp [hBpos.ne']

/-- Step 3 of bilinear decoupling: eliminating a single `1`-bounded `H2` on `ZMod B × ZMod B'`
yields the exact 1-step Gowers difference sum of `H3`. -/
lemma cs_step_two_factors {B d0 B' : ℕ} [NeZero B] [NeZero B']
    (hB : B = d0 * B') (H2 H3 : ZMod B → ℂ) (hH2 : ∀ z, ‖H2 z‖ ≤ 1)
    {a2 a3 : ℤ} (ha32 : (d0 : ℤ) ∣ (a3 - a2)) :
    ‖(1 / ((B : ℂ) * (B' : ℂ))) * ∑ x : ZMod B, ∑ m1 : ZMod B',
        H2 (x + (a2 : ZMod B) * (m1.val : ZMod B)) *
        H3 (x + (a3 : ZMod B) * (m1.val : ZMod B))‖ ^ 2 ≤
      (1 / ((B : ℝ) * (B' : ℝ))) *
        (∑ h4 : ZMod B', ∑ z : ZMod B,
          gowerDelta (((a3 - a2 : ℤ) : ZMod B) * (h4.val : ZMod B)) H3 z).re := by
  have hB'0 : (B' : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne B')
  have hshift : (1 / ((B : ℂ) * (B' : ℂ))) * ∑ x : ZMod B, ∑ m1 : ZMod B',
        H2 (x + (a2 : ZMod B) * (m1.val : ZMod B)) *
        H3 (x + (a3 : ZMod B) * (m1.val : ZMod B)) =
      (1 / (B : ℂ)) * ∑ x' : ZMod B, H2 x' *
        ((1 / (B' : ℂ)) * ∑ m1 : ZMod B', H3 (x' + ((a3 - a2 : ℤ) : ZMod B) * (m1.val : ZMod B))) := by
    rw [Finset.sum_comm]
    have hinner : ∀ m1 : ZMod B',
        (∑ x : ZMod B, H2 (x + (a2 : ZMod B) * (m1.val : ZMod B)) *
          H3 (x + (a3 : ZMod B) * (m1.val : ZMod B))) =
        ∑ x' : ZMod B, H2 x' * H3 (x' + ((a3 - a2 : ℤ) : ZMod B) * (m1.val : ZMod B)) := by
      intro m1
      refine Fintype.sum_equiv (Equiv.addRight ((a2 : ZMod B) * (m1.val : ZMod B))) _ _ fun x => ?_
      simp only [Equiv.coe_addRight]
      congr 2; push_cast; ring
    simp_rw [hinner]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [← Finset.mul_sum]; ring
  rw [hshift]
  refine le_trans (cs_elim_first_factor H2 hH2 _) (le_of_eq ?_)
  have hexpand : (((1 / (B : ℝ)) * ∑ x' : ZMod B,
        ‖(1 / (B' : ℂ)) * ∑ m1 : ZMod B', H3 (x' + ((a3 - a2 : ℤ) : ZMod B) * (m1.val : ZMod B))‖ ^ 2 : ℝ) : ℂ) =
      (1 / ((B : ℂ) * (B' : ℂ))) * ∑ h4 : ZMod B', ∑ z : ZMod B,
        gowerDelta (((a3 - a2 : ℤ) : ZMod B) * (h4.val : ZMod B)) H3 z := by
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_pow]
    have hterm : ∀ x' : ZMod B,
        (‖(1 / (B' : ℂ)) * ∑ m1 : ZMod B', H3 (x' + ((a3 - a2 : ℤ) : ZMod B) * (m1.val : ZMod B))‖ : ℂ) ^ 2 =
        (1 / ((B' : ℂ) * (B' : ℂ))) * ∑ h4 : ZMod B', ∑ m1 : ZMod B',
          gowerDelta (((a3 - a2 : ℤ) : ZMod B) * (h4.val : ZMod B)) H3
            (x' + ((a3 - a2 : ℤ) : ZMod B) * (m1.val : ZMod B)) := by
      intro x'
      have h1 := cs_avg_norm_sq_expand (fun m1 : ZMod B' => H3 (x' + ((a3 - a2 : ℤ) : ZMod B) * (m1.val : ZMod B)))
      rw [h1]
      congr 1; refine Finset.sum_congr rfl fun h4 _ => Finset.sum_congr rfl fun m1 _ => ?_
      unfold gowerDelta
      rw [mul_val_add_of_dvd hB ha32 m1 h4, add_assoc]
    simp_rw [hterm]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hcol : ∀ h4 : ZMod B',
        (∑ x' : ZMod B, ∑ m1 : ZMod B',
          gowerDelta (((a3 - a2 : ℤ) : ZMod B) * (h4.val : ZMod B)) H3
            (x' + ((a3 - a2 : ℤ) : ZMod B) * (m1.val : ZMod B))) =
        (B' : ℂ) * ∑ z : ZMod B, gowerDelta (((a3 - a2 : ℤ) : ZMod B) * (h4.val : ZMod B)) H3 z := by
      intro h4; rw [Finset.sum_comm]
      have htr : ∀ m1 : ZMod B',
          (∑ x' : ZMod B, gowerDelta (((a3 - a2 : ℤ) : ZMod B) * (h4.val : ZMod B)) H3
            (x' + ((a3 - a2 : ℤ) : ZMod B) * (m1.val : ZMod B))) =
          ∑ z : ZMod B, gowerDelta (((a3 - a2 : ℤ) : ZMod B) * (h4.val : ZMod B)) H3 z :=
        fun _ => Fintype.sum_equiv (Equiv.addRight _) _ _ (fun _ => rfl)
      simp_rw [htr, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    simp_rw [hcol, ← Finset.mul_sum]
    field_simp [hB'0]
  have hre := congrArg Complex.re hexpand
  simp only [Complex.ofReal_re] at hre
  rw [hre, show (1 / ((B : ℂ) * (B' : ℂ))) = (((1 / ((B : ℝ) * (B' : ℝ)) : ℝ) : ℂ)) by push_cast; rfl,
      Complex.re_ofReal_mul]

/-- Step 2 of bilinear decoupling: eliminating `1`-bounded `G1, G2` from a 3-factor sum on
`ZMod B × ZMod B'`. -/
lemma cs_step_three_factors {B d0 B' : ℕ} [NeZero B] [NeZero B']
    (hB : B = d0 * B') (G1 G2 G3 : ZMod B → ℂ)
    (hG1 : ∀ z, ‖G1 z‖ ≤ 1) (hG2 : ∀ z, ‖G2 z‖ ≤ 1)
    {d1 d2 d3 : ℤ} (hd21 : (d0 : ℤ) ∣ (d2 - d1)) (hd31 : (d0 : ℤ) ∣ (d3 - d1))
    (hd32 : (d0 : ℤ) ∣ (d3 - d2)) :
    ‖(1 / ((B : ℂ) * (B' : ℂ))) * ∑ x : ZMod B, ∑ m1 : ZMod B',
        G1 (x + (d1 : ZMod B) * (m1.val : ZMod B)) *
        G2 (x + (d2 : ZMod B) * (m1.val : ZMod B)) *
        G3 (x + (d3 : ZMod B) * (m1.val : ZMod B))‖ ^ 4 ≤
      (1 / ((B : ℝ) * (B' : ℝ) ^ 2)) *
        (∑ h3 : ZMod B', ∑ h4 : ZMod B', ∑ z : ZMod B,
          gowerDelta (((d3 - d2 : ℤ) : ZMod B) * (h4.val : ZMod B))
            (gowerDelta (((d3 - d1 : ℤ) : ZMod B) * (h3.val : ZMod B)) G3) z).re := by
  have hB'pos : (0 : ℝ) < (B' : ℝ) := Nat.cast_pos.2 (NeZero.pos B')
  have hshift : (1 / ((B : ℂ) * (B' : ℂ))) * ∑ x : ZMod B, ∑ m1 : ZMod B',
        G1 (x + (d1 : ZMod B) * (m1.val : ZMod B)) *
        G2 (x + (d2 : ZMod B) * (m1.val : ZMod B)) *
        G3 (x + (d3 : ZMod B) * (m1.val : ZMod B)) =
      (1 / (B : ℂ)) * ∑ x' : ZMod B, G1 x' *
        ((1 / (B' : ℂ)) * ∑ m1 : ZMod B',
          G2 (x' + ((d2 - d1 : ℤ) : ZMod B) * (m1.val : ZMod B)) *
          G3 (x' + ((d3 - d1 : ℤ) : ZMod B) * (m1.val : ZMod B))) := by
    rw [Finset.sum_comm]
    have hinner : ∀ m1 : ZMod B',
        (∑ x : ZMod B, G1 (x + (d1 : ZMod B) * (m1.val : ZMod B)) *
          G2 (x + (d2 : ZMod B) * (m1.val : ZMod B)) *
          G3 (x + (d3 : ZMod B) * (m1.val : ZMod B))) =
        ∑ x' : ZMod B, G1 x' *
          (G2 (x' + ((d2 - d1 : ℤ) : ZMod B) * (m1.val : ZMod B)) *
           G3 (x' + ((d3 - d1 : ℤ) : ZMod B) * (m1.val : ZMod B))) := by
      intro m1
      refine Fintype.sum_equiv (Equiv.addRight ((d1 : ZMod B) * (m1.val : ZMod B))) _ _ fun x => ?_
      simp only [Equiv.coe_addRight]
      rw [mul_assoc]; congr 2
      · congr 1; push_cast; ring
      · congr 1; push_cast; ring
    simp_rw [hinner]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [← Finset.mul_sum]; ring
  have hsq : ‖(1 / ((B : ℂ) * (B' : ℂ))) * ∑ x : ZMod B, ∑ m1 : ZMod B',
        G1 (x + (d1 : ZMod B) * (m1.val : ZMod B)) *
        G2 (x + (d2 : ZMod B) * (m1.val : ZMod B)) *
        G3 (x + (d3 : ZMod B) * (m1.val : ZMod B))‖ ^ 2 ≤
      (1 / (B' : ℝ)) * ∑ h3 : ZMod B',
        ‖(1 / ((B : ℂ) * (B' : ℂ))) * ∑ x' : ZMod B, ∑ m1 : ZMod B',
          gowerDelta (((d2 - d1 : ℤ) : ZMod B) * (h3.val : ZMod B)) G2
            (x' + ((d2 - d1 : ℤ) : ZMod B) * (m1.val : ZMod B)) *
          gowerDelta (((d3 - d1 : ℤ) : ZMod B) * (h3.val : ZMod B)) G3
            (x' + ((d3 - d1 : ℤ) : ZMod B) * (m1.val : ZMod B))‖ := by
    rw [hshift]
    refine le_trans (cs_elim_first_factor G1 hG1 _) ?_
    set W2 : ℝ := (1 / (B : ℝ)) * ∑ x' : ZMod B,
      ‖(1 / (B' : ℂ)) * ∑ m1 : ZMod B',
        G2 (x' + ((d2 - d1 : ℤ) : ZMod B) * (m1.val : ZMod B)) *
        G3 (x' + ((d3 - d1 : ℤ) : ZMod B) * (m1.val : ZMod B))‖ ^ 2
    have hW20 : 0 ≤ W2 := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hW2_eq : (W2 : ℂ) = (1 / (B' : ℂ)) * ∑ h3 : ZMod B',
        (1 / ((B : ℂ) * (B' : ℂ))) * ∑ x' : ZMod B, ∑ m1 : ZMod B',
          gowerDelta (((d2 - d1 : ℤ) : ZMod B) * (h3.val : ZMod B)) G2
            (x' + ((d2 - d1 : ℤ) : ZMod B) * (m1.val : ZMod B)) *
          gowerDelta (((d3 - d1 : ℤ) : ZMod B) * (h3.val : ZMod B)) G3
            (x' + ((d3 - d1 : ℤ) : ZMod B) * (m1.val : ZMod B)) := by
      dsimp only [W2]
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_pow]
      have hterm : ∀ x' : ZMod B,
          (‖(1 / (B' : ℂ)) * ∑ m1 : ZMod B',
            G2 (x' + ((d2 - d1 : ℤ) : ZMod B) * (m1.val : ZMod B)) *
            G3 (x' + ((d3 - d1 : ℤ) : ZMod B) * (m1.val : ZMod B))‖ : ℂ) ^ 2 =
          (1 / ((B' : ℂ) * (B' : ℂ))) * ∑ h3 : ZMod B', ∑ m1 : ZMod B',
            gowerDelta (((d2 - d1 : ℤ) : ZMod B) * (h3.val : ZMod B)) G2
              (x' + ((d2 - d1 : ℤ) : ZMod B) * (m1.val : ZMod B)) *
            gowerDelta (((d3 - d1 : ℤ) : ZMod B) * (h3.val : ZMod B)) G3
              (x' + ((d3 - d1 : ℤ) : ZMod B) * (m1.val : ZMod B)) := by
        intro x'
        have h1 := cs_avg_norm_sq_expand (fun m1 : ZMod B' =>
          G2 (x' + ((d2 - d1 : ℤ) : ZMod B) * (m1.val : ZMod B)) *
          G3 (x' + ((d3 - d1 : ℤ) : ZMod B) * (m1.val : ZMod B)))
        rw [h1]
        congr 1; refine Finset.sum_congr rfl fun h3 _ => Finset.sum_congr rfl fun m1 _ => ?_
        unfold gowerDelta; simp only [star_mul]
        rw [mul_val_add_of_dvd hB hd21 m1 h3, mul_val_add_of_dvd hB hd31 m1 h3,
            add_assoc, add_assoc]; ring
      simp_rw [hterm]
      rw [← Finset.mul_sum, Finset.sum_comm, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h3 _ => by ring
    change W2 ≤ _
    rw [← show ‖(W2 : ℂ)‖ = W2 by rw [Complex.norm_real, Real.norm_of_nonneg hW20],
        hW2_eq, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  set f3 : ZMod B' → ℝ := fun h3 =>
    ‖(1 / ((B : ℂ) * (B' : ℂ))) * ∑ x' : ZMod B, ∑ m1 : ZMod B',
      gowerDelta (((d2 - d1 : ℤ) : ZMod B) * (h3.val : ZMod B)) G2
        (x' + ((d2 - d1 : ℤ) : ZMod B) * (m1.val : ZMod B)) *
      gowerDelta (((d3 - d1 : ℤ) : ZMod B) * (h3.val : ZMod B)) G3
        (x' + ((d3 - d1 : ℤ) : ZMod B) * (m1.val : ZMod B))‖
  have hcs : ((1 / (B' : ℝ)) * ∑ h3 : ZMod B', f3 h3) ^ 2 ≤
      (1 / (B' : ℝ)) * ∑ h3 : ZMod B', (f3 h3) ^ 2 := by
    calc _ = (1 / (B' : ℝ) ^ 2) * (∑ h3 : ZMod B', (1 : ℝ) * f3 h3) ^ 2 := by simp only [one_mul]; ring
      _ ≤ (1 / (B' : ℝ) ^ 2) * ((∑ _h3 : ZMod B', (1 : ℝ) ^ 2) * ∑ h3 : ZMod B', (f3 h3) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) (by positivity)
      _ = (1 / (B' : ℝ)) * ∑ h3 : ZMod B', (f3 h3) ^ 2 := by
          simp only [one_pow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
          field_simp [hB'pos.ne']
  set S3 : ℝ := ‖(1 / ((B : ℂ) * (B' : ℂ))) * ∑ x : ZMod B, ∑ m1 : ZMod B',
        G1 (x + (d1 : ZMod B) * (m1.val : ZMod B)) *
        G2 (x + (d2 : ZMod B) * (m1.val : ZMod B)) *
        G3 (x + (d3 : ZMod B) * (m1.val : ZMod B))‖
  have h4 : S3 ^ 4 ≤
      (1 / (B' : ℝ)) * ∑ h3 : ZMod B',
        (1 / ((B : ℝ) * (B' : ℝ))) *
          (∑ h4 : ZMod B', ∑ z : ZMod B,
            gowerDelta (((d3 - d2 : ℤ) : ZMod B) * (h4.val : ZMod B))
              (gowerDelta (((d3 - d1 : ℤ) : ZMod B) * (h3.val : ZMod B)) G3) z).re := by
    have hsq' : S3 ^ 2 ≤ (1 / (B' : ℝ)) * ∑ h3 : ZMod B', f3 h3 := hsq
    calc S3 ^ 4 = (S3 ^ 2) ^ 2 := by ring
      _ ≤ ((1 / (B' : ℝ)) * ∑ h3 : ZMod B', f3 h3) ^ 2 := pow_le_pow_left₀ (sq_nonneg S3) hsq' 2
      _ ≤ (1 / (B' : ℝ)) * ∑ h3 : ZMod B', (f3 h3) ^ 2 := hcs
      _ ≤ (1 / (B' : ℝ)) * ∑ h3 : ZMod B', _ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h3 _ => ?_) (by positivity)
          have hG2' : ∀ z, ‖gowerDelta (((d2 - d1 : ℤ) : ZMod B) * (h3.val : ZMod B)) G2 z‖ ≤ 1 := by
            intro z; unfold gowerDelta; rw [norm_mul, norm_star]
            nlinarith [hG2 z, hG2 (z + ((d2 - d1 : ℤ) : ZMod B) * (h3.val : ZMod B)), norm_nonneg (G2 z), norm_nonneg (G2 (z + ((d2 - d1 : ℤ) : ZMod B) * (h3.val : ZMod B)))]
          have hsub : (d3 - d1) - (d2 - d1) = d3 - d2 := by ring
          have hd' : (d0 : ℤ) ∣ ((d3 - d1) - (d2 - d1)) := by rwa [hsub]
          have hstep := cs_step_two_factors hB
            (gowerDelta (((d2 - d1 : ℤ) : ZMod B) * (h3.val : ZMod B)) G2)
            (gowerDelta (((d3 - d1 : ℤ) : ZMod B) * (h3.val : ZMod B)) G3)
            hG2' (a2 := d2 - d1) (a3 := d3 - d1) hd'
          dsimp only [f3]
          simpa only [hsub] using hstep
  refine le_trans h4 (le_of_eq ?_)
  simp_rw [← Finset.mul_sum, Complex.re_sum]
  ring

/-- Periodic-character 3-step bound `V(t)^4 ≤ T` (independent of `t : ℕ`). -/
lemma three_step_cs_u3_periodic {B d0 B' : ℕ} [NeZero B] [NeZero B']
    (hB : B = d0 * B') (g1 g2 g3 : ZMod B → ℂ)
    (hg1 : ∀ z, ‖g1 z‖ ≤ 1) (hg2 : ∀ z, ‖g2 z‖ ≤ 1)
    {d1 d2 d3 : ℤ} (hd1 : (d0 : ℤ) ∣ d1) (hd2 : (d0 : ℤ) ∣ d2) (hd3 : (d0 : ℤ) ∣ d3)
    (t : ℕ) :
    ((1 / (B : ℝ)) * ∑ x' : ZMod B,
      ‖(1 / (B' : ℂ)) * ∑ m1 : ZMod B',
        e (((t : ℝ) * (m1.val : ℝ)) / (B' : ℝ)) *
        (g1 (x' + (d1 : ZMod B) * (m1.val : ZMod B)) *
         g2 (x' + (d2 : ZMod B) * (m1.val : ZMod B)) *
         g3 (x' + (d3 : ZMod B) * (m1.val : ZMod B)))‖ ^ 2) ^ 4 ≤
    (1 / ((B : ℝ) * (B' : ℝ) ^ 3)) *
      (∑ h2 : ZMod B', ∑ h3 : ZMod B', ∑ h4 : ZMod B', ∑ z : ZMod B,
        gowerDelta (((d3 - d2 : ℤ) : ZMod B) * (h4.val : ZMod B))
          (gowerDelta (((d3 - d1 : ℤ) : ZMod B) * (h3.val : ZMod B))
            (gowerDelta ((d3 : ZMod B) * (h2.val : ZMod B)) g3)) z).re := by
  have hB'pos : (0 : ℝ) < (B' : ℝ) := Nat.cast_pos.2 (NeZero.pos B')
  have hd21 : (d0 : ℤ) ∣ (d2 - d1) := dvd_sub hd2 hd1
  have hd31 : (d0 : ℤ) ∣ (d3 - d1) := dvd_sub hd3 hd1
  have hd32 : (d0 : ℤ) ∣ (d3 - d2) := dvd_sub hd3 hd2
  set V : ℝ := (1 / (B : ℝ)) * ∑ x' : ZMod B,
    ‖(1 / (B' : ℂ)) * ∑ m1 : ZMod B',
      e (((t : ℝ) * (m1.val : ℝ)) / (B' : ℝ)) *
      (g1 (x' + (d1 : ZMod B) * (m1.val : ZMod B)) *
       g2 (x' + (d2 : ZMod B) * (m1.val : ZMod B)) *
       g3 (x' + (d3 : ZMod B) * (m1.val : ZMod B)))‖ ^ 2
  have hV0 : 0 ≤ V := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have he_diff : ∀ m1 h : ZMod B',
      e (((t : ℝ) * (m1.val : ℝ)) / (B' : ℝ)) *
      star (e (((t : ℝ) * ((m1 + h).val : ℝ)) / (B' : ℝ))) =
      e (-(((t : ℝ) * (h.val : ℝ)) / (B' : ℝ))) := by
    intro m1 h
    have hstar : ∀ u : ℝ, star (e u) = e (-u) := by
      intro u; rw [Complex.star_def]; unfold e
      rw [← Complex.exp_conj]; congr 1
      have harg : (2 : ℂ) * Real.pi * Complex.I * (u : ℂ) = ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
    rw [hstar, ← e_add]
    have hdiv : (m1 + h).val = (m1.val + h.val) % B' := ZMod.val_add m1 h
    have hq : (m1.val + h.val : ℕ) = B' * ((m1.val + h.val) / B') + (m1.val + h.val) % B' :=
      (Nat.div_add_mod _ _).symm
    have hdiff_eq : ((t : ℝ) * (m1.val : ℝ)) / (B' : ℝ) + -(((t : ℝ) * ((m1 + h).val : ℝ)) / (B' : ℝ)) =
        -(((t : ℝ) * (h.val : ℝ)) / (B' : ℝ)) + (((t * ((m1.val + h.val) / B') : ℕ) : ℤ) : ℝ) := by
      rw [hdiv]
      have hqR : (m1.val : ℝ) + (h.val : ℝ) =
          (B' : ℝ) * (((m1.val + h.val) / B' : ℕ) : ℝ) + (((m1.val + h.val) % B' : ℕ) : ℝ) := by
        exact_mod_cast hq
      rw [Int.cast_natCast, Nat.cast_mul]; field_simp [hB'pos.ne']; linear_combination (t : ℝ) * hqR
    rw [hdiff_eq, e_add, e_int, mul_one]
  have hV_le1 : V ≤ (1 / (B' : ℝ)) * ∑ h2 : ZMod B',
      ‖(1 / ((B : ℂ) * (B' : ℂ))) * ∑ x' : ZMod B, ∑ m1 : ZMod B',
        gowerDelta ((d1 : ZMod B) * (h2.val : ZMod B)) g1 (x' + (d1 : ZMod B) * (m1.val : ZMod B)) *
        gowerDelta ((d2 : ZMod B) * (h2.val : ZMod B)) g2 (x' + (d2 : ZMod B) * (m1.val : ZMod B)) *
        gowerDelta ((d3 : ZMod B) * (h2.val : ZMod B)) g3 (x' + (d3 : ZMod B) * (m1.val : ZMod B))‖ := by
    have hV_eq : (V : ℂ) = (1 / (B' : ℂ)) * ∑ h2 : ZMod B',
        e (-(((t : ℝ) * (h2.val : ℝ)) / (B' : ℝ))) *
        ((1 / ((B : ℂ) * (B' : ℂ))) * ∑ x' : ZMod B, ∑ m1 : ZMod B',
          gowerDelta ((d1 : ZMod B) * (h2.val : ZMod B)) g1 (x' + (d1 : ZMod B) * (m1.val : ZMod B)) *
          gowerDelta ((d2 : ZMod B) * (h2.val : ZMod B)) g2 (x' + (d2 : ZMod B) * (m1.val : ZMod B)) *
          gowerDelta ((d3 : ZMod B) * (h2.val : ZMod B)) g3 (x' + (d3 : ZMod B) * (m1.val : ZMod B))) := by
      dsimp only [V]; push_cast
      have hterm : ∀ x' : ZMod B,
          (‖(1 / (B' : ℂ)) * ∑ m1 : ZMod B',
            e (((t : ℝ) * (m1.val : ℝ)) / (B' : ℝ)) *
            (g1 (x' + (d1 : ZMod B) * (m1.val : ZMod B)) *
             g2 (x' + (d2 : ZMod B) * (m1.val : ZMod B)) *
             g3 (x' + (d3 : ZMod B) * (m1.val : ZMod B)))‖ : ℂ) ^ 2 =
          (1 / ((B' : ℂ) * (B' : ℂ))) * ∑ h2 : ZMod B',
            e (-(((t : ℝ) * (h2.val : ℝ)) / (B' : ℝ))) *
            ∑ m1 : ZMod B',
              gowerDelta ((d1 : ZMod B) * (h2.val : ZMod B)) g1 (x' + (d1 : ZMod B) * (m1.val : ZMod B)) *
              gowerDelta ((d2 : ZMod B) * (h2.val : ZMod B)) g2 (x' + (d2 : ZMod B) * (m1.val : ZMod B)) *
              gowerDelta ((d3 : ZMod B) * (h2.val : ZMod B)) g3 (x' + (d3 : ZMod B) * (m1.val : ZMod B)) := by
        intro x'
        have h1 := cs_avg_norm_sq_expand (fun m1 : ZMod B' =>
          e (((t : ℝ) * (m1.val : ℝ)) / (B' : ℝ)) *
          (g1 (x' + (d1 : ZMod B) * (m1.val : ZMod B)) *
           g2 (x' + (d2 : ZMod B) * (m1.val : ZMod B)) *
           g3 (x' + (d3 : ZMod B) * (m1.val : ZMod B))))
        rw [h1]
        congr 1; refine Finset.sum_congr rfl fun h2 _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m1 _ => ?_
        unfold gowerDelta; simp only [star_mul]
        rw [mul_val_add_of_dvd hB hd1 m1 h2, mul_val_add_of_dvd hB hd2 m1 h2,
            mul_val_add_of_dvd hB hd3 m1 h2, ← add_assoc, ← add_assoc, ← add_assoc]
        set A1 := g1 (x' + (d1 : ZMod B) * (m1.val : ZMod B))
        set B1 := star (g1 (x' + (d1 : ZMod B) * (m1.val : ZMod B) + (d1 : ZMod B) * (h2.val : ZMod B)))
        set A2 := g2 (x' + (d2 : ZMod B) * (m1.val : ZMod B))
        set B2 := star (g2 (x' + (d2 : ZMod B) * (m1.val : ZMod B) + (d2 : ZMod B) * (h2.val : ZMod B)))
        set A3 := g3 (x' + (d3 : ZMod B) * (m1.val : ZMod B))
        set B3 := star (g3 (x' + (d3 : ZMod B) * (m1.val : ZMod B) + (d3 : ZMod B) * (h2.val : ZMod B)))
        calc e (((t : ℝ) * (m1.val : ℝ)) / (B' : ℝ)) * (A1 * A2 * A3) *
              (B3 * (B2 * B1) * star (e (((t : ℝ) * ((m1 + h2).val : ℝ)) / (B' : ℝ))))
            = (e (((t : ℝ) * (m1.val : ℝ)) / (B' : ℝ)) *
                star (e (((t : ℝ) * ((m1 + h2).val : ℝ)) / (B' : ℝ)))) * (A1 * B1 * (A2 * B2) * (A3 * B3)) := by ring
          _ = e (-(((t : ℝ) * (h2.val : ℝ)) / (B' : ℝ))) * (A1 * B1 * (A2 * B2) * (A3 * B3)) := by rw [he_diff m1 h2]
      simp_rw [hterm]
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h2 _ => by ring
    rw [← show ‖(V : ℂ)‖ = V by rw [Complex.norm_real, Real.norm_of_nonneg hV0],
        hV_eq, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left (le_trans (norm_sum_le _ _) ?_) (by positivity)
    refine Finset.sum_le_sum fun h2 _ => by rw [norm_mul, norm_e, one_mul]
  set a : ZMod B' → ℝ := fun h2 =>
    ‖(1 / ((B : ℂ) * (B' : ℂ))) * ∑ x' : ZMod B, ∑ m1 : ZMod B',
      gowerDelta ((d1 : ZMod B) * (h2.val : ZMod B)) g1 (x' + (d1 : ZMod B) * (m1.val : ZMod B)) *
      gowerDelta ((d2 : ZMod B) * (h2.val : ZMod B)) g2 (x' + (d2 : ZMod B) * (m1.val : ZMod B)) *
      gowerDelta ((d3 : ZMod B) * (h2.val : ZMod B)) g3 (x' + (d3 : ZMod B) * (m1.val : ZMod B))‖
  have hJ4 : ((1 / (B' : ℝ)) * ∑ h2 : ZMod B', a h2) ^ 4 ≤
      (1 / (B' : ℝ)) * ∑ h2 : ZMod B', (a h2) ^ 4 := by
    have hcs1 : ((1 / (B' : ℝ)) * ∑ h2 : ZMod B', a h2) ^ 2 ≤
        (1 / (B' : ℝ)) * ∑ h2 : ZMod B', (a h2) ^ 2 := by
      calc _ = (1 / (B' : ℝ) ^ 2) * (∑ h2 : ZMod B', (1 : ℝ) * a h2) ^ 2 := by simp only [one_mul]; ring
        _ ≤ (1 / (B' : ℝ) ^ 2) * ((∑ _h2 : ZMod B', (1 : ℝ) ^ 2) * ∑ h2 : ZMod B', (a h2) ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) (by positivity)
        _ = (1 / (B' : ℝ)) * ∑ h2 : ZMod B', (a h2) ^ 2 := by
            simp only [one_pow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
            field_simp [hB'pos.ne']
    have hcs2 : ((1 / (B' : ℝ)) * ∑ h2 : ZMod B', (a h2) ^ 2) ^ 2 ≤
        (1 / (B' : ℝ)) * ∑ h2 : ZMod B', (a h2) ^ 4 := by
      calc _ = (1 / (B' : ℝ) ^ 2) * (∑ h2 : ZMod B', (1 : ℝ) * (a h2) ^ 2) ^ 2 := by simp only [one_mul]; ring
        _ ≤ (1 / (B' : ℝ) ^ 2) * ((∑ _h2 : ZMod B', (1 : ℝ) ^ 2) * ∑ h2 : ZMod B', ((a h2) ^ 2) ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) (by positivity)
        _ = (1 / (B' : ℝ)) * ∑ h2 : ZMod B', (a h2) ^ 4 := by
            simp only [one_pow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one,
              ← pow_mul]
            field_simp [hB'pos.ne']
    calc ((1 / (B' : ℝ)) * ∑ h2 : ZMod B', a h2) ^ 4
        = (((1 / (B' : ℝ)) * ∑ h2 : ZMod B', a h2) ^ 2) ^ 2 := by ring
      _ ≤ ((1 / (B' : ℝ)) * ∑ h2 : ZMod B', (a h2) ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
      _ ≤ (1 / (B' : ℝ)) * ∑ h2 : ZMod B', (a h2) ^ 4 := hcs2
  calc V ^ 4 ≤ ((1 / (B' : ℝ)) * ∑ h2 : ZMod B', a h2) ^ 4 := pow_le_pow_left₀ hV0 hV_le1 4
    _ ≤ (1 / (B' : ℝ)) * ∑ h2 : ZMod B', (a h2) ^ 4 := hJ4
    _ ≤ (1 / (B' : ℝ)) * ∑ h2 : ZMod B',
          (1 / ((B : ℝ) * (B' : ℝ) ^ 2)) *
            (∑ h3 : ZMod B', ∑ h4 : ZMod B', ∑ z : ZMod B,
              gowerDelta (((d3 - d2 : ℤ) : ZMod B) * (h4.val : ZMod B))
                (gowerDelta (((d3 - d1 : ℤ) : ZMod B) * (h3.val : ZMod B))
                  (gowerDelta ((d3 : ZMod B) * (h2.val : ZMod B)) g3)) z).re := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h2 _ => ?_) (by positivity)
        have hG1 : ∀ z, ‖gowerDelta ((d1 : ZMod B) * (h2.val : ZMod B)) g1 z‖ ≤ 1 := by
          intro z; unfold gowerDelta; rw [norm_mul, norm_star]
          nlinarith [hg1 z, hg1 (z + (d1 : ZMod B) * (h2.val : ZMod B)), norm_nonneg (g1 z), norm_nonneg (g1 (z + (d1 : ZMod B) * (h2.val : ZMod B)))]
        have hG2 : ∀ z, ‖gowerDelta ((d2 : ZMod B) * (h2.val : ZMod B)) g2 z‖ ≤ 1 := by
          intro z; unfold gowerDelta; rw [norm_mul, norm_star]
          nlinarith [hg2 z, hg2 (z + (d2 : ZMod B) * (h2.val : ZMod B)), norm_nonneg (g2 z), norm_nonneg (g2 (z + (d2 : ZMod B) * (h2.val : ZMod B)))]
        exact cs_step_three_factors hB _ _ _ hG1 hG2 hd21 hd31 hd32
    _ = _ := by
        simp_rw [← Finset.mul_sum, Complex.re_sum]
        ring

/-- **3-Step Bilinear Cauchy–Schwarz Decoupling on `ZMod B × ZMod B'`** (`B = d0 * B'`):
For `1`-bounded `g0, g1, g2 : ZMod B → ℂ`, arbitrary `g3 : ZMod B → ℂ`, and integer slopes
`c0, c1, c2, c3` with `d0 ∣ (c_j - c0)` (`j = 1, 2, 3`),
`|(1/(B*B')) ∑_{x : ZMod B} ∑_{m1 ∈ range B'} e(s'*x.val/B + r*m1/B') * ∏_{j=0}^3 g_j(x + c_j*m1)|^8`
is bounded by `(3 + log B')^8` times the nonnegative 3-axis Gowers difference sum of `g3`
with shifts `(c3 - c0) h2, (c3 - c1) h3, (c3 - c2) h4`. -/
theorem three_step_cs_u3 {B d0 B' : ℕ} [NeZero B] [NeZero B']
    (hB : B = d0 * B') (hB' : 1 ≤ B')
    (g0 g1 g2 g3 : ZMod B → ℂ)
    (hg0 : ∀ z, ‖g0 z‖ ≤ 1) (hg1 : ∀ z, ‖g1 z‖ ≤ 1) (hg2 : ∀ z, ‖g2 z‖ ≤ 1)
    (c0 c1 c2 c3 : ℤ)
    (hd1 : (d0 : ℤ) ∣ (c1 - c0)) (hd2 : (d0 : ℤ) ∣ (c2 - c0)) (hd3 : (d0 : ℤ) ∣ (c3 - c0))
    (s' : ZMod B) (r : ℕ) :
    ‖(1 / ((B : ℂ) * (B' : ℂ))) *
      ∑ x : ZMod B, ∑ m1 ∈ Finset.range B',
        e (((s'.val : ℝ) * (x.val : ℝ)) / (B : ℝ) + ((r : ℝ) * (m1 : ℝ)) / (B' : ℝ)) *
        (g0 (x + (c0 : ZMod B) * (m1 : ZMod B)) *
         g1 (x + (c1 : ZMod B) * (m1 : ZMod B)) *
         g2 (x + (c2 : ZMod B) * (m1 : ZMod B)) *
         g3 (x + (c3 : ZMod B) * (m1 : ZMod B)))‖ ^ 8 ≤
    (3 + Real.log (B' : ℝ)) ^ 8 *
      (((1 / ((B : ℝ) * (B' : ℝ) ^ 3)) *
        (∑ h2 : ZMod B', ∑ h3 : ZMod B', ∑ h4 : ZMod B', ∑ z : ZMod B,
          gowerDelta (((c3 - c2 : ℤ) : ZMod B) * (h4.val : ZMod B))
            (gowerDelta (((c3 - c1 : ℤ) : ZMod B) * (h3.val : ZMod B))
              (gowerDelta (((c3 - c0 : ℤ) : ZMod B) * (h2.val : ZMod B)) g3)) z).re)) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 (NeZero.pos B)
  have hB'pos : (0 : ℝ) < (B' : ℝ) := Nat.cast_pos.2 (by omega)
  set d1 : ℤ := c1 - c0
  set d2 : ℤ := c2 - c0
  set d3 : ℤ := c3 - c0
  have hd32_eq : d3 - d2 = c3 - c2 := by dsimp [d3, d2]; ring
  have hd31_eq : d3 - d1 = c3 - c1 := by dsimp [d3, d1]; ring
  set T : ℝ := (1 / ((B : ℝ) * (B' : ℝ) ^ 3)) *
    (∑ h2 : ZMod B', ∑ h3 : ZMod B', ∑ h4 : ZMod B', ∑ z : ZMod B,
      gowerDelta (((c3 - c2 : ℤ) : ZMod B) * (h4.val : ZMod B))
        (gowerDelta (((c3 - c1 : ℤ) : ZMod B) * (h3.val : ZMod B))
          (gowerDelta (((c3 - c0 : ℤ) : ZMod B) * (h2.val : ZMod B)) g3)) z).re
  have hVt4 : ∀ t : ℕ,
      ((1 / (B : ℝ)) * ∑ x' : ZMod B,
        ‖(1 / (B' : ℂ)) * ∑ m1 : ZMod B',
          e (((t : ℝ) * (m1.val : ℝ)) / (B' : ℝ)) *
          (g1 (x' + (d1 : ZMod B) * (m1.val : ZMod B)) *
           g2 (x' + (d2 : ZMod B) * (m1.val : ZMod B)) *
           g3 (x' + (d3 : ZMod B) * (m1.val : ZMod B)))‖ ^ 2) ^ 4 ≤ T := by
    intro t
    have h := three_step_cs_u3_periodic hB g1 g2 g3 hg1 hg2 hd1 hd2 hd3 t
    simpa only [hd32_eq, hd31_eq, d3] using h
  set β : ℝ := (r : ℝ) / (B' : ℝ) - ((s'.val : ℝ) * (c0 : ℝ)) / (B : ℝ)
  have hH2_le : ‖(1 / ((B : ℂ) * (B' : ℂ))) *
      ∑ x : ZMod B, ∑ m1 ∈ Finset.range B',
        e (((s'.val : ℝ) * (x.val : ℝ)) / (B : ℝ) + ((r : ℝ) * (m1 : ℝ)) / (B' : ℝ)) *
        (g0 (x + (c0 : ZMod B) * (m1 : ZMod B)) *
         g1 (x + (c1 : ZMod B) * (m1 : ZMod B)) *
         g2 (x + (c2 : ZMod B) * (m1 : ZMod B)) *
         g3 (x + (c3 : ZMod B) * (m1 : ZMod B)))‖ ^ 2 ≤
      (1 / (B : ℝ)) * ∑ x' : ZMod B,
        ‖(1 / (B' : ℂ)) * ∑ m1 ∈ Finset.range B',
          e (β * (m1 : ℝ)) *
          (g1 (x' + (d1 : ZMod B) * (m1 : ZMod B)) *
           g2 (x' + (d2 : ZMod B) * (m1 : ZMod B)) *
           g3 (x' + (d3 : ZMod B) * (m1 : ZMod B)))‖ ^ 2 := by
    have hshift0 : (1 / ((B : ℂ) * (B' : ℂ))) * ∑ x : ZMod B, ∑ m1 ∈ Finset.range B',
          e (((s'.val : ℝ) * (x.val : ℝ)) / (B : ℝ) + ((r : ℝ) * (m1 : ℝ)) / (B' : ℝ)) *
          (g0 (x + (c0 : ZMod B) * (m1 : ZMod B)) *
           g1 (x + (c1 : ZMod B) * (m1 : ZMod B)) *
           g2 (x + (c2 : ZMod B) * (m1 : ZMod B)) *
           g3 (x + (c3 : ZMod B) * (m1 : ZMod B))) =
        (1 / (B : ℂ)) * ∑ x' : ZMod B, (e (((s'.val : ℝ) * (x'.val : ℝ)) / (B : ℝ)) * g0 x') *
          ((1 / (B' : ℂ)) * ∑ m1 ∈ Finset.range B',
            e (β * (m1 : ℝ)) *
            (g1 (x' + (d1 : ZMod B) * (m1 : ZMod B)) *
             g2 (x' + (d2 : ZMod B) * (m1 : ZMod B)) *
             g3 (x' + (d3 : ZMod B) * (m1 : ZMod B)))) := by
      rw [Finset.sum_comm]
      have hinner : ∀ m1 ∈ Finset.range B',
          (∑ x : ZMod B,
            e (((s'.val : ℝ) * (x.val : ℝ)) / (B : ℝ) + ((r : ℝ) * (m1 : ℝ)) / (B' : ℝ)) *
            (g0 (x + (c0 : ZMod B) * (m1 : ZMod B)) *
             g1 (x + (c1 : ZMod B) * (m1 : ZMod B)) *
             g2 (x + (c2 : ZMod B) * (m1 : ZMod B)) *
             g3 (x + (c3 : ZMod B) * (m1 : ZMod B)))) =
          ∑ x' : ZMod B, (e (((s'.val : ℝ) * (x'.val : ℝ)) / (B : ℝ)) * g0 x') *
            (e (β * (m1 : ℝ)) *
              (g1 (x' + (d1 : ZMod B) * (m1 : ZMod B)) *
               g2 (x' + (d2 : ZMod B) * (m1 : ZMod B)) *
               g3 (x' + (d3 : ZMod B) * (m1 : ZMod B)))) := by
        intro m1 _
        refine Fintype.sum_equiv (Equiv.addRight ((c0 : ZMod B) * (m1 : ZMod B))) _ _ fun x => ?_
        simp only [Equiv.coe_addRight]
        have h1eq : x + (c1 : ZMod B) * (m1 : ZMod B) =
            x + (c0 : ZMod B) * (m1 : ZMod B) + (d1 : ZMod B) * (m1 : ZMod B) := by
          dsimp only [d1]; push_cast; ring
        have h2eq : x + (c2 : ZMod B) * (m1 : ZMod B) =
            x + (c0 : ZMod B) * (m1 : ZMod B) + (d2 : ZMod B) * (m1 : ZMod B) := by
          dsimp only [d2]; push_cast; ring
        have h3eq : x + (c3 : ZMod B) * (m1 : ZMod B) =
            x + (c0 : ZMod B) * (m1 : ZMod B) + (d3 : ZMod B) * (m1 : ZMod B) := by
          dsimp only [d3]; push_cast; ring
        have he_eq : e (((s'.val : ℝ) * (x.val : ℝ)) / (B : ℝ) + ((r : ℝ) * (m1 : ℝ)) / (B' : ℝ)) =
            e (((s'.val : ℝ) * ((x + (c0 : ZMod B) * (m1 : ZMod B)).val : ℝ)) / (B : ℝ)) *
            e (β * (m1 : ℝ)) := by
          rw [← e_add]
          have hcong : ((x + (c0 : ZMod B) * (m1 : ZMod B)).val : ℤ) ≡ (x.val : ℤ) + c0 * (m1 : ℤ) [ZMOD (B : ℤ)] := by
            rw [← ZMod.intCast_eq_intCast_iff]; push_cast; simp
          rcases Int.modEq_iff_dvd.1 hcong.symm with ⟨k, hk⟩
          have harg : ((s'.val : ℝ) * (x.val : ℝ)) / (B : ℝ) + ((r : ℝ) * (m1 : ℝ)) / (B' : ℝ) =
              (((s'.val : ℝ) * ((x + (c0 : ZMod B) * (m1 : ZMod B)).val : ℝ)) / (B : ℝ) + β * (m1 : ℝ)) +
              (((-(s'.val : ℤ) * k) : ℤ) : ℝ) := by
            have hkR : ((x + (c0 : ZMod B) * (m1 : ZMod B)).val : ℝ) - ((x.val : ℝ) + (c0 : ℝ) * (m1 : ℝ)) =
                (B : ℝ) * (k : ℝ) := by exact_mod_cast hk
            have hsk : (s'.val : ℝ) * (((x + (c0 : ZMod B) * (m1 : ZMod B)).val : ℝ) - ((x.val : ℝ) + (c0 : ℝ) * (m1 : ℝ))) =
                (s'.val : ℝ) * ((B : ℝ) * (k : ℝ)) := by rw [hkR]
            dsimp only [β]; push_cast; field_simp [hBpos.ne', hB'pos.ne']; nlinarith
          rw [harg, e_add, e_int, mul_one]
        rw [h1eq, h2eq, h3eq, he_eq]; ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [← Finset.mul_sum]; ring
    rw [hshift0]
    refine cs_elim_first_factor (fun x' => e (((s'.val : ℝ) * (x'.val : ℝ)) / (B : ℝ)) * g0 x') ?_ _
    intro x'; rw [norm_mul, norm_e, one_mul]; exact hg0 x'
  set ηhat : ℕ → ℂ := dft B' (fun m1 => e (β * (m1 : ℝ)))
  have hη_l1 : ∑ t ∈ Finset.range B', ‖ηhat t‖ ≤ 3 + Real.log (B' : ℝ) :=
    dft_l1_phase_le hB' β
  have hT_nonneg : 0 ≤ T := le_trans (by positivity) (hVt4 0)
  have hL1_nonneg : 0 ≤ ∑ t ∈ Finset.range B', ‖ηhat t‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hsum_dft : (1 / (B : ℝ)) * ∑ x' : ZMod B,
        ‖(1 / (B' : ℂ)) * ∑ m1 ∈ Finset.range B',
          e (β * (m1 : ℝ)) *
          (g1 (x' + (d1 : ZMod B) * (m1 : ZMod B)) *
           g2 (x' + (d2 : ZMod B) * (m1 : ZMod B)) *
           g3 (x' + (d3 : ZMod B) * (m1 : ZMod B)))‖ ^ 2 ≤
      (∑ t ∈ Finset.range B', ‖ηhat t‖) *
        ∑ t ∈ Finset.range B', ‖ηhat t‖ *
          ((1 / (B : ℝ)) * ∑ x' : ZMod B,
            ‖(1 / (B' : ℂ)) * ∑ m1 : ZMod B',
              e (((t : ℝ) * (m1.val : ℝ)) / (B' : ℝ)) *
              (g1 (x' + (d1 : ZMod B) * (m1.val : ZMod B)) *
               g2 (x' + (d2 : ZMod B) * (m1.val : ZMod B)) *
               g3 (x' + (d3 : ZMod B) * (m1.val : ZMod B)))‖ ^ 2) := by
    have hx_bound : ∀ x' : ZMod B,
        ‖(1 / (B' : ℂ)) * ∑ m1 ∈ Finset.range B',
          e (β * (m1 : ℝ)) *
          (g1 (x' + (d1 : ZMod B) * (m1 : ZMod B)) *
           g2 (x' + (d2 : ZMod B) * (m1 : ZMod B)) *
           g3 (x' + (d3 : ZMod B) * (m1 : ZMod B)))‖ ^ 2 ≤
        (∑ t ∈ Finset.range B', ‖ηhat t‖) *
          ∑ t ∈ Finset.range B', ‖ηhat t‖ *
            ‖(1 / (B' : ℂ)) * ∑ m1 : ZMod B',
              e (((t : ℝ) * (m1.val : ℝ)) / (B' : ℝ)) *
              (g1 (x' + (d1 : ZMod B) * (m1.val : ZMod B)) *
               g2 (x' + (d2 : ZMod B) * (m1.val : ZMod B)) *
               g3 (x' + (d3 : ZMod B) * (m1.val : ZMod B)))‖ ^ 2 := by
      intro x'
      have heq_dft : (1 / (B' : ℂ)) * ∑ m1 ∈ Finset.range B',
            e (β * (m1 : ℝ)) *
            (g1 (x' + (d1 : ZMod B) * (m1 : ZMod B)) *
             g2 (x' + (d2 : ZMod B) * (m1 : ZMod B)) *
             g3 (x' + (d3 : ZMod B) * (m1 : ZMod B))) =
          ∑ t ∈ Finset.range B', ηhat t *
            ((1 / (B' : ℂ)) * ∑ m1 : ZMod B',
              e (((t : ℝ) * (m1.val : ℝ)) / (B' : ℝ)) *
              (g1 (x' + (d1 : ZMod B) * (m1.val : ZMod B)) *
               g2 (x' + (d2 : ZMod B) * (m1.val : ZMod B)) *
               g3 (x' + (d3 : ZMod B) * (m1.val : ZMod B)))) := by
        have hstep1 : ∑ m1 ∈ Finset.range B',
              e (β * (m1 : ℝ)) *
              (g1 (x' + (d1 : ZMod B) * (m1 : ZMod B)) *
               g2 (x' + (d2 : ZMod B) * (m1 : ZMod B)) *
               g3 (x' + (d3 : ZMod B) * (m1 : ZMod B))) =
            ∑ t ∈ Finset.range B', ηhat t *
              ∑ m1 ∈ Finset.range B',
                e (((t * m1 : ℕ) : ℝ) / (B' : ℝ)) *
                (g1 (x' + (d1 : ZMod B) * (m1 : ZMod B)) *
                 g2 (x' + (d2 : ZMod B) * (m1 : ZMod B)) *
                 g3 (x' + (d3 : ZMod B) * (m1 : ZMod B))) := by
          have hsub : ∀ m1 ∈ Finset.range B',
              e (β * (m1 : ℝ)) *
              (g1 (x' + (d1 : ZMod B) * (m1 : ZMod B)) *
               g2 (x' + (d2 : ZMod B) * (m1 : ZMod B)) *
               g3 (x' + (d3 : ZMod B) * (m1 : ZMod B))) =
              ∑ t ∈ Finset.range B', ηhat t *
                (e (((t * m1 : ℕ) : ℝ) / (B' : ℝ)) *
                (g1 (x' + (d1 : ZMod B) * (m1 : ZMod B)) *
                 g2 (x' + (d2 : ZMod B) * (m1 : ZMod B)) *
                 g3 (x' + (d3 : ZMod B) * (m1 : ZMod B)))) := by
            intro m1 hm1
            rw [dft_inversion (by omega : 0 < B') (fun k => e (β * (k : ℝ))) (Finset.mem_range.1 hm1),
                Finset.sum_mul]
            refine Finset.sum_congr rfl fun t _ => by dsimp only [ηhat]; ring
          rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
        rw [hstep1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hbij : (∑ m1 ∈ Finset.range B',
              e (((t * m1 : ℕ) : ℝ) / (B' : ℝ)) *
              (g1 (x' + (d1 : ZMod B) * (m1 : ZMod B)) *
               g2 (x' + (d2 : ZMod B) * (m1 : ZMod B)) *
               g3 (x' + (d3 : ZMod B) * (m1 : ZMod B)))) =
            ∑ m1 : ZMod B',
              e (((t : ℝ) * (m1.val : ℝ)) / (B' : ℝ)) *
              (g1 (x' + (d1 : ZMod B) * (m1.val : ZMod B)) *
               g2 (x' + (d2 : ZMod B) * (m1.val : ZMod B)) *
               g3 (x' + (d3 : ZMod B) * (m1.val : ZMod B))) := by
          refine Finset.sum_bij (fun m1 _ => (m1 : ZMod B')) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro m1 hm1 m2 hm2 heq
            have h1 := congrArg ZMod.val heq
            rw [ZMod.val_natCast_of_lt (Finset.mem_range.1 hm1),
                ZMod.val_natCast_of_lt (Finset.mem_range.1 hm2)] at h1
            exact h1
          · intro m1 _
            exact ⟨m1.val, Finset.mem_range.2 (ZMod.val_lt m1), ZMod.natCast_zmod_val m1⟩
          · intro m1 hm1
            rw [ZMod.val_natCast_of_lt (Finset.mem_range.1 hm1)]
            push_cast; rfl
        rw [hbij]; ring
      rw [heq_dft]
      calc ‖∑ t ∈ Finset.range B', ηhat t * _‖ ^ 2
          ≤ (∑ t ∈ Finset.range B', ‖ηhat t‖ * ‖_‖) ^ 2 := by
            refine pow_le_pow_left₀ (norm_nonneg _) (le_trans (norm_sum_le _ _) ?_) 2
            exact le_of_eq (Finset.sum_congr rfl fun t _ => norm_mul _ _)
        _ = (∑ t ∈ Finset.range B', Real.sqrt ‖ηhat t‖ * (Real.sqrt ‖ηhat t‖ * ‖_‖)) ^ 2 := by
            congr 1; refine Finset.sum_congr rfl fun t _ => ?_
            rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
        _ ≤ (∑ t ∈ Finset.range B', Real.sqrt ‖ηhat t‖ ^ 2) *
              ∑ t ∈ Finset.range B', (Real.sqrt ‖ηhat t‖ * ‖_‖) ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ = (∑ t ∈ Finset.range B', ‖ηhat t‖) * ∑ t ∈ Finset.range B', ‖ηhat t‖ * ‖_‖ ^ 2 := by
            congr 1
            · exact Finset.sum_congr rfl fun t _ => Real.sq_sqrt (norm_nonneg _)
            · exact Finset.sum_congr rfl fun t _ => by rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
    calc (1 / (B : ℝ)) * ∑ x' : ZMod B, ‖_‖ ^ 2
        ≤ (1 / (B : ℝ)) * ∑ x' : ZMod B,
            ((∑ t ∈ Finset.range B', ‖ηhat t‖) * ∑ t ∈ Finset.range B', ‖ηhat t‖ * ‖_‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x' _ => hx_bound x') (by positivity)
      _ = (∑ t ∈ Finset.range B', ‖ηhat t‖) *
          ∑ t ∈ Finset.range B', ‖ηhat t‖ * ((1 / (B : ℝ)) * ∑ x' : ZMod B, ‖_‖ ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp_rw [← Finset.mul_sum]
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by ring
  have hV_uniform : ∀ t ∈ Finset.range B',
      ((1 / (B : ℝ)) * ∑ x' : ZMod B,
        ‖(1 / (B' : ℂ)) * ∑ m1 : ZMod B',
          e (((t : ℝ) * (m1.val : ℝ)) / (B' : ℝ)) *
          (g1 (x' + (d1 : ZMod B) * (m1.val : ZMod B)) *
           g2 (x' + (d2 : ZMod B) * (m1.val : ZMod B)) *
           g3 (x' + (d3 : ZMod B) * (m1.val : ZMod B)))‖ ^ 2) ≤
      T ^ ((1 : ℝ) / 4) := by
    intro t _
    set v := (1 / (B : ℝ)) * ∑ x' : ZMod B,
      ‖(1 / (B' : ℂ)) * ∑ m1 : ZMod B',
        e (((t : ℝ) * (m1.val : ℝ)) / (B' : ℝ)) *
        (g1 (x' + (d1 : ZMod B) * (m1.val : ZMod B)) *
         g2 (x' + (d2 : ZMod B) * (m1.val : ZMod B)) *
         g3 (x' + (d3 : ZMod B) * (m1.val : ZMod B)))‖ ^ 2
    have hv0 : 0 ≤ v := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    calc v = (v ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by rw [← Real.rpow_mul hv0]; norm_num
      _ = (v ^ 4) ^ ((1 : ℝ) / 4) := by congr 1; exact Real.rpow_natCast v 4
      _ ≤ T ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) (hVt4 t) (by positivity)
  have hH2_final : ‖(1 / ((B : ℂ) * (B' : ℂ))) * ∑ x : ZMod B, ∑ m1 ∈ Finset.range B',
        e (((s'.val : ℝ) * (x.val : ℝ)) / (B : ℝ) + ((r : ℝ) * (m1 : ℝ)) / (B' : ℝ)) *
        (g0 (x + (c0 : ZMod B) * (m1 : ZMod B)) *
         g1 (x + (c1 : ZMod B) * (m1 : ZMod B)) *
         g2 (x + (c2 : ZMod B) * (m1 : ZMod B)) *
         g3 (x + (c3 : ZMod B) * (m1 : ZMod B)))‖ ^ 2 ≤
      (3 + Real.log (B' : ℝ)) ^ 2 * T ^ ((1 : ℝ) / 4) := by
    calc _ ≤ (∑ t ∈ Finset.range B', ‖ηhat t‖) *
            ∑ t ∈ Finset.range B', ‖ηhat t‖ * T ^ ((1 : ℝ) / 4) :=
          le_trans hH2_le (le_trans hsum_dft (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hV_uniform t ht) (norm_nonneg _))
            hL1_nonneg))
      _ = (∑ t ∈ Finset.range B', ‖ηhat t‖) ^ 2 * T ^ ((1 : ℝ) / 4) := by rw [← Finset.sum_mul]; ring
      _ ≤ (3 + Real.log (B' : ℝ)) ^ 2 * T ^ ((1 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL1_nonneg hη_l1 2) (Real.rpow_nonneg hT_nonneg _)
  calc ‖(1 / ((B : ℂ) * (B' : ℂ))) * ∑ x : ZMod B, ∑ m1 ∈ Finset.range B', _‖ ^ 8
      = (‖(1 / ((B : ℂ) * (B' : ℂ))) * ∑ x : ZMod B, ∑ m1 ∈ Finset.range B', _‖ ^ 2) ^ 4 := by ring
    _ ≤ ((3 + Real.log (B' : ℝ)) ^ 2 * T ^ ((1 : ℝ) / 4)) ^ 4 :=
        pow_le_pow_left₀ (sq_nonneg _) hH2_final 4
    _ = (3 + Real.log (B' : ℝ)) ^ 8 * (T ^ ((1 : ℝ) / 4)) ^ (4 : ℝ) := by
        rw [mul_pow, ← pow_mul]; congr 1; exact (Real.rpow_natCast _ 4).symm
    _ = (3 + Real.log (B' : ℝ)) ^ 8 * T := by
        rw [← Real.rpow_mul hT_nonneg]; norm_num

/-! ## Section 6B: Main Theorem `lem:bilinear_halfscale_u4` (`eq:bilinear_halfscale_u4`) -/

/-- Normalized squared `U^4` norm `‖f‖_{U^4(ℤ/Nℤ)}^2 = (u4Pow16 f)^{1/8}`. -/
noncomputable def u4NormSq {N : ℕ} [NeZero N] (f : ZMod N → ℂ) : ℝ :=
  (u4Pow16 f) ^ ((1 : ℝ) / 8)

lemma u4NormSq_nonneg {N : ℕ} [NeZero N] (f : ZMod N → ℂ) : 0 ≤ u4NormSq f :=
  Real.rpow_nonneg (u4Pow16_nonneg f) _

/-- Four-factor bilinear-phase digital kernel `B_m^{(r_0, d_0, q_0)}(y; A, δ)` on `ℤ / g^{2K} ℤ`. -/
noncomputable def Bm (g K : ℕ) (γ : ℝ) (r0 d0 : ℕ) (q0 A δ : ℤ) (m y : ℕ) : ℂ :=
  psiK g γ (2 * K) ((q0 * (m : ℤ) * (y : ℤ) + (q0 * (m : ℤ) * (r0 : ℤ)) / (d0 : ℤ) : ℤ) : ZMod (g ^ (2 * K))) *
  star (psiK g γ (2 * K) ((q0 * (m : ℤ) * ((y : ℤ) + A) + (q0 * (m : ℤ) * (r0 : ℤ)) / (d0 : ℤ) : ℤ) : ZMod (g ^ (2 * K)))) *
  star (psiK g γ (2 * K) ((q0 * (m : ℤ) * ((y : ℤ) + δ) + (q0 * (m : ℤ) * (r0 : ℤ)) / (d0 : ℤ) : ℤ) : ZMod (g ^ (2 * K)))) *
  psiK g γ (2 * K) ((q0 * (m : ℤ) * ((y : ℤ) + A + δ) + (q0 * (m : ℤ) * (r0 : ℤ)) / (d0 : ℤ) : ℤ) : ZMod (g ^ (2 * K)))

lemma norm_Bm (g K : ℕ) (γ : ℝ) (r0 d0 : ℕ) (q0 A δ : ℤ) (m y : ℕ) :
    ‖Bm g K γ r0 d0 q0 A δ m y‖ = 1 := by
  unfold Bm
  simp only [norm_mul, norm_star, norm_psiK, mul_one]

/-- Mean-square bilinear-phase exponential sum `S_{θ, α}^{(r_0, d_0, q_0)}(L, M_0', I_0; A, δ)`
for `L = g^{2K}` and subinterval `I_0 = Finset.Ico a b`. -/
noncomputable def S_bilinear (g K : ℕ) (γ θ α : ℝ) (r0 d0 M0' a b : ℕ) (q0 A δ : ℤ) : ℝ :=
  (1 / ((g ^ (2 * K) : ℕ) : ℝ)) *
    ∑ y ∈ Finset.range (g ^ (2 * K)),
      ‖(1 / (M0' : ℂ)) *
        ∑ m ∈ (Finset.Ico a b).filter (fun m => Nat.Coprime m g),
          Bm g K γ r0 d0 q0 A δ m y * e (θ * (m : ℝ) * (y : ℝ) + α * (m : ℝ))‖ ^ 2

/-- Multiplicative `v_g^*` bound: if `d0 ∣ g ^ e0`, `gcd(q0, g) = 1`, `x ≠ 0`, and
`v_g^*(x) + e0 ≤ V`, then `vgStarLe g (q0 * d0 * x) V`. -/
lemma vgStarLe_mul_of_dvd_pow {g e0 d0 V : ℕ} {q0 x : ℤ}
    (hg : 2 ≤ g) (hd0 : d0 ∣ g ^ e0) (hcop : Nat.Coprime q0.natAbs g)
    (hx0 : x ≠ 0) (hxV : vgStarNat g x.natAbs + e0 ≤ V) :
    vgStarLe g (q0 * (d0 : ℤ) * x) V := by
  have hg0 : g ≠ 0 := by omega
  have hd0_pos : 0 < d0 := Nat.pos_of_dvd_of_pos hd0 (pow_pos (by omega : 0 < g) e0)
  have hq0_ne : q0 ≠ 0 := by
    intro h0; rw [h0, Int.natAbs_zero, Nat.coprime_zero_left] at hcop; omega
  have hne : q0 * (d0 : ℤ) * x ≠ 0 :=
    mul_ne_zero (mul_ne_zero hq0_ne (Nat.cast_ne_zero.2 hd0_pos.ne')) hx0
  refine ⟨hne, Finset.sup_le fun p hp => ?_⟩
  have hp' := Nat.mem_primeFactors.1 hp
  have hvpg : 1 ≤ g.factorization p := Nat.Prime.factorization_pos_of_dvd hp'.1 hg0 hp'.2.1
  have hq0_ndvd : ¬ p ∣ q0.natAbs := by
    intro hpd; exact hp'.1.not_dvd_one ((Nat.Coprime.coprime_dvd_right hp'.2.1 hcop).gcd_eq_one ▸
      Nat.dvd_gcd hpd (dvd_refl p))
  have hvq0 : q0.natAbs.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hq0_ndvd
  have hvd0 : d0.factorization p ≤ e0 * g.factorization p := by
    have hfac := (Nat.factorization_le_iff_dvd hd0_pos.ne' (pow_ne_zero e0 hg0)).2 hd0 p
    simpa [Nat.factorization_pow] using hfac
  have hvx_div : (x.natAbs.factorization p + g.factorization p - 1) / g.factorization p ≤
      vgStarNat g x.natAbs :=
    Finset.le_sup (f := fun q => (x.natAbs.factorization q + g.factorization q - 1) / g.factorization q) hp
  have hvx : x.natAbs.factorization p ≤ vgStarNat g x.natAbs * g.factorization p := by
    by_contra hgt; push Not at hgt
    have h1 : (vgStarNat g x.natAbs + 1) * g.factorization p ≤ x.natAbs.factorization p + g.factorization p - 1 := by
      have : (vgStarNat g x.natAbs + 1) * g.factorization p = vgStarNat g x.natAbs * g.factorization p + g.factorization p := by ring
      omega
    have h2 := (Nat.le_div_iff_mul_le (by omega)).2 h1
    omega
  have hprod : (q0 * (d0 : ℤ) * x).natAbs = q0.natAbs * d0 * x.natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
  rw [hprod, Nat.factorization_mul (mul_ne_zero (Int.natAbs_ne_zero.2 hq0_ne) hd0_pos.ne') (Int.natAbs_ne_zero.2 hx0),
      Nat.factorization_mul (Int.natAbs_ne_zero.2 hq0_ne) hd0_pos.ne',
      Finsupp.add_apply, Finsupp.add_apply, hvq0, zero_add]
  have htot : d0.factorization p + x.natAbs.factorization p ≤ V * g.factorization p := by
    have h1 : (vgStarNat g x.natAbs + e0) * g.factorization p ≤ V * g.factorization p :=
      Nat.mul_le_mul_right _ hxV
    have h2 : (vgStarNat g x.natAbs + e0) * g.factorization p =
        vgStarNat g x.natAbs * g.factorization p + e0 * g.factorization p := by ring
    omega
  have hlt : (d0.factorization p + x.natAbs.factorization p + g.factorization p - 1) / g.factorization p < V + 1 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have : (V + 1) * g.factorization p = V * g.factorization p + g.factorization p := by ring
    omega
  omega

/-- Shifted `c_3`-density bound on `Finset.range (g ^ K)` for arbitrary integer shift `C : ℤ`. -/
lemma card_vgStarGt_c3_shift_le {g K V e0 d0 r0 : ℕ} {q0 C : ℤ}
    (hg : 2 ≤ g) (hd0 : d0 ∣ g ^ e0) (he0V : e0 ≤ V) (hVK : V < K)
    (hcop : Nat.Coprime q0.natAbs g) :
    (((Finset.range (g ^ K)).filter
      (fun y0 : ℕ => vgStarGt g (q0 * ((d0 : ℤ) * ((y0 : ℤ) + C) + (r0 : ℤ))) V)).card : ℝ) ≤
      (g.primeFactors.card : ℝ) * ((g ^ K : ℕ) : ℝ) / (2 : ℝ) ^ (V - e0) := by
  set B := g ^ K
  have hBpos : 0 < B := pow_pos (by omega : 0 < g) K
  have : NeZero B := ⟨hBpos.ne'⟩
  -- For V < K, vgStarGt g x V depends only on x mod B
  have hper : ∀ x1 x2 : ℤ, ((B : ℕ) : ℤ) ∣ (x1 - x2) → (vgStarGt g x1 V ↔ vgStarGt g x2 V) := by
    intro x1 x2 hdvdB
    rw [vgStarGt_iff_exists_prime_dvd hg _ V, vgStarGt_iff_exists_prime_dvd hg _ V]
    refine exists_congr fun p => and_congr_right fun hp => ?_
    have hp' := Nat.mem_primeFactors.1 hp
    have hvpg : 1 ≤ g.factorization p := Nat.Prime.factorization_pos_of_dvd hp'.1 (by omega) hp'.2.1
    have hmB : p ^ (V * g.factorization p + 1) ∣ B := by
      have h1 : V * g.factorization p + 1 ≤ K * g.factorization p := by
        have : (V + 1) * g.factorization p ≤ K * g.factorization p := Nat.mul_le_mul_right _ (by omega)
        have : (V + 1) * g.factorization p = V * g.factorization p + g.factorization p := by ring
        omega
      have h2 : p ^ (K * g.factorization p) ∣ g ^ K := by
        rw [mul_comm, pow_mul]
        exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd g p) K
      exact dvd_trans (Nat.pow_dvd_pow p h1) h2
    have hmdvd : ((p ^ (V * g.factorization p + 1) : ℕ) : ℤ) ∣ (x1 - x2) :=
      dvd_trans (Int.natCast_dvd_natCast.2 hmB) hdvdB
    rw [← Int.natCast_dvd, ← Int.natCast_dvd]
    exact dvd_iff_dvd_of_dvd_sub hmdvd
  -- Bijection y0 ↦ ((y0 : ZMod B) + (C : ZMod B)).val on Finset.range B
  have hcard_eq : ((Finset.range B).filter
        (fun y0 : ℕ => vgStarGt g (q0 * ((d0 : ℤ) * ((y0 : ℤ) + C) + (r0 : ℤ))) V)).card =
      ((Finset.range B).filter
        (fun u : ℕ => vgStarGt g (q0 * ((d0 : ℤ) * (u : ℤ) + (r0 : ℤ))) V)).card := by
    refine Finset.card_bij (fun y0 _ => (((y0 : ZMod B) + (C : ZMod B)).val)) ?_ ?_ ?_
    · intro y0 hy0
      simp only [Finset.mem_filter, Finset.mem_range] at hy0 ⊢
      refine ⟨ZMod.val_lt _, ?_⟩
      have hcong : (((y0 : ZMod B) + (C : ZMod B)).val : ℤ) ≡ (y0 : ℤ) + C [ZMOD (B : ℤ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]; push_cast; simp
      have hsub : ((B : ℕ) : ℤ) ∣
          (q0 * ((d0 : ℤ) * ((y0 : ℤ) + C) + (r0 : ℤ)) -
           q0 * ((d0 : ℤ) * ((((y0 : ZMod B) + (C : ZMod B)).val : ℕ) : ℤ) + (r0 : ℤ))) := by
        have h1 : ((B : ℕ) : ℤ) ∣ ((y0 : ℤ) + C - ((((y0 : ZMod B) + (C : ZMod B)).val : ℕ) : ℤ)) :=
          Int.modEq_iff_dvd.1 hcong
        rcases h1 with ⟨k, hk⟩
        refine ⟨q0 * (d0 : ℤ) * k, ?_⟩
        linear_combination q0 * (d0 : ℤ) * hk
      exact (hper _ _ hsub).1 hy0.2
    · intro y1 hy1 y2 hy2 heq
      have h1lt := (Finset.mem_range.1 (Finset.mem_filter.1 hy1).1)
      have h2lt := (Finset.mem_range.1 (Finset.mem_filter.1 hy2).1)
      have hz : ((y1 : ZMod B) + (C : ZMod B)) = ((y2 : ZMod B) + (C : ZMod B)) := by
        rw [← ZMod.natCast_zmod_val ((y1 : ZMod B) + (C : ZMod B)),
            ← ZMod.natCast_zmod_val ((y2 : ZMod B) + (C : ZMod B)), heq]
      have hyz : (y1 : ZMod B) = (y2 : ZMod B) := add_right_cancel hz
      have hval := congrArg ZMod.val hyz
      rwa [ZMod.val_natCast_of_lt h1lt, ZMod.val_natCast_of_lt h2lt] at hval
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_range] at hu
      set y0 := ((u : ZMod B) - (C : ZMod B)).val
      refine ⟨y0, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨ZMod.val_lt _, ?_⟩
        have hcong : ((y0 : ℤ) + C) ≡ (u : ℤ) [ZMOD (B : ℤ)] := by
          rw [← ZMod.intCast_eq_intCast_iff]; push_cast
          dsimp only [y0]; rw [ZMod.natCast_zmod_val, sub_add_cancel]
        have hsub : ((B : ℕ) : ℤ) ∣
            (q0 * ((d0 : ℤ) * (u : ℤ) + (r0 : ℤ)) -
             q0 * ((d0 : ℤ) * ((y0 : ℤ) + C) + (r0 : ℤ))) := by
          rcases Int.modEq_iff_dvd.1 hcong with ⟨k, hk⟩
          refine ⟨q0 * (d0 : ℤ) * k, ?_⟩
          linear_combination q0 * (d0 : ℤ) * hk
        exact (hper _ _ hsub).1 hu.2
      · dsimp only [y0]
        rw [ZMod.natCast_zmod_val, sub_add_cancel, ZMod.val_natCast_of_lt hu.1]
  rw [hcard_eq]
  exact card_vgStarGt_c3_le hg hd0 he0V hVK hcop

/-- Exact half-scale splitting of `psiK g γ (2 * K)` at `m = m0 + g^K * d0 * m1`, `y = y0 + g^K * y1`. -/
lemma psiK_halfscale_split {g K d0 r0 : ℕ} (hg : 2 ≤ g) (hd0 : 0 < d0) (γ : ℝ)
    (q0 C : ℤ) (m0 y0 m1 y1 : ℕ) :
    let B := g ^ K
    let z0 : ZMod (g ^ (2 * K)) :=
      ((q0 * (m0 : ℤ) * ((y0 : ℤ) + C) + (q0 * (m0 : ℤ) * (r0 : ℤ)) / (d0 : ℤ) : ℤ) : ZMod (g ^ (2 * K)))
    let a : ZMod B := ((z0.val / B : ℕ) : ZMod B)
    let x : ZMod B := (q0 : ZMod B) * (m0 : ZMod B) * (y1 : ZMod B)
    let c : ℤ := q0 * ((d0 : ℤ) * ((y0 : ℤ) + C) + (r0 : ℤ))
    psiK g γ (2 * K)
      ((q0 * ((m0 + B * d0 * m1 : ℕ) : ℤ) * (((y0 + B * y1 : ℕ) : ℤ) + C) +
        (q0 * ((m0 + B * d0 * m1 : ℕ) : ℤ) * (r0 : ℤ)) / (d0 : ℤ) : ℤ) : ZMod (g ^ (2 * K))) =
    e (γ * ((Nat.digits g (z0.val % B)).sum : ℝ)) *
      psiK g γ K (a + (x + (c : ZMod B) * (m1 : ZMod B))) := by
  intro B z0 a x c
  have hBpos : 0 < B := pow_pos (by omega : 0 < g) K
  have : NeZero B := ⟨hBpos.ne'⟩
  have h2K : 2 * K - K = K := by omega
  have hL : g ^ (2 * K) = B * B := by dsimp only [B]; rw [← pow_add, two_mul]
  have hd0Z : (d0 : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hd0.ne'
  -- Exact floor-division shift: ⌊q0*(m0 + B*d0*m1)*r0 / d0⌋ = ⌊q0*m0*r0 / d0⌋ + B * q0 * r0 * m1
  have hdiv_shift : (q0 * ((m0 + B * d0 * m1 : ℕ) : ℤ) * (r0 : ℤ)) / (d0 : ℤ) =
      (q0 * (m0 : ℤ) * (r0 : ℤ)) / (d0 : ℤ) + (B : ℤ) * q0 * (r0 : ℤ) * (m1 : ℤ) := by
    have hnum : q0 * ((m0 + B * d0 * m1 : ℕ) : ℤ) * (r0 : ℤ) =
        q0 * (m0 : ℤ) * (r0 : ℤ) + (d0 : ℤ) * ((B : ℤ) * q0 * (r0 : ℤ) * (m1 : ℤ)) := by
      push_cast; ring
    rw [hnum, Int.add_mul_ediv_left _ _ hd0Z]
  set t : ZMod B := x + (c : ZMod B) * (m1 : ZMod B)
  -- Show the argument in ZMod (g ^ (2 * K)) equals z0 + B * t.val
  have harg : ((q0 * ((m0 + B * d0 * m1 : ℕ) : ℤ) * (((y0 + B * y1 : ℕ) : ℤ) + C) +
        (q0 * ((m0 + B * d0 * m1 : ℕ) : ℤ) * (r0 : ℤ)) / (d0 : ℤ) : ℤ) : ZMod (g ^ (2 * K))) =
      z0 + ((B : ℕ) : ZMod (g ^ (2 * K))) * ((t.val : ℕ) : ZMod (g ^ (2 * K))) := by
    rw [hdiv_shift]
    have hB2_zero : ((B : ℕ) : ZMod (g ^ (2 * K))) * ((B : ℕ) : ZMod (g ^ (2 * K))) = 0 := by
      have : ((B * B : ℕ) : ZMod (g ^ (2 * K))) = 0 := by rw [← hL]; exact ZMod.natCast_self _
      simpa [Nat.cast_mul] using this
    have ht_cong : (t.val : ℤ) ≡ q0 * (m0 : ℤ) * (y1 : ℤ) + c * (m1 : ℤ) [ZMOD (B : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]; push_cast
      dsimp only [t, x, c]; simp only [ZMod.natCast_zmod_val]
    rcases Int.modEq_iff_dvd.1 ht_cong with ⟨k, hk⟩
    have hBt : ((B : ℕ) : ZMod (g ^ (2 * K))) * ((t.val : ℕ) : ZMod (g ^ (2 * K))) =
        ((B : ℕ) : ZMod (g ^ (2 * K))) * ((q0 * (m0 : ℤ) * (y1 : ℤ) + c * (m1 : ℤ) : ℤ) : ZMod (g ^ (2 * K))) := by
      have hcast := congrArg (Int.cast : ℤ → ZMod (g ^ (2 * K))) hk
      push_cast at hcast
      have hdiff : ((B : ℕ) : ZMod (g ^ (2 * K))) * (((q0 * (m0 : ℤ) * (y1 : ℤ) + c * (m1 : ℤ) : ℤ) : ZMod (g ^ (2 * K))) - ((t.val : ℕ) : ZMod (g ^ (2 * K)))) = 0 := by
        have h1 : (((q0 * (m0 : ℤ) * (y1 : ℤ) + c * (m1 : ℤ) : ℤ) : ZMod (g ^ (2 * K))) - ((t.val : ℕ) : ZMod (g ^ (2 * K)))) =
            ((B : ℕ) : ZMod (g ^ (2 * K))) * (k : ZMod (g ^ (2 * K))) := by
          simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hcast
        rw [h1, ← mul_assoc, hB2_zero, zero_mul]
      exact (sub_eq_zero.1 (by rw [mul_sub] at hdiff; exact hdiff)).symm
    rw [hBt]
    dsimp only [z0, c]
    push_cast
    rw [← add_assoc]
    calc (q0 : ZMod (g ^ (2 * K))) * ((m0 : ZMod (g ^ (2 * K))) + (B : ZMod (g ^ (2 * K))) * (d0 : ZMod (g ^ (2 * K))) * (m1 : ZMod (g ^ (2 * K)))) *
            ((y0 : ZMod (g ^ (2 * K))) + (B : ZMod (g ^ (2 * K))) * (y1 : ZMod (g ^ (2 * K))) + (C : ZMod (g ^ (2 * K)))) +
          (((q0 * (m0 : ℤ) * (r0 : ℤ)) / (d0 : ℤ) : ℤ) : ZMod (g ^ (2 * K))) +
          (B : ZMod (g ^ (2 * K))) * (q0 : ZMod (g ^ (2 * K))) * (r0 : ZMod (g ^ (2 * K))) * (m1 : ZMod (g ^ (2 * K)))
        = (q0 : ZMod (g ^ (2 * K))) * (m0 : ZMod (g ^ (2 * K))) * ((y0 : ZMod (g ^ (2 * K))) + (C : ZMod (g ^ (2 * K)))) +
          (((q0 * (m0 : ℤ) * (r0 : ℤ)) / (d0 : ℤ) : ℤ) : ZMod (g ^ (2 * K))) +
          (B : ZMod (g ^ (2 * K))) * ((q0 : ZMod (g ^ (2 * K))) * (m0 : ZMod (g ^ (2 * K))) * (y1 : ZMod (g ^ (2 * K))) +
            (q0 : ZMod (g ^ (2 * K))) * ((d0 : ZMod (g ^ (2 * K))) * ((y0 : ZMod (g ^ (2 * K))) + (C : ZMod (g ^ (2 * K)))) + (r0 : ZMod (g ^ (2 * K)))) * (m1 : ZMod (g ^ (2 * K)))) +
          ((B : ZMod (g ^ (2 * K))) * (B : ZMod (g ^ (2 * K)))) * ((q0 : ZMod (g ^ (2 * K))) * (d0 : ZMod (g ^ (2 * K))) * (m1 : ZMod (g ^ (2 * K))) * (y1 : ZMod (g ^ (2 * K)))) := by ring
      _ = _ := by rw [hB2_zero, zero_mul, add_zero]
  rw [harg]
  have hsplit_eq : ∀ {K' : ℕ} (h : K' = K) (t' : ZMod (g ^ K')),
      t'.val = (cast (by rw [h] : ZMod (g ^ K') = ZMod (g ^ K)) t').val →
      psiK g γ K' (((z0.val / B : ℕ) : ZMod (g ^ K')) + t') =
      psiK g γ K (a + cast (by rw [h] : ZMod (g ^ K') = ZMod (g ^ K)) t') := by
    rintro _ rfl t' _; rfl
  have hcast_val : ∀ {M N : ℕ} (h : M = N) (u : ZMod (g ^ M)),
      (cast (by rw [h] : ZMod (g ^ M) = ZMod (g ^ N)) u).val = u.val := by
    rintro M _ rfl u; rfl
  set t' : ZMod (g ^ (2 * K - K)) := cast (by rw [h2K]) t
  have ht'_val : t'.val = t.val := hcast_val h2K.symm t
  have hsplit := psiK_add_pow_mul (g := g) (K := 2 * K) (V := K) hg (by omega) γ z0 t'
  rw [ht'_val] at hsplit
  rw [hsplit]
  congr 1
  have hback : cast (by rw [h2K] : ZMod (g ^ (2 * K - K)) = ZMod (g ^ K)) t' = t := by
    dsimp only [t']; exact cast_cast _ _ _
  rw [hsplit_eq h2K t' (by rw [hback, ht'_val]), hback]

/-- Periodicity lift from `ZMod B'` to `ZMod B` when `B = d0 * B'` and `d0 ∣ d`. -/
lemma zmod_sum_lift_of_dvd {B d0 B' : ℕ} [NeZero B] [NeZero B']
    (hB : B = d0 * B') (hd0_pos : 0 < d0) (d : ℤ) (hd : (d0 : ℤ) ∣ d) (F : ZMod B → ℂ) :
    (∑ h : ZMod B, F ((d : ZMod B) * h)) =
      (d0 : ℂ) * ∑ h' : ZMod B', F ((d : ZMod B) * (h'.val : ZMod B)) := by
  rcases hd with ⟨k, rfl⟩
  have hB' : 0 < B' := NeZero.pos B'
  have hB0 : ((d0 : ℤ) : ZMod B) * ((B' : ℕ) : ZMod B) = 0 := by
    have : ((d0 * B' : ℕ) : ZMod B) = 0 := by rw [← hB]; exact ZMod.natCast_self B
    simpa [Nat.cast_mul, Int.cast_natCast] using this
  have hper : ∀ (q : ZMod d0) (h' : ZMod B'),
      (((d0 : ℤ) * k : ℤ) : ZMod B) * (((q.val * B' + h'.val : ℕ) : ZMod B)) =
      (((d0 : ℤ) * k : ℤ) : ZMod B) * (h'.val : ZMod B) := by
    intro q h'
    push_cast
    have hzero : (d0 : ZMod B) * (k : ZMod B) * ((q.val : ZMod B) * (B' : ZMod B)) = 0 := by
      calc _ = ((d0 : ZMod B) * (B' : ZMod B)) * ((k : ZMod B) * (q.val : ZMod B)) := by ring
        _ = 0 := by rw [show (d0 : ZMod B) * (B' : ZMod B) = 0 by simpa using hB0, zero_mul]
    rw [mul_add, hzero, zero_add]
  have : NeZero d0 := ⟨hd0_pos.ne'⟩
  have hbij : (∑ h : ZMod B, F ((((d0 : ℤ) * k : ℤ) : ZMod B) * h)) =
      ∑ p : ZMod d0 × ZMod B', F ((((d0 : ℤ) * k : ℤ) : ZMod B) * (((p.1.val * B' + p.2.val : ℕ) : ZMod B))) := by
    refine Finset.sum_bij (fun h _ => (((h.val / B' : ℕ) : ZMod d0), ((h.val % B' : ℕ) : ZMod B'))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro h1 _ h2 _ heq
      have h1lt : h1.val < B' * d0 := by rw [mul_comm, ← hB]; exact ZMod.val_lt h1
      have h2lt : h2.val < B' * d0 := by rw [mul_comm, ← hB]; exact ZMod.val_lt h2
      have hq : h1.val / B' = h2.val / B' := by
        have := congrArg (fun p : ZMod d0 × ZMod B' => p.1.val) heq
        rwa [ZMod.val_natCast_of_lt ((Nat.div_lt_iff_lt_mul hB').2 (by rw [mul_comm]; exact h1lt)),
             ZMod.val_natCast_of_lt ((Nat.div_lt_iff_lt_mul hB').2 (by rw [mul_comm]; exact h2lt))] at this
      have hr : h1.val % B' = h2.val % B' := by
        have := congrArg (fun p : ZMod d0 × ZMod B' => p.2.val) heq
        rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hB'),
             ZMod.val_natCast_of_lt (Nat.mod_lt _ hB')] at this
      have hv : h1.val = h2.val := by
        rw [← Nat.div_add_mod h1.val B', ← Nat.div_add_mod h2.val B', hq, hr]
      exact (ZMod.val_injective B) hv
    · intro p _
      set n := p.1.val * B' + p.2.val
      have hn_lt : n < B := by
        dsimp only [n]; rw [hB]
        have h1 : p.1.val + 1 ≤ d0 := ZMod.val_lt p.1
        have h2 : p.2.val < B' := ZMod.val_lt p.2
        nlinarith
      refine ⟨(n : ZMod B), Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast_of_lt hn_lt]
      have hdiv : n / B' = p.1.val := by
        dsimp only [n]
        rw [mul_comm p.1.val B', Nat.mul_add_div hB', Nat.div_eq_of_lt (ZMod.val_lt p.2), add_zero]
      have hmod : n % B' = p.2.val := by
        dsimp only [n]
        rw [mul_comm p.1.val B', Nat.mul_add_mod, Nat.mod_eq_of_lt (ZMod.val_lt p.2)]
      ext
      · simp [hdiv]
      · simp [hmod]
    · intro h _
      have h1lt : h.val < B' * d0 := by rw [mul_comm, ← hB]; exact ZMod.val_lt h
      have hdiv_lt : h.val / B' < d0 := (Nat.div_lt_iff_lt_mul hB').2 (by rw [mul_comm]; exact h1lt)
      rw [ZMod.val_natCast_of_lt hdiv_lt, ZMod.val_natCast_of_lt (Nat.mod_lt _ hB')]
      have hrec : h.val / B' * B' + h.val % B' = h.val := by rw [mul_comm]; exact Nat.div_add_mod h.val B'
      rw [hrec, ZMod.natCast_zmod_val]
  rw [hbij, Fintype.sum_prod_type]
  simp_rw [hper, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

/-- Helper: lifting the 3 inner `ZMod B'` shifts to `ZMod B` and bounding by `B * u4Pow16`. -/
lemma u4_sum_lift3_le {g K V d0 B' : ℕ} (hg : 2 ≤ g) (hVK : V ≤ K)
    (hB : g ^ K = d0 * B') (hd0_pos : 0 < d0) (hB' : 1 ≤ B') (γ : ℝ)
    (a3 : ZMod (g ^ K)) (c0 c1 c2 c3 : ℤ)
    (hd1 : (d0 : ℤ) ∣ (c3 - c0)) (hd2 : (d0 : ℤ) ∣ (c3 - c1)) (hd3 : (d0 : ℤ) ∣ (c3 - c2))
    (hgcd0 : Nat.gcd c3.natAbs (g ^ K) ∣ g ^ V)
    (hgcd1 : Nat.gcd (c3 - c0).natAbs (g ^ K) ∣ g ^ V)
    (hgcd2 : Nat.gcd (c3 - c1).natAbs (g ^ K) ∣ g ^ V)
    (hgcd3 : Nat.gcd (c3 - c2).natAbs (g ^ K) ∣ g ^ V) :
    haveI : NeZero (g ^ K) := ⟨(pow_pos (by omega : 0 < g) K).ne'⟩
    haveI : NeZero B' := ⟨by omega⟩
    haveI : NeZero (g ^ (K - V)) := ⟨(pow_pos (by omega : 0 < g) (K - V)).ne'⟩
    (∑ u : ZMod (g ^ K),
      (1 / (((g ^ K : ℕ) : ℝ) * (B' : ℝ) ^ 3)) *
        (∑ h2 : ZMod B', ∑ h3 : ZMod B', ∑ h4 : ZMod B', ∑ z : ZMod (g ^ K),
          gowerDelta (((c3 - c2 : ℤ) : ZMod (g ^ K)) * (h4.val : ZMod (g ^ K)))
            (gowerDelta (((c3 - c1 : ℤ) : ZMod (g ^ K)) * (h3.val : ZMod (g ^ K)))
              (gowerDelta (((c3 - c0 : ℤ) : ZMod (g ^ K)) * (h2.val : ZMod (g ^ K)))
                (gowerDelta ((c3 : ZMod (g ^ K)) * u) (fun z => psiK g γ K (a3 + z))))) z).re) ≤
      ((g ^ K : ℕ) : ℝ) * u4Pow16 (psiK g γ (K - V)) := by
  let B := g ^ K
  have : NeZero B := ⟨(pow_pos (by omega : 0 < g) K).ne'⟩
  have : NeZero B' := ⟨by omega⟩
  have : NeZero (g ^ (K - V)) := ⟨(pow_pos (by omega : 0 < g) (K - V)).ne'⟩
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 (NeZero.pos B)
  have hB'pos : (0 : ℝ) < (B' : ℝ) := Nat.cast_pos.2 (by omega)
  let g3 : ZMod B → ℂ := fun z => psiK g γ K (a3 + z)
  have hsum_lift := zmod_sum_lift_of_dvd hB hd0_pos
  set Sbig : ℂ := ∑ z : ZMod B, ∑ u : ZMod B, ∑ h2 : ZMod B, ∑ h3 : ZMod B, ∑ h4 : ZMod B,
    gowerDelta (((c3 - c2 : ℤ) : ZMod B) * h4)
      (gowerDelta (((c3 - c1 : ℤ) : ZMod B) * h3)
        (gowerDelta (((c3 - c0 : ℤ) : ZMod B) * h2)
          (gowerDelta ((c3 : ZMod B) * u) (psiK g γ K)))) z
  have htr : ∀ (h : ZMod B) (f : ZMod B → ℂ),
      gowerDelta h (fun y => f (a3 + y)) = fun y => gowerDelta h f (a3 + y) := by
    intro h f; ext y; unfold gowerDelta; dsimp only; rw [add_assoc]
  have hg3_eq : ∀ u h2 h3 h4 : ZMod B,
      (∑ z : ZMod B, gowerDelta (((c3 - c2 : ℤ) : ZMod B) * h4)
        (gowerDelta (((c3 - c1 : ℤ) : ZMod B) * h3)
          (gowerDelta (((c3 - c0 : ℤ) : ZMod B) * h2)
            (gowerDelta ((c3 : ZMod B) * u) g3))) z) =
      ∑ z : ZMod B, gowerDelta (((c3 - c2 : ℤ) : ZMod B) * h4)
        (gowerDelta (((c3 - c1 : ℤ) : ZMod B) * h3)
          (gowerDelta (((c3 - c0 : ℤ) : ZMod B) * h2)
            (gowerDelta ((c3 : ZMod B) * u) (psiK g γ K)))) z := by
    intro u h2 h3 h4; dsimp only [g3]; simp_rw [htr]
    exact Fintype.sum_equiv (Equiv.addLeft a3) _ _ (fun _ => rfl)
  have hmove : Sbig = ∑ u : ZMod B, ∑ h2 : ZMod B, ∑ h3 : ZMod B, ∑ h4 : ZMod B, ∑ z : ZMod B,
      gowerDelta (((c3 - c2 : ℤ) : ZMod B) * h4)
        (gowerDelta (((c3 - c1 : ℤ) : ZMod B) * h3)
          (gowerDelta (((c3 - c0 : ℤ) : ZMod B) * h2)
            (gowerDelta ((c3 : ZMod B) * u) g3))) z := by
    dsimp only [Sbig]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h2 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h3 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h4 _ => (hg3_eq u h2 h3 h4).symm
  have hSbig_eq : Sbig = ((d0 : ℂ) ^ 3) *
      ∑ u : ZMod B, ∑ h2 : ZMod B', ∑ h3 : ZMod B', ∑ h4 : ZMod B', ∑ z : ZMod B,
        gowerDelta (((c3 - c2 : ℤ) : ZMod B) * (h4.val : ZMod B))
          (gowerDelta (((c3 - c1 : ℤ) : ZMod B) * (h3.val : ZMod B))
            (gowerDelta (((c3 - c0 : ℤ) : ZMod B) * (h2.val : ZMod B))
              (gowerDelta ((c3 : ZMod B) * u) g3))) z := by
    rw [hmove]
    have hl1 : ∀ u : ZMod B,
        (∑ h2 : ZMod B, ∑ h3 : ZMod B, ∑ h4 : ZMod B, ∑ z : ZMod B,
          gowerDelta (((c3 - c2 : ℤ) : ZMod B) * h4)
            (gowerDelta (((c3 - c1 : ℤ) : ZMod B) * h3)
              (gowerDelta (((c3 - c0 : ℤ) : ZMod B) * h2)
                (gowerDelta ((c3 : ZMod B) * u) g3))) z) =
        ((d0 : ℂ) ^ 3) * ∑ h2 : ZMod B', ∑ h3 : ZMod B', ∑ h4 : ZMod B', ∑ z : ZMod B,
          gowerDelta (((c3 - c2 : ℤ) : ZMod B) * (h4.val : ZMod B))
            (gowerDelta (((c3 - c1 : ℤ) : ZMod B) * (h3.val : ZMod B))
              (gowerDelta (((c3 - c0 : ℤ) : ZMod B) * (h2.val : ZMod B))
                (gowerDelta ((c3 : ZMod B) * u) g3))) z := by
      intro u
      rw [hsum_lift (c3 - c0) hd1 (fun x2 => ∑ h3 : ZMod B, ∑ h4 : ZMod B, ∑ z : ZMod B,
        gowerDelta (((c3 - c2 : ℤ) : ZMod B) * h4)
          (gowerDelta (((c3 - c1 : ℤ) : ZMod B) * h3)
            (gowerDelta x2 (gowerDelta ((c3 : ZMod B) * u) g3))) z)]
      have hl2 : ∀ h2 : ZMod B',
          (∑ h3 : ZMod B, ∑ h4 : ZMod B, ∑ z : ZMod B,
            gowerDelta (((c3 - c2 : ℤ) : ZMod B) * h4)
              (gowerDelta (((c3 - c1 : ℤ) : ZMod B) * h3)
                (gowerDelta (((c3 - c0 : ℤ) : ZMod B) * (h2.val : ZMod B))
                  (gowerDelta ((c3 : ZMod B) * u) g3))) z) =
          ((d0 : ℂ) ^ 2) * ∑ h3 : ZMod B', ∑ h4 : ZMod B', ∑ z : ZMod B,
            gowerDelta (((c3 - c2 : ℤ) : ZMod B) * (h4.val : ZMod B))
              (gowerDelta (((c3 - c1 : ℤ) : ZMod B) * (h3.val : ZMod B))
                (gowerDelta (((c3 - c0 : ℤ) : ZMod B) * (h2.val : ZMod B))
                  (gowerDelta ((c3 : ZMod B) * u) g3))) z := by
        intro h2
        rw [hsum_lift (c3 - c1) hd2 (fun x3 => ∑ h4 : ZMod B, ∑ z : ZMod B,
          gowerDelta (((c3 - c2 : ℤ) : ZMod B) * h4)
            (gowerDelta x3 (gowerDelta (((c3 - c0 : ℤ) : ZMod B) * (h2.val : ZMod B))
              (gowerDelta ((c3 : ZMod B) * u) g3))) z)]
        have hl3 : ∀ h3 : ZMod B',
            (∑ h4 : ZMod B, ∑ z : ZMod B,
              gowerDelta (((c3 - c2 : ℤ) : ZMod B) * h4)
                (gowerDelta (((c3 - c1 : ℤ) : ZMod B) * (h3.val : ZMod B))
                  (gowerDelta (((c3 - c0 : ℤ) : ZMod B) * (h2.val : ZMod B))
                    (gowerDelta ((c3 : ZMod B) * u) g3))) z) =
            (d0 : ℂ) * ∑ h4 : ZMod B', ∑ z : ZMod B,
              gowerDelta (((c3 - c2 : ℤ) : ZMod B) * (h4.val : ZMod B))
                (gowerDelta (((c3 - c1 : ℤ) : ZMod B) * (h3.val : ZMod B))
                  (gowerDelta (((c3 - c0 : ℤ) : ZMod B) * (h2.val : ZMod B))
                    (gowerDelta ((c3 : ZMod B) * u) g3))) z :=
          fun h3 => hsum_lift (c3 - c2) hd3 (fun x4 => ∑ z : ZMod B,
            gowerDelta x4 (gowerDelta (((c3 - c1 : ℤ) : ZMod B) * (h3.val : ZMod B))
              (gowerDelta (((c3 - c0 : ℤ) : ZMod B) * (h2.val : ZMod B))
                (gowerDelta ((c3 : ZMod B) * u) g3))) z)
        simp_rw [hl3, ← Finset.mul_sum]
        rw [← mul_assoc, sq]
      simp_rw [hl2, ← Finset.mul_sum]
      rw [← mul_assoc, show (d0 : ℂ) * (d0 : ℂ) ^ 2 = (d0 : ℂ) ^ 3 by ring]
    simp_rw [hl1, ← Finset.mul_sum]
  have hre_eq : (∑ u : ZMod B,
      (1 / ((B : ℝ) * (B' : ℝ) ^ 3)) *
        (∑ h2 : ZMod B', ∑ h3 : ZMod B', ∑ h4 : ZMod B', ∑ z : ZMod B,
          gowerDelta (((c3 - c2 : ℤ) : ZMod B) * (h4.val : ZMod B))
            (gowerDelta (((c3 - c1 : ℤ) : ZMod B) * (h3.val : ZMod B))
              (gowerDelta (((c3 - c0 : ℤ) : ZMod B) * (h2.val : ZMod B))
                (gowerDelta ((c3 : ZMod B) * u) g3))) z).re) = Sbig.re / ((B : ℝ) ^ 4) := by
    have hre := congrArg Complex.re hSbig_eq
    rw [show ((d0 : ℂ) ^ 3) = (((d0 : ℝ) ^ 3 : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul] at hre
    have hBR : (B : ℝ) = (d0 : ℝ) * (B' : ℝ) := by exact_mod_cast hB
    have hd0R : (0 : ℝ) < (d0 : ℝ) := Nat.cast_pos.2 hd0_pos
    rw [← Finset.mul_sum, ← Complex.re_sum, hre, hBR]
    field_simp [hd0R.ne', hB'pos.ne']
  have hgoal : (∑ u : ZMod B, (1 / ((B : ℝ) * (B' : ℝ) ^ 3)) *
        (∑ h2 : ZMod B', ∑ h3 : ZMod B', ∑ h4 : ZMod B', ∑ z : ZMod B,
          gowerDelta (((c3 - c2 : ℤ) : ZMod B) * (h4.val : ZMod B))
            (gowerDelta (((c3 - c1 : ℤ) : ZMod B) * (h3.val : ZMod B))
              (gowerDelta (((c3 - c0 : ℤ) : ZMod B) * (h2.val : ZMod B))
                (gowerDelta ((c3 : ZMod B) * u) g3))) z).re) ≤ (B : ℝ) * u4Pow16 (psiK g γ (K - V)) := by
    rw [hre_eq]
    have hbound := norm_u4_scaled_shifts_le_u4Pow16 hg hVK γ hgcd0 hgcd1 hgcd2 hgcd3
    have hre_le : Sbig.re ≤ ((B : ℝ) ^ 5) * u4Pow16 (psiK g γ (K - V)) :=
      le_trans (Complex.re_le_norm Sbig) hbound
    rw [div_le_iff₀ (pow_pos hBpos 4)]
    calc Sbig.re ≤ (B : ℝ) ^ 5 * u4Pow16 (psiK g γ (K - V)) := hre_le
      _ = (B : ℝ) * u4Pow16 (psiK g γ (K - V)) * (B : ℝ) ^ 4 := by ring
  exact hgoal

/-- Extending the 3-axis `ZMod B'` Gowers sum + `h1 ∈ Ioo (-B') B'` sum to the full `ZMod (g ^ K)`
`U^4` sum bounded by `2 * d0 * u4Pow16 (psiK g γ (K - V))`. -/
lemma u4_sum_scaled_zmodB'_to_zmodB {g K V d0 B' : ℕ} (hg : 2 ≤ g) (hVK : V ≤ K)
    (hB : g ^ K = d0 * B') (hB' : 1 ≤ B') (γ : ℝ)
    (a3 : ZMod (g ^ K)) (c0 c1 c2 c3 : ℤ)
    (hd1 : (d0 : ℤ) ∣ (c3 - c0)) (hd2 : (d0 : ℤ) ∣ (c3 - c1)) (hd3 : (d0 : ℤ) ∣ (c3 - c2))
    (hgcd0 : Nat.gcd c3.natAbs (g ^ K) ∣ g ^ V)
    (hgcd1 : Nat.gcd (c3 - c0).natAbs (g ^ K) ∣ g ^ V)
    (hgcd2 : Nat.gcd (c3 - c1).natAbs (g ^ K) ∣ g ^ V)
    (hgcd3 : Nat.gcd (c3 - c2).natAbs (g ^ K) ∣ g ^ V) :
    haveI : NeZero (g ^ K) := ⟨(pow_pos (by omega : 0 < g) K).ne'⟩
    haveI : NeZero B' := ⟨by omega⟩
    haveI : NeZero (g ^ (K - V)) := ⟨(pow_pos (by omega : 0 < g) (K - V)).ne'⟩
    let g3 : ZMod (g ^ K) → ℂ := fun z => psiK g γ K (a3 + z)
    (1 / (B' : ℝ)) * ∑ h1 ∈ Finset.Ioo (-(B' : ℤ)) (B' : ℤ),
      ((1 / (((g ^ K : ℕ) : ℝ) * (B' : ℝ) ^ 3)) *
        (∑ h2 : ZMod B', ∑ h3 : ZMod B', ∑ h4 : ZMod B', ∑ z : ZMod (g ^ K),
          gowerDelta (((c3 - c2 : ℤ) : ZMod (g ^ K)) * (h4.val : ZMod (g ^ K)))
            (gowerDelta (((c3 - c1 : ℤ) : ZMod (g ^ K)) * (h3.val : ZMod (g ^ K)))
              (gowerDelta (((c3 - c0 : ℤ) : ZMod (g ^ K)) * (h2.val : ZMod (g ^ K)))
                (gowerDelta ((c3 : ZMod (g ^ K)) * (h1 : ZMod (g ^ K))) g3))) z).re) ≤
      2 * (d0 : ℝ) * u4Pow16 (psiK g γ (K - V)) := by
  let B := g ^ K
  have : NeZero B := ⟨(pow_pos (by omega : 0 < g) K).ne'⟩
  have : NeZero B' := ⟨by omega⟩
  have : NeZero (g ^ (K - V)) := ⟨(pow_pos (by omega : 0 < g) (K - V)).ne'⟩
  have hB'pos : (0 : ℝ) < (B' : ℝ) := Nat.cast_pos.2 (by omega)
  have hd0_pos : 0 < d0 := by
    by_contra h0; push Not at h0
    have hd00 : d0 = 0 := by omega
    rw [hd00, zero_mul] at hB
    exact (pow_pos (by omega : 0 < g) K).ne' hB
  let g3 : ZMod B → ℂ := fun z => psiK g γ K (a3 + z)
  let Tfull : ZMod B → ℝ := fun u =>
    (1 / ((B : ℝ) * (B' : ℝ) ^ 3)) *
      (∑ h2 : ZMod B', ∑ h3 : ZMod B', ∑ h4 : ZMod B', ∑ z : ZMod B,
        gowerDelta (((c3 - c2 : ℤ) : ZMod B) * (h4.val : ZMod B))
          (gowerDelta (((c3 - c1 : ℤ) : ZMod B) * (h3.val : ZMod B))
            (gowerDelta (((c3 - c0 : ℤ) : ZMod B) * (h2.val : ZMod B))
              (gowerDelta ((c3 : ZMod B) * u) g3))) z).re
  have hTfull_nn : ∀ u : ZMod B, 0 ≤ Tfull u := by
    intro u
    have hd10 : (d0 : ℤ) ∣ (c1 - c0) := by
      have : c1 - c0 = (c3 - c0) - (c3 - c1) := by ring
      rw [this]; exact dvd_sub hd1 hd2
    have hd20 : (d0 : ℤ) ∣ (c2 - c0) := by
      have : c2 - c0 = (c3 - c0) - (c3 - c2) := by ring
      rw [this]; exact dvd_sub hd1 hd3
    have hcs := three_step_cs_u3 hB hB'
      (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ))
      (gowerDelta ((c3 : ZMod B) * u) g3)
      (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)
      c0 c1 c2 c3 hd10 hd20 hd1 0 0
    have hlog_pos : 0 < (3 + Real.log (B' : ℝ)) ^ 8 := by
      have h1 : 0 ≤ Real.log (B' : ℝ) := Real.log_nonneg (by exact_mod_cast hB')
      positivity
    have hnn : 0 ≤ (3 + Real.log (B' : ℝ)) ^ 8 * Tfull u := le_trans (by positivity) hcs
    exact nonneg_of_mul_nonneg_right hnn hlog_pos
  have hIoo_le : ∑ h1 ∈ Finset.Ioo (-(B' : ℤ)) (B' : ℤ), Tfull (h1 : ZMod B) ≤
      2 * ∑ u : ZMod B, Tfull u := by
    have hB'leB : B' ≤ B := by dsimp only [B]; rw [hB]; exact Nat.le_mul_of_pos_left B' hd0_pos
    have hsplit : Finset.Ioo (-(B' : ℤ)) (B' : ℤ) =
        Finset.Ico (0 : ℤ) (B' : ℤ) ∪ Finset.Ioo (-(B' : ℤ)) (0 : ℤ) := by
      ext z; simp only [Finset.mem_Ioo, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.Ico (0 : ℤ) (B' : ℤ)) (Finset.Ioo (-(B' : ℤ)) (0 : ℤ)) := by
      rw [Finset.disjoint_left]; intro z h1 h2
      simp only [Finset.mem_Ico, Finset.mem_Ioo] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj, two_mul]
    refine add_le_add ?_ ?_
    · have hinj : Set.InjOn (fun z : ℤ => (z : ZMod B)) (Finset.Ico (0 : ℤ) (B' : ℤ) : Set ℤ) := by
        intro z1 hz1 z2 hz2 heq
        simp only [Finset.coe_Ico, Set.mem_Ico] at hz1 hz2
        have hdvd : ((B : ℕ) : ℤ) ∣ (z1 - z2) := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 heq.symm
        rcases hdvd with ⟨k, hk⟩
        have hlt : |z1 - z2| < (B : ℤ) := by rw [abs_lt]; omega
        rw [hk, abs_mul, abs_of_pos (show (0 : ℤ) < (B : ℤ) by omega)] at hlt
        have hk0 : k = 0 := by
          by_contra hk'; have := Int.one_le_abs hk'; nlinarith
        rw [hk0, mul_zero] at hk; omega
      calc ∑ h1 ∈ Finset.Ico (0 : ℤ) (B' : ℤ), Tfull (h1 : ZMod B)
          = ∑ u ∈ (Finset.Ico (0 : ℤ) (B' : ℤ)).image (fun z : ℤ => (z : ZMod B)), Tfull u :=
            (Finset.sum_image (fun x hx y hy h => hinj hx hy h)).symm
        _ ≤ ∑ u : ZMod B, Tfull u := Finset.sum_le_univ_sum_of_nonneg hTfull_nn
    · have hinj : Set.InjOn (fun z : ℤ => (z : ZMod B)) (Finset.Ioo (-(B' : ℤ)) (0 : ℤ) : Set ℤ) := by
        intro z1 hz1 z2 hz2 heq
        simp only [Finset.coe_Ioo, Set.mem_Ioo] at hz1 hz2
        have hdvd : ((B : ℕ) : ℤ) ∣ (z1 - z2) := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 heq.symm
        rcases hdvd with ⟨k, hk⟩
        have hlt : |z1 - z2| < (B : ℤ) := by rw [abs_lt]; omega
        rw [hk, abs_mul, abs_of_pos (show (0 : ℤ) < (B : ℤ) by omega)] at hlt
        have hk0 : k = 0 := by
          by_contra hk'; have := Int.one_le_abs hk'; nlinarith
        rw [hk0, mul_zero] at hk; omega
      calc ∑ h1 ∈ Finset.Ioo (-(B' : ℤ)) (0 : ℤ), Tfull (h1 : ZMod B)
          = ∑ u ∈ (Finset.Ioo (-(B' : ℤ)) (0 : ℤ)).image (fun z : ℤ => (z : ZMod B)), Tfull u :=
            (Finset.sum_image (fun x hx y hy h => hinj hx hy h)).symm
        _ ≤ ∑ u : ZMod B, Tfull u := Finset.sum_le_univ_sum_of_nonneg hTfull_nn
  have hsum_full : (∑ u : ZMod B, Tfull u) ≤ (B : ℝ) * u4Pow16 (psiK g γ (K - V)) :=
    u4_sum_lift3_le hg hVK hB hd0_pos hB' γ a3 c0 c1 c2 c3 hd1 hd2 hd3 hgcd0 hgcd1 hgcd2 hgcd3
  have hBR : (B : ℝ) = (d0 : ℝ) * (B' : ℝ) := by exact_mod_cast hB
  calc (1 / (B' : ℝ)) * ∑ h1 ∈ Finset.Ioo (-(B' : ℤ)) (B' : ℤ), Tfull (h1 : ZMod B)
      ≤ (1 / (B' : ℝ)) * (2 * ∑ u : ZMod B, Tfull u) :=
        mul_le_mul_of_nonneg_left hIoo_le (by positivity)
    _ ≤ (1 / (B' : ℝ)) * (2 * ((B : ℝ) * u4Pow16 (psiK g γ (K - V)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_full (by positivity)) (by positivity)
    _ = 2 * (d0 : ℝ) * u4Pow16 (psiK g γ (K - V)) := by
        rw [hBR]; field_simp [hB'pos.ne']

/-- DFT expansion + change of variables `x = q0 * m0 * y1 mod B` for the mean-square `F_theta`. -/
lemma F_theta_expand_le {B B' : ℕ} [NeZero B] [NeZero B'] (hB' : 1 ≤ B')
    (g0 g1 g2 g3 : ZMod B → ℂ) (c0 c1 c2 c3 : ℤ)
    (qm : ℤ) (hcop_qm : Nat.Coprime qm.natAbs B)
    (a' b' : ℕ) (_ha'b' : a' ≤ b') (hb' : b' ≤ B') (θ1 β0 : ℝ) :
    let a'' : ℤ → ℕ := fun h1 => if 0 ≤ h1 then a' else min b' (a' + (-h1).toNat)
    let b'' : ℤ → ℕ := fun h1 => if 0 ≤ h1 then max a' (b' - h1.toNat) else b'
    let inv_qm : ZMod B := (Int.gcdA qm (B : ℤ) : ZMod B)
    let ηhat : ℤ → ℕ → ℂ := fun h1 s => dft B (fun y1 => e (-θ1 * (h1 : ℝ) * (y1 : ℝ))) s
    let χhat : ℤ → ℕ → ℂ := fun h1 r => dft B' (fun m1 => if a'' h1 ≤ m1 ∧ m1 < b'' h1 then (1 : ℂ) else 0) r
    (1 / (B : ℝ)) * ∑ y1 ∈ Finset.range B,
      ‖(1 / (B' : ℂ)) * ∑ m1 ∈ Finset.Ico a' b',
        (g0 ((qm : ZMod B) * (y1 : ZMod B) + (c0 : ZMod B) * (m1 : ZMod B)) *
         g1 ((qm : ZMod B) * (y1 : ZMod B) + (c1 : ZMod B) * (m1 : ZMod B)) *
         g2 ((qm : ZMod B) * (y1 : ZMod B) + (c2 : ZMod B) * (m1 : ZMod B)) *
         g3 ((qm : ZMod B) * (y1 : ZMod B) + (c3 : ZMod B) * (m1 : ZMod B))) *
        e (θ1 * (m1 : ℝ) * (y1 : ℝ) + β0 * (m1 : ℝ))‖ ^ 2 ≤
    ∑ h1 ∈ Finset.Ioo (-(B' : ℤ)) (B' : ℤ), ∑ s ∈ Finset.range B, ∑ r ∈ Finset.range B',
      ((1 / (B' : ℝ)) * ‖ηhat h1 s‖ * ‖χhat h1 r‖) *
      ‖(1 / ((B : ℂ) * (B' : ℂ))) * ∑ x : ZMod B, ∑ m1 ∈ Finset.range B',
        e ((((((s : ZMod B) * inv_qm).val : ℝ) * (x.val : ℝ)) / (B : ℝ)) + ((r : ℝ) * (m1 : ℝ)) / (B' : ℝ)) *
        (gowerDelta ((c0 : ZMod B) * (h1 : ZMod B)) g0 (x + (c0 : ZMod B) * (m1 : ZMod B)) *
         gowerDelta ((c1 : ZMod B) * (h1 : ZMod B)) g1 (x + (c1 : ZMod B) * (m1 : ZMod B)) *
         gowerDelta ((c2 : ZMod B) * (h1 : ZMod B)) g2 (x + (c2 : ZMod B) * (m1 : ZMod B)) *
         gowerDelta ((c3 : ZMod B) * (h1 : ZMod B)) g3 (x + (c3 : ZMod B) * (m1 : ZMod B)))‖ := by
  intro a'' b'' inv_qm ηhat χhat
  have hBpos : 0 < B := NeZero.pos B
  have hB'pos : 0 < B' := by omega
  have hBRpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 hBpos
  have hB'Rpos : (0 : ℝ) < (B' : ℝ) := Nat.cast_pos.2 hB'pos
  have hqm_inv : (qm : ZMod B) * inv_qm = 1 := by
    have hbez := Int.gcd_eq_gcd_ab qm (B : ℤ)
    have hgcd : Int.gcd qm (B : ℤ) = 1 := by
      have : Int.gcd qm (B : ℤ) = Nat.gcd qm.natAbs B := by simp [Int.gcd]
      rw [this]; exact hcop_qm.gcd_eq_one
    rw [hgcd] at hbez
    have hcast := congrArg (Int.cast : ℤ → ZMod B) hbez
    simpa only [Int.cast_one, Nat.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self, zero_mul, add_zero] using hcast.symm
  have hstar_e : ∀ u : ℝ, star (e u) = e (-u) := by
    intro u; rw [Complex.star_def]; unfold e
    rw [← Complex.exp_conj]; congr 1
    have harg : (2 : ℂ) * Real.pi * Complex.I * (u : ℂ) = ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  let Φ : ℕ → ℕ → ℂ := fun y1 m1 =>
    g0 ((qm : ZMod B) * (y1 : ZMod B) + (c0 : ZMod B) * (m1 : ZMod B)) *
    g1 ((qm : ZMod B) * (y1 : ZMod B) + (c1 : ZMod B) * (m1 : ZMod B)) *
    g2 ((qm : ZMod B) * (y1 : ZMod B) + (c2 : ZMod B) * (m1 : ZMod B)) *
    g3 ((qm : ZMod B) * (y1 : ZMod B) + (c3 : ZMod B) * (m1 : ZMod B))
  let F : ℝ := (1 / (B : ℝ)) * ∑ y1 ∈ Finset.range B,
    ‖(1 / (B' : ℂ)) * ∑ m1 ∈ Finset.Ico a' b',
      Φ y1 m1 * e (θ1 * (m1 : ℝ) * (y1 : ℝ) + β0 * (m1 : ℝ))‖ ^ 2
  have hF0 : 0 ≤ F := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hF_eq : (F : ℂ) = ∑ h1 ∈ Finset.Ioo (-(B' : ℤ)) (B' : ℤ), ∑ s ∈ Finset.range B, ∑ r ∈ Finset.range B',
      ((1 / (B' : ℂ)) * e (-β0 * (h1 : ℝ)) * ηhat h1 s * χhat h1 r) *
      ((1 / ((B : ℂ) * (B' : ℂ))) * ∑ x : ZMod B, ∑ m1 ∈ Finset.range B',
        e ((((((s : ZMod B) * inv_qm).val : ℝ) * (x.val : ℝ)) / (B : ℝ)) + ((r : ℝ) * (m1 : ℝ)) / (B' : ℝ)) *
        (gowerDelta ((c0 : ZMod B) * (h1 : ZMod B)) g0 (x + (c0 : ZMod B) * (m1 : ZMod B)) *
         gowerDelta ((c1 : ZMod B) * (h1 : ZMod B)) g1 (x + (c1 : ZMod B) * (m1 : ZMod B)) *
         gowerDelta ((c2 : ZMod B) * (h1 : ZMod B)) g2 (x + (c2 : ZMod B) * (m1 : ZMod B)) *
         gowerDelta ((c3 : ZMod B) * (h1 : ZMod B)) g3 (x + (c3 : ZMod B) * (m1 : ZMod B)))) := by
    have hy1_expand : ∀ y1 ∈ Finset.range B,
        (‖(1 / (B' : ℂ)) * ∑ m1 ∈ Finset.Ico a' b',
          Φ y1 m1 * e (θ1 * (m1 : ℝ) * (y1 : ℝ) + β0 * (m1 : ℝ))‖ : ℂ) ^ 2 =
        (1 / ((B' : ℂ) * (B' : ℂ))) * ∑ h1 ∈ Finset.Ioo (-(B' : ℤ)) (B' : ℤ),
          e (-β0 * (h1 : ℝ)) * e (-θ1 * (h1 : ℝ) * (y1 : ℝ)) *
          ∑ m1 ∈ Finset.range B',
            (if a'' h1 ≤ m1 ∧ m1 < b'' h1 then (1 : ℂ) else 0) *
            (gowerDelta ((c0 : ZMod B) * (h1 : ZMod B)) g0 ((qm : ZMod B) * (y1 : ZMod B) + (c0 : ZMod B) * (m1 : ZMod B)) *
             gowerDelta ((c1 : ZMod B) * (h1 : ZMod B)) g1 ((qm : ZMod B) * (y1 : ZMod B) + (c1 : ZMod B) * (m1 : ZMod B)) *
             gowerDelta ((c2 : ZMod B) * (h1 : ZMod B)) g2 ((qm : ZMod B) * (y1 : ZMod B) + (c2 : ZMod B) * (m1 : ZMod B)) *
             gowerDelta ((c3 : ZMod B) * (h1 : ZMod B)) g3 ((qm : ZMod B) * (y1 : ZMod B) + (c3 : ZMod B) * (m1 : ZMod B))) := by
      intro y1 _
      have hnsq : (‖(1 / (B' : ℂ)) * ∑ m1 ∈ Finset.Ico a' b',
            Φ y1 m1 * e (θ1 * (m1 : ℝ) * (y1 : ℝ) + β0 * (m1 : ℝ))‖ : ℂ) ^ 2 =
          (1 / ((B' : ℂ) * (B' : ℂ))) * ∑ m1 ∈ Finset.Ico a' b', ∑ m2 ∈ Finset.Ico a' b',
            (Φ y1 m1 * e (θ1 * (m1 : ℝ) * (y1 : ℝ) + β0 * (m1 : ℝ))) *
            star (Φ y1 m2 * e (θ1 * (m2 : ℝ) * (y1 : ℝ) + β0 * (m2 : ℝ))) := by
        have h1 : (‖(1 / (B' : ℂ)) * ∑ m1 ∈ Finset.Ico a' b',
              Φ y1 m1 * e (θ1 * (m1 : ℝ) * (y1 : ℝ) + β0 * (m1 : ℝ))‖ : ℂ) ^ 2 =
            ((1 / (B' : ℂ)) * ∑ m1 ∈ Finset.Ico a' b',
              Φ y1 m1 * e (θ1 * (m1 : ℝ) * (y1 : ℝ) + β0 * (m1 : ℝ))) *
            star ((1 / (B' : ℂ)) * ∑ m2 ∈ Finset.Ico a' b',
              Φ y1 m2 * e (θ1 * (m2 : ℝ) * (y1 : ℝ) + β0 * (m2 : ℝ))) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
        rw [h1, star_mul, star_sum, show star (1 / (B' : ℂ)) = 1 / (B' : ℂ) by
          simp only [one_div, star_inv₀, Complex.star_def, Complex.conj_natCast]]
        set S1 : ℂ := ∑ m1 ∈ Finset.Ico a' b', Φ y1 m1 * e (θ1 * (m1 : ℝ) * (y1 : ℝ) + β0 * (m1 : ℝ))
        set S2 : ℂ := ∑ m2 ∈ Finset.Ico a' b', star (Φ y1 m2 * e (θ1 * (m2 : ℝ) * (y1 : ℝ) + β0 * (m2 : ℝ)))
        calc (1 / (B' : ℂ)) * S1 * (S2 * (1 / (B' : ℂ))) = (1 / ((B' : ℂ) * (B' : ℂ))) * (S1 * S2) := by ring
          _ = _ := by congr 1; dsimp only [S1, S2]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
      rw [hnsq]; congr 1
      have hbij : (∑ m1 ∈ Finset.Ico a' b', ∑ m2 ∈ Finset.Ico a' b',
            (Φ y1 m1 * e (θ1 * (m1 : ℝ) * (y1 : ℝ) + β0 * (m1 : ℝ))) *
            star (Φ y1 m2 * e (θ1 * (m2 : ℝ) * (y1 : ℝ) + β0 * (m2 : ℝ)))) =
          ∑ h1 ∈ Finset.Ioo (-(B' : ℤ)) (B' : ℤ), ∑ m1 ∈ Finset.Ico (a'' h1) (b'' h1),
            e (-β0 * (h1 : ℝ)) * e (-θ1 * (h1 : ℝ) * (y1 : ℝ)) *
            (gowerDelta ((c0 : ZMod B) * (h1 : ZMod B)) g0 ((qm : ZMod B) * (y1 : ZMod B) + (c0 : ZMod B) * (m1 : ZMod B)) *
             gowerDelta ((c1 : ZMod B) * (h1 : ZMod B)) g1 ((qm : ZMod B) * (y1 : ZMod B) + (c1 : ZMod B) * (m1 : ZMod B)) *
             gowerDelta ((c2 : ZMod B) * (h1 : ZMod B)) g2 ((qm : ZMod B) * (y1 : ZMod B) + (c2 : ZMod B) * (m1 : ZMod B)) *
             gowerDelta ((c3 : ZMod B) * (h1 : ZMod B)) g3 ((qm : ZMod B) * (y1 : ZMod B) + (c3 : ZMod B) * (m1 : ZMod B))) := by
        have hR_sigma : (∑ h1 ∈ Finset.Ioo (-(B' : ℤ)) (B' : ℤ), ∑ m1 ∈ Finset.Ico (a'' h1) (b'' h1),
            e (-β0 * (h1 : ℝ)) * e (-θ1 * (h1 : ℝ) * (y1 : ℝ)) *
            (gowerDelta ((c0 : ZMod B) * (h1 : ZMod B)) g0 ((qm : ZMod B) * (y1 : ZMod B) + (c0 : ZMod B) * (m1 : ZMod B)) *
             gowerDelta ((c1 : ZMod B) * (h1 : ZMod B)) g1 ((qm : ZMod B) * (y1 : ZMod B) + (c1 : ZMod B) * (m1 : ZMod B)) *
             gowerDelta ((c2 : ZMod B) * (h1 : ZMod B)) g2 ((qm : ZMod B) * (y1 : ZMod B) + (c2 : ZMod B) * (m1 : ZMod B)) *
             gowerDelta ((c3 : ZMod B) * (h1 : ZMod B)) g3 ((qm : ZMod B) * (y1 : ZMod B) + (c3 : ZMod B) * (m1 : ZMod B)))) =
            ∑ q ∈ (Finset.Ioo (-(B' : ℤ)) (B' : ℤ)).sigma (fun h1 => Finset.Ico (a'' h1) (b'' h1)),
            e (-β0 * (q.1 : ℝ)) * e (-θ1 * (q.1 : ℝ) * (y1 : ℝ)) *
            (gowerDelta ((c0 : ZMod B) * (q.1 : ZMod B)) g0 ((qm : ZMod B) * (y1 : ZMod B) + (c0 : ZMod B) * (q.2 : ZMod B)) *
             gowerDelta ((c1 : ZMod B) * (q.1 : ZMod B)) g1 ((qm : ZMod B) * (y1 : ZMod B) + (c1 : ZMod B) * (q.2 : ZMod B)) *
             gowerDelta ((c2 : ZMod B) * (q.1 : ZMod B)) g2 ((qm : ZMod B) * (y1 : ZMod B) + (c2 : ZMod B) * (q.2 : ZMod B)) *
             gowerDelta ((c3 : ZMod B) * (q.1 : ZMod B)) g3 ((qm : ZMod B) * (y1 : ZMod B) + (c3 : ZMod B) * (q.2 : ZMod B))) :=
          (Finset.sum_sigma (Finset.Ioo (-(B' : ℤ)) (B' : ℤ)) (fun h1 => Finset.Ico (a'' h1) (b'' h1))
            (fun q : (h1 : ℤ) × ℕ =>
              e (-β0 * (q.1 : ℝ)) * e (-θ1 * (q.1 : ℝ) * (y1 : ℝ)) *
              (gowerDelta ((c0 : ZMod B) * (q.1 : ZMod B)) g0 ((qm : ZMod B) * (y1 : ZMod B) + (c0 : ZMod B) * (q.2 : ZMod B)) *
               gowerDelta ((c1 : ZMod B) * (q.1 : ZMod B)) g1 ((qm : ZMod B) * (y1 : ZMod B) + (c1 : ZMod B) * (q.2 : ZMod B)) *
               gowerDelta ((c2 : ZMod B) * (q.1 : ZMod B)) g2 ((qm : ZMod B) * (y1 : ZMod B) + (c2 : ZMod B) * (q.2 : ZMod B)) *
               gowerDelta ((c3 : ZMod B) * (q.1 : ZMod B)) g3 ((qm : ZMod B) * (y1 : ZMod B) + (c3 : ZMod B) * (q.2 : ZMod B))))).symm
        rw [← Finset.sum_product', hR_sigma]
        refine Finset.sum_bij (fun p _ => ⟨(p.2 : ℤ) - (p.1 : ℤ), p.1⟩) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_product, Finset.mem_Ico] at hp
          simp only [Finset.mem_sigma, Finset.mem_Ioo, Finset.mem_Ico, a'', b'']
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          split_ifs <;> omega
        · intro p1 _ p2 _ heq
          have h1 : p1.1 = p2.1 := by simpa using congrArg Sigma.snd heq
          have h2 : (p1.2 : ℤ) - (p1.1 : ℤ) = (p2.2 : ℤ) - (p2.1 : ℤ) := congrArg Sigma.fst heq
          ext; exact h1; omega
        · intro q hq
          simp only [Finset.mem_sigma, Finset.mem_Ioo, Finset.mem_Ico, a'', b''] at hq
          set m2 : ℕ := ((q.2 : ℤ) + q.1).toNat
          have hm2Z : (m2 : ℤ) = (q.2 : ℤ) + q.1 := Int.toNat_of_nonneg (by split_ifs at hq <;> omega)
          refine ⟨(q.2, m2), ?_, ?_⟩
          · simp only [Finset.mem_product, Finset.mem_Ico]
            split_ifs at hq <;> omega
          · ext; dsimp only; omega; rfl
        · intro p _
          set h1 : ℤ := (p.2 : ℤ) - (p.1 : ℤ)
          have hp2_Z : (p.2 : ZMod B) = (p.1 : ZMod B) + (h1 : ZMod B) := by
            dsimp only [h1]; push_cast; ring
          have hp2_R : (p.2 : ℝ) = (p.1 : ℝ) + (h1 : ℝ) := by
            dsimp only [h1]; push_cast; ring
          have he_prod : e (θ1 * (p.1 : ℝ) * (y1 : ℝ) + β0 * (p.1 : ℝ)) *
              star (e (θ1 * (p.2 : ℝ) * (y1 : ℝ) + β0 * (p.2 : ℝ))) =
              e (-β0 * (h1 : ℝ)) * e (-θ1 * (h1 : ℝ) * (y1 : ℝ)) := by
            rw [hstar_e, ← e_add, ← e_add, hp2_R]; congr 1; ring
          dsimp only [Φ]; unfold gowerDelta; simp only [star_mul, hp2_Z]
          have hshift_c : ∀ c : ℤ, (qm : ZMod B) * (y1 : ZMod B) + (c : ZMod B) * ((p.1 : ZMod B) + (h1 : ZMod B)) =
              (qm : ZMod B) * (y1 : ZMod B) + (c : ZMod B) * (p.1 : ZMod B) + (c : ZMod B) * (h1 : ZMod B) := fun c => by ring
          rw [hshift_c c0, hshift_c c1, hshift_c c2, hshift_c c3]
          set P : ℂ :=
            g0 ((qm : ZMod B) * (y1 : ZMod B) + (c0 : ZMod B) * (p.1 : ZMod B)) *
              star (g0 ((qm : ZMod B) * (y1 : ZMod B) + (c0 : ZMod B) * (p.1 : ZMod B) + (c0 : ZMod B) * (h1 : ZMod B))) *
            (g1 ((qm : ZMod B) * (y1 : ZMod B) + (c1 : ZMod B) * (p.1 : ZMod B)) *
              star (g1 ((qm : ZMod B) * (y1 : ZMod B) + (c1 : ZMod B) * (p.1 : ZMod B) + (c1 : ZMod B) * (h1 : ZMod B)))) *
            (g2 ((qm : ZMod B) * (y1 : ZMod B) + (c2 : ZMod B) * (p.1 : ZMod B)) *
              star (g2 ((qm : ZMod B) * (y1 : ZMod B) + (c2 : ZMod B) * (p.1 : ZMod B) + (c2 : ZMod B) * (h1 : ZMod B)))) *
            (g3 ((qm : ZMod B) * (y1 : ZMod B) + (c3 : ZMod B) * (p.1 : ZMod B)) *
              star (g3 ((qm : ZMod B) * (y1 : ZMod B) + (c3 : ZMod B) * (p.1 : ZMod B) + (c3 : ZMod B) * (h1 : ZMod B))))
          calc _ = (e (θ1 * (p.1 : ℝ) * (y1 : ℝ) + β0 * (p.1 : ℝ)) *
                    star (e (θ1 * (p.2 : ℝ) * (y1 : ℝ) + β0 * (p.2 : ℝ)))) * P := by dsimp only [P]; ring
            _ = e (-β0 * (h1 : ℝ)) * e (-θ1 * (h1 : ℝ) * (y1 : ℝ)) * P := by rw [he_prod]
      rw [hbij]
      refine Finset.sum_congr rfl fun h1 _ => ?_
      rw [← Finset.mul_sum]; congr 1
      have hsub : Finset.Ico (a'' h1) (b'' h1) ⊆ Finset.range B' := by
        intro m1 hm1; simp only [Finset.mem_Ico, Finset.mem_range, a'', b''] at hm1 ⊢
        split_ifs at hm1 <;> omega
      simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext m1; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · intro hm; exact ⟨Finset.mem_range.1 (hsub (Finset.mem_Ico.2 hm)), hm⟩
      · exact fun hm => hm.2
    dsimp only [F]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
      Complex.ofReal_sum, Complex.ofReal_pow]
    rw [Finset.sum_congr rfl hy1_expand, ← Finset.mul_sum, Finset.sum_comm]
    have hinner_h1 : ∀ h1 ∈ Finset.Ioo (-(B' : ℤ)) (B' : ℤ),
        (1 / (B : ℂ)) * ((1 / ((B' : ℂ) * (B' : ℂ))) * ∑ y1 ∈ Finset.range B,
          e (-β0 * (h1 : ℝ)) * e (-θ1 * (h1 : ℝ) * (y1 : ℝ)) *
          ∑ m1 ∈ Finset.range B',
            (if a'' h1 ≤ m1 ∧ m1 < b'' h1 then (1 : ℂ) else 0) *
            (gowerDelta ((c0 : ZMod B) * (h1 : ZMod B)) g0 ((qm : ZMod B) * (y1 : ZMod B) + (c0 : ZMod B) * (m1 : ZMod B)) *
             gowerDelta ((c1 : ZMod B) * (h1 : ZMod B)) g1 ((qm : ZMod B) * (y1 : ZMod B) + (c1 : ZMod B) * (m1 : ZMod B)) *
             gowerDelta ((c2 : ZMod B) * (h1 : ZMod B)) g2 ((qm : ZMod B) * (y1 : ZMod B) + (c2 : ZMod B) * (m1 : ZMod B)) *
             gowerDelta ((c3 : ZMod B) * (h1 : ZMod B)) g3 ((qm : ZMod B) * (y1 : ZMod B) + (c3 : ZMod B) * (m1 : ZMod B)))) =
        ∑ s ∈ Finset.range B, ∑ r ∈ Finset.range B',
          ((1 / (B' : ℂ)) * e (-β0 * (h1 : ℝ)) * ηhat h1 s * χhat h1 r) *
          ((1 / ((B : ℂ) * (B' : ℂ))) * ∑ x : ZMod B, ∑ m1 ∈ Finset.range B',
            e ((((((s : ZMod B) * inv_qm).val : ℝ) * (x.val : ℝ)) / (B : ℝ)) + ((r : ℝ) * (m1 : ℝ)) / (B' : ℝ)) *
            (gowerDelta ((c0 : ZMod B) * (h1 : ZMod B)) g0 (x + (c0 : ZMod B) * (m1 : ZMod B)) *
             gowerDelta ((c1 : ZMod B) * (h1 : ZMod B)) g1 (x + (c1 : ZMod B) * (m1 : ZMod B)) *
             gowerDelta ((c2 : ZMod B) * (h1 : ZMod B)) g2 (x + (c2 : ZMod B) * (m1 : ZMod B)) *
             gowerDelta ((c3 : ZMod B) * (h1 : ZMod B)) g3 (x + (c3 : ZMod B) * (m1 : ZMod B)))) := by
      intro h1 _
      set G : ℕ → ℕ → ℂ := fun y1 m1 =>
        gowerDelta ((c0 : ZMod B) * (h1 : ZMod B)) g0 ((qm : ZMod B) * (y1 : ZMod B) + (c0 : ZMod B) * (m1 : ZMod B)) *
        gowerDelta ((c1 : ZMod B) * (h1 : ZMod B)) g1 ((qm : ZMod B) * (y1 : ZMod B) + (c1 : ZMod B) * (m1 : ZMod B)) *
        gowerDelta ((c2 : ZMod B) * (h1 : ZMod B)) g2 ((qm : ZMod B) * (y1 : ZMod B) + (c2 : ZMod B) * (m1 : ZMod B)) *
        gowerDelta ((c3 : ZMod B) * (h1 : ZMod B)) g3 ((qm : ZMod B) * (y1 : ZMod B) + (c3 : ZMod B) * (m1 : ZMod B))
      have hsub_y1 : ∀ y1 ∈ Finset.range B,
          e (-β0 * (h1 : ℝ)) * e (-θ1 * (h1 : ℝ) * (y1 : ℝ)) *
            ∑ m1 ∈ Finset.range B', (if a'' h1 ≤ m1 ∧ m1 < b'' h1 then (1 : ℂ) else 0) * G y1 m1 =
          ∑ s ∈ Finset.range B, ∑ r ∈ Finset.range B',
            (e (-β0 * (h1 : ℝ)) * ηhat h1 s * χhat h1 r) *
            ∑ m1 ∈ Finset.range B',
              e (((s * y1 : ℕ) : ℝ) / (B : ℝ) + ((r * m1 : ℕ) : ℝ) / (B' : ℝ)) * G y1 m1 := by
        intro y1 hy1
        rw [dft_inversion hBpos (fun k => e (-θ1 * (h1 : ℝ) * (k : ℝ))) (Finset.mem_range.1 hy1)]
        have hm1_dft : (∑ m1 ∈ Finset.range B', (if a'' h1 ≤ m1 ∧ m1 < b'' h1 then (1 : ℂ) else 0) * G y1 m1) =
            ∑ r ∈ Finset.range B', χhat h1 r * ∑ m1 ∈ Finset.range B', e (((r * m1 : ℕ) : ℝ) / (B' : ℝ)) * G y1 m1 := by
          have hpt : ∀ m1 ∈ Finset.range B',
              (if a'' h1 ≤ m1 ∧ m1 < b'' h1 then (1 : ℂ) else 0) * G y1 m1 =
              ∑ r ∈ Finset.range B', χhat h1 r * (e (((r * m1 : ℕ) : ℝ) / (B' : ℝ)) * G y1 m1) := by
            intro m1 hm1
            rw [dft_inversion hB'pos (fun k => if a'' h1 ≤ k ∧ k < b'' h1 then (1 : ℂ) else 0) (Finset.mem_range.1 hm1),
                Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => by dsimp only [χhat]; ring
          rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
        rw [hm1_dft, mul_assoc, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m1 _ => ?_
        rw [e_add]; dsimp only [ηhat]; ring
      rw [Finset.sum_congr rfl hsub_y1, Finset.sum_comm]
      have hcomm2 : (∑ s ∈ Finset.range B, ∑ y1 ∈ Finset.range B, ∑ r ∈ Finset.range B',
            (e (-β0 * (h1 : ℝ)) * ηhat h1 s * χhat h1 r) *
            ∑ m1 ∈ Finset.range B', e (((s * y1 : ℕ) : ℝ) / (B : ℝ) + ((r * m1 : ℕ) : ℝ) / (B' : ℝ)) * G y1 m1) =
          ∑ s ∈ Finset.range B, ∑ r ∈ Finset.range B', (e (-β0 * (h1 : ℝ)) * ηhat h1 s * χhat h1 r) *
            ∑ y1 ∈ Finset.range B, ∑ m1 ∈ Finset.range B',
              e (((s * y1 : ℕ) : ℝ) / (B : ℝ) + ((r * m1 : ℕ) : ℝ) / (B' : ℝ)) * G y1 m1 := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
      rw [hcomm2, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hcov : (∑ y1 ∈ Finset.range B, ∑ m1 ∈ Finset.range B',
            e (((s * y1 : ℕ) : ℝ) / (B : ℝ) + ((r * m1 : ℕ) : ℝ) / (B' : ℝ)) * G y1 m1) =
          ∑ x : ZMod B, ∑ m1 ∈ Finset.range B',
            e ((((((s : ZMod B) * inv_qm).val : ℝ) * (x.val : ℝ)) / (B : ℝ)) + ((r : ℝ) * (m1 : ℝ)) / (B' : ℝ)) *
            (gowerDelta ((c0 : ZMod B) * (h1 : ZMod B)) g0 (x + (c0 : ZMod B) * (m1 : ZMod B)) *
             gowerDelta ((c1 : ZMod B) * (h1 : ZMod B)) g1 (x + (c1 : ZMod B) * (m1 : ZMod B)) *
             gowerDelta ((c2 : ZMod B) * (h1 : ZMod B)) g2 (x + (c2 : ZMod B) * (m1 : ZMod B)) *
             gowerDelta ((c3 : ZMod B) * (h1 : ZMod B)) g3 (x + (c3 : ZMod B) * (m1 : ZMod B))) := by
        refine Finset.sum_bij (fun y1 _ => (qm : ZMod B) * (y1 : ZMod B)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro y1 hy1 y2 hy2 heq
          have h1 : (y1 : ZMod B) = (y2 : ZMod B) := by
            calc (y1 : ZMod B) = 1 * (y1 : ZMod B) := (one_mul _).symm
              _ = (inv_qm * (qm : ZMod B)) * (y1 : ZMod B) := by rw [mul_comm inv_qm, hqm_inv]
              _ = inv_qm * ((qm : ZMod B) * (y1 : ZMod B)) := mul_assoc _ _ _
              _ = inv_qm * ((qm : ZMod B) * (y2 : ZMod B)) := by rw [heq]
              _ = (inv_qm * (qm : ZMod B)) * (y2 : ZMod B) := (mul_assoc _ _ _).symm
              _ = (y2 : ZMod B) := by rw [mul_comm inv_qm, hqm_inv, one_mul]
          have hval := congrArg ZMod.val h1
          rwa [ZMod.val_natCast_of_lt (Finset.mem_range.1 hy1), ZMod.val_natCast_of_lt (Finset.mem_range.1 hy2)] at hval
        · intro x _
          refine ⟨(inv_qm * x).val, Finset.mem_range.2 (ZMod.val_lt _), ?_⟩
          rw [ZMod.natCast_zmod_val, ← mul_assoc, hqm_inv, one_mul]
        · intro y1 _
          refine Finset.sum_congr rfl fun m1 _ => ?_
          congr 1
          have hcong : ((((s : ZMod B) * inv_qm).val * ((qm : ZMod B) * (y1 : ZMod B)).val : ℕ) : ℤ) ≡
              ((s * y1 : ℕ) : ℤ) [ZMOD (B : ℤ)] := by
            rw [← ZMod.intCast_eq_intCast_iff]; push_cast
            simp only [ZMod.natCast_zmod_val]
            calc (s : ZMod B) * inv_qm * ((qm : ZMod B) * (y1 : ZMod B))
                = (s : ZMod B) * ((qm : ZMod B) * inv_qm) * (y1 : ZMod B) := by ring
              _ = (s : ZMod B) * (y1 : ZMod B) := by rw [hqm_inv, mul_one]
          rcases Int.modEq_iff_dvd.1 hcong with ⟨k, hk⟩
          have harg : ((s * y1 : ℕ) : ℝ) / (B : ℝ) + ((r * m1 : ℕ) : ℝ) / (B' : ℝ) =
              ((((((s : ZMod B) * inv_qm).val : ℝ) * (((qm : ZMod B) * (y1 : ZMod B)).val : ℝ)) / (B : ℝ)) +
                ((r : ℝ) * (m1 : ℝ)) / (B' : ℝ)) + (k : ℝ) := by
            have hkR : (((s * y1 : ℕ) : ℝ) - (((s : ZMod B) * inv_qm).val : ℝ) * (((qm : ZMod B) * (y1 : ZMod B)).val : ℝ)) =
                (B : ℝ) * (k : ℝ) := by exact_mod_cast hk
            have h1 : ((s * y1 : ℕ) : ℝ) / (B : ℝ) =
                ((((s : ZMod B) * inv_qm).val : ℝ) * (((qm : ZMod B) * (y1 : ZMod B)).val : ℝ)) / (B : ℝ) + (k : ℝ) := by
              field_simp [hBRpos.ne']; linarith
            rw [h1]; push_cast; ring
          rw [harg, e_add, e_int, mul_one]
      rw [hcov]; ring
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl hinner_h1
  change F ≤ _
  rw [← show ‖(F : ℂ)‖ = F by rw [Complex.norm_real, Real.norm_of_nonneg hF0], hF_eq]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun h1 _ => ?_)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun s _ => ?_)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun r _ => ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_div, norm_one, Complex.norm_natCast, norm_e, mul_one]

/-- Good-`(m0, y0)` bound: for `g0, g1, g2` 1-bounded and `g3 z = psiK g γ K (a3 + z)`,
with `gcd(c3, g^K), gcd(c3 - c_j, g^K) ∣ g^V`, `F_theta ≤ 2 * d0 * (3 + log B)^3 * u4NormSq (psiK g γ (K - V))`. -/
lemma F_theta_good_le {g K V d0 B' : ℕ} (hg : 2 ≤ g) (hVK : V ≤ K)
    (hB : g ^ K = d0 * B') (hB' : 1 ≤ B') (γ : ℝ)
    (g0 g1 g2 : ZMod (g ^ K) → ℂ) (a3 : ZMod (g ^ K))
    (hg0 : ∀ z, ‖g0 z‖ ≤ 1) (hg1 : ∀ z, ‖g1 z‖ ≤ 1) (hg2 : ∀ z, ‖g2 z‖ ≤ 1)
    (c0 c1 c2 c3 : ℤ)
    (hd1 : (d0 : ℤ) ∣ (c1 - c0)) (hd2 : (d0 : ℤ) ∣ (c2 - c0)) (hd3 : (d0 : ℤ) ∣ (c3 - c0))
    (hgcd0 : Nat.gcd c3.natAbs (g ^ K) ∣ g ^ V)
    (hgcd1 : Nat.gcd (c3 - c0).natAbs (g ^ K) ∣ g ^ V)
    (hgcd2 : Nat.gcd (c3 - c1).natAbs (g ^ K) ∣ g ^ V)
    (hgcd3 : Nat.gcd (c3 - c2).natAbs (g ^ K) ∣ g ^ V)
    (qm : ℤ) (hcop_qm : Nat.Coprime qm.natAbs (g ^ K))
    (a' b' : ℕ) (ha'b' : a' ≤ b') (hb' : b' ≤ B') (θ1 β0 : ℝ) :
    haveI : NeZero (g ^ K) := ⟨(pow_pos (by omega : 0 < g) K).ne'⟩
    haveI : NeZero (g ^ (K - V)) := ⟨(pow_pos (by omega : 0 < g) (K - V)).ne'⟩
    (1 / ((g ^ K : ℕ) : ℝ)) * ∑ y1 ∈ Finset.range (g ^ K),
      ‖(1 / (B' : ℂ)) * ∑ m1 ∈ Finset.Ico a' b',
        (g0 ((qm : ZMod (g ^ K)) * (y1 : ZMod (g ^ K)) + (c0 : ZMod (g ^ K)) * (m1 : ZMod (g ^ K))) *
         g1 ((qm : ZMod (g ^ K)) * (y1 : ZMod (g ^ K)) + (c1 : ZMod (g ^ K)) * (m1 : ZMod (g ^ K))) *
         g2 ((qm : ZMod (g ^ K)) * (y1 : ZMod (g ^ K)) + (c2 : ZMod (g ^ K)) * (m1 : ZMod (g ^ K))) *
         psiK g γ K (a3 + ((qm : ZMod (g ^ K)) * (y1 : ZMod (g ^ K)) + (c3 : ZMod (g ^ K)) * (m1 : ZMod (g ^ K))))) *
        e (θ1 * (m1 : ℝ) * (y1 : ℝ) + β0 * (m1 : ℝ))‖ ^ 2 ≤
    2 * (d0 : ℝ) * (3 + Real.log ((g ^ K : ℕ) : ℝ)) ^ 3 * u4NormSq (psiK g γ (K - V)) := by
  let B := g ^ K
  have hBpos : 0 < B := pow_pos (by omega : 0 < g) K
  have : NeZero B := ⟨hBpos.ne'⟩
  have : NeZero B' := ⟨by omega⟩
  have : NeZero (g ^ (K - V)) := ⟨(pow_pos (by omega : 0 < g) (K - V)).ne'⟩
  have hd0_pos : 0 < d0 := by
    by_contra h0; push Not at h0
    have hd00 : d0 = 0 := by omega
    rw [hd00, zero_mul] at hB; exact hBpos.ne' hB
  have hB'leB : B' ≤ B := by dsimp only [B]; rw [hB]; exact Nat.le_mul_of_pos_left B' hd0_pos
  have hB'Rpos : (0 : ℝ) < (B' : ℝ) := Nat.cast_pos.2 (by omega)
  let g3 : ZMod B → ℂ := fun z => psiK g γ K (a3 + z)
  let a'' : ℤ → ℕ := fun h1 => if 0 ≤ h1 then a' else min b' (a' + (-h1).toNat)
  let b'' : ℤ → ℕ := fun h1 => if 0 ≤ h1 then max a' (b' - h1.toNat) else b'
  let inv_qm : ZMod B := (Int.gcdA qm (B : ℤ) : ZMod B)
  let ηhat : ℤ → ℕ → ℂ := fun h1 s => dft B (fun y1 => e (-θ1 * (h1 : ℝ) * (y1 : ℝ))) s
  let χhat : ℤ → ℕ → ℂ := fun h1 r => dft B' (fun m1 => if a'' h1 ≤ m1 ∧ m1 < b'' h1 then (1 : ℂ) else 0) r
  let F : ℝ := (1 / (B : ℝ)) * ∑ y1 ∈ Finset.range B,
    ‖(1 / (B' : ℂ)) * ∑ m1 ∈ Finset.Ico a' b',
      (g0 ((qm : ZMod B) * (y1 : ZMod B) + (c0 : ZMod B) * (m1 : ZMod B)) *
       g1 ((qm : ZMod B) * (y1 : ZMod B) + (c1 : ZMod B) * (m1 : ZMod B)) *
       g2 ((qm : ZMod B) * (y1 : ZMod B) + (c2 : ZMod B) * (m1 : ZMod B)) *
       g3 ((qm : ZMod B) * (y1 : ZMod B) + (c3 : ZMod B) * (m1 : ZMod B))) *
      e (θ1 * (m1 : ℝ) * (y1 : ℝ) + β0 * (m1 : ℝ))‖ ^ 2
  have hF0 : 0 ≤ F := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let Sidx := Finset.Ioo (-(B' : ℤ)) (B' : ℤ) ×ˢ (Finset.range B ×ˢ Finset.range B')
  let w : ℤ × ℕ × ℕ → ℝ := fun p => (1 / (B' : ℝ)) * ‖ηhat p.1 p.2.1‖ * ‖χhat p.1 p.2.2‖
  let H : ℤ × ℕ × ℕ → ℝ := fun p =>
    ‖(1 / ((B : ℂ) * (B' : ℂ))) * ∑ x : ZMod B, ∑ m1 ∈ Finset.range B',
      e ((((((p.2.1 : ZMod B) * inv_qm).val : ℝ) * (x.val : ℝ)) / (B : ℝ)) + ((p.2.2 : ℝ) * (m1 : ℝ)) / (B' : ℝ)) *
      (gowerDelta ((c0 : ZMod B) * (p.1 : ZMod B)) g0 (x + (c0 : ZMod B) * (m1 : ZMod B)) *
       gowerDelta ((c1 : ZMod B) * (p.1 : ZMod B)) g1 (x + (c1 : ZMod B) * (m1 : ZMod B)) *
       gowerDelta ((c2 : ZMod B) * (p.1 : ZMod B)) g2 (x + (c2 : ZMod B) * (m1 : ZMod B)) *
       gowerDelta ((c3 : ZMod B) * (p.1 : ZMod B)) g3 (x + (c3 : ZMod B) * (m1 : ZMod B)))‖
  have hF_le_sum : F ≤ ∑ p ∈ Sidx, w p * H p := by
    have hexp := F_theta_expand_le hB' g0 g1 g2 g3 c0 c1 c2 c3 qm hcop_qm a' b' ha'b' hb' θ1 β0
    dsimp only [Sidx, w, H]
    rw [Finset.sum_product]
    simp_rw [Finset.sum_product]
    exact hexp
  have hw_nn : ∀ p ∈ Sidx, 0 ≤ w p := fun _ _ => by dsimp only [w]; positivity
  have hH_nn : ∀ p ∈ Sidx, 0 ≤ H p := fun _ _ => norm_nonneg _
  have hlogB_nn : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hBpos)
  have hlogB'_nn : 0 ≤ Real.log (B' : ℝ) := Real.log_nonneg (by exact_mod_cast hB')
  have hlog_le : 3 + Real.log (B' : ℝ) ≤ 3 + Real.log (B : ℝ) :=
    by linarith [Real.log_le_log hB'Rpos (show (B' : ℝ) ≤ (B : ℝ) by exact_mod_cast hB'leB)]
  have hsr_le : ∀ h1 : ℤ,
      ∑ s ∈ Finset.range B, ∑ r ∈ Finset.range B', ‖ηhat h1 s‖ * ‖χhat h1 r‖ ≤
        (3 + Real.log (B : ℝ)) * (3 + Real.log (B' : ℝ)) := by
    intro h1
    have h1η : ∑ s ∈ Finset.range B, ‖ηhat h1 s‖ ≤ 3 + Real.log (B : ℝ) :=
      dft_l1_phase_le (by omega) (-θ1 * (h1 : ℝ))
    have ha''b'' : a'' h1 ≤ b'' h1 := by dsimp only [a'', b'']; split_ifs <;> omega
    have hb''B' : b'' h1 ≤ B' := by dsimp only [b'']; split_ifs <;> omega
    have h1χ : ∑ r ∈ Finset.range B', ‖χhat h1 r‖ ≤ 3 + Real.log (B' : ℝ) :=
      dft_l1_interval_le hB' ha''b'' hb''B'
    have hfac : ∑ s ∈ Finset.range B, ∑ r ∈ Finset.range B', ‖ηhat h1 s‖ * ‖χhat h1 r‖ =
        (∑ s ∈ Finset.range B, ‖ηhat h1 s‖) * (∑ r ∈ Finset.range B', ‖χhat h1 r‖) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
    rw [hfac]
    exact mul_le_mul h1η h1χ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by linarith)
  have hW_le : ∑ p ∈ Sidx, w p ≤ 2 * (3 + Real.log (B : ℝ)) * (3 + Real.log (B' : ℝ)) := by
    have hW_eq : ∑ p ∈ Sidx, w p = ∑ h1 ∈ Finset.Ioo (-(B' : ℤ)) (B' : ℤ),
        (1 / (B' : ℝ)) * ∑ s ∈ Finset.range B, ∑ r ∈ Finset.range B', ‖ηhat h1 s‖ * ‖χhat h1 r‖ := by
      dsimp only [Sidx, w]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun h1 _ => ?_
      rw [Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hW_eq]
    have hcard_ioo : ((Finset.Ioo (-(B' : ℤ)) (B' : ℤ)).card : ℝ) ≤ 2 * (B' : ℝ) := by
      rw [Int.card_Ioo]
      have : ((B' : ℤ) - (-(B' : ℤ)) - 1).toNat ≤ 2 * B' := by omega
      exact_mod_cast this
    calc ∑ h1 ∈ Finset.Ioo (-(B' : ℤ)) (B' : ℤ), (1 / (B' : ℝ)) * ∑ s ∈ Finset.range B, ∑ r ∈ Finset.range B', ‖ηhat h1 s‖ * ‖χhat h1 r‖
        ≤ ∑ _h1 ∈ Finset.Ioo (-(B' : ℤ)) (B' : ℤ), (1 / (B' : ℝ)) * ((3 + Real.log (B : ℝ)) * (3 + Real.log (B' : ℝ))) :=
          Finset.sum_le_sum fun h1 _ => mul_le_mul_of_nonneg_left (hsr_le h1) (by positivity)
      _ = ((Finset.Ioo (-(B' : ℤ)) (B' : ℤ)).card : ℝ) * ((1 / (B' : ℝ)) * ((3 + Real.log (B : ℝ)) * (3 + Real.log (B' : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (B' : ℝ)) * ((1 / (B' : ℝ)) * ((3 + Real.log (B : ℝ)) * (3 + Real.log (B' : ℝ)))) :=
          mul_le_mul_of_nonneg_right hcard_ioo (by positivity)
      _ = 2 * (3 + Real.log (B : ℝ)) * (3 + Real.log (B' : ℝ)) := by field_simp [hB'Rpos.ne']
  let T : ℤ → ℝ := fun h1 =>
    (1 / ((B : ℝ) * (B' : ℝ) ^ 3)) *
      (∑ h2 : ZMod B', ∑ h3 : ZMod B', ∑ h4 : ZMod B', ∑ z : ZMod B,
        gowerDelta (((c3 - c2 : ℤ) : ZMod B) * (h4.val : ZMod B))
          (gowerDelta (((c3 - c1 : ℤ) : ZMod B) * (h3.val : ZMod B))
            (gowerDelta (((c3 - c0 : ℤ) : ZMod B) * (h2.val : ZMod B))
              (gowerDelta ((c3 : ZMod B) * (h1 : ZMod B)) g3))) z).re
  have hH8_le : ∀ p ∈ Sidx, (H p) ^ 8 ≤ (3 + Real.log (B' : ℝ)) ^ 8 * T p.1 := by
    intro p _
    have hg0' : ∀ z, ‖gowerDelta ((c0 : ZMod B) * (p.1 : ZMod B)) g0 z‖ ≤ 1 := by
      intro z; unfold gowerDelta; rw [norm_mul, norm_star]
      nlinarith [hg0 z, hg0 (z + (c0 : ZMod B) * (p.1 : ZMod B)), norm_nonneg (g0 z), norm_nonneg (g0 (z + (c0 : ZMod B) * (p.1 : ZMod B)))]
    have hg1' : ∀ z, ‖gowerDelta ((c1 : ZMod B) * (p.1 : ZMod B)) g1 z‖ ≤ 1 := by
      intro z; unfold gowerDelta; rw [norm_mul, norm_star]
      nlinarith [hg1 z, hg1 (z + (c1 : ZMod B) * (p.1 : ZMod B)), norm_nonneg (g1 z), norm_nonneg (g1 (z + (c1 : ZMod B) * (p.1 : ZMod B)))]
    have hg2' : ∀ z, ‖gowerDelta ((c2 : ZMod B) * (p.1 : ZMod B)) g2 z‖ ≤ 1 := by
      intro z; unfold gowerDelta; rw [norm_mul, norm_star]
      nlinarith [hg2 z, hg2 (z + (c2 : ZMod B) * (p.1 : ZMod B)), norm_nonneg (g2 z), norm_nonneg (g2 (z + (c2 : ZMod B) * (p.1 : ZMod B)))]
    exact three_step_cs_u3 hB hB' _ _ _ _ hg0' hg1' hg2' c0 c1 c2 c3 hd1 hd2 hd3
      ((p.2.1 : ZMod B) * inv_qm) p.2.2
  have hT_nn : ∀ h1 : ℤ, 0 ≤ T h1 := by
    intro h1
    have hg0' : ∀ z, ‖gowerDelta ((c0 : ZMod B) * (h1 : ZMod B)) g0 z‖ ≤ 1 := by
      intro z; unfold gowerDelta; rw [norm_mul, norm_star]
      nlinarith [hg0 z, hg0 (z + (c0 : ZMod B) * (h1 : ZMod B)), norm_nonneg (g0 z), norm_nonneg (g0 (z + (c0 : ZMod B) * (h1 : ZMod B)))]
    have hg1' : ∀ z, ‖gowerDelta ((c1 : ZMod B) * (h1 : ZMod B)) g1 z‖ ≤ 1 := by
      intro z; unfold gowerDelta; rw [norm_mul, norm_star]
      nlinarith [hg1 z, hg1 (z + (c1 : ZMod B) * (h1 : ZMod B)), norm_nonneg (g1 z), norm_nonneg (g1 (z + (c1 : ZMod B) * (h1 : ZMod B)))]
    have hg2' : ∀ z, ‖gowerDelta ((c2 : ZMod B) * (h1 : ZMod B)) g2 z‖ ≤ 1 := by
      intro z; unfold gowerDelta; rw [norm_mul, norm_star]
      nlinarith [hg2 z, hg2 (z + (c2 : ZMod B) * (h1 : ZMod B)), norm_nonneg (g2 z), norm_nonneg (g2 (z + (c2 : ZMod B) * (h1 : ZMod B)))]
    have hcs := three_step_cs_u3 hB hB' _ _ _ (gowerDelta ((c3 : ZMod B) * (h1 : ZMod B)) g3) hg0' hg1' hg2' c0 c1 c2 c3 hd1 hd2 hd3 0 0
    exact nonneg_of_mul_nonneg_right (le_trans (by positivity) hcs) (by positivity)
  have hd31 : (d0 : ℤ) ∣ (c3 - c1) := by
    have : c3 - c1 = (c3 - c0) - (c1 - c0) := by ring
    rw [this]; exact dvd_sub hd3 hd1
  have hd32 : (d0 : ℤ) ∣ (c3 - c2) := by
    have : c3 - c2 = (c3 - c0) - (c2 - c0) := by ring
    rw [this]; exact dvd_sub hd3 hd2
  have hsumT_le : (1 / (B' : ℝ)) * ∑ h1 ∈ Finset.Ioo (-(B' : ℤ)) (B' : ℤ), T h1 ≤
      2 * (d0 : ℝ) * u4Pow16 (psiK g γ (K - V)) :=
    u4_sum_scaled_zmodB'_to_zmodB hg hVK hB hB' γ a3 c0 c1 c2 c3 hd3 hd31 hd32 hgcd0 hgcd1 hgcd2 hgcd3
  have hwH8_le : ∑ p ∈ Sidx, w p * (H p) ^ 8 ≤
      2 * (d0 : ℝ) * (3 + Real.log (B : ℝ)) * (3 + Real.log (B' : ℝ)) ^ 9 * u4Pow16 (psiK g γ (K - V)) := by
    calc ∑ p ∈ Sidx, w p * (H p) ^ 8
        ≤ ∑ p ∈ Sidx, w p * ((3 + Real.log (B' : ℝ)) ^ 8 * T p.1) :=
          Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hH8_le p hp) (hw_nn p hp)
      _ = (3 + Real.log (B' : ℝ)) ^ 8 * ∑ h1 ∈ Finset.Ioo (-(B' : ℤ)) (B' : ℤ),
            (1 / (B' : ℝ)) * (∑ s ∈ Finset.range B, ∑ r ∈ Finset.range B', ‖ηhat h1 s‖ * ‖χhat h1 r‖) * T h1 := by
          dsimp only [Sidx, w]
          rw [Finset.sum_product, Finset.mul_sum]
          refine Finset.sum_congr rfl fun h1 _ => ?_
          rw [Finset.sum_product]
          calc ∑ s ∈ Finset.range B, ∑ r ∈ Finset.range B',
                1 / (B' : ℝ) * ‖ηhat h1 s‖ * ‖χhat h1 r‖ * ((3 + Real.log (B' : ℝ)) ^ 8 * T h1)
              = ∑ s ∈ Finset.range B, ∑ r ∈ Finset.range B',
                  ((3 + Real.log (B' : ℝ)) ^ 8 * (1 / (B' : ℝ)) * T h1) * (‖ηhat h1 s‖ * ‖χhat h1 r‖) := by
                refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring
            _ = ((3 + Real.log (B' : ℝ)) ^ 8 * (1 / (B' : ℝ)) * T h1) *
                  ∑ s ∈ Finset.range B, ∑ r ∈ Finset.range B', ‖ηhat h1 s‖ * ‖χhat h1 r‖ := by
                simp_rw [← Finset.mul_sum]
            _ = _ := by ring
      _ ≤ (3 + Real.log (B' : ℝ)) ^ 8 * ∑ h1 ∈ Finset.Ioo (-(B' : ℤ)) (B' : ℤ),
            (1 / (B' : ℝ)) * ((3 + Real.log (B : ℝ)) * (3 + Real.log (B' : ℝ))) * T h1 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h1 _ => ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsr_le h1) (by positivity)) (hT_nn h1)
      _ = (3 + Real.log (B : ℝ)) * (3 + Real.log (B' : ℝ)) ^ 9 *
            ((1 / (B' : ℝ)) * ∑ h1 ∈ Finset.Ioo (-(B' : ℤ)) (B' : ℤ), T h1) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun h1 _ => by ring
      _ ≤ (3 + Real.log (B : ℝ)) * (3 + Real.log (B' : ℝ)) ^ 9 *
            (2 * (d0 : ℝ) * u4Pow16 (psiK g γ (K - V))) :=
          mul_le_mul_of_nonneg_left hsumT_le (by positivity)
      _ = 2 * (d0 : ℝ) * (3 + Real.log (B : ℝ)) * (3 + Real.log (B' : ℝ)) ^ 9 * u4Pow16 (psiK g γ (K - V)) := by ring
  have hF8 : F ^ 8 ≤ (2 * (d0 : ℝ) * (3 + Real.log (B : ℝ)) ^ 3) ^ 8 * u4Pow16 (psiK g γ (K - V)) := by
    have hd0_ge1 : (1 : ℝ) ≤ (d0 : ℝ) := by exact_mod_cast hd0_pos
    have hd0_le8 : (d0 : ℝ) ≤ (d0 : ℝ) ^ 8 := by
      have : (1 : ℝ) ≤ (d0 : ℝ) ^ 7 := one_le_pow₀ hd0_ge1
      nlinarith
    calc F ^ 8 ≤ (∑ p ∈ Sidx, w p * H p) ^ 8 := pow_le_pow_left₀ hF0 hF_le_sum 8
      _ ≤ (∑ p ∈ Sidx, w p) ^ 7 * ∑ p ∈ Sidx, w p * (H p) ^ 8 :=
          pow_eight_weighted_sum_le Sidx w H hw_nn hH_nn
      _ ≤ (2 * (3 + Real.log (B : ℝ)) * (3 + Real.log (B' : ℝ))) ^ 7 *
            (2 * (d0 : ℝ) * (3 + Real.log (B : ℝ)) * (3 + Real.log (B' : ℝ)) ^ 9 * u4Pow16 (psiK g γ (K - V))) := by
          refine mul_le_mul (pow_le_pow_left₀ (Finset.sum_nonneg hw_nn) hW_le 7) hwH8_le
            (Finset.sum_nonneg fun p hp => mul_nonneg (hw_nn p hp) (by positivity)) (by positivity)
      _ = 2 ^ 8 * (d0 : ℝ) * (3 + Real.log (B : ℝ)) ^ 8 * (3 + Real.log (B' : ℝ)) ^ 16 * u4Pow16 (psiK g γ (K - V)) := by ring
      _ ≤ 2 ^ 8 * (d0 : ℝ) ^ 8 * (3 + Real.log (B : ℝ)) ^ 8 * (3 + Real.log (B : ℝ)) ^ 16 * u4Pow16 (psiK g γ (K - V)) := by
          refine mul_le_mul_of_nonneg_right ?_ (u4Pow16_nonneg _)
          have hpow16 : (3 + Real.log (B' : ℝ)) ^ 16 ≤ (3 + Real.log (B : ℝ)) ^ 16 :=
            pow_le_pow_left₀ (by linarith) hlog_le 16
          have h1 : 2 ^ 8 * (d0 : ℝ) * (3 + Real.log (B : ℝ)) ^ 8 ≤
              2 ^ 8 * (d0 : ℝ) ^ 8 * (3 + Real.log (B : ℝ)) ^ 8 := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd0_le8 (by positivity)) (by positivity)
          exact mul_le_mul h1 hpow16 (by positivity) (by positivity)
      _ = (2 * (d0 : ℝ) * (3 + Real.log (B : ℝ)) ^ 3) ^ 8 * u4Pow16 (psiK g γ (K - V)) := by ring
  change F ≤ _
  set C : ℝ := 2 * (d0 : ℝ) * (3 + Real.log (B : ℝ)) ^ 3
  have hC0 : 0 ≤ C := by dsimp only [C]; positivity
  calc F = (F ^ (8 : ℝ)) ^ ((1 : ℝ) / 8) := by rw [← Real.rpow_mul hF0]; norm_num
    _ = (F ^ 8) ^ ((1 : ℝ) / 8) := by congr 1; exact Real.rpow_natCast F 8
    _ ≤ (C ^ 8 * u4Pow16 (psiK g γ (K - V))) ^ ((1 : ℝ) / 8) :=
        Real.rpow_le_rpow (by positivity) hF8 (by positivity)
    _ = (C ^ 8) ^ ((1 : ℝ) / 8) * (u4Pow16 (psiK g γ (K - V))) ^ ((1 : ℝ) / 8) :=
        Real.mul_rpow (by positivity) (u4Pow16_nonneg _)
    _ = C * u4NormSq (psiK g γ (K - V)) := by
        unfold u4NormSq; congr 1
        rw [← Real.rpow_natCast C 8, ← Real.rpow_mul hC0]; norm_num

/-- Good-`(m0, y0)` bound for `Bm` on a subinterval `Ico a' b' ⊆ range B'`. -/
lemma F_my_good_le {g K e0 d0 r0 V B' a' b' m0 y0 : ℕ} {γ θ α : ℝ} {q0 A δ : ℤ}
    (hg : 2 ≤ g) (hVK : V ≤ K)
    (hδ : δ ≠ 0) (hA : A ≠ 0) (hAδ : A + δ ≠ 0)
    (hd0 : d0 ∣ g ^ e0) (hd0_pos : 0 < d0) (hB : g ^ K = d0 * B') (hB' : 1 ≤ B')
    (hq0 : Nat.Coprime q0.natAbs g) (hm0_cop : Nat.Coprime m0 g)
    (ha'b' : a' ≤ b') (hb'_le : b' ≤ B')
    (hVδ : vgStarNat g δ.natAbs + e0 ≤ V)
    (hVA : vgStarNat g A.natAbs + e0 ≤ V)
    (hVAδ : vgStarNat g (A + δ).natAbs + e0 ≤ V)
    (hc3_good : vgStarLe g (q0 * ((d0 : ℤ) * ((y0 : ℤ) + A + δ) + (r0 : ℤ))) V) :
    haveI : NeZero (g ^ (K - V)) := ⟨(pow_pos (by omega : 0 < g) (K - V)).ne'⟩
    (1 / ((g ^ K : ℕ) : ℝ)) * ∑ y1 ∈ Finset.range (g ^ K),
      ‖(1 / (B' : ℂ)) * ∑ m1 ∈ Finset.Ico a' b',
        Bm g K γ r0 d0 q0 A δ (m0 + g ^ K * d0 * m1) (y0 + g ^ K * y1) *
        e (θ * ((m0 + g ^ K * d0 * m1 : ℕ) : ℝ) * ((y0 + g ^ K * y1 : ℕ) : ℝ) +
           α * ((m0 + g ^ K * d0 * m1 : ℕ) : ℝ))‖ ^ 2 ≤
    2 * (d0 : ℝ) * (3 + Real.log ((g ^ K : ℕ) : ℝ)) ^ 3 * u4NormSq (psiK g γ (K - V)) := by
  let B := g ^ K
  let L := g ^ (2 * K)
  let D := B * d0
  have : NeZero B := ⟨(pow_pos (by omega : 0 < g) K).ne'⟩
  have : NeZero B' := ⟨by omega⟩
  have : NeZero (g ^ (K - V)) := ⟨(pow_pos (by omega : 0 < g) (K - V)).ne'⟩
  let c0 : ℤ := q0 * ((d0 : ℤ) * (y0 : ℤ) + (r0 : ℤ))
  let c1 : ℤ := q0 * ((d0 : ℤ) * ((y0 : ℤ) + A) + (r0 : ℤ))
  let c2 : ℤ := q0 * ((d0 : ℤ) * ((y0 : ℤ) + δ) + (r0 : ℤ))
  let c3 : ℤ := q0 * ((d0 : ℤ) * ((y0 : ℤ) + (A + δ)) + (r0 : ℤ))
  let z0_0 : ZMod L := ((q0 * (m0 : ℤ) * (y0 : ℤ) + (q0 * (m0 : ℤ) * (r0 : ℤ)) / (d0 : ℤ) : ℤ) : ZMod L)
  let z0_1 : ZMod L := ((q0 * (m0 : ℤ) * ((y0 : ℤ) + A) + (q0 * (m0 : ℤ) * (r0 : ℤ)) / (d0 : ℤ) : ℤ) : ZMod L)
  let z0_2 : ZMod L := ((q0 * (m0 : ℤ) * ((y0 : ℤ) + δ) + (q0 * (m0 : ℤ) * (r0 : ℤ)) / (d0 : ℤ) : ℤ) : ZMod L)
  let z0_3 : ZMod L := ((q0 * (m0 : ℤ) * ((y0 : ℤ) + (A + δ)) + (q0 * (m0 : ℤ) * (r0 : ℤ)) / (d0 : ℤ) : ℤ) : ZMod L)
  let a0 : ZMod B := ((z0_0.val / B : ℕ) : ZMod B)
  let a1 : ZMod B := ((z0_1.val / B : ℕ) : ZMod B)
  let a2 : ZMod B := ((z0_2.val / B : ℕ) : ZMod B)
  let a3 : ZMod B := ((z0_3.val / B : ℕ) : ZMod B)
  let g0 : ZMod B → ℂ := fun z => psiK g γ K (a0 + z)
  let g1 : ZMod B → ℂ := fun z => star (psiK g γ K (a1 + z))
  let g2 : ZMod B → ℂ := fun z => star (psiK g γ K (a2 + z))
  let θ1 : ℝ := θ * (D : ℝ) * (B : ℝ)
  let β0 : ℝ := (θ * (y0 : ℝ) + α) * (D : ℝ)
  let qm : ℤ := q0 * (m0 : ℤ)
  have hF_eq : ((1 / (B : ℝ)) * ∑ y1 ∈ Finset.range B,
      ‖(1 / (B' : ℂ)) * ∑ m1 ∈ Finset.Ico a' b',
        Bm g K γ r0 d0 q0 A δ (m0 + D * m1) (y0 + B * y1) *
        e (θ * ((m0 + D * m1 : ℕ) : ℝ) * ((y0 + B * y1 : ℕ) : ℝ) + α * ((m0 + D * m1 : ℕ) : ℝ))‖ ^ 2) =
      (1 / (B : ℝ)) * ∑ y1 ∈ Finset.range B,
        ‖(1 / (B' : ℂ)) * ∑ m1 ∈ Finset.Ico a' b',
          (g0 ((qm : ZMod B) * (y1 : ZMod B) + (c0 : ZMod B) * (m1 : ZMod B)) *
           g1 ((qm : ZMod B) * (y1 : ZMod B) + (c1 : ZMod B) * (m1 : ZMod B)) *
           g2 ((qm : ZMod B) * (y1 : ZMod B) + (c2 : ZMod B) * (m1 : ZMod B)) *
           psiK g γ K (a3 + ((qm : ZMod B) * (y1 : ZMod B) + (c3 : ZMod B) * (m1 : ZMod B)))) *
          e (θ1 * (m1 : ℝ) * (y1 : ℝ) + β0 * (m1 : ℝ))‖ ^ 2 := by
    apply congrArg ((1 / (B : ℝ)) * ·)
    refine Finset.sum_congr rfl fun y1 _ => ?_
    let U0 : ℂ :=
      e (γ * ((Nat.digits g (z0_0.val % B)).sum : ℝ)) *
      star (e (γ * ((Nat.digits g (z0_1.val % B)).sum : ℝ))) *
      star (e (γ * ((Nat.digits g (z0_2.val % B)).sum : ℝ))) *
      e (γ * ((Nat.digits g (z0_3.val % B)).sum : ℝ)) *
      e (θ * (m0 : ℝ) * ((y0 + B * y1 : ℕ) : ℝ) + α * (m0 : ℝ))
    have hU0_norm : ‖U0‖ = 1 := by
      dsimp only [U0]; simp only [norm_mul, norm_star, norm_e, mul_one]
    have hqm_cast : (qm : ZMod B) * (y1 : ZMod B) = (q0 : ZMod B) * (m0 : ZMod B) * (y1 : ZMod B) := by
      dsimp only [qm]; push_cast; rfl
    have hpull : (1 / (B' : ℂ)) * ∑ m1 ∈ Finset.Ico a' b',
          Bm g K γ r0 d0 q0 A δ (m0 + D * m1) (y0 + B * y1) *
          e (θ * ((m0 + D * m1 : ℕ) : ℝ) * ((y0 + B * y1 : ℕ) : ℝ) + α * ((m0 + D * m1 : ℕ) : ℝ)) =
        U0 * ((1 / (B' : ℂ)) * ∑ m1 ∈ Finset.Ico a' b',
          (g0 ((qm : ZMod B) * (y1 : ZMod B) + (c0 : ZMod B) * (m1 : ZMod B)) *
           g1 ((qm : ZMod B) * (y1 : ZMod B) + (c1 : ZMod B) * (m1 : ZMod B)) *
           g2 ((qm : ZMod B) * (y1 : ZMod B) + (c2 : ZMod B) * (m1 : ZMod B)) *
           psiK g γ K (a3 + ((qm : ZMod B) * (y1 : ZMod B) + (c3 : ZMod B) * (m1 : ZMod B)))) *
          e (θ1 * (m1 : ℝ) * (y1 : ℝ) + β0 * (m1 : ℝ))) := by
      rw [mul_left_comm]
      apply congrArg ((1 / (B' : ℂ)) * ·)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m1 _ => ?_
      have h0 := psiK_halfscale_split (g := g) (K := K) (d0 := d0) (r0 := r0) hg hd0_pos γ q0 0 m0 y0 m1 y1
      have h1 := psiK_halfscale_split (g := g) (K := K) (d0 := d0) (r0 := r0) hg hd0_pos γ q0 A m0 y0 m1 y1
      have h2 := psiK_halfscale_split (g := g) (K := K) (d0 := d0) (r0 := r0) hg hd0_pos γ q0 δ m0 y0 m1 y1
      have h3 := psiK_halfscale_split (g := g) (K := K) (d0 := d0) (r0 := r0) hg hd0_pos γ q0 (A + δ) m0 y0 m1 y1
      simp only [add_zero] at h0
      have h3' : ((y0 + B * y1 : ℕ) : ℤ) + A + δ = ((y0 + B * y1 : ℕ) : ℤ) + (A + δ) := by ring
      have hBm : Bm g K γ r0 d0 q0 A δ (m0 + D * m1) (y0 + B * y1) =
          (e (γ * ((Nat.digits g (z0_0.val % B)).sum : ℝ)) *
           star (e (γ * ((Nat.digits g (z0_1.val % B)).sum : ℝ))) *
           star (e (γ * ((Nat.digits g (z0_2.val % B)).sum : ℝ))) *
           e (γ * ((Nat.digits g (z0_3.val % B)).sum : ℝ))) *
          (g0 ((qm : ZMod B) * (y1 : ZMod B) + (c0 : ZMod B) * (m1 : ZMod B)) *
           g1 ((qm : ZMod B) * (y1 : ZMod B) + (c1 : ZMod B) * (m1 : ZMod B)) *
           g2 ((qm : ZMod B) * (y1 : ZMod B) + (c2 : ZMod B) * (m1 : ZMod B)) *
           psiK g γ K (a3 + ((qm : ZMod B) * (y1 : ZMod B) + (c3 : ZMod B) * (m1 : ZMod B)))) := by
        unfold Bm
        rw [h3', show m0 + D * m1 = m0 + B * d0 * m1 by rfl, h0, h1, h2, h3]
        simp only [star_mul, hqm_cast, g0, g1, g2]
        ring
      have he_split : e (θ * ((m0 + D * m1 : ℕ) : ℝ) * ((y0 + B * y1 : ℕ) : ℝ) + α * ((m0 + D * m1 : ℕ) : ℝ)) =
          e (θ * (m0 : ℝ) * ((y0 + B * y1 : ℕ) : ℝ) + α * (m0 : ℝ)) *
          e (θ1 * (m1 : ℝ) * (y1 : ℝ) + β0 * (m1 : ℝ)) := by
        rw [← e_add]; congr 1; dsimp only [θ1, β0]; push_cast; ring
      rw [hBm, he_split]; dsimp only [U0]; ring
    rw [hpull, norm_mul, hU0_norm, one_mul]
  have hcop_qm : Nat.Coprime qm.natAbs B := by
    dsimp only [qm, B]; rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact (hq0.mul_left hm0_cop).pow_right K
  have hd1 : (d0 : ℤ) ∣ (c1 - c0) := ⟨q0 * A, by dsimp only [c1, c0]; ring⟩
  have hd2 : (d0 : ℤ) ∣ (c2 - c0) := ⟨q0 * δ, by dsimp only [c2, c0]; ring⟩
  have hd3 : (d0 : ℤ) ∣ (c3 - c0) := ⟨q0 * (A + δ), by dsimp only [c3, c0]; ring⟩
  have hgcd0 : Nat.gcd c3.natAbs B ∣ g ^ V := by
    have hc3_eq : c3 = q0 * ((d0 : ℤ) * ((y0 : ℤ) + A + δ) + (r0 : ℤ)) := by dsimp only [c3]; ring
    rw [hc3_eq]; exact lem_smooth_and_vgstar_4 hg hVK hc3_good
  have hgcd1 : Nat.gcd (c3 - c0).natAbs B ∣ g ^ V := by
    have heq : c3 - c0 = q0 * (d0 : ℤ) * (A + δ) := by dsimp only [c3, c0]; ring
    rw [heq]; exact lem_smooth_and_vgstar_4 hg hVK (vgStarLe_mul_of_dvd_pow hg hd0 hq0 hAδ hVAδ)
  have hgcd2 : Nat.gcd (c3 - c1).natAbs B ∣ g ^ V := by
    have heq : c3 - c1 = q0 * (d0 : ℤ) * δ := by dsimp only [c3, c1]; ring
    rw [heq]; exact lem_smooth_and_vgstar_4 hg hVK (vgStarLe_mul_of_dvd_pow hg hd0 hq0 hδ hVδ)
  have hgcd3 : Nat.gcd (c3 - c2).natAbs B ∣ g ^ V := by
    have heq : c3 - c2 = q0 * (d0 : ℤ) * A := by dsimp only [c3, c2]; ring
    rw [heq]; exact lem_smooth_and_vgstar_4 hg hVK (vgStarLe_mul_of_dvd_pow hg hd0 hq0 hA hVA)
  have hbound := F_theta_good_le hg hVK hB hB' γ g0 g1 g2 a3
    (fun _ => by dsimp only [g0]; rw [norm_psiK])
    (fun _ => by dsimp only [g1]; rw [norm_star, norm_psiK])
    (fun _ => by dsimp only [g2]; rw [norm_star, norm_psiK])
    c0 c1 c2 c3 hd1 hd2 hd3 hgcd0 hgcd1 hgcd2 hgcd3 qm hcop_qm a' b' ha'b' hb'_le θ1 β0
  simpa only [D, B] using hF_eq.symm ▸ hbound

/-- **D13 Lemma `lem:bilinear_halfscale_u4` (`eq:bilinear_halfscale_u4`)**:
Bilinear-phase composite-safe half-scale `U^4`-decoupling on `ℤ / g^{2K} ℤ`,
with explicit absolute constant `128`. -/
theorem lem_bilinear_halfscale_u4 {g K e0 d0 r0 M0' a b V : ℕ} {γ θ α : ℝ} {q0 A δ : ℤ}
    (hg : 2 ≤ g) (hK : 1 ≤ K)
    (hδ : δ ≠ 0) (hA : A ≠ 0) (hAδ : A + δ ≠ 0)
    (hd0 : d0 ∣ g ^ e0) (he0 : e0 ≤ K / 4) (_hr0 : r0 < d0)
    (hq0 : Nat.Coprime q0.natAbs g)
    (hM0' : 1 ≤ M0') (hM0'_le : M0' ≤ g ^ (2 * K) / 2)
    (_ha : M0' ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * M0')
    (hVδ : vgStarNat g δ.natAbs + e0 ≤ V)
    (hVA : vgStarNat g A.natAbs + e0 ≤ V)
    (hVAδ : vgStarNat g (A + δ).natAbs + e0 ≤ V)
    (hVK : V ≤ K / 2) :
    haveI : NeZero (g ^ (K - V)) := ⟨(pow_pos (by omega : 0 < g) (K - V)).ne'⟩
    S_bilinear g K γ θ α r0 d0 M0' a b q0 A δ ≤
      128 * (((g ^ (2 * K) : ℕ) : ℝ) / (M0' : ℝ)) ^ 2 * (d0 : ℝ) *
        (Real.log ((g ^ (2 * K) : ℕ) : ℝ)) ^ 4 *
        ((d0 : ℝ) * (g.primeFactors.card : ℝ) / (2 : ℝ) ^ (V - e0) +
          u4NormSq (psiK g γ (K - V))) := by
  let B := g ^ K
  let L := g ^ (2 * K)
  have hg_pos : 0 < g := by omega
  have hBpos : 0 < B := pow_pos hg_pos K
  have hLpos : 0 < L := pow_pos hg_pos (2 * K)
  have hL_eq : L = B * B := by dsimp only [L, B]; rw [← pow_add, two_mul]
  have hd0_pos : 0 < d0 := Nat.pos_of_dvd_of_pos hd0 (pow_pos hg_pos e0)
  have he0K : e0 ≤ K := by omega
  have hd0_B : d0 ∣ B := dvd_trans hd0 (pow_dvd_pow g he0K)
  let B' := B / d0
  have hB : B = d0 * B' := (Nat.mul_div_cancel' hd0_B).symm
  have hB'pos : 0 < B' := Nat.div_pos (Nat.le_of_dvd hBpos hd0_B) hd0_pos
  have hB' : 1 ≤ B' := hB'pos
  have : NeZero B := ⟨hBpos.ne'⟩
  have : NeZero B' := ⟨hB'pos.ne'⟩
  have : NeZero (g ^ (K - V)) := ⟨(pow_pos hg_pos (K - V)).ne'⟩
  have hVK_lt : V < K := by omega
  have he0V : e0 ≤ V := by omega
  let D := B * d0
  have hDpos : 0 < D := Nat.mul_pos hBpos hd0_pos
  have hL_DB' : L = D * B' := by
    calc L = B * B := hL_eq
      _ = B * (d0 * B') := by rw [hB]
      _ = D * B' := by dsimp only [D]; ring
  let a' : ℕ → ℕ := fun m0 => if a ≤ m0 then 0 else (a - m0 + D - 1) / D
  let b' : ℕ → ℕ := fun m0 => if b ≤ m0 then 0 else (b - m0 + D - 1) / D
  have ha'b' : ∀ m0, a' m0 ≤ b' m0 := by
    intro m0; dsimp only [a', b']
    split_ifs with h1 h2 h2
    · exact le_refl 0
    · exact Nat.zero_le _
    · omega
    · exact Nat.div_le_div_right (by omega)
  have hb'_le : ∀ m0, b' m0 ≤ B' := by
    intro m0; dsimp only [b']
    split_ifs with h1
    · exact Nat.zero_le _
    · have hbL : b ≤ D * B' := by rw [← hL_DB']; dsimp only [L]; omega
      have hlt : (b - m0 + D - 1) / D < B' + 1 := by
        rw [Nat.div_lt_iff_lt_mul hDpos]
        have : (B' + 1) * D = D * B' + D := by ring
        omega
      omega
  have hIco_iff : ∀ m0 m1 : ℕ, (a ≤ m0 + D * m1 ∧ m0 + D * m1 < b) ↔ (a' m0 ≤ m1 ∧ m1 < b' m0) := by
    intro m0 m1
    have hlt_iff : ∀ c : ℕ, m0 + D * m1 < c ↔ m1 < (if c ≤ m0 then 0 else (c - m0 + D - 1) / D) := by
      intro c; split_ifs with hc
      · constructor <;> intro h <;> omega
      · rw [show m1 < (c - m0 + D - 1) / D ↔ m1 + 1 ≤ (c - m0 + D - 1) / D by omega,
            Nat.le_div_iff_mul_le hDpos]
        have : (m1 + 1) * D = D * m1 + D := by ring
        omega
    have hge_iff : a ≤ m0 + D * m1 ↔ a' m0 ≤ m1 := by
      rw [← not_lt, hlt_iff a, not_lt]
    exact and_congr hge_iff (hlt_iff b)
  let F_my : ℕ → ℕ → ℝ := fun m0 y0 =>
    (1 / (B : ℝ)) * ∑ y1 ∈ Finset.range B,
      ‖(1 / (B' : ℂ)) * ∑ m1 ∈ Finset.Ico (a' m0) (b' m0),
        Bm g K γ r0 d0 q0 A δ (m0 + D * m1) (y0 + B * y1) *
        e (θ * ((m0 + D * m1 : ℕ) : ℝ) * ((y0 + B * y1 : ℕ) : ℝ) + α * ((m0 + D * m1 : ℕ) : ℝ))‖ ^ 2
  have hS_le : S_bilinear g K γ θ α r0 d0 M0' a b q0 A δ ≤
      (((L : ℝ) / (M0' : ℝ)) ^ 2) * (1 / (D : ℝ)) *
        ∑ m0 ∈ (Finset.range D).filter (fun m0 => Nat.Coprime m0 g),
          (1 / (B : ℝ)) * ∑ y0 ∈ Finset.range B, F_my m0 y0 := by
    have hM0'R : (0 : ℝ) < (M0' : ℝ) := Nat.cast_pos.2 (by omega)
    have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 hDpos
    have hBR : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 hBpos
    have hB'R : (0 : ℝ) < (B' : ℝ) := Nat.cast_pos.2 hB'pos
    have hm_split : ∀ y : ℕ,
        (∑ m ∈ (Finset.Ico a b).filter (fun m => Nat.Coprime m g),
          Bm g K γ r0 d0 q0 A δ m y * e (θ * (m : ℝ) * (y : ℝ) + α * (m : ℝ))) =
        ∑ m0 ∈ (Finset.range D).filter (fun m0 => Nat.Coprime m0 g),
          ∑ m1 ∈ Finset.Ico (a' m0) (b' m0),
            Bm g K γ r0 d0 q0 A δ (m0 + D * m1) y *
            e (θ * ((m0 + D * m1 : ℕ) : ℝ) * (y : ℝ) + α * ((m0 + D * m1 : ℕ) : ℝ)) := by
      intro y
      have hgD : g ∣ D := dvd_mul_of_dvd_left (dvd_pow_self g (by omega : K ≠ 0)) d0
      have hcop_iff : ∀ m0 m1 : ℕ, Nat.Coprime (m0 + D * m1) g ↔ Nat.Coprime m0 g := by
        intro m0 m1
        rcases hgD with ⟨k, hk⟩
        rw [hk, mul_assoc, Nat.coprime_add_mul_left_left]
      have hR_sigma : (∑ m0 ∈ (Finset.range D).filter (fun m0 => Nat.Coprime m0 g),
            ∑ m1 ∈ Finset.Ico (a' m0) (b' m0),
              Bm g K γ r0 d0 q0 A δ (m0 + D * m1) y *
              e (θ * ((m0 + D * m1 : ℕ) : ℝ) * (y : ℝ) + α * ((m0 + D * m1 : ℕ) : ℝ))) =
          ∑ q ∈ ((Finset.range D).filter (fun m0 => Nat.Coprime m0 g)).sigma (fun m0 => Finset.Ico (a' m0) (b' m0)),
            Bm g K γ r0 d0 q0 A δ (q.1 + D * q.2) y *
            e (θ * ((q.1 + D * q.2 : ℕ) : ℝ) * (y : ℝ) + α * ((q.1 + D * q.2 : ℕ) : ℝ)) :=
        (Finset.sum_sigma _ _ (fun q : (m0 : ℕ) × ℕ =>
          Bm g K γ r0 d0 q0 A δ (q.1 + D * q.2) y *
          e (θ * ((q.1 + D * q.2 : ℕ) : ℝ) * (y : ℝ) + α * ((q.1 + D * q.2 : ℕ) : ℝ)))).symm
      rw [hR_sigma]
      refine Finset.sum_bij (fun m _ => ⟨m % D, m / D⟩) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_Ico] at hm
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        have hrec : m % D + D * (m / D) = m := by rw [add_comm]; exact Nat.div_add_mod m D
        refine ⟨⟨Nat.mod_lt m hDpos, (hcop_iff (m % D) (m / D)).1 (by rw [hrec]; exact hm.2)⟩, ?_⟩
        exact (hIco_iff (m % D) (m / D)).1 (by rw [hrec]; exact hm.1)
      · intro m1 _ m2 _ heq
        have hmod : m1 % D = m2 % D := congrArg Sigma.fst heq
        have hdiv : m1 / D = m2 / D := by simpa using congrArg Sigma.snd heq
        rw [← Nat.div_add_mod m1 D, ← Nat.div_add_mod m2 D, hdiv, hmod]
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hq
        refine ⟨q.1 + D * q.2, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_Ico]
          exact ⟨(hIco_iff q.1 q.2).2 hq.2, (hcop_iff q.1 q.2).2 hq.1.2⟩
        · ext
          · dsimp only; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq.1.1]
          · dsimp only; rw [Nat.add_mul_div_left _ _ hDpos, Nat.div_eq_of_lt hq.1.1, zero_add]
      · intro m _
        have hrec : m % D + D * (m / D) = m := by rw [add_comm]; exact Nat.div_add_mod m D
        simp only [hrec]
    have hy_cs : ∀ y : ℕ,
        ‖(1 / (M0' : ℂ)) * ∑ m ∈ (Finset.Ico a b).filter (fun m => Nat.Coprime m g),
          Bm g K γ r0 d0 q0 A δ m y * e (θ * (m : ℝ) * (y : ℝ) + α * (m : ℝ))‖ ^ 2 ≤
        ((D : ℝ) * (B' : ℝ) ^ 2 / (M0' : ℝ) ^ 2) *
          ∑ m0 ∈ (Finset.range D).filter (fun m0 => Nat.Coprime m0 g),
            ‖(1 / (B' : ℂ)) * ∑ m1 ∈ Finset.Ico (a' m0) (b' m0),
              Bm g K γ r0 d0 q0 A δ (m0 + D * m1) y *
              e (θ * ((m0 + D * m1 : ℕ) : ℝ) * (y : ℝ) + α * ((m0 + D * m1 : ℕ) : ℝ))‖ ^ 2 := by
      intro y
      rw [hm_split y, norm_mul, norm_div, norm_one, Complex.norm_natCast, mul_pow]
      have hcs := norm_sum_sq_le_card_mul_sum_norm_sq
        ((Finset.range D).filter (fun m0 => Nat.Coprime m0 g))
        (fun m0 => ∑ m1 ∈ Finset.Ico (a' m0) (b' m0),
          Bm g K γ r0 d0 q0 A δ (m0 + D * m1) y *
          e (θ * ((m0 + D * m1 : ℕ) : ℝ) * (y : ℝ) + α * ((m0 + D * m1 : ℕ) : ℝ)))
      have hcard_le : (((Finset.range D).filter (fun m0 => Nat.Coprime m0 g)).card : ℝ) ≤ (D : ℝ) := by
        exact_mod_cast le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range])
      have hscale : ∀ m0 : ℕ,
          ‖∑ m1 ∈ Finset.Ico (a' m0) (b' m0),
            Bm g K γ r0 d0 q0 A δ (m0 + D * m1) y *
            e (θ * ((m0 + D * m1 : ℕ) : ℝ) * (y : ℝ) + α * ((m0 + D * m1 : ℕ) : ℝ))‖ ^ 2 =
          (B' : ℝ) ^ 2 * ‖(1 / (B' : ℂ)) * ∑ m1 ∈ Finset.Ico (a' m0) (b' m0),
            Bm g K γ r0 d0 q0 A δ (m0 + D * m1) y *
            e (θ * ((m0 + D * m1 : ℕ) : ℝ) * (y : ℝ) + α * ((m0 + D * m1 : ℕ) : ℝ))‖ ^ 2 := by
        intro m0; rw [norm_mul, norm_div, norm_one, Complex.norm_natCast, mul_pow, ← mul_assoc,
          show (B' : ℝ) ^ 2 * (1 / (B' : ℝ)) ^ 2 = 1 by field_simp [hB'R.ne'], one_mul]
      calc (1 / (M0' : ℝ)) ^ 2 * ‖∑ m0 ∈ _, _‖ ^ 2
          ≤ (1 / (M0' : ℝ)) ^ 2 * (((Finset.range D).filter (fun m0 => Nat.Coprime m0 g)).card * ∑ m0 ∈ _, ‖_‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ ≤ (1 / (M0' : ℝ)) ^ 2 * ((D : ℝ) * ∑ m0 ∈ _, ‖_‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _)
        _ = ((D : ℝ) * (B' : ℝ) ^ 2 / (M0' : ℝ) ^ 2) * ∑ m0 ∈ _, ‖(1 / (B' : ℂ)) * _‖ ^ 2 := by
            simp_rw [hscale, ← Finset.mul_sum]; ring
    have hy_split : ∀ (f : ℕ → ℝ), ∑ y ∈ Finset.range L, f y =
        ∑ y0 ∈ Finset.range B, ∑ y1 ∈ Finset.range B, f (y0 + B * y1) := by
      intro f
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun y _ => (y % B, y / B)) ?_ ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_range] at hy
        simp only [Finset.mem_product, Finset.mem_range]
        exact ⟨Nat.mod_lt y hBpos, (Nat.div_lt_iff_lt_mul hBpos).2 (by rw [← hL_eq]; exact hy)⟩
      · intro y1 _ y2 _ heq
        have h1 : y1 % B = y2 % B := congrArg Prod.fst heq
        have h2 : y1 / B = y2 / B := congrArg Prod.snd heq
        rw [← Nat.div_add_mod y1 B, ← Nat.div_add_mod y2 B, h1, h2]
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_range] at hp
        refine ⟨p.1 + B * p.2, ?_, ?_⟩
        · simp only [Finset.mem_range, hL_eq]
          have : p.2 + 1 ≤ B := hp.2
          nlinarith
        · ext
          · dsimp only; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1]
          · dsimp only; rw [Nat.add_mul_div_left _ _ hBpos, Nat.div_eq_of_lt hp.1, zero_add]
      · intro y _
        have hrec : y % B + B * (y / B) = y := by rw [add_comm]; exact Nat.div_add_mod y B
        simp only [hrec]
    unfold S_bilinear
    have hLR : (L : ℝ) = (B : ℝ) * (B : ℝ) := by exact_mod_cast hL_eq
    have hLR2 : (L : ℝ) = (D : ℝ) * (B' : ℝ) := by exact_mod_cast hL_DB'
    calc (1 / (L : ℝ)) * ∑ y ∈ Finset.range L, ‖_‖ ^ 2
        ≤ (1 / (L : ℝ)) * ∑ y ∈ Finset.range L,
            ((D : ℝ) * (B' : ℝ) ^ 2 / (M0' : ℝ) ^ 2) *
              ∑ m0 ∈ (Finset.range D).filter (fun m0 => Nat.Coprime m0 g),
                ‖(1 / (B' : ℂ)) * ∑ m1 ∈ Finset.Ico (a' m0) (b' m0),
                  Bm g K γ r0 d0 q0 A δ (m0 + D * m1) y *
                  e (θ * ((m0 + D * m1 : ℕ) : ℝ) * (y : ℝ) + α * ((m0 + D * m1 : ℕ) : ℝ))‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hy_cs y) (by positivity)
      _ = ((D : ℝ) * (B' : ℝ) ^ 2 / (M0' : ℝ) ^ 2) *
            ∑ m0 ∈ (Finset.range D).filter (fun m0 => Nat.Coprime m0 g),
              (1 / (B : ℝ)) * ∑ y0 ∈ Finset.range B, F_my m0 y0 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          have hpull : ∀ m0 ∈ (Finset.range D).filter (fun m0 => Nat.Coprime m0 g),
              (1 / (L : ℝ)) * ∑ y ∈ Finset.range L,
                ‖(1 / (B' : ℂ)) * ∑ m1 ∈ Finset.Ico (a' m0) (b' m0),
                  Bm g K γ r0 d0 q0 A δ (m0 + D * m1) y *
                  e (θ * ((m0 + D * m1 : ℕ) : ℝ) * (y : ℝ) + α * ((m0 + D * m1 : ℕ) : ℝ))‖ ^ 2 =
              (1 / (B : ℝ)) * ∑ y0 ∈ Finset.range B, F_my m0 y0 := by
            intro m0 _
            rw [hy_split]
            dsimp only [F_my]
            rw [← Finset.mul_sum, ← mul_assoc, hLR]
            ring
          rw [mul_left_comm, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl hpull
      _ = (((L : ℝ) / (M0' : ℝ)) ^ 2) * (1 / (D : ℝ)) *
            ∑ m0 ∈ (Finset.range D).filter (fun m0 => Nat.Coprime m0 g),
              (1 / (B : ℝ)) * ∑ y0 ∈ Finset.range B, F_my m0 y0 := by
          congr 1; rw [hLR2]; field_simp [hDR.ne', hM0'R.ne']
  have hF_triv : ∀ m0 y0 : ℕ, F_my m0 y0 ≤ 1 := by
    intro m0 y0
    dsimp only [F_my]
    have hBR : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 hBpos
    have hB'R : (0 : ℝ) < (B' : ℝ) := Nat.cast_pos.2 hB'pos
    have hterm : ∀ y1 ∈ Finset.range B,
        ‖(1 / (B' : ℂ)) * ∑ m1 ∈ Finset.Ico (a' m0) (b' m0),
          Bm g K γ r0 d0 q0 A δ (m0 + D * m1) (y0 + B * y1) *
          e (θ * ((m0 + D * m1 : ℕ) : ℝ) * ((y0 + B * y1 : ℕ) : ℝ) + α * ((m0 + D * m1 : ℕ) : ℝ))‖ ^ 2 ≤ 1 := by
      intro y1 _
      have hle1 : ‖(1 / (B' : ℂ)) * ∑ m1 ∈ Finset.Ico (a' m0) (b' m0),
            Bm g K γ r0 d0 q0 A δ (m0 + D * m1) (y0 + B * y1) *
            e (θ * ((m0 + D * m1 : ℕ) : ℝ) * ((y0 + B * y1 : ℕ) : ℝ) + α * ((m0 + D * m1 : ℕ) : ℝ))‖ ≤ 1 := by
        rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
        have hsum_le : ‖∑ m1 ∈ Finset.Ico (a' m0) (b' m0),
              Bm g K γ r0 d0 q0 A δ (m0 + D * m1) (y0 + B * y1) *
              e (θ * ((m0 + D * m1 : ℕ) : ℝ) * ((y0 + B * y1 : ℕ) : ℝ) + α * ((m0 + D * m1 : ℕ) : ℝ))‖ ≤ (B' : ℝ) := by
          calc _ ≤ ∑ m1 ∈ Finset.Ico (a' m0) (b' m0),
                  ‖Bm g K γ r0 d0 q0 A δ (m0 + D * m1) (y0 + B * y1) *
                    e (θ * ((m0 + D * m1 : ℕ) : ℝ) * ((y0 + B * y1 : ℕ) : ℝ) + α * ((m0 + D * m1 : ℕ) : ℝ))‖ :=
                norm_sum_le _ _
            _ = ((Finset.Ico (a' m0) (b' m0)).card : ℝ) := by
                have h1 : ∀ m1 ∈ Finset.Ico (a' m0) (b' m0),
                    ‖Bm g K γ r0 d0 q0 A δ (m0 + D * m1) (y0 + B * y1) *
                      e (θ * ((m0 + D * m1 : ℕ) : ℝ) * ((y0 + B * y1 : ℕ) : ℝ) + α * ((m0 + D * m1 : ℕ) : ℝ))‖ = 1 := by
                  intro m1 _; rw [norm_mul, norm_Bm, norm_e, mul_one]
                rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
            _ ≤ (B' : ℝ) := by
                rw [Nat.card_Ico]; exact_mod_cast le_trans (Nat.sub_le (b' m0) (a' m0)) (hb'_le m0)
        calc 1 / (B' : ℝ) * ‖_‖ ≤ 1 / (B' : ℝ) * (B' : ℝ) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = 1 := by field_simp [hB'R.ne']
      nlinarith [norm_nonneg ((1 / (B' : ℂ)) * ∑ m1 ∈ Finset.Ico (a' m0) (b' m0),
        Bm g K γ r0 d0 q0 A δ (m0 + D * m1) (y0 + B * y1) *
        e (θ * ((m0 + D * m1 : ℕ) : ℝ) * ((y0 + B * y1 : ℕ) : ℝ) + α * ((m0 + D * m1 : ℕ) : ℝ)))]
    calc (1 / (B : ℝ)) * ∑ y1 ∈ Finset.range B, _
        ≤ (1 / (B : ℝ)) * ∑ _y1 ∈ Finset.range B, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ = 1 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; field_simp [hBR.ne']
  have hF_good : ∀ m0 y0 : ℕ, Nat.Coprime m0 g →
      vgStarLe g (q0 * ((d0 : ℤ) * ((y0 : ℤ) + A + δ) + (r0 : ℤ))) V →
      F_my m0 y0 ≤ 2 * (d0 : ℝ) * (3 + Real.log (B : ℝ)) ^ 3 * u4NormSq (psiK g γ (K - V)) :=
    fun m0 y0 hm0_cop hc3_good =>
      F_my_good_le hg (by omega) hδ hA hAδ hd0 hd0_pos hB hB' hq0 hm0_cop
        (ha'b' m0) (hb'_le m0) hVδ hVA hVAδ hc3_good
  have hlogL_gt1 : 1 < Real.log (L : ℝ) := by
    have h4 : (4 : ℝ) ≤ (L : ℝ) := by
      have hnat : 4 ≤ g ^ (2 * K) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ g ^ 2 := Nat.pow_le_pow_left hg 2
          _ ≤ g ^ (2 * K) := Nat.pow_le_pow_right hg_pos (by omega)
      exact_mod_cast hnat
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; ring
    have hlog2 := Real.log_two_gt_d9
    linarith [Real.log_le_log (by positivity : (0 : ℝ) < 4) h4]
  have hlogB_le : 3 + Real.log (B : ℝ) ≤ 4 * Real.log (L : ℝ) := by
    have hBL : (B : ℝ) ≤ (L : ℝ) := by
      rw [hL_eq]; exact_mod_cast Nat.le_mul_of_pos_left B hBpos
    have h1 : Real.log (B : ℝ) ≤ Real.log (L : ℝ) := Real.log_le_log (Nat.cast_pos.2 hBpos) hBL
    linarith
  have hm0_bound : ∀ m0 ∈ (Finset.range D).filter (fun m0 => Nat.Coprime m0 g),
      (1 / (B : ℝ)) * ∑ y0 ∈ Finset.range B, F_my m0 y0 ≤
      128 * (d0 : ℝ) * (Real.log (L : ℝ)) ^ 4 *
        ((d0 : ℝ) * (g.primeFactors.card : ℝ) / (2 : ℝ) ^ (V - e0) +
          u4NormSq (psiK g γ (K - V))) := by
    intro m0 hm0
    have hm0_cop : Nat.Coprime m0 g := (Finset.mem_filter.1 hm0).2
    have hBR : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 hBpos
    let P : ℕ → Prop := fun y0 => vgStarGt g (q0 * ((d0 : ℤ) * ((y0 : ℤ) + (A + δ)) + (r0 : ℤ))) V
    have hsplit_y0 : ∑ y0 ∈ Finset.range B, F_my m0 y0 =
        (∑ y0 ∈ (Finset.range B).filter P, F_my m0 y0) +
        (∑ y0 ∈ (Finset.range B).filter (fun y0 => ¬ P y0), F_my m0 y0) :=
      (Finset.sum_filter_add_sum_filter_not (Finset.range B) P (F_my m0)).symm
    have hbad : (1 / (B : ℝ)) * ∑ y0 ∈ (Finset.range B).filter P, F_my m0 y0 ≤
        (g.primeFactors.card : ℝ) / (2 : ℝ) ^ (V - e0) := by
      have h1 : ∑ y0 ∈ (Finset.range B).filter P, F_my m0 y0 ≤ (((Finset.range B).filter P).card : ℝ) := by
        calc _ ≤ ∑ _y0 ∈ (Finset.range B).filter P, (1 : ℝ) := Finset.sum_le_sum fun y0 _ => hF_triv m0 y0
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard := card_vgStarGt_c3_shift_le (r0 := r0) (C := A + δ) hg hd0 he0V hVK_lt hq0
      calc (1 / (B : ℝ)) * ∑ y0 ∈ (Finset.range B).filter P, F_my m0 y0
          ≤ (1 / (B : ℝ)) * (((Finset.range B).filter P).card : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ (1 / (B : ℝ)) * ((g.primeFactors.card : ℝ) * (B : ℝ) / (2 : ℝ) ^ (V - e0)) :=
            mul_le_mul_of_nonneg_left hcard (by positivity)
        _ = (g.primeFactors.card : ℝ) / (2 : ℝ) ^ (V - e0) := by
            rw [mul_div_assoc', mul_comm (g.primeFactors.card : ℝ) (B : ℝ), ← mul_assoc,
              show (1 / (B : ℝ)) * (B : ℝ) = 1 by field_simp [hBR.ne'], one_mul]
    have hgood : (1 / (B : ℝ)) * ∑ y0 ∈ (Finset.range B).filter (fun y0 => ¬ P y0), F_my m0 y0 ≤
        2 * (d0 : ℝ) * (3 + Real.log (B : ℝ)) ^ 3 * u4NormSq (psiK g γ (K - V)) := by
      have hterm : ∀ y0 ∈ (Finset.range B).filter (fun y0 => ¬ P y0),
          F_my m0 y0 ≤ 2 * (d0 : ℝ) * (3 + Real.log (B : ℝ)) ^ 3 * u4NormSq (psiK g γ (K - V)) := by
        intro y0 hy0
        have hnot : ¬ P y0 := (Finset.mem_filter.1 hy0).2
        have hle : vgStarLe g (q0 * ((d0 : ℤ) * ((y0 : ℤ) + A + δ) + (r0 : ℤ))) V := by
          rw [vgStarLe_iff_not_gt]
          have : (y0 : ℤ) + A + δ = (y0 : ℤ) + (A + δ) := by ring
          rwa [this]
        exact hF_good m0 y0 hm0_cop hle
      have hcard_le : (((Finset.range B).filter (fun y0 => ¬ P y0)).card : ℝ) ≤ (B : ℝ) := by
        exact_mod_cast le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range])
      have hlogB_nn : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hBpos)
      calc (1 / (B : ℝ)) * ∑ y0 ∈ (Finset.range B).filter (fun y0 => ¬ P y0), F_my m0 y0
          ≤ (1 / (B : ℝ)) * ((((Finset.range B).filter (fun y0 => ¬ P y0)).card : ℝ) *
              (2 * (d0 : ℝ) * (3 + Real.log (B : ℝ)) ^ 3 * u4NormSq (psiK g γ (K - V)))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc _ ≤ ∑ _y0 ∈ (Finset.range B).filter (fun y0 => ¬ P y0),
                      (2 * (d0 : ℝ) * (3 + Real.log (B : ℝ)) ^ 3 * u4NormSq (psiK g γ (K - V))) :=
                  Finset.sum_le_sum hterm
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (1 / (B : ℝ)) * ((B : ℝ) *
              (2 * (d0 : ℝ) * (3 + Real.log (B : ℝ)) ^ 3 * u4NormSq (psiK g γ (K - V)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_le (by have := u4NormSq_nonneg (psiK g γ (K - V)); positivity)) (by positivity)
        _ = 2 * (d0 : ℝ) * (3 + Real.log (B : ℝ)) ^ 3 * u4NormSq (psiK g γ (K - V)) := by field_simp [hBR.ne']
    have hd0_ge1 : (1 : ℝ) ≤ (d0 : ℝ) := by exact_mod_cast hd0_pos
    have hlog4_ge1 : (1 : ℝ) ≤ (Real.log (L : ℝ)) ^ 4 := one_le_pow₀ (le_of_lt hlogL_gt1)
    have hlog3_le4 : (Real.log (L : ℝ)) ^ 3 ≤ (Real.log (L : ℝ)) ^ 4 := by
      have : (0 : ℝ) ≤ (Real.log (L : ℝ)) ^ 3 := by positivity
      nlinarith
    have hpow3 : 2 * (3 + Real.log (B : ℝ)) ^ 3 ≤ 128 * (Real.log (L : ℝ)) ^ 4 := by
      have hlogB_nn : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hBpos)
      have h1 : (3 + Real.log (B : ℝ)) ^ 3 ≤ (4 * Real.log (L : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by linarith) hlogB_le 3
      have h2 : (4 * Real.log (L : ℝ)) ^ 3 = 64 * (Real.log (L : ℝ)) ^ 3 := by ring
      nlinarith
    rw [hsplit_y0, mul_add]
    have hsum_le := add_le_add hbad hgood
    have h1 : (g.primeFactors.card : ℝ) / (2 : ℝ) ^ (V - e0) ≤
        128 * (d0 : ℝ) * (Real.log (L : ℝ)) ^ 4 * ((d0 : ℝ) * (g.primeFactors.card : ℝ) / (2 : ℝ) ^ (V - e0)) := by
      have hnn : 0 ≤ (g.primeFactors.card : ℝ) / (2 : ℝ) ^ (V - e0) :=
        div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
      have hd0_sq : (1 : ℝ) ≤ (d0 : ℝ) * (d0 : ℝ) := by nlinarith
      have hcoef : (1 : ℝ) ≤ 128 * (d0 : ℝ) * (Real.log (L : ℝ)) ^ 4 * (d0 : ℝ) := by
        calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
          _ ≤ (128 * (Real.log (L : ℝ)) ^ 4) * ((d0 : ℝ) * (d0 : ℝ)) :=
              mul_le_mul (by linarith) hd0_sq zero_le_one (by linarith)
          _ = _ := by ring
      calc (g.primeFactors.card : ℝ) / (2 : ℝ) ^ (V - e0)
          = 1 * ((g.primeFactors.card : ℝ) / (2 : ℝ) ^ (V - e0)) := (one_mul _).symm
        _ ≤ (128 * (d0 : ℝ) * (Real.log (L : ℝ)) ^ 4 * (d0 : ℝ)) * ((g.primeFactors.card : ℝ) / (2 : ℝ) ^ (V - e0)) :=
            mul_le_mul_of_nonneg_right hcoef hnn
        _ = _ := by ring
    have h2 : 2 * (d0 : ℝ) * (3 + Real.log (B : ℝ)) ^ 3 * u4NormSq (psiK g γ (K - V)) ≤
        128 * (d0 : ℝ) * (Real.log (L : ℝ)) ^ 4 * u4NormSq (psiK g γ (K - V)) := by
      have hnn := u4NormSq_nonneg (psiK g γ (K - V))
      have hcoef : 2 * (d0 : ℝ) * (3 + Real.log (B : ℝ)) ^ 3 ≤ 128 * (d0 : ℝ) * (Real.log (L : ℝ)) ^ 4 := by
        calc 2 * (d0 : ℝ) * (3 + Real.log (B : ℝ)) ^ 3
            = (d0 : ℝ) * (2 * (3 + Real.log (B : ℝ)) ^ 3) := by ring
          _ ≤ (d0 : ℝ) * (128 * (Real.log (L : ℝ)) ^ 4) := mul_le_mul_of_nonneg_left hpow3 (by positivity)
          _ = 128 * (d0 : ℝ) * (Real.log (L : ℝ)) ^ 4 := by ring
      exact mul_le_mul_of_nonneg_right hcoef hnn
    linarith
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 hDpos
  have hcard_m0 : (((Finset.range D).filter (fun m0 => Nat.Coprime m0 g)).card : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range])
  have hRHS_nn : 0 ≤ 128 * (d0 : ℝ) * (Real.log (L : ℝ)) ^ 4 *
      ((d0 : ℝ) * (g.primeFactors.card : ℝ) / (2 : ℝ) ^ (V - e0) + u4NormSq (psiK g γ (K - V))) :=
    mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        (pow_nonneg (le_of_lt (lt_trans zero_lt_one hlogL_gt1)) 4))
      (add_nonneg
        (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _))
        (u4NormSq_nonneg _))
  calc S_bilinear g K γ θ α r0 d0 M0' a b q0 A δ
      ≤ (((L : ℝ) / (M0' : ℝ)) ^ 2) * (1 / (D : ℝ)) *
          ∑ m0 ∈ (Finset.range D).filter (fun m0 => Nat.Coprime m0 g),
            (1 / (B : ℝ)) * ∑ y0 ∈ Finset.range B, F_my m0 y0 := hS_le
    _ ≤ (((L : ℝ) / (M0' : ℝ)) ^ 2) * (1 / (D : ℝ)) *
          ((((Finset.range D).filter (fun m0 => Nat.Coprime m0 g)).card : ℝ) *
            (128 * (d0 : ℝ) * (Real.log (L : ℝ)) ^ 4 *
              ((d0 : ℝ) * (g.primeFactors.card : ℝ) / (2 : ℝ) ^ (V - e0) + u4NormSq (psiK g γ (K - V))))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc _ ≤ ∑ _m0 ∈ (Finset.range D).filter (fun m0 => Nat.Coprime m0 g),
                  (128 * (d0 : ℝ) * (Real.log (L : ℝ)) ^ 4 *
                    ((d0 : ℝ) * (g.primeFactors.card : ℝ) / (2 : ℝ) ^ (V - e0) + u4NormSq (psiK g γ (K - V)))) :=
              Finset.sum_le_sum hm0_bound
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((L : ℝ) / (M0' : ℝ)) ^ 2) * (1 / (D : ℝ)) *
          ((D : ℝ) * (128 * (d0 : ℝ) * (Real.log (L : ℝ)) ^ 4 *
            ((d0 : ℝ) * (g.primeFactors.card : ℝ) / (2 : ℝ) ^ (V - e0) + u4NormSq (psiK g γ (K - V))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_m0 hRHS_nn) (by positivity)
    _ = 128 * ((L : ℝ) / (M0' : ℝ)) ^ 2 * (d0 : ℝ) * (Real.log (L : ℝ)) ^ 4 *
          ((d0 : ℝ) * (g.primeFactors.card : ℝ) / (2 : ℝ) ^ (V - e0) + u4NormSq (psiK g γ (K - V))) := by
        rw [mul_assoc (((L : ℝ) / (M0' : ℝ)) ^ 2) (1 / (D : ℝ)),
            ← mul_assoc (1 / (D : ℝ)) (D : ℝ),
            show (1 / (D : ℝ)) * (D : ℝ) = 1 by field_simp [hDR.ne'], one_mul]
        ring

#print axioms lem_smooth_and_vgstar_3
#print axioms lem_smooth_and_vgstar_4
#print axioms gowers_cauchy_schwarz_u4_le
#print axioms norm_u4_scaled_shifts_le_u4Pow16
#print axioms three_step_cs_u3
#print axioms lem_bilinear_halfscale_u4

end DigitSums.D13HalfscaleU4
