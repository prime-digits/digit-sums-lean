import DigitSums.D8TheoremRpoly13
import DigitSums.D8TheoremNI
import DigitSums.D8CorZ

/-!
# D8 Section 8: Proposition `prop:f26v2-locked` (Explicit `L₀^lock(1) = ⌈exp(500)⌉` in `thm:f22-locked`)

Formalizes **Proposition `prop:f26v2-locked`** (`notes/round4-2026-11-25/papers-staging/D8-central-without-note/central_without_the_note.tex`,
lines 4057–4075) **exactly as printed**, with no existential `L₀` and no `ThmNWith 2` hypothesis
(the large-frequency bound uses the unconditional `D8TheoremNI.thmNWith : ThmNWith 7068`):

For every `L ≥ ⌈exp(500)⌉` and every `n ∈ [2^{L-1}, 2^L)` with `T(n) ≤ L^{1/20}`:
1. `∀ α ∈ ℝ, ‖S_n(α) - M(α)‖ ≤ 10 · 2^L · L^{-2}`,
2. `|Jsum n - 2 Z(n)| ≤ 10 · 2^L · L^{-2}`,
3. if moreover `n` is neither `2^k - 1` with `k` odd nor a power of `4`, then
   `∑_{p < n prime, s(p) = s(n - p)} log p ≥ 2^L / (19 √L)`.

## Inputs (named Props, quoting sources verbatim)
- `FourierApprox1e12`: Proposition `prop:f26v2-fourier` (explicit `C₀ = 10¹²` in `thm:f22-fourier`,
  valid for all `N ≥ 3`, `θ ∈ ℝ`, with `w = exp((ln N)^{1/10})`).
- `D8TheoremRpoly.FLK 1`: Fundamental lemma of the sieve with `C₇ = 1` (H. Iwaniec and E. Kowalski,
  *Analytic Number Theory*, Lemma 6.3; explicit `C₇ = 1` from `lem:f26v2-brun`).
- `D1Main.P5`: Rosser–Schoenfeld (1962), Theorem 12 (`ψ(x) ≤ 1.04 x`).
- `D8TheoremRpoly10.LandauPageComplex`: Landau–Page theorem (H. Davenport, *Multiplicative Number
  Theory*, Ch. 14).
- `D8TheoremRpoly3.NoRealZeroSmallConductor`: no real zero in `(0, 1)` for primitive real
  Dirichlet characters of conductor `1, 4, 8`.
- `MertensExplicit14`: Rosser–Schoenfeld (1962), Theorem 7/8 (`W(w) / φ(W(w)) ≤ 2 ln w` for
  all `w ≥ 14`, `lem:f26v2-p7`).
-/

namespace DigitSums.D8Sec8Row1b

open Finset Real ArithmeticFunction
open DigitSums
open DigitSums.D8Coverage (InRange NonExc)
open DigitSums.D8TheoremRpoly (Wof IsSiegelZero LamTildeSiegel LamTilde0 LamZ FLK)
open DigitSums.D8TheoremRpoly4 (Dr Hk Ht Ht_eq W_Ht_le)
open DigitSums.D8TheoremRpoly5 (SwC Sn_sub_SwC_le sum_weightC_rho_le norm_LamTildeSiegel_le norm_LamTilde0_le)
open DigitSums.D8TheoremRpoly8 (DeltaDec DeltaDec_nonneg I1_complete)
open DigitSums.D8TheoremRpoly9 (DeltaGen DeltaGen_nonneg I2_bound)
open DigitSums.D8TheoremRpoly11 (Sodd_eq norm_Sigma_odd_le DeltaGen_mono E2)

/-- **Explicit `L^∞` Fourier approximation (`prop:f26v2-fourier`, `C₀ = 10¹²`)**:
for every `N ≥ 3` and `w = exp((ln N)^{1/10})`, both in the Siegel-zero and no-Siegel-zero cases,
`sup_{θ ∈ ℝ} ‖∑_{1 ≤ m ≤ N} (Λ(m) - Λ̃_W(m)) e(θ m)‖ ≤ 10¹² N exp(-(1/3) (ln N)^{1/10})`. -/
def FourierApprox1e12 : Prop :=
  ∀ N : ℕ, 3 ≤ N →
    let w := Real.exp (Real.log N ^ ((1 : ℝ) / 10))
    (∀ q : ℕ, [NeZero q] → ∀ χ : DirichletCharacter ℂ q, ∀ β : ℝ, IsSiegelZero w q χ β →
      ∀ θ : ℝ, ‖∑ m ∈ Icc 1 N, (LamZ m - LamTildeSiegel w q χ β m) * ee (θ * m)‖ ≤
        1e12 * (N : ℝ) * Real.exp (-(1 / 3 : ℝ) * Real.log N ^ ((1 : ℝ) / 10))) ∧
    ((¬ ∃ q : ℕ, ∃ _ : NeZero q, ∃ χ : DirichletCharacter ℂ q, ∃ β : ℝ, IsSiegelZero w q χ β) →
      ∀ θ : ℝ, ‖∑ m ∈ Icc 1 N, (LamZ m - LamTilde0 w m) * ee (θ * m)‖ ≤
        1e12 * (N : ℝ) * Real.exp (-(1 / 3 : ℝ) * Real.log N ^ ((1 : ℝ) / 10)))

/-- **Published input (Mertens' third theorem, explicit `w₀ = 14`)**:
J. B. Rosser and L. Schoenfeld, *Approximate formulas for some functions of prime numbers*,
Illinois J. Math. 6 (1962), 64–94 (`lem:f26v2-p7`): `W(w) / φ(W(w)) ≤ 2 ln w` for all `w ≥ 14`. -/
def MertensExplicit14 : Prop :=
  ∀ w : ℝ, 14 ≤ w → (Wof w : ℝ) / (Nat.totient (Wof w) : ℝ) ≤ 2 * Real.log w

/-- Fourier transfer bound on `ℤ/2^Lℤ` using `D8Analytic5.inversion` and `D8Analytic5.W`. -/
private lemma sum_mul_le_W_mul_sup {N L : ℕ} (hNL : N < 2 ^ L) (f : ℕ → ℂ) (H : ℕ → ℂ)
    {M : ℝ} (hsup : ∀ θ : ℝ, ‖∑ m ∈ Icc 1 N, f m * ee (θ * m)‖ ≤ M) :
    ‖∑ m ∈ Icc 1 N, f m * H m‖ ≤ D8Analytic5.W (2 ^ L) H * M := by
  have hP : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  set c := D8Analytic5.coef (2 ^ L) H
  have hexp : ∑ m ∈ Icc 1 N, f m * H m =
      ∑ h ∈ range (2 ^ L), c h * ∑ m ∈ Icc 1 N, f m * ee (((h : ℝ) / 2 ^ L) * m) := by
    have : ∀ m ∈ Icc 1 N, f m * H m =
        ∑ h ∈ range (2 ^ L), c h * (f m * ee (((h : ℝ) / 2 ^ L) * m)) := by
      intro m hm
      have hm' := mem_Icc.1 hm
      rw [← D8Analytic5.inversion (2 ^ L) hP H m (by omega), mul_sum]
      refine sum_congr rfl fun h _ => ?_
      have harg : DigitSums.ClassicalIneq.eC ((h : ℝ) * m / ((2 ^ L : ℕ) : ℝ)) =
          ee ((h : ℝ) / 2 ^ L * m) := by
        unfold DigitSums.ClassicalIneq.eC ee; push_cast; ring_nf
      rw [harg]; ring
    rw [sum_congr rfl this, sum_comm]
    exact sum_congr rfl fun h _ => by rw [mul_sum]
  rw [hexp]
  refine (norm_sum_le _ _).trans ?_
  unfold D8Analytic5.W
  rw [sum_mul]
  refine sum_le_sum fun h _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hsup _) (norm_nonneg _)

/-- `Sn - SwC` via `FourierApprox1e12` (replacing `P6K` in `D8TheoremRpoly5.lam_to_tildeC_U2`). -/
private lemma lam_to_tildeC_fourier (h5 : D1Main.P5) {n L : ℕ} (hL : 1 ≤ L) (hn2 : 2 ≤ n)
    (hn : n < 2 ^ L) {K : ℕ} (hK : 1 ≤ K) (ν : ℤ) (δ : ℝ) (f : ℕ → ℂ) {c M : ℝ}
    (hfc : ∀ m, ‖f m‖ ≤ c) (hfz : f 0 = 0)
    (hsup : ∀ θ : ℝ, ‖∑ m ∈ Icc 1 (n - 1), ((Λ m : ℂ) - f m) * ee (θ * m)‖ ≤ M) :
    ‖DigitSums.Sn n ((ν : ℝ) / 2 + δ) - SwC n f ((ν : ℝ) / 2 + δ)‖ ≤
      (((L : ℝ) ^ 2) ^ (D8Analytic5.Tr n 0 L + 1) *
          (2 * K * (1 + 2 * Real.pi * |δ| * (3 * L ^ 2 + 3 * L)) ^ (2 * K))) * M +
        (Real.sqrt (0.73 * n * L) * Real.sqrt (2 * (n + 1)) + c * (2 * (n + 1))) *
          (4 * Real.pi ^ 2 * Real.exp 1 * δ ^ 2 * L / K) ^ K := by
  have hsplit := Sn_sub_SwC_le n K ((ν : ℝ) / 2) δ f
  have h1 := D8TheoremRpoly4.sum_Lam_rho_le h5 (by omega) hn hL hK δ
  have h2 := sum_weightC_rho_le hn hL hK δ f hfc
  have hsum : ∑ m ∈ range n, ((Λ m : ℂ) - f m) * Hk n K ((ν : ℝ) / 2) δ m =
      ∑ m ∈ Icc 1 (n - 1), ((Λ m : ℂ) - f m) * Ht n L K ν δ m := by
    rw [← sum_subset (s₁ := Icc 1 (n - 1)) (s₂ := range n)
      (fun x hx => by simp only [mem_Icc] at hx; simp only [mem_range]; omega)
      (fun x hx hx' => ?_)]
    · refine sum_congr rfl fun m hm => ?_
      have hm' : m ≤ n := by simp only [mem_Icc] at hm; omega
      rw [Ht_eq hL hn ν δ hm']
    · have : x = 0 := by simp only [mem_Icc, mem_range] at hx hx'; omega
      subst this; simp [hfz]
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hsup 0)
  have h3 : ‖∑ m ∈ range n, ((Λ m : ℂ) - f m) * Hk n K ((ν : ℝ) / 2) δ m‖ ≤
      (((L : ℝ) ^ 2) ^ (D8Analytic5.Tr n 0 L + 1) *
          (2 * K * (1 + 2 * Real.pi * |δ| * (3 * L ^ 2 + 3 * L)) ^ (2 * K))) * M := by
    rw [hsum]
    refine (sum_mul_le_W_mul_sup (L := L) (by omega) _ _ hsup).trans ?_
    exact mul_le_mul_of_nonneg_right (W_Ht_le hL hn K ν δ) hM0
  have hc : 0 ≤ c := (norm_nonneg _).trans (hfc 0)
  have e4 : c * (2 * (n + 1) * (4 * Real.pi ^ 2 * Real.exp 1 * δ ^ 2 * L / K) ^ K) =
      c * (2 * (n + 1)) * (4 * Real.pi ^ 2 * Real.exp 1 * δ ^ 2 * L / K) ^ K := by ring
  rw [e4] at h2
  linarith

set_option maxHeartbeats 800000 in
/-- Small-frequency bound `‖Sn - Sodd‖ ≤ E_fourier + E_mom + E2` using `FourierApprox1e12`
in place of `P6K`, reusing `D8TheoremRpoly11`'s `I1_complete`, `I2_bound`, and `siegel_conductor`. -/
private lemma smallFreq_fourier_explicit (h5 : D1Main.P5) (hF : FourierApprox1e12)
    (hFL : FLK 1) (hLP : D8TheoremRpoly10.LandauPageComplex)
    (hNR : D8TheoremRpoly3.NoRealZeroSmallConductor) {n L : ℕ} (hL : 1 ≤ L) (hn4 : 4 ≤ n)
    (hn : n < 2 ^ L) {s : ℝ} (hs : 10 ≤ s) {B : ℕ}
    (hB : Real.exp (Real.log (n - 1 : ℕ) ^ ((1 : ℝ) / 10)) ^ s *
          Real.exp (Real.log (n - 1 : ℕ) ^ ((1 : ℝ) / 10)) ≤ 2 ^ B)
    {K : ℕ} (hK : 1 ≤ K) (ν : ℤ) (δ : ℝ)
    (hα : dnorm (2 * ((ν : ℝ) / 2 + δ)) ≤ 1 / 20) {kstar : ℕ} (hks : 1 ≤ kstar)
    (hw2 : 2 ≤ Real.exp (Real.log (n - 1 : ℕ) ^ ((1 : ℝ) / 10))) :
    let w := Real.exp (Real.log (n - 1 : ℕ) ^ ((1 : ℝ) / 10))
    let M := 1e12 * ((n - 1 : ℕ) : ℝ) * Real.exp (-(1 / 3 : ℝ) * Real.log (n - 1 : ℕ) ^ ((1 : ℝ) / 10))
    ‖DigitSums.Sn n ((ν : ℝ) / 2 + δ) - D5EveryGRH.Sodd n ((ν : ℝ) / 2 + δ)‖ ≤
      (((L : ℝ) ^ 2) ^ (D8Analytic5.Tr n 0 L + 1) *
          (2 * K * (1 + 2 * Real.pi * |δ| * (3 * L ^ 2 + 3 * L)) ^ (2 * K))) * M +
        (Real.sqrt (0.73 * n * L) * Real.sqrt (2 * (n + 1)) +
          2 * (2 / D8TheoremRpoly.Vodd w) * (2 * (n + 1))) *
          (4 * Real.pi ^ 2 * Real.exp 1 * δ ^ 2 * L / K) ^ K +
        E2 1 s w n L kstar B := by
  intro w M
  set α := (ν : ℝ) / 2 + δ
  set V := D8TheoremRpoly.Vodd w
  have hV0 : 0 < V := D8TheoremRpoly6.Vodd_pos w
  have hR := D8TheoremRpoly6.Wratio_eq hw2
  have hws1 : 1 ≤ w ^ s := Real.one_le_rpow (by linarith) (by linarith)
  have hBs : w ^ s ≤ 2 ^ B := by nlinarith
  set So := ∑ m ∈ (range n).filter (fun m => m % 2 = 1), ee (α * Dr n m)
  have hSo := norm_Sigma_odd_le n α
  obtain ⟨θ, hθ, hI1⟩ := I1_complete hFL (by norm_num) hw2 hs hBs hn le_rfl hα hks
  set I1 := D8TheoremRpoly6.I1 n w α
  have hI1' : ‖I1 - (((1 + θ * 1 * Real.exp (-s)) * V : ℝ) : ℂ) * So‖ ≤
      n * (1 * Real.exp (-s) * V) + 2 * w ^ s + w ^ s * DeltaDec n L kstar B := by
    rw [abs_of_pos hV0] at hI1; exact hI1
  have hmain : ‖((2 / V : ℝ) : ℂ) * I1 - D5EveryGRH.Sodd n α‖ ≤
      2 / V * (n * (1 * Real.exp (-s) * V) + 2 * w ^ s + w ^ s * DeltaDec n L kstar B) +
        2 * 1 * Real.exp (-s) * n := by
    rw [Sodd_eq]
    have e : ((2 / V : ℝ) : ℂ) * I1 - 2 * So =
        ((2 / V : ℝ) : ℂ) * (I1 - (((1 + θ * 1 * Real.exp (-s)) * V : ℝ) : ℂ) * So) +
          ((2 * θ * 1 * Real.exp (-s) : ℝ) : ℂ) * So := by
      have hVC : (V : ℂ) ≠ 0 := by exact_mod_cast hV0.ne'
      push_cast; field_simp; ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left hI1' (by positivity)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hth : |2 * θ * 1 * Real.exp (-s)| ≤ 2 * 1 * Real.exp (-s) := by
        rw [show 2 * θ * 1 * Real.exp (-s) = θ * (2 * 1 * Real.exp (-s)) by ring, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * 1 * Real.exp (-s))]
        exact mul_le_of_le_one_left (by positivity) hθ
      exact mul_le_mul hth hSo (norm_nonneg _) (by positivity)
  have hE2 : 2 / V * (n * (1 * Real.exp (-s) * V) + 2 * w ^ s + w ^ s * DeltaDec n L kstar B) +
      2 * 1 * Real.exp (-s) * n + 2 / V * (n * (1 * Real.exp (-s) * V) + 2 * w ^ s +
        w ^ s * (w * DeltaGen n L kstar B B)) ≤ E2 1 s w n L kstar B :=
    le_of_eq (by unfold E2; simp only [V]; ring)
  have hE2pos : 0 ≤ 2 / V * (n * (1 * Real.exp (-s) * V) + 2 * w ^ s +
      w ^ s * (w * DeltaGen n L kstar B B)) := by
    have := DeltaGen_nonneg n L kstar B B
    have : 0 ≤ w := by linarith
    positivity
  have hF_apply := hF (n - 1) (by omega)
  by_cases hS : ∃ q : ℕ, ∃ _ : NeZero q, ∃ χ : DirichletCharacter ℂ q, ∃ β : ℝ,
      IsSiegelZero w q χ β
  · obtain ⟨q, hq0, χ, β, hSz⟩ := hS
    have hβ : β ≤ 1 := hSz.2.2.2.2.1.le
    have h1 := lam_to_tildeC_fourier h5 hL (by omega) hn hK ν δ
      (fun m => LamTildeSiegel w q χ β m)
      (c := 2 * ((Wof w : ℝ) / (Nat.totient (Wof w) : ℝ)))
      (M := M)
      (fun m => norm_LamTildeSiegel_le w q χ hβ m)
      (by unfold LamTildeSiegel; simp)
      (fun θ' => by
        have hs := hF_apply.1 q χ β hSz θ'
        have hcongr : ∑ m ∈ Icc 1 (n - 1), ((Λ m : ℂ) - LamTildeSiegel w q χ β m) * ee (θ' * m) =
            ∑ m ∈ Icc 1 (n - 1), (LamZ m - LamTildeSiegel w q χ β m) * ee (θ' * m) := by
          refine sum_congr rfl fun m hm => ?_
          have hm1 : 1 ≤ m := (mem_Icc.1 hm).1
          simp [LamZ, hm1]
        rw [hcongr]; exact hs)
    rw [hR, D8TheoremRpoly6.SwC_siegel_eq hw2] at h1
    obtain ⟨e, qo, hqe, hqo, hqo3⟩ := D8TheoremRpoly10.siegel_conductor hLP hNR hw2 hSz
    have hqw : (q : ℝ) ≤ w := hSz.2.1
    have hqo_le : (qo : ℝ) ≤ w := by
      have : qo ≤ q := by rw [hqe]; exact Nat.le_mul_of_pos_left _ (by positivity)
      exact le_trans (by exact_mod_cast this) hqw
    have hBq : w ^ s * qo ≤ 2 ^ B :=
      le_trans (mul_le_mul_of_nonneg_left hqo_le (by linarith)) hB
    have hI2 := I2_bound hFL (by norm_num) hw2 hs χ hSz.2.2.1 hqe hqo (by omega) hBq hn (α := α) hβ hα hks
    rw [abs_of_pos hV0] at hI2
    have heB : e ≤ B := by
      have h2e : ((2 ^ e : ℕ) : ℝ) ≤ 2 ^ B := by
        have : 2 ^ e ≤ q := by rw [hqe]; exact Nat.le_mul_of_pos_right _ (by have := hqo.pos; omega)
        calc ((2 ^ e : ℕ) : ℝ) ≤ q := by exact_mod_cast this
          _ ≤ w := hqw
          _ ≤ w ^ s * w := le_mul_of_one_le_left (by linarith) hws1
          _ ≤ 2 ^ B := hB
      push_cast at h2e
      exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h2e
    have hqΔ : (q : ℝ) * DeltaGen n L kstar B e ≤ w * DeltaGen n L kstar B B :=
      mul_le_mul hqw (DeltaGen_mono heB) (DeltaGen_nonneg _ _ _ _ _) (by linarith)
    have hI2' : ‖D8TheoremRpoly6.I2 n w q χ β α‖ ≤ n * (1 * Real.exp (-s) * V) + 2 * w ^ s +
        w ^ s * (w * DeltaGen n L kstar B B) := by
      refine hI2.trans ?_
      have := mul_le_mul_of_nonneg_left hqΔ (by linarith : (0 : ℝ) ≤ w ^ s)
      linarith
    have hsplit : DigitSums.Sn n α - D5EveryGRH.Sodd n α =
        (DigitSums.Sn n α - ((2 / V : ℝ) : ℂ) * (I1 - D8TheoremRpoly6.I2 n w q χ β α)) +
          (((2 / V : ℝ) : ℂ) * I1 - D5EveryGRH.Sodd n α) -
            ((2 / V : ℝ) : ℂ) * D8TheoremRpoly6.I2 n w q χ β α := by ring
    rw [hsplit]
    refine (norm_sub_le _ _).trans ?_
    refine le_trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 hmain)) le_rfl) ?_
    have h2V : (0 : ℝ) < 2 / V := div_pos (by norm_num) hV0
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2V]
    have := mul_le_mul_of_nonneg_left hI2' h2V.le
    linarith
  · have h1 := lam_to_tildeC_fourier h5 hL (by omega) hn hK ν δ
      (fun m => LamTilde0 w m)
      (c := 2 * ((Wof w : ℝ) / (Nat.totient (Wof w) : ℝ)))
      (M := M)
      (fun m => norm_LamTilde0_le w m)
      (by unfold LamTilde0; simp)
      (fun θ' => by
        have hs := hF_apply.2 hS θ'
        have hcongr : ∑ m ∈ Icc 1 (n - 1), ((Λ m : ℂ) - LamTilde0 w m) * ee (θ' * m) =
            ∑ m ∈ Icc 1 (n - 1), (LamZ m - LamTilde0 w m) * ee (θ' * m) := by
          refine sum_congr rfl fun m hm => ?_
          have hm1 : 1 ≤ m := (mem_Icc.1 hm).1
          simp [LamZ, hm1]
        rw [hcongr]; exact hs)
    rw [hR, D8TheoremRpoly6.SwC_none_eq hw2] at h1
    have hsplit : DigitSums.Sn n α - D5EveryGRH.Sodd n α =
        (DigitSums.Sn n α - ((2 / V : ℝ) : ℂ) * I1) +
          (((2 / V : ℝ) : ℂ) * I1 - D5EveryGRH.Sodd n α) := by ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    linarith

/-- Elementary growth inequalities at `ln L ≥ 500`. -/
private lemma exp500_bounds {L : ℕ} (hlog : (500 : ℝ) ≤ Real.log L) :
    (1e200 : ℝ) ≤ L ∧
    (6e10 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 20) ∧
    (4e21 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 10) ∧
    (1.5e16 : ℝ) * Real.log L ^ 2 ≤ (L : ℝ) ^ ((1 : ℝ) / 10) ∧
    (1e5 : ℝ) * Real.log L ≤ (L : ℝ) ^ ((1 : ℝ) / 20) := by
  set t := Real.log L with ht_def
  have hL_pos : (0 : ℝ) < L := by
    by_contra h
    have hle : (L : ℝ) ≤ 0 := le_of_not_gt h
    have hL0 : L = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg L)
    subst hL0; simp [t] at hlog; linarith
  have he : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hL_eq : (L : ℝ) = Real.exp t := (Real.exp_log hL_pos).symm
  have hexp25 : (6e10 : ℝ) ≤ Real.exp 25 := by
    have h1 : (2.71 : ℝ) ^ 25 ≤ Real.exp 25 := by
      rw [show (25 : ℝ) = ((25 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by norm_num) he 25
    have h2 : (6e10 : ℝ) ≤ (2.71 : ℝ) ^ 25 := by norm_num
    linarith
  have hexp50 : (4e21 : ℝ) ≤ Real.exp 50 := by
    have h2 : (2.71 : ℝ) ^ 50 ≤ Real.exp 50 := by
      rw [show (50 : ℝ) = ((50 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by norm_num) he 50
    have h3 : (4e21 : ℝ) ≤ (2.71 : ℝ) ^ 50 := by norm_num
    linarith
  have hL200 : (1e200 : ℝ) ≤ L := by
    rw [hL_eq]
    have h1 : Real.exp 500 ≤ Real.exp t := Real.exp_le_exp.mpr hlog
    have h2 : Real.exp 500 = (Real.exp 50) ^ 10 := by
      rw [← Real.exp_natCast_mul]; norm_num
    have h3 : (4e21 : ℝ) ^ 10 ≤ (Real.exp 50) ^ 10 := pow_le_pow_left₀ (by norm_num) hexp50 10
    have h4 : (1e200 : ℝ) ≤ (4e21 : ℝ) ^ 10 := by norm_num
    linarith
  have hr20 : (L : ℝ) ^ ((1 : ℝ) / 20) = Real.exp 25 * Real.exp ((t - 500) / 20) := by
    rw [Real.rpow_def_of_pos hL_pos, ← Real.exp_add]; congr 1; ring
  have hr10 : (L : ℝ) ^ ((1 : ℝ) / 10) = Real.exp 50 * Real.exp ((t - 500) / 10) := by
    rw [Real.rpow_def_of_pos hL_pos, ← Real.exp_add]; congr 1; ring
  have hexp_ge1_20 : 1 ≤ Real.exp ((t - 500) / 20) := Real.one_le_exp (by linarith)
  have hexp_ge1_10 : 1 ≤ Real.exp ((t - 500) / 10) := Real.one_le_exp (by linarith)
  have h20 : (6e10 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 20) := by
    rw [hr20]; nlinarith [Real.exp_pos 25]
  have h10 : (4e21 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 10) := by
    rw [hr10]; nlinarith [Real.exp_pos 50]
  have ht_exp : t ≤ 500 * Real.exp ((t - 500) / 500) := by
    have h1 : 1 + (t - 500) / 500 ≤ Real.exp ((t - 500) / 500) := by
      linarith [Real.add_one_le_exp ((t - 500) / 500)]
    have h2 : t = 500 * (1 + (t - 500) / 500) := by ring
    nlinarith
  have ht2_exp : t ^ 2 ≤ 2.5e5 * Real.exp ((t - 500) / 250) := by
    have h1 := pow_le_pow_left₀ (by linarith) ht_exp 2
    rw [mul_pow, ← Real.exp_natCast_mul] at h1
    have h2 : ((2 : ℕ) : ℝ) * ((t - 500) / 500) = (t - 500) / 250 := by norm_num; ring
    rw [h2] at h1
    linarith [show (500 : ℝ) ^ 2 = 2.5e5 by norm_num]
  have hmono10 : Real.exp ((t - 500) / 250) ≤ Real.exp ((t - 500) / 10) :=
    Real.exp_le_exp.mpr (by linarith)
  have hmono20 : Real.exp ((t - 500) / 500) ≤ Real.exp ((t - 500) / 20) :=
    Real.exp_le_exp.mpr (by linarith)
  have ht2_10 : (1.5e16 : ℝ) * t ^ 2 ≤ (L : ℝ) ^ ((1 : ℝ) / 10) := by
    rw [hr10]
    have h1 : (1.5e16 : ℝ) * t ^ 2 ≤ (1.5e16 * 2.5e5) * Real.exp ((t - 500) / 250) := by linarith
    have h2 : (1.5e16 * 2.5e5 : ℝ) ≤ Real.exp 50 := by linarith [show (1.5e16 * 2.5e5 : ℝ) = 3.75e21 by norm_num]
    have h3 : (1.5e16 * 2.5e5 : ℝ) * Real.exp ((t - 500) / 250) ≤
        Real.exp 50 * Real.exp ((t - 500) / 10) :=
      mul_le_mul h2 hmono10 (Real.exp_pos _).le (Real.exp_pos _).le
    linarith
  have ht_20 : (1e5 : ℝ) * t ≤ (L : ℝ) ^ ((1 : ℝ) / 20) := by
    rw [hr20]
    have h1 : (1e5 : ℝ) * t ≤ (1e5 * 500) * Real.exp ((t - 500) / 500) := by linarith
    have h2 : (1e5 * 500 : ℝ) ≤ Real.exp 25 := by linarith [show (1e5 * 500 : ℝ) = 5e7 by norm_num]
    have h3 : (1e5 * 500 : ℝ) * Real.exp ((t - 500) / 500) ≤
        Real.exp 25 * Real.exp ((t - 500) / 20) :=
      mul_le_mul h2 hmono20 (Real.exp_pos _).le (Real.exp_pos _).le
    linarith
  exact ⟨hL200, h20, h10, ht2_10, ht_20⟩

/-- Large-frequency bound on `Sodd` via `D5EveryGRH2.norm_Sodd_middle` at `η = √((2^{36}·13 ln L + r)/L)`. -/
private lemma norm_Sodd_large_f26v2 {L n : ℕ} (hlog : (500 : ℝ) ≤ Real.log L)
    (hn : InRange n L) {η : ℝ} (hη0 : 0 ≤ η) (hη_le : η ≤ 1 / 50)
    (hη_ge : (2 : ℝ) ^ 36 * 13 * Real.log L ≤ η ^ 2 * L)
    (α : ℝ) (hα : η ≤ dnorm (2 * α)) :
    ‖D5EveryGRH.Sodd n α‖ ≤ 2 ^ L * (L : ℝ) ^ (-2 : ℝ) + 2 := by
  obtain ⟨hL200, -, -, -, -⟩ := exp500_bounds hlog
  have hL4 : 4 ≤ L := by
    have : (4 : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have hLpos : (0 : ℝ) < L := by linarith
  have hsz := D8TheoremRpoly.size_eq_of_inRange hn (by omega)
  set η' := η / 2
  have hη'0 : 0 ≤ η' := by positivity
  have hη'2 : 2 * η' ≤ dnorm (2 * α) := by simp only [η']; linarith
  obtain ⟨hb1, hb2⟩ := D8TheoremRpoly2.abs_rep_bounds hη'2
  have hpi : π < 3.15 := Real.pi_lt_d2
  have hpi0 : 0 < π := Real.pi_pos
  have hpi3 : 3 < π := Real.pi_gt_three
  have hM := D5EveryGRH2.norm_Sodd_middle (n := n) (by omega) hη'0 (by simp only [η']; nlinarith) hb1 hb2
  rw [D8TheoremRpoly2.Sodd_sub_int, hsz] at hM
  refine hM.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl)
  set x : ℝ := π ^ 2 * η' ^ 2 / 2
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    have : η' ^ 2 ≤ 1 / 10000 := by simp only [η']; nlinarith
    have : π ^ 2 ≤ 10 := by nlinarith
    simp only [x]; nlinarith
  set k := (L - 1) / 2
  have hk : (L : ℝ) / 4 ≤ k := by
    have : L ≤ 2 * k + 2 := by omega
    have : (L : ℝ) ≤ 2 * k + 2 := by exact_mod_cast this
    linarith
  have hpow : (1 - x) ^ k ≤ Real.exp (-(x * k)) := by
    calc (1 - x) ^ k ≤ Real.exp (-x) ^ k :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-x)]) k
      _ = Real.exp (-((k : ℝ) * x)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
      _ = Real.exp (-(x * k)) := by congr 1; ring
  have hxk : 2 * Real.log L ≤ x * k := by
    have hx_ge : η ^ 2 ≤ x := by
      simp only [x, η']
      have : (9 : ℝ) ≤ π ^ 2 := by nlinarith
      nlinarith
    have h1 : (1 : ℝ) * (η ^ 2 * L) / 4 ≤ x * k := by
      have ha : η ^ 2 * ((L : ℝ) / 4) ≤ x * k := mul_le_mul hx_ge hk (by positivity) (by positivity)
      linarith
    have h2 : 2 * Real.log L ≤ (2 : ℝ) ^ 36 * 13 * Real.log L / 4 := by
      have : 0 ≤ Real.log L := by linarith
      nlinarith
    linarith
  calc (1 - x) ^ k ≤ Real.exp (-(x * k)) := hpow
    _ ≤ Real.exp (-(2 * Real.log L)) := Real.exp_le_exp.mpr (by linarith)
    _ = (L : ℝ) ^ (-2 : ℝ) := by rw [Real.rpow_def_of_pos hLpos]; congr 1; ring

set_option maxHeartbeats 600000 in
/-- Helper isolating the `E2` piece (`D8TheoremRpoly12.pieceE2`) at `ln L ≥ 500`, `A = 1`, `κ = 1/20`. -/
private lemma pieceC_500 {L n B : ℕ} {w : ℝ} (hlog : (500 : ℝ) ≤ Real.log L)
    (hn : InRange n L) (hT : (D8Coverage.Ttot n L : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 20))
    (hw14 : 14 ≤ w) (hlogw_le : Real.log w ≤ (L : ℝ) ^ ((1 : ℝ) / 10))
    (hV_pos : 0 < D8TheoremRpoly.Vodd w) (hR_le : 2 / D8TheoremRpoly.Vodd w ≤ 2 * (L : ℝ))
    (hB_eq : B = ⌈(((1 + 2) * Real.log L + 10) + 1) * Real.log w / Real.log 2⌉₊ + 1) :
    E2 1 ((1 + 2) * Real.log L + 10) w n L (L / 2) B ≤ 3 * (2 ^ L * (L : ℝ) ^ (-2 : ℝ)) := by
  obtain ⟨hL200, hL20, hL10, _, ht_20⟩ := exp500_bounds hlog
  set t := Real.log L with ht_def
  set s : ℝ := (1 + 2) * t + 10
  set kstar : ℕ := L / 2
  have hL_pos : (0 : ℝ) < L := by linarith
  have hL_nat : 1000 ≤ L := by exact_mod_cast (show (1000 : ℝ) ≤ L by linarith)
  have h2ks : 2 * kstar ≤ L := by omega
  have hlogw_nn : 0 ≤ Real.log w := Real.log_nonneg (by linarith)
  have hB_le : (B : ℝ) ≤ 6 * s * (L : ℝ) ^ ((1 : ℝ) / 10) := by
    have hl2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ (s + 1) * Real.log w / Real.log 2 by positivity)
    have h1 : (s + 1) * Real.log w / Real.log 2 ≤ 2 * (s + 1) * (L : ℝ) ^ ((1 : ℝ) / 10) := by
      rw [div_le_iff₀ (by linarith)]
      have hnn : 0 ≤ (s + 1) * (L : ℝ) ^ ((1 : ℝ) / 10) := by positivity
      have hprod : (s + 1) * Real.log w ≤ (s + 1) * (L : ℝ) ^ ((1 : ℝ) / 10) :=
        mul_le_mul_of_nonneg_left hlogw_le (by linarith)
      nlinarith
    have hBcast : (B : ℝ) = (⌈(s + 1) * Real.log w / Real.log 2⌉₊ : ℝ) + 1 := by
      rw [hB_eq]; push_cast; rfl
    have h3 : 2 * (s + 1) + 2 ≤ 6 * s := by linarith
    have h4 : (2 * (s + 1) + 2) * (L : ℝ) ^ ((1 : ℝ) / 10) ≤ 6 * s * (L : ℝ) ^ ((1 : ℝ) / 10) :=
      mul_le_mul_of_nonneg_right h3 (by linarith)
    linarith
  have hs_le : s ≤ 4 * t := by linarith
  have hB_small : (B : ℝ) ≤ 24 * t * (L : ℝ) ^ ((1 : ℝ) / 10) := by
    have : 6 * s * (L : ℝ) ^ ((1 : ℝ) / 10) ≤ 6 * (4 * t) * (L : ℝ) ^ ((1 : ℝ) / 10) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hL_pos.le _)
    linarith
  have hB_L20 : 24 * t * (L : ℝ) ^ ((1 : ℝ) / 10) ≤ (L : ℝ) ^ ((1 : ℝ) / 5) := by
    have hsq : (L : ℝ) ^ ((1 : ℝ) / 10) * (L : ℝ) ^ ((1 : ℝ) / 10) = (L : ℝ) ^ ((1 : ℝ) / 5) := by
      rw [← Real.rpow_add hL_pos]; norm_num
    have h1 : 24 * t ≤ (L : ℝ) ^ ((1 : ℝ) / 10) := by
      have : 24 * t ≤ (L : ℝ) ^ ((1 : ℝ) / 20) := by linarith
      have : (L : ℝ) ^ ((1 : ℝ) / 20) ≤ (L : ℝ) ^ ((1 : ℝ) / 10) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      linarith
    nlinarith [Real.rpow_nonneg hL_pos.le ((1 : ℝ) / 10)]
  have hB_le_L5 : (B : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 5) := le_trans hB_small hB_L20
  have hB_pos : 0 < B := by omega
  have hEb : (L : ℝ) ^ ((3 : ℝ) / 4) ≤ (((kstar - 1 - B) / B - D8TheoremRpoly7.Tb n L : ℕ) : ℝ) := by
    have h1 : (kstar : ℝ) ≥ (L : ℝ) / 2 - 1 := by
      have : L ≤ 2 * kstar + 1 := by omega
      have : (L : ℝ) ≤ 2 * (kstar : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hdiv : ((kstar - 1 - B : ℕ) : ℝ) / (B : ℝ) - 1 ≤ (((kstar - 1 - B) / B : ℕ) : ℝ) :=
      D8TheoremRpoly13.nat_div_ge (kstar - 1 - B) B hB_pos
    have hsub1 : (kstar : ℝ) - 1 - (B : ℝ) ≤ ((kstar - 1 - B : ℕ) : ℝ) := by
      have hsub1a := D8TheoremRpoly13.nat_sub_ge (kstar - 1) B
      have hsub1b := D8TheoremRpoly13.nat_sub_ge kstar 1
      push_cast at hsub1b
      linarith
    have hTb : (D8TheoremRpoly7.Tb n L : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 20) + 1 := by
      have := D8TheoremRpoly13.Tb_le_Ttot n L
      have : (D8TheoremRpoly7.Tb n L : ℝ) ≤ (D8Coverage.Ttot n L : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hsub2 : (((kstar - 1 - B) / B : ℕ) : ℝ) - (D8TheoremRpoly7.Tb n L : ℝ) ≤
        (((kstar - 1 - B) / B - D8TheoremRpoly7.Tb n L : ℕ) : ℝ) :=
      D8TheoremRpoly13.nat_sub_ge _ _
    have hL45 : (L : ℝ) / (4 * (B : ℝ)) ≤ ((kstar - 1 - B : ℕ) : ℝ) / (B : ℝ) := by
      rw [show (L : ℝ) / (4 * (B : ℝ)) = ((L : ℝ) / 4) / (B : ℝ) by ring,
        div_le_div_iff_of_pos_right (by exact_mod_cast hB_pos : (0 : ℝ) < B)]
      have : (L : ℝ) ^ ((1 : ℝ) / 5) ≤ (L : ℝ) / 8 := by
        have hpow : (L : ℝ) ^ ((1 : ℝ) / 5) * (L : ℝ) ^ ((4 : ℝ) / 5) = (L : ℝ) := by
          rw [← Real.rpow_add hL_pos]; norm_num
        have h8 : (8 : ℝ) ≤ (L : ℝ) ^ ((4 : ℝ) / 5) := by
          have : (L : ℝ) ^ ((1 : ℝ) / 10) ≤ (L : ℝ) ^ ((4 : ℝ) / 5) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          linarith
        nlinarith [Real.rpow_pos_of_pos hL_pos ((1 : ℝ) / 5)]
      linarith
    have hL45_ge : (L : ℝ) ^ ((4 : ℝ) / 5) / 4 ≤ (L : ℝ) / (4 * (B : ℝ)) := by
      have hpow : (L : ℝ) ^ ((4 : ℝ) / 5) * (L : ℝ) ^ ((1 : ℝ) / 5) = (L : ℝ) := by
        rw [← Real.rpow_add hL_pos]; norm_num
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [Real.rpow_pos_of_pos hL_pos ((4 : ℝ) / 5)]
    have hgap : (L : ℝ) ^ ((3 : ℝ) / 4) + (L : ℝ) ^ ((1 : ℝ) / 20) + 2 ≤ (L : ℝ) ^ ((4 : ℝ) / 5) / 4 := by
      have hpow1 : (L : ℝ) ^ ((3 : ℝ) / 4) * (L : ℝ) ^ ((1 : ℝ) / 20) = (L : ℝ) ^ ((4 : ℝ) / 5) := by
        rw [← Real.rpow_add hL_pos]; norm_num
      have h34_ge : (L : ℝ) ^ ((1 : ℝ) / 20) + 2 ≤ (L : ℝ) ^ ((3 : ℝ) / 4) := by
        have hpow2 : (L : ℝ) ^ ((1 : ℝ) / 20) * (L : ℝ) ^ ((7 : ℝ) / 10) = (L : ℝ) ^ ((3 : ℝ) / 4) := by
          rw [← Real.rpow_add hL_pos]; norm_num
        have h710 : (2 : ℝ) ≤ (L : ℝ) ^ ((7 : ℝ) / 10) := by
          have : (L : ℝ) ^ ((1 : ℝ) / 10) ≤ (L : ℝ) ^ ((7 : ℝ) / 10) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          linarith
        nlinarith [Real.rpow_pos_of_pos hL_pos ((1 : ℝ) / 20)]
      nlinarith [Real.rpow_pos_of_pos hL_pos ((3 : ℝ) / 4)]
    linarith
  have h5a : Real.log 12 + (1 + 2) * Real.log L + (s + 1) * Real.log w ≤ (L : ℝ) / 2 * Real.log 2 := by
    rw [← ht_def]
    have hl12 : Real.log 12 ≤ 12 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12)]
    have hl2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h1 : (s + 1) * Real.log w ≤ (L : ℝ) ^ ((1 : ℝ) / 5) := by
      have : (s + 1) ≤ 24 * t := by linarith
      have h2 := mul_le_mul this hlogw_le hlogw_nn (by positivity)
      linarith
    have h2 : (L : ℝ) ^ ((1 : ℝ) / 5) ≤ (L : ℝ) / 10 := by
      have hpow : (L : ℝ) ^ ((1 : ℝ) / 5) * (L : ℝ) ^ ((4 : ℝ) / 5) = (L : ℝ) := by
        rw [← Real.rpow_add hL_pos]; norm_num
      have h10' : (10 : ℝ) ≤ (L : ℝ) ^ ((4 : ℝ) / 5) := by
        have : (L : ℝ) ^ ((1 : ℝ) / 10) ≤ (L : ℝ) ^ ((4 : ℝ) / 5) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        linarith
      nlinarith [Real.rpow_pos_of_pos hL_pos ((1 : ℝ) / 5)]
    have htL : t ≤ (L : ℝ) / 1000 := by
      have : (1e5 : ℝ) * t ≤ (L : ℝ) := by
        calc (1e5 : ℝ) * t ≤ (L : ℝ) ^ ((1 : ℝ) / 20) := ht_20
          _ ≤ (L : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = L := Real.rpow_one _
      linarith
    nlinarith
  have h5b : Real.log 8 + (1 + 3) * Real.log L + (s + 1) * Real.log w +
      (D8TheoremRpoly7.Tb n L : ℝ) * Real.log 2 - 0.18 * (L : ℝ) ^ ((3 : ℝ) / 4) ≤ 0 := by
    rw [← ht_def]
    have hl8 : Real.log 8 ≤ 8 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)]
    have hl2 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
    have h1 : (s + 1) * Real.log w ≤ (L : ℝ) ^ ((1 : ℝ) / 5) := by
      have : (s + 1) ≤ 24 * t := by linarith
      have h2 := mul_le_mul this hlogw_le hlogw_nn (by positivity)
      linarith
    have hTb : (D8TheoremRpoly7.Tb n L : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 20) + 1 := by
      have := D8TheoremRpoly13.Tb_le_Ttot n L
      have : (D8TheoremRpoly7.Tb n L : ℝ) ≤ (D8Coverage.Ttot n L : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hL5_le : (L : ℝ) ^ ((1 : ℝ) / 5) ≤ 0.01 * (L : ℝ) ^ ((3 : ℝ) / 4) := by
      have hpow : (L : ℝ) ^ ((1 : ℝ) / 5) * (L : ℝ) ^ ((11 : ℝ) / 20) = (L : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_add hL_pos]; norm_num
      have h100 : (100 : ℝ) ≤ (L : ℝ) ^ ((11 : ℝ) / 20) := by
        have : (L : ℝ) ^ ((1 : ℝ) / 10) ≤ (L : ℝ) ^ ((11 : ℝ) / 20) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        linarith
      nlinarith [Real.rpow_pos_of_pos hL_pos ((1 : ℝ) / 5)]
    have hL20_le : (L : ℝ) ^ ((1 : ℝ) / 20) ≤ (L : ℝ) ^ ((1 : ℝ) / 5) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    nlinarith
  have h := D8TheoremRpoly12.pieceE2 (A := 1) (C₇ := 1) (s := s) (w := w)
    (n := n) (L := L) (kstar := kstar) (B := B)
    (by norm_num) (by omega) hn.2 (by norm_num) (by linarith) rfl hV_pos hR_le (by linarith)
    h2ks hEb h5a h5b
  rw [show (-(1 : ℝ) - 1) = -2 by norm_num] at h
  exact h

set_option maxHeartbeats 1600000 in
/-- **Proposition `prop:f26v2-locked` (pointwise uniform bound)**:
for every `L ≥ ⌈exp(500)⌉`, every `n ∈ [2^{L-1}, 2^L)` with `T(n) ≤ L^{1/20}`, and every `α ∈ ℝ`:
`‖S_n(α) - M(α)‖ ≤ 10 · 2^L · L^{-2}`. -/
theorem prop_f26v2_locked_pointwise
    (hF : FourierApprox1e12)
    (hFL : FLK 1)
    (h5 : D1Main.P5)
    (hLP : D8TheoremRpoly10.LandauPageComplex)
    (hNR : D8TheoremRpoly3.NoRealZeroSmallConductor)
    (hMert : MertensExplicit14)
    {L : ℕ} (hL : ⌈Real.exp (500 : ℝ)⌉₊ ≤ L)
    {n : ℕ} (hn : InRange n L)
    (hT : (D8Coverage.Ttot n L : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 20))
    (α : ℝ) :
    ‖D8Coverage.Sn n α - D5EveryGRH.Sodd n α‖ ≤ 10 * (2 : ℝ) ^ L * (L : ℝ) ^ (-2 : ℝ) := by
  have hL_ge : Real.exp 500 ≤ (L : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hL)
  have hlog : (500 : ℝ) ≤ Real.log L := by
    have h1 := Real.log_le_log (Real.exp_pos 500) hL_ge
    rwa [Real.log_exp] at h1
  obtain ⟨hL200, hL20, hL10, ht2_10, ht_20⟩ := exp500_bounds hlog
  set t := Real.log L with ht_def
  have hL_pos : (0 : ℝ) < L := by linarith
  have hL_nat : 1000 ≤ L := by
    have : (1000 : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have hn4 : 4 ≤ n := by
    have : 2 ^ 3 ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := hn.1; omega
  set r : ℕ := D8Coverage.Ttot n L + 1 with hr_def
  have hr_le : (r : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 20) + 1 := by
    simp only [r, Nat.cast_add, Nat.cast_one]; linarith
  set η : ℝ := Real.sqrt (((2 : ℝ) ^ 36 * 13 * t + (r : ℝ)) / (L : ℝ)) with hη_def
  have hη0 : 0 ≤ η := Real.sqrt_nonneg _
  have hη_sq : η ^ 2 = ((2 : ℝ) ^ 36 * 13 * t + (r : ℝ)) / (L : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hη_sq_L : η ^ 2 * (L : ℝ) = (2 : ℝ) ^ 36 * 13 * t + (r : ℝ) := by
    rw [hη_sq, div_mul_cancel₀ _ hL_pos.ne']
  have hη_le_50 : η ≤ 1 / 50 := by
    have hnum_le : (2 : ℝ) ^ 36 * 13 * t + (r : ℝ) ≤ (L : ℝ) / 2500 := by
      have h1 : (2 : ℝ) ^ 36 * 13 * t ≤ (L : ℝ) ^ ((1 : ℝ) / 10) := by
        have ht1 : (1 : ℝ) ≤ t := by linarith
        have : (2 : ℝ) ^ 36 * 13 * t ≤ (1.5e16 : ℝ) * t ^ 2 := by nlinarith
        linarith
      have h2 : (r : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 10) := by
        have hsq : (L : ℝ) ^ ((1 : ℝ) / 20) * (L : ℝ) ^ ((1 : ℝ) / 20) = (L : ℝ) ^ ((1 : ℝ) / 10) := by
          rw [← Real.rpow_add hL_pos]; norm_num
        nlinarith
      have h3 : (L : ℝ) ^ ((1 : ℝ) / 10) ≤ (L : ℝ) / 5000 := by
        have hpow : (L : ℝ) ^ ((1 : ℝ) / 10) * (L : ℝ) ^ ((9 : ℝ) / 10) = (L : ℝ) := by
          rw [← Real.rpow_add hL_pos]; norm_num
        have h9 : (5000 : ℝ) ≤ (L : ℝ) ^ ((9 : ℝ) / 10) := by
          have : (L : ℝ) ^ ((1 : ℝ) / 10) ≤ (L : ℝ) ^ ((9 : ℝ) / 10) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          linarith
        nlinarith [Real.rpow_pos_of_pos hL_pos ((1 : ℝ) / 10)]
      linarith
    have hsq : η ^ 2 ≤ (1 / 50 : ℝ) ^ 2 := by
      rw [hη_sq, div_le_iff₀ hL_pos]; linarith
    nlinarith
  -- Split on `η ≤ dnorm (2 * α)` vs `dnorm (2 * α) < η`
  by_cases hbig : η ≤ dnorm (2 * α)
  · -- Large frequencies: `‖Sn‖ ≤ 4 · 2^L · L^{-3}`, `‖Sodd‖ ≤ 2^L · L^{-2} + 2`
    have hsmall_L : 2 * ((1 : ℝ) + 12) * t / L ≤ Real.log 2 := by
      rw [div_le_iff₀ hL_pos]
      have hl2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h2 : (L : ℝ) ^ ((1 : ℝ) / 20) ≤ (L : ℝ) := by
        calc (L : ℝ) ^ ((1 : ℝ) / 20) ≤ (L : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = L := Real.rpow_one _
      have h4 : (1e5 : ℝ) * t ≤ L := le_trans ht_20 h2
      nlinarith
    have hSn_eq : D8Coverage.Sn n α = D8Interfaces.sumN ((n : ℝ) - 1) α 0 n L := by
      unfold D8Coverage.Sn D8Interfaces.sumN D8Interfaces.fNQ D8Interfaces.sQ
      have hfl : ⌊(n : ℝ) - 1⌋₊ = n - 1 := by
        rw [show (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega)]; norm_num,
          Nat.floor_natCast]
      rw [hfl]
      rw [show Ico 1 n = Icc 1 (n - 1) by ext u; simp only [mem_Ico, mem_Icc]; omega]
      refine sum_congr rfl fun u hu => ?_
      have hu' : 1 ≤ u ∧ u ≤ n - 1 := mem_Icc.1 hu
      have hsub : ((n : ℤ) - (u : ℤ)) = ((n - u : ℕ) : ℤ) := by omega
      have hmod : (((n - u : ℕ) : ℤ) % (2 ^ L : ℤ)).toNat = n - u := by
        have hlt : (n - u : ℕ) < 2 ^ L := by have := hn.2; omega
        rw [show (2 ^ L : ℤ) = ((2 ^ L : ℕ) : ℤ) by push_cast; rfl,
          ← Int.natCast_emod, Nat.mod_eq_of_lt hlt, Int.toNat_natCast]
      rw [hsub, hmod]
      simp [D8Interfaces.e]
    have hSn : ‖D8Coverage.Sn n α‖ ≤ 4 * (2 : ℝ) ^ L * (L : ℝ) ^ (-2 : ℝ) := by
      rw [hSn_eq]
      have h2_le : (2 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
        linarith
      have hN_apply := D8TheoremNI.thmNWith ((n : ℝ) - 1) h2_le α 0 L n (by omega) hn.2
      have hlog_ge : (L : ℝ) - 2 ≤ Real.logb 2 ((n : ℝ) - 1) := by
        have hpow : (2 : ℝ) ^ (L - 2) ≤ (n : ℝ) - 1 := by
          have h1 : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) := by rw [← pow_succ']; congr 1; omega
          have h2 : 1 ≤ 2 ^ (L - 2) := Nat.one_le_pow _ _ (by norm_num)
          have h3 : 2 ^ (L - 2) + 1 ≤ n := by linarith [hn.1]
          have : ((2 ^ (L - 2) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h3
          push_cast at this; linarith
        rw [show Real.logb 2 ((n : ℝ) - 1) = Real.log ((n : ℝ) - 1) / Real.log 2 from rfl,
          le_div_iff₀ (Real.log_pos (by norm_num))]
        have hl := Real.log_le_log (by positivity) hpow
        rw [Real.log_pow] at hl
        have hsub : ((L - 2 : ℕ) : ℝ) = (L : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
        rw [hsub] at hl; linarith
      have hlog_le : Real.logb 2 ((n : ℝ) - 1) ≤ (L : ℝ) := by
        have hlt : (n : ℝ) - 1 ≤ (2 : ℝ) ^ L := by
          have : (n : ℝ) < (2 : ℝ) ^ L := by exact_mod_cast hn.2
          linarith
        rw [show Real.logb 2 ((n : ℝ) - 1) = Real.log ((n : ℝ) - 1) / Real.log 2 from rfl,
          div_le_iff₀ (Real.log_pos (by norm_num))]
        have hl := Real.log_le_log (by linarith) hlt
        rw [Real.log_pow] at hl; linarith
      have hlog_nn : 0 ≤ Real.logb 2 ((n : ℝ) - 1) := by linarith
      have hn_le : (n : ℝ) - 1 ≤ (2 : ℝ) ^ L := by
        have : (n : ℝ) < (2 : ℝ) ^ L := by exact_mod_cast hn.2
        linarith
      have hexp_le : Real.exp (-(2 : ℝ)⁻¹ ^ 36 * D8Interfaces.distInt (2 * α) ^ 2 * Real.logb 2 ((n : ℝ) - 1)) ≤
          2 * (L : ℝ) ^ (-(13 : ℝ)) := by
        have hα_ge : η ≤ D8Interfaces.distInt (2 * α) := hbig
        have hd2 : η ^ 2 ≤ D8Interfaces.distInt (2 * α) ^ 2 := by nlinarith
        have hfactor : 13 * t ≤ (2 : ℝ)⁻¹ ^ 36 * η ^ 2 * L := by
          have h236 : (2 : ℝ)⁻¹ ^ 36 * (2 : ℝ) ^ 36 = 1 := by norm_num
          have hr0 : (0 : ℝ) ≤ (r : ℝ) := by positivity
          nlinarith [hη_sq_L, show (0 : ℝ) < (2 : ℝ)⁻¹ ^ 36 by positivity]
        have h1 : 13 * t * (1 - 2 / (L : ℝ)) ≤
            (2 : ℝ)⁻¹ ^ 36 * D8Interfaces.distInt (2 * α) ^ 2 * Real.logb 2 ((n : ℝ) - 1) := by
          have hrew : 13 * t * (1 - 2 / (L : ℝ)) = (13 * t / L) * ((L : ℝ) - 2) := by
            field_simp [hL_pos.ne']
          have hdiv : 13 * t / L ≤ (2 : ℝ)⁻¹ ^ 36 * η ^ 2 := by
            rw [div_le_iff₀ hL_pos]; linarith
          have hL2_nn : 0 ≤ (L : ℝ) - 2 := by linarith
          have hstep1 : (2 : ℝ)⁻¹ ^ 36 * η ^ 2 * ((L : ℝ) - 2) ≤
              (2 : ℝ)⁻¹ ^ 36 * D8Interfaces.distInt (2 * α) ^ 2 * ((L : ℝ) - 2) := by gcongr
          have hstep2 : (2 : ℝ)⁻¹ ^ 36 * D8Interfaces.distInt (2 * α) ^ 2 * ((L : ℝ) - 2) ≤
              (2 : ℝ)⁻¹ ^ 36 * D8Interfaces.distInt (2 * α) ^ 2 * Real.logb 2 ((n : ℝ) - 1) := by gcongr
          calc 13 * t * (1 - 2 / (L : ℝ))
              = (13 * t / L) * ((L : ℝ) - 2) := hrew
            _ ≤ ((2 : ℝ)⁻¹ ^ 36 * η ^ 2) * ((L : ℝ) - 2) := mul_le_mul_of_nonneg_right hdiv hL2_nn
            _ ≤ (2 : ℝ)⁻¹ ^ 36 * D8Interfaces.distInt (2 * α) ^ 2 * Real.logb 2 ((n : ℝ) - 1) := le_trans hstep1 hstep2
        have h2 : -(2 : ℝ)⁻¹ ^ 36 * D8Interfaces.distInt (2 * α) ^ 2 * Real.logb 2 ((n : ℝ) - 1) ≤
            Real.log 2 - 13 * t := by
          have hsplit : 13 * t * (1 - 2 / (L : ℝ)) = 13 * t - 2 * 13 * t / L := by ring
          linarith
        calc Real.exp (-(2 : ℝ)⁻¹ ^ 36 * D8Interfaces.distInt (2 * α) ^ 2 * Real.logb 2 ((n : ℝ) - 1))
            ≤ Real.exp (Real.log 2 - 13 * t) := Real.exp_le_exp.2 h2
          _ = Real.exp (Real.log 2) * Real.exp (-(13 : ℝ) * t) := by rw [sub_eq_add_neg, Real.exp_add]; ring_nf
          _ = 2 * (L : ℝ) ^ (-(13 : ℝ)) := by
              rw [Real.exp_log (by norm_num), Real.rpow_def_of_pos hL_pos, ht_def]; ring_nf
      have hL10_le : Real.logb 2 ((n : ℝ) - 1) ^ 10 ≤ (L : ℝ) ^ 10 :=
        pow_le_pow_left₀ hlog_nn hlog_le 10
      have hrpow_combine : (L : ℝ) ^ 10 * (L : ℝ) ^ (-(13 : ℝ)) = (L : ℝ) ^ (-3 : ℝ) := by
        rw [← Real.rpow_natCast (L : ℝ) 10, ← Real.rpow_add hL_pos]; congr 1; norm_num
      have h14136 : 14136 * (L : ℝ) ^ (-3 : ℝ) ≤ 4 * (L : ℝ) ^ (-2 : ℝ) := by
        have hsplit : (L : ℝ) ^ (-3 : ℝ) = (L : ℝ) ^ (-2 : ℝ) * (L : ℝ) ^ (-1 : ℝ) := by
          rw [← Real.rpow_add hL_pos]; congr 1; norm_num
        rw [hsplit, Real.rpow_neg_one]
        have hinv : 14136 * (L : ℝ)⁻¹ ≤ 4 := by
          rw [mul_comm, inv_mul_le_iff₀ hL_pos]; linarith
        have hnn : 0 ≤ (L : ℝ) ^ (-2 : ℝ) := by positivity
        calc 14136 * ((L : ℝ) ^ (-2 : ℝ) * (L : ℝ)⁻¹)
            = (14136 * (L : ℝ)⁻¹) * (L : ℝ) ^ (-2 : ℝ) := by ring
          _ ≤ 4 * (L : ℝ) ^ (-2 : ℝ) := mul_le_mul_of_nonneg_right hinv hnn
      calc ‖D8Interfaces.sumN ((n : ℝ) - 1) α 0 n L‖
          ≤ 7068 * ((n : ℝ) - 1) * Real.logb 2 ((n : ℝ) - 1) ^ 10 *
              Real.exp (-(2 : ℝ)⁻¹ ^ 36 * D8Interfaces.distInt (2 * α) ^ 2 * Real.logb 2 ((n : ℝ) - 1)) := hN_apply
        _ ≤ 7068 * (2 : ℝ) ^ L * (L : ℝ) ^ 10 * (2 * (L : ℝ) ^ (-(13 : ℝ))) := by
            have hstep1 : 7068 * ((n : ℝ) - 1) * Real.logb 2 ((n : ℝ) - 1) ^ 10 ≤ 7068 * (2 : ℝ) ^ L * (L : ℝ) ^ 10 := by
              gcongr
            exact mul_le_mul hstep1 hexp_le (Real.exp_pos _).le (by positivity)
        _ = (2 : ℝ) ^ L * (14136 * ((L : ℝ) ^ 10 * (L : ℝ) ^ (-(13 : ℝ)))) := by ring
        _ = (2 : ℝ) ^ L * (14136 * (L : ℝ) ^ (-3 : ℝ)) := by rw [hrpow_combine]
        _ ≤ (2 : ℝ) ^ L * (4 * (L : ℝ) ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_left h14136 (by positivity)
        _ = 4 * (2 : ℝ) ^ L * (L : ℝ) ^ (-2 : ℝ) := by ring
    have hSodd := norm_Sodd_large_f26v2 hlog hn hη0 hη_le_50
      (by rw [hη_sq_L]; linarith [show (0 : ℝ) ≤ (r : ℝ) by positivity]) α hbig
    have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ L * (L : ℝ) ^ (-2 : ℝ) := by
      have hL2 : (L : ℝ) ^ (2 : ℝ) ≤ (2 : ℝ) ^ (L - 1) := by
        have h1 : (L : ℝ) ^ (2 : ℝ) = (L : ℝ) ^ (2 : ℕ) := Real.rpow_natCast _ 2
        rw [h1]
        have h2 : (L : ℝ) ^ 2 ≤ (2 : ℝ) ^ L / 2 := by
          have hstep : ((L : ℝ) * Real.log 2 / 3) ^ 3 ≤ Real.exp ((L : ℝ) * Real.log 2) := by
            have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
            have ha : (L : ℝ) * Real.log 2 / 3 ≤ Real.exp ((L : ℝ) * Real.log 2 / 3) := by
              linarith [Real.add_one_le_exp ((L : ℝ) * Real.log 2 / 3)]
            have hb := pow_le_pow_left₀ (by positivity) ha 3
            rw [← Real.exp_natCast_mul] at hb
            have hc : ((3 : ℕ) : ℝ) * ((L : ℝ) * Real.log 2 / 3) = (L : ℝ) * Real.log 2 := by
              norm_num; ring
            rwa [hc] at hb
          have hexp : Real.exp ((L : ℝ) * Real.log 2) = (2 : ℝ) ^ L := by
            rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
          rw [hexp] at hstep
          have hl2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
          have h3 : (0.2 * (L : ℝ)) ^ 3 ≤ ((L : ℝ) * Real.log 2 / 3) ^ 3 :=
            pow_le_pow_left₀ (by positivity) (by nlinarith) 3
          have h4 : 2 * (L : ℝ) ^ 2 ≤ (0.2 * (L : ℝ)) ^ 3 := by nlinarith
          linarith
        have h3 : (2 : ℝ) ^ L / 2 = (2 : ℝ) ^ (L - 1) := by
          have : (2 : ℝ) ^ L = 2 * (2 : ℝ) ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
          linarith
        linarith
      have h4 : (2 : ℝ) * (L : ℝ) ^ (2 : ℝ) ≤ (2 : ℝ) ^ L := by
        have : (2 : ℝ) ^ L = 2 * (2 : ℝ) ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
        linarith
      have hinv : (2 : ℝ) ^ L * (L : ℝ) ^ (-2 : ℝ) = (2 : ℝ) ^ L / (L : ℝ) ^ (2 : ℝ) := by
        rw [Real.rpow_neg hL_pos.le, div_eq_mul_inv]
      rw [hinv, le_div_iff₀ (Real.rpow_pos_of_pos hL_pos 2)]
      linarith
    have htri := norm_sub_le (D8Coverage.Sn n α) (D5EveryGRH.Sodd n α)
    linarith
  · -- Small frequencies: `dnorm (2 * α) < η ≤ 1 / 50`
    replace hbig : dnorm (2 * α) < η := lt_of_not_ge hbig
    set ν : ℤ := round (2 * α)
    set δ : ℝ := α - (ν : ℝ) / 2
    have hα_eq : α = (ν : ℝ) / 2 + δ := by ring
    have h2δ : |2 * δ| = dnorm (2 * α) := by
      unfold dnorm
      have : 2 * α - (ν : ℝ) = 2 * δ := by ring
      rw [this]
    have hδ_le : |δ| ≤ η / 2 := by
      have : 2 * |δ| = |2 * δ| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hδ_le_η : |δ| ≤ η := by linarith
    have hα_small : dnorm (2 * ((ν : ℝ) / 2 + δ)) ≤ 1 / 20 := by
      rw [← hα_eq]; linarith
    set K : ℕ := ⌈max (8 * π ^ 2 * Real.exp 1 * η ^ 2 * L) (5 * t / Real.log 2)⌉₊
    have hK_ge1 : 1 ≤ K := by
      have h1 : (1 : ℝ) ≤ 5 * t / Real.log 2 := by
        have hl2 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
        rw [le_div_iff₀ (Real.log_pos (by norm_num))]; linarith
      have : (1 : ℝ) ≤ K := le_trans h1 (le_trans (le_max_right _ _) (Nat.le_ceil _))
      exact_mod_cast this
    have hK_ge_X : 8 * π ^ 2 * Real.exp 1 * η ^ 2 * L ≤ K :=
      le_trans (le_max_left _ _) (Nat.le_ceil _)
    have hK_ge_log : 5 * t ≤ K * Real.log 2 := by
      have h1 : 5 * t / Real.log 2 ≤ K := le_trans (le_max_right _ _) (Nat.le_ceil _)
      exact (div_le_iff₀ (Real.log_pos (by norm_num))).1 h1
    have hK_le : (K : ℝ) ≤ 216 * ((2 : ℝ) ^ 36 * 13 * t + (r : ℝ)) := by
      have h8pie : 8 * π ^ 2 * Real.exp 1 < 215 := by
        have hpi : π < 3.1416 := Real.pi_lt_d4
        have he : Real.exp 1 < 2.7183 := by linarith [Real.exp_one_lt_d9]
        have hpi2 : π ^ 2 < 3.1416 ^ 2 := by nlinarith [Real.pi_pos]
        nlinarith [Real.exp_pos 1]
      have hmax1 : 8 * π ^ 2 * Real.exp 1 * η ^ 2 * L ≤ 215 * ((2 : ℝ) ^ 36 * 13 * t + (r : ℝ)) := by
        have : 8 * π ^ 2 * Real.exp 1 * η ^ 2 * L = (8 * π ^ 2 * Real.exp 1) * (η ^ 2 * L) := by ring
        rw [this, hη_sq_L]
        exact mul_le_mul_of_nonneg_right h8pie.le (by positivity)
      have hmax2 : 5 * t / Real.log 2 ≤ 215 * ((2 : ℝ) ^ 36 * 13 * t + (r : ℝ)) := by
        have hl2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        rw [div_le_iff₀ (by linarith)]; nlinarith [show (0 : ℝ) ≤ (r : ℝ) by positivity]
      have hceil := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ max (8 * π ^ 2 * Real.exp 1 * η ^ 2 * L) (5 * t / Real.log 2) by positivity)
      have hm : max (8 * π ^ 2 * Real.exp 1 * η ^ 2 * L) (5 * t / Real.log 2) ≤
          215 * ((2 : ℝ) ^ 36 * 13 * t + (r : ℝ)) := max_le hmax1 hmax2
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ 36 * 13 * t + (r : ℝ) := by
        have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r; linarith
      linarith
    set N : ℕ := n - 1
    have hN_ge : (2 : ℝ) ^ (L - 2) ≤ (N : ℝ) := by
      have h1 : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) := by rw [← pow_succ']; congr 1; omega
      have h2 : 1 ≤ 2 ^ (L - 2) := Nat.one_le_pow _ _ (by norm_num)
      have h3 : 2 ^ (L - 2) ≤ n - 1 := by have := hn.1; omega
      exact_mod_cast h3
    have hlogN_ge : 0.69 * (L : ℝ) ≤ Real.log N := by
      have h1 := Real.log_le_log (by positivity) hN_ge
      rw [Real.log_pow] at h1
      have hsub : ((L - 2 : ℕ) : ℝ) = (L : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
      rw [hsub] at h1
      have hl2 : (0.6931 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith
    have hlogN_le : Real.log N ≤ (L : ℝ) := by
      have h1 : (N : ℝ) ≤ (2 : ℝ) ^ L := by have := hn.2; exact_mod_cast (show N ≤ 2 ^ L by omega)
      have h2 := Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) h1
      rw [Real.log_pow] at h2
      have hl2 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
      nlinarith
    have hlogN10_ge : 0.96 * (L : ℝ) ^ ((1 : ℝ) / 10) ≤ Real.log N ^ ((1 : ℝ) / 10) := by
      have h1 : (0.69 * (L : ℝ)) ^ ((1 : ℝ) / 10) ≤ Real.log N ^ ((1 : ℝ) / 10) :=
        Real.rpow_le_rpow (by positivity) hlogN_ge (by norm_num)
      rw [Real.mul_rpow (by norm_num) hL_pos.le] at h1
      have h69 : (0.96 : ℝ) ≤ (0.69 : ℝ) ^ ((1 : ℝ) / 10) := by
        rw [← Real.rpow_le_rpow_iff (by norm_num) (by positivity) (show (0 : ℝ) < 10 by norm_num),
          ← Real.rpow_mul (by norm_num)]
        norm_num
      have h2 : 0.96 * (L : ℝ) ^ ((1 : ℝ) / 10) ≤ (0.69 : ℝ) ^ ((1 : ℝ) / 10) * (L : ℝ) ^ ((1 : ℝ) / 10) :=
        mul_le_mul_of_nonneg_right h69 (Real.rpow_nonneg hL_pos.le _)
      linarith
    have hlogN10_le : Real.log N ^ ((1 : ℝ) / 10) ≤ (L : ℝ) ^ ((1 : ℝ) / 10) :=
      Real.rpow_le_rpow (by positivity) hlogN_le (by norm_num)
    set w : ℝ := Real.exp (Real.log N ^ ((1 : ℝ) / 10))
    have hlogw : Real.log w = Real.log N ^ ((1 : ℝ) / 10) := Real.log_exp _
    have hw14 : 14 ≤ w := by
      have h1 : Real.log 14 ≤ Real.log N ^ ((1 : ℝ) / 10) := by
        have : Real.log 14 ≤ 14 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 14)]
        linarith
      calc (14 : ℝ) = Real.exp (Real.log 14) := (Real.exp_log (by norm_num)).symm
        _ ≤ w := Real.exp_le_exp.mpr h1
    set s : ℝ := (1 + 2) * t + 10
    have hs10 : 10 ≤ s := by linarith
    set B : ℕ := ⌈(s + 1) * Real.log w / Real.log 2⌉₊ + 1
    have hB_ws : w ^ s * w ≤ 2 ^ B := by
      have hw_pos : 0 < w := by linarith
      have h1 : w ^ s * w = Real.exp ((s + 1) * Real.log w) := by
        calc w ^ s * w = Real.exp (Real.log w * s) * Real.exp (Real.log w) := by
              rw [Real.rpow_def_of_pos hw_pos, Real.exp_log hw_pos]
          _ = Real.exp ((s + 1) * Real.log w) := by rw [← Real.exp_add]; congr 1; ring
      have h2 : (2 : ℝ) ^ B = Real.exp ((B : ℝ) * Real.log 2) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      rw [h1, h2]
      apply Real.exp_le_exp.mpr
      have hceil : (s + 1) * Real.log w / Real.log 2 ≤ (B : ℝ) := by
        have := Nat.le_ceil ((s + 1) * Real.log w / Real.log 2)
        have hB1 : (⌈(s + 1) * Real.log w / Real.log 2⌉₊ : ℝ) ≤ (B : ℝ) := by
          exact_mod_cast (show ⌈(s + 1) * Real.log w / Real.log 2⌉₊ ≤ B by omega)
        linarith
      exact (div_le_iff₀ (Real.log_pos (by norm_num))).1 hceil
    set kstar : ℕ := L / 2
    have hks1 : 1 ≤ kstar := by omega
    have h2ks : 2 * kstar ≤ L := by omega
    -- Apply `smallFreq_fourier_explicit`
    have hmain := smallFreq_fourier_explicit h5 hF hFL hLP hNR (by omega) hn4 hn.2 hs10 hB_ws hK_ge1 ν δ hα_small hks1 (by linarith)
    dsimp only at hmain
    rw [← hα_eq, ← D8CorZ.Sn_eq] at hmain
    -- Bound each of the three pieces:
    -- Piece A (Fourier transfer) ≤ 2^L * L^{-2}
    have hPieceA : (((L : ℝ) ^ 2) ^ (D8Analytic5.Tr n 0 L + 1) *
        (2 * K * (1 + 2 * Real.pi * |δ| * (3 * L ^ 2 + 3 * L)) ^ (2 * K))) *
        (1e12 * (N : ℝ) * Real.exp (-(1 / 3 : ℝ) * Real.log N ^ ((1 : ℝ) / 10))) ≤
        2 ^ L * (L : ℝ) ^ (-2 : ℝ) := by
      have hTr_le : D8Analytic5.Tr n 0 L + 1 ≤ r := by
        have := D8TheoremRpoly2.Tr_le_Ttot n L; omega
      have hW1 : ((L : ℝ) ^ 2) ^ (D8Analytic5.Tr n 0 L + 1) ≤ (L : ℝ) ^ (2 * r) := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ (by linarith) (by omega)
      have hbase_le : 1 + 2 * Real.pi * |δ| * (3 * (L : ℝ) ^ 2 + 3 * (L : ℝ)) ≤ (L : ℝ) ^ 2 := by
        have hpi : Real.pi < 3.15 := Real.pi_lt_d2
        have h1 : 2 * Real.pi * |δ| ≤ 0.13 := by nlinarith [abs_nonneg δ, Real.pi_pos]
        have h2 : 3 * (L : ℝ) ^ 2 + 3 * (L : ℝ) ≤ 4 * (L : ℝ) ^ 2 := by nlinarith
        nlinarith
      have hW2 : (1 + 2 * Real.pi * |δ| * (3 * (L : ℝ) ^ 2 + 3 * (L : ℝ))) ^ (2 * K) ≤ (L : ℝ) ^ (4 * K) := by
        calc (1 + 2 * Real.pi * |δ| * (3 * (L : ℝ) ^ 2 + 3 * (L : ℝ))) ^ (2 * K)
            ≤ ((L : ℝ) ^ 2) ^ (2 * K) := pow_le_pow_left₀ (by positivity) hbase_le (2 * K)
          _ = (L : ℝ) ^ (4 * K) := by rw [← pow_mul]; congr 1; ring
      have h2K_le : (2 * (K : ℝ)) ≤ (L : ℝ) ^ K := by
        have hKL : 2 * (K : ℝ) ≤ (L : ℝ) := by
          have h1 : (2 : ℝ) ^ 36 * 13 * t + (r : ℝ) ≤ (L : ℝ) / 2500 := by
            have ha : (2 : ℝ) ^ 36 * 13 * t ≤ (L : ℝ) ^ ((1 : ℝ) / 10) := by
              have : (2 : ℝ) ^ 36 * 13 * t ≤ (1.5e16 : ℝ) * t ^ 2 := by nlinarith
              linarith
            have hb : (r : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 10) := by
              have hsq : (L : ℝ) ^ ((1 : ℝ) / 20) * (L : ℝ) ^ ((1 : ℝ) / 20) = (L : ℝ) ^ ((1 : ℝ) / 10) := by
                rw [← Real.rpow_add hL_pos]; norm_num
              nlinarith
            have hc : (L : ℝ) ^ ((1 : ℝ) / 10) ≤ (L : ℝ) / 5000 := by
              have hpow : (L : ℝ) ^ ((1 : ℝ) / 10) * (L : ℝ) ^ ((9 : ℝ) / 10) = (L : ℝ) := by
                rw [← Real.rpow_add hL_pos]; norm_num
              have h9 : (5000 : ℝ) ≤ (L : ℝ) ^ ((9 : ℝ) / 10) := by
                have : (L : ℝ) ^ ((1 : ℝ) / 10) ≤ (L : ℝ) ^ ((9 : ℝ) / 10) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
                linarith
              nlinarith [Real.rpow_pos_of_pos hL_pos ((1 : ℝ) / 10)]
            linarith
          linarith
        calc 2 * (K : ℝ) ≤ (L : ℝ) := hKL
          _ = (L : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (L : ℝ) ^ K := pow_le_pow_right₀ (by linarith) hK_ge1
      have hW_all : ((L : ℝ) ^ 2) ^ (D8Analytic5.Tr n 0 L + 1) *
          (2 * (K : ℝ) * (1 + 2 * Real.pi * |δ| * (3 * (L : ℝ) ^ 2 + 3 * (L : ℝ))) ^ (2 * K)) ≤
          (L : ℝ) ^ (2 * r + 5 * K) := by
        have h1 : 2 * (K : ℝ) * (1 + 2 * Real.pi * |δ| * (3 * (L : ℝ) ^ 2 + 3 * (L : ℝ))) ^ (2 * K) ≤
            (L : ℝ) ^ K * (L : ℝ) ^ (4 * K) := mul_le_mul h2K_le hW2 (by positivity) (by positivity)
        have h2 : (L : ℝ) ^ K * (L : ℝ) ^ (4 * K) = (L : ℝ) ^ (5 * K) := by rw [← pow_add]; congr 1; ring
        have h3 := mul_le_mul hW1 (h1.trans_eq h2) (by positivity) (by positivity)
        rwa [← pow_add] at h3
      have hN_le : (N : ℝ) ≤ (2 : ℝ) ^ L := by have := hn.2; exact_mod_cast (show N ≤ 2 ^ L by omega)
      -- Show `L^(2r + 5K) * 1e12 * exp(-(1/3) * (log N)^(1/10)) ≤ L^(-2)`
      have hexp_dom : (L : ℝ) ^ (2 * r + 5 * K) * 1e12 *
          Real.exp (-(1 / 3 : ℝ) * Real.log N ^ ((1 : ℝ) / 10)) ≤ (L : ℝ) ^ (-2 : ℝ) := by
        have h1 : (L : ℝ) ^ (2 * r + 5 * K) * 1e12 *
            Real.exp (-(1 / 3 : ℝ) * Real.log N ^ ((1 : ℝ) / 10)) =
            Real.exp (((2 * r + 5 * K : ℕ) : ℝ) * t + Real.log 1e12 -
              (1 / 3 : ℝ) * Real.log N ^ ((1 : ℝ) / 10)) := by
          calc (L : ℝ) ^ (2 * r + 5 * K) * 1e12 *
                Real.exp (-(1 / 3 : ℝ) * Real.log N ^ ((1 : ℝ) / 10))
              = Real.exp (((2 * r + 5 * K : ℕ) : ℝ) * t) * Real.exp (Real.log 1e12) *
                Real.exp (-(1 / 3 : ℝ) * Real.log N ^ ((1 : ℝ) / 10)) := by
                  rw [Real.exp_log (by norm_num), ← Real.rpow_natCast, Real.rpow_def_of_pos hL_pos]
                  congr 2; rw [ht_def]; ring
            _ = Real.exp (((2 * r + 5 * K : ℕ) : ℝ) * t + Real.log 1e12 -
                (1 / 3 : ℝ) * Real.log N ^ ((1 : ℝ) / 10)) := by
                  rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [h1, Real.rpow_def_of_pos hL_pos]
        apply Real.exp_le_exp.mpr
        have hlog1e12 : Real.log (1e12 : ℝ) ≤ 28 := by
          rw [Real.log_le_iff_le_exp (by norm_num)]
          have he : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h2 : (2.71 : ℝ) ^ 28 ≤ Real.exp 28 := by
            rw [show (28 : ℝ) = ((28 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
            exact pow_le_pow_left₀ (by norm_num) he 28
          have h3 : (1e12 : ℝ) ≤ (2.71 : ℝ) ^ 28 := by norm_num
          linarith
        have h2r5K : ((2 * r + 5 * K : ℕ) : ℝ) * t ≤ 0.25 * (L : ℝ) ^ ((1 : ℝ) / 10) := by
          push_cast
          have hsum : 2 * (r : ℝ) + 5 * (K : ℝ) ≤ 1082 * ((2 : ℝ) ^ 36 * 13 * t + (r : ℝ)) := by
            linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ 36 * 13 * t by positivity]
          have hmul : (2 * (r : ℝ) + 5 * (K : ℝ)) * t ≤
              1082 * (2 : ℝ) ^ 36 * 13 * t ^ 2 + 1082 * (r : ℝ) * t := by
            have := mul_le_mul_of_nonneg_right hsum (by linarith : 0 ≤ t)
            linarith
          have ha : 1082 * (2 : ℝ) ^ 36 * 13 * t ^ 2 ≤ 0.2 * (L : ℝ) ^ ((1 : ℝ) / 10) := by
            have hnum : 1082 * (2 : ℝ) ^ 36 * 13 ≤ 0.2 * 1.5e16 := by norm_num
            have h1 : 1082 * (2 : ℝ) ^ 36 * 13 * t ^ 2 ≤ (0.2 * 1.5e16) * t ^ 2 :=
              mul_le_mul_of_nonneg_right hnum (sq_nonneg t)
            linarith
          have hb : 1082 * (r : ℝ) * t ≤ 0.05 * (L : ℝ) ^ ((1 : ℝ) / 10) := by
            have hr2 : (r : ℝ) ≤ 2 * (L : ℝ) ^ ((1 : ℝ) / 20) := by linarith
            have hsq : (L : ℝ) ^ ((1 : ℝ) / 20) * (L : ℝ) ^ ((1 : ℝ) / 20) = (L : ℝ) ^ ((1 : ℝ) / 10) := by
              rw [← Real.rpow_add hL_pos]; norm_num
            have h1 : (r : ℝ) * (1e5 * t) ≤ (2 * (L : ℝ) ^ ((1 : ℝ) / 20)) * (L : ℝ) ^ ((1 : ℝ) / 20) :=
              mul_le_mul hr2 ht_20 (by positivity) (by positivity)
            have h2 : (r : ℝ) * t ≤ 2e-5 * (L : ℝ) ^ ((1 : ℝ) / 10) := by linarith
            linarith
          linarith
        have ht_10 : 2 * t ≤ 0.01 * (L : ℝ) ^ ((1 : ℝ) / 10) := by
          have ht1 : (1 : ℝ) ≤ t := by linarith
          have : 2 * t ≤ 0.01 * (1.5e16 * t ^ 2) := by nlinarith
          linarith
        linarith
      calc (((L : ℝ) ^ 2) ^ (D8Analytic5.Tr n 0 L + 1) *
              (2 * (K : ℝ) * (1 + 2 * Real.pi * |δ| * (3 * (L : ℝ) ^ 2 + 3 * (L : ℝ))) ^ (2 * K))) *
              (1e12 * (N : ℝ) * Real.exp (-(1 / 3 : ℝ) * Real.log N ^ ((1 : ℝ) / 10)))
          ≤ (L : ℝ) ^ (2 * r + 5 * K) * (1e12 * (2 : ℝ) ^ L *
              Real.exp (-(1 / 3 : ℝ) * Real.log N ^ ((1 : ℝ) / 10))) :=
            mul_le_mul hW_all
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN_le (by norm_num)) (Real.exp_pos _).le)
              (by positivity) (by positivity)
        _ = (2 : ℝ) ^ L * ((L : ℝ) ^ (2 * r + 5 * K) * 1e12 *
              Real.exp (-(1 / 3 : ℝ) * Real.log N ^ ((1 : ℝ) / 10))) := by ring
        _ ≤ (2 : ℝ) ^ L * (L : ℝ) ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left hexp_dom (by positivity)
    -- Piece B (moment tail) ≤ 2^L * L^{-2} via `D8TheoremRpoly12.piece2`
    have hV_pos : 0 < D8TheoremRpoly.Vodd w := D8TheoremRpoly6.Vodd_pos w
    have hR_le : 2 / D8TheoremRpoly.Vodd w ≤ 2 * (L : ℝ) := by
      rw [← D8TheoremRpoly6.Wratio_eq (by linarith)]
      have hm := hMert w hw14
      rw [hlogw] at hm
      have h1 : (L : ℝ) ^ ((1 : ℝ) / 10) ≤ (L : ℝ) := by
        calc (L : ℝ) ^ ((1 : ℝ) / 10) ≤ (L : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = L := Real.rpow_one _
      linarith
    have hPieceB : (Real.sqrt (0.73 * n * L) * Real.sqrt (2 * (n + 1)) +
        2 * (2 / D8TheoremRpoly.Vodd w) * (2 * (n + 1))) *
        (4 * Real.pi ^ 2 * Real.exp 1 * δ ^ 2 * L / K) ^ K ≤ 2 ^ L * (L : ℝ) ^ (-2 : ℝ) := by
      have hX : 4 * Real.pi ^ 2 * Real.exp 1 * δ ^ 2 * L / K ≤ 1 / 2 := by
        rw [div_le_iff₀ (by exact_mod_cast (show 0 < K by omega))]
        have hδ2 : δ ^ 2 ≤ η ^ 2 := by
          rw [← sq_abs δ]; exact pow_le_pow_left₀ (abs_nonneg δ) hδ_le_η 2
        have h1 : 4 * Real.pi ^ 2 * Real.exp 1 * δ ^ 2 * L ≤ 4 * Real.pi ^ 2 * Real.exp 1 * η ^ 2 * L :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ2 (by positivity)) hL_pos.le
        linarith
      have h := D8TheoremRpoly12.piece2 (A := 1) (δ := δ) (R := 2 / D8TheoremRpoly.Vodd w)
        (L := L) (n := n) (K := K) (by omega) hn.2 (by positivity) hR_le hX
        (by norm_num; exact hK_ge_log)
      rw [show (-(1 : ℝ) - 1) = -2 by norm_num] at h
      exact h
    -- Piece C (E2 sieve + odd-model error) ≤ 3 * 2^L * L^{-2} via `pieceC_500`
    have hPieceC : E2 1 s w n L kstar B ≤ 3 * (2 ^ L * (L : ℝ) ^ (-2 : ℝ)) :=
      pieceC_500 hlog hn hT hw14 (by rw [hlogw]; exact hlogN10_le) hV_pos hR_le rfl
    have htot : (2 : ℝ) ^ L * (L : ℝ) ^ (-2 : ℝ) + (2 : ℝ) ^ L * (L : ℝ) ^ (-2 : ℝ) +
        3 * ((2 : ℝ) ^ L * (L : ℝ) ^ (-2 : ℝ)) ≤ 10 * (2 : ℝ) ^ L * (L : ℝ) ^ (-2 : ℝ) := by
      have hnn : 0 ≤ (2 : ℝ) ^ L * (L : ℝ) ^ (-2 : ℝ) := by positivity
      linarith
    exact le_trans hmain (le_trans (add_le_add (add_le_add hPieceA hPieceB) hPieceC) htot)

set_option maxHeartbeats 800000 in
/-- **Proposition `prop:f26v2-locked` (asymptotic formula)**:
`|Jsum n - 2 Z(n)| ≤ 10 · 2^L · L^{-2}` for `L ≥ ⌈exp(500)⌉`, `n ∈ [2^{L-1}, 2^L)`, `T(n) ≤ L^{1/20}`. -/
theorem prop_f26v2_locked_asymp
    (hF : FourierApprox1e12)
    (hFL : FLK 1)
    (h5 : D1Main.P5)
    (hLP : D8TheoremRpoly10.LandauPageComplex)
    (hNR : D8TheoremRpoly3.NoRealZeroSmallConductor)
    (hMert : MertensExplicit14)
    {L : ℕ} (hL : ⌈Real.exp (500 : ℝ)⌉₊ ≤ L)
    {n : ℕ} (hn : InRange n L)
    (hT : (D8Coverage.Ttot n L : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 20)) :
    |D5TheoremJ.Jsum n - 2 * (D5EveryGRH.Nodd n : ℝ)| ≤ 10 * (2 : ℝ) ^ L * (L : ℝ) ^ (-2 : ℝ) := by
  have hpt := prop_f26v2_locked_pointwise hF hFL h5 hLP hNR hMert hL hn hT
  have hcS : Continuous fun α => (D5EveryGRH.Sodd n α).re := Complex.continuous_re.comp
    (continuous_const.mul (continuous_finsetSum _ fun u _ => D5TheoremG.continuous_ee_mul _))
  have hcN : Continuous fun α => (DigitSums.Sn n α).re := Complex.continuous_re.comp
    (D5TheoremG.continuous_Sn n)
  have hdiff : ∫ α in (-1 / 2 : ℝ)..(1 / 2), ((DigitSums.Sn n α).re - (D5EveryGRH.Sodd n α).re) =
      D5TheoremJ.Jsum n - 2 * (D5EveryGRH.Nodd n : ℝ) := by
    rw [intervalIntegral.integral_sub (hcN.intervalIntegrable _ _) (hcS.intervalIntegrable _ _),
      D5TheoremJ.Jsum_eq_integral, D5EveryGRH.Sodd_integral]
  have hbd : ∀ α ∈ Set.uIoc (-1 / 2 : ℝ) (1 / 2),
      ‖(DigitSums.Sn n α).re - (D5EveryGRH.Sodd n α).re‖ ≤ 10 * (2 : ℝ) ^ L * (L : ℝ) ^ (-2 : ℝ) := by
    intro α _
    rw [Real.norm_eq_abs, ← Complex.sub_re, ← D8CorZ.Sn_eq n α]
    exact (Complex.abs_re_le_norm _).trans (hpt α)
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [hdiff, Real.norm_eq_abs] at hI
  have hlen : |(1 / 2 : ℝ) - (-1 / 2)| = 1 := by norm_num
  rw [hlen, mul_one] at hI
  exact hI

/-- **Proposition `prop:f26v2-locked` (prime-sum lower bound)**:
for `L ≥ ⌈exp(500)⌉`, `n ∈ [2^{L-1}, 2^L)`, `NonExc n`, `T(n) ≤ L^{1/20}`:
`∑_{p < n prime, s(p) = s(n - p)} log p ≥ 2^L / (19 √L)`. -/
theorem prop_f26v2_locked_primeSum
    (hF : FourierApprox1e12)
    (hFL : FLK 1)
    (h5 : D1Main.P5)
    (hLP : D8TheoremRpoly10.LandauPageComplex)
    (hNR : D8TheoremRpoly3.NoRealZeroSmallConductor)
    (hMert : MertensExplicit14)
    {L : ℕ} (hL : ⌈Real.exp (500 : ℝ)⌉₊ ≤ L)
    {n : ℕ} (hn : InRange n L) (hne : NonExc n)
    (hT : (D8Coverage.Ttot n L : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 20)) :
    (2 : ℝ) ^ L / (19 * Real.sqrt L) ≤ D8Coverage.primeSum n := by
  have hL_ge : Real.exp 500 ≤ (L : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hL)
  have hlog : (500 : ℝ) ≤ Real.log L := by
    have h1 := Real.log_le_log (Real.exp_pos 500) hL_ge
    rwa [Real.log_exp] at h1
  obtain ⟨hL200, -, -, -, -⟩ := exp500_bounds hlog
  have hL2 : 2 ≤ L := by
    have : (2 : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have hLpos : (0 : ℝ) < L := by linarith
  have hasymp := prop_f26v2_locked_asymp hF hFL h5 hLP hNR hMert hL hn hT
  have hZ := (D8TheoremRpoly.Z_lower hL2 hn hne).1
  have hJ_ge : 2 * ((2 : ℝ) ^ L / (32 * Real.sqrt L)) - 10 * (2 : ℝ) ^ L * (L : ℝ) ^ (-2 : ℝ) ≤
      D5TheoremJ.Jsum n := by
    have := (abs_le.1 hasymp).1
    linarith
  -- Remove proper prime powers: `Jsum n - primeSum n ≤ ψ(n - 1) - θ(n - 1) ≤ 2 √n * log n`
  have hpp : D5TheoremJ.Jsum n - D8Coverage.primeSum n ≤ 2 * Real.sqrt n * Real.log n := by
    have hn2_nat : 2 ≤ n := le_trans (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 1 ≤ L - 1)) hn.1
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2_nat
    have hge1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by linarith
    have h1 := D5TheoremJ.Jsum_le n
    rw [D8TheoremRpoly.filter_Dz_eq] at h1
    have h2 : Chebyshev.psi ((n : ℝ) - 1) - Chebyshev.theta ((n : ℝ) - 1) ≤
        2 * Real.sqrt ((n : ℝ) - 1) * Real.log ((n : ℝ) - 1) := by
      exact le_trans (Chebyshev.psi_sub_theta_le (by linarith)) (by
        have : Real.sqrt ((n : ℝ) - 1) * Real.log ((n : ℝ) - 1) ≥ 0 :=
          mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hge1)
        linarith)
    have h3 : Real.sqrt ((n : ℝ) - 1) ≤ Real.sqrt n := Real.sqrt_le_sqrt (by linarith)
    have h4 : Real.log ((n : ℝ) - 1) ≤ Real.log n := Real.log_le_log (by linarith) (by linarith)
    have h5' : 2 * Real.sqrt ((n : ℝ) - 1) * Real.log ((n : ℝ) - 1) ≤
        2 * Real.sqrt n * Real.log n := by
      have hlog_nn : 0 ≤ Real.log ((n : ℝ) - 1) := Real.log_nonneg hge1
      have := mul_le_mul h3 h4 hlog_nn (Real.sqrt_nonneg _)
      linarith
    unfold D8Coverage.primeSum
    linarith
  -- Compare `2^L/(16√L) - 10 * 2^L * L^{-2} - 2 √n log n ≥ 2^L/(19√L)`
  have hsqL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
  have herr1 : 10 * (2 : ℝ) ^ L * (L : ℝ) ^ (-2 : ℝ) ≤ (2 : ℝ) ^ L / (1000 * Real.sqrt L) := by
    rw [Real.rpow_neg hLpos.le, show (L : ℝ) ^ (2 : ℝ) = (L : ℝ) ^ 2 by exact_mod_cast Real.rpow_natCast (L : ℝ) 2]
    rw [show 10 * (2 : ℝ) ^ L * ((L : ℝ) ^ 2)⁻¹ = (2 : ℝ) ^ L * (10 / (L : ℝ) ^ 2) by ring,
      show (2 : ℝ) ^ L / (1000 * Real.sqrt L) = (2 : ℝ) ^ L * (1 / (1000 * Real.sqrt L)) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : Real.sqrt L ≤ L := by
      calc Real.sqrt L ≤ Real.sqrt ((L : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = L := Real.sqrt_sq hLpos.le
    nlinarith
  have herr2 : 2 * Real.sqrt n * Real.log n ≤ (2 : ℝ) ^ L / (1000 * Real.sqrt L) := by
    have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hn.2.le
    have hsqn : Real.sqrt n ≤ (2 : ℝ) ^ ((L : ℝ) / 2) := by
      calc Real.sqrt n ≤ Real.sqrt ((2 : ℝ) ^ L) := Real.sqrt_le_sqrt hn_le
        _ = (2 : ℝ) ^ ((L : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    have hlogn : Real.log n ≤ (L : ℝ) := by
      have h1 := Real.log_le_log (by
        have : 1 ≤ 2 ^ (L - 1) := Nat.one_le_two_pow
        exact_mod_cast le_trans this hn.1) hn_le
      rw [Real.log_pow] at h1
      have hl2 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
      nlinarith
    have h2half : 2000 * (L : ℝ) ^ 2 ≤ (2 : ℝ) ^ ((L : ℝ) / 2) := by
      have hl2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hstep : (((L : ℝ) / 2 * Real.log 2) / 3) ^ 3 ≤ Real.exp ((L : ℝ) / 2 * Real.log 2) := by
        have h1 : ((L : ℝ) / 2 * Real.log 2) / 3 ≤ Real.exp (((L : ℝ) / 2 * Real.log 2) / 3) := by
          linarith [Real.add_one_le_exp (((L : ℝ) / 2 * Real.log 2) / 3)]
        have h2 := pow_le_pow_left₀ (by positivity) h1 3
        rw [← Real.exp_natCast_mul] at h2
        have h3 : ((3 : ℕ) : ℝ) * (((L : ℝ) / 2 * Real.log 2) / 3) = (L : ℝ) / 2 * Real.log 2 := by
          norm_num; ring
        rwa [h3] at h2
      have hexp : Real.exp ((L : ℝ) / 2 * Real.log 2) = (2 : ℝ) ^ ((L : ℝ) / 2) := by
        rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [hexp] at hstep
      have h1 : (0.1 * (L : ℝ)) ^ 3 ≤ (((L : ℝ) / 2 * Real.log 2) / 3) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by nlinarith) 3
      have h2 : 2000 * (L : ℝ) ^ 2 ≤ (0.1 * (L : ℝ)) ^ 3 := by nlinarith
      linarith
    have hsq_le_L : Real.sqrt L ≤ L := by
      calc Real.sqrt L ≤ Real.sqrt ((L : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = L := Real.sqrt_sq hLpos.le
    rw [le_div_iff₀ (by positivity)]
    have hprod : 2 * Real.sqrt n * Real.log n * (1000 * Real.sqrt L) ≤
        (2 : ℝ) ^ ((L : ℝ) / 2) * (2000 * (L : ℝ) ^ 2) := by
      have ha : 2 * Real.sqrt n * Real.log n * (1000 * Real.sqrt L) =
          Real.sqrt n * (2000 * (Real.log n * Real.sqrt L)) := by ring
      have hb : Real.log n * Real.sqrt L ≤ (L : ℝ) ^ 2 := by
        have := mul_le_mul hlogn hsq_le_L (Real.sqrt_nonneg _) hLpos.le
        nlinarith
      rw [ha]
      exact mul_le_mul hsqn (by linarith) (by positivity) (by positivity)
    have h2L_eq : (2 : ℝ) ^ ((L : ℝ) / 2) * (2 : ℝ) ^ ((L : ℝ) / 2) = (2 : ℝ) ^ L := by
      rw [← Real.rpow_add (by norm_num), show (L : ℝ) / 2 + (L : ℝ) / 2 = (L : ℝ) by ring, Real.rpow_natCast]
    have hprod2 : (2 : ℝ) ^ ((L : ℝ) / 2) * (2000 * (L : ℝ) ^ 2) ≤ (2 : ℝ) ^ L := by
      rw [← h2L_eq]
      exact mul_le_mul_of_nonneg_left h2half (by positivity)
    linarith
  have hcoeff : (2 : ℝ) ^ L / (19 * Real.sqrt L) ≤
      2 * ((2 : ℝ) ^ L / (32 * Real.sqrt L)) - (2 : ℝ) ^ L / (1000 * Real.sqrt L) -
        (2 : ℝ) ^ L / (1000 * Real.sqrt L) := by
    have h1 : (2 : ℝ) ^ L / (19 * Real.sqrt L) = (1 / 19 : ℝ) * ((2 : ℝ) ^ L / Real.sqrt L) := by ring
    have h2 : 2 * ((2 : ℝ) ^ L / (32 * Real.sqrt L)) - (2 : ℝ) ^ L / (1000 * Real.sqrt L) -
        (2 : ℝ) ^ L / (1000 * Real.sqrt L) = (1 / 16 - 2 / 1000 : ℝ) * ((2 : ℝ) ^ L / Real.sqrt L) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  linarith

/-- **Proposition `prop:f26v2-locked` (complete combined statement at `A = 1`, `κ = 1/20`)**:
Theorem `thm:f22-locked` holds at `A = 1` (with `κ = 1/20`) for every `L ≥ ⌈exp(500)⌉`. -/
theorem prop_f26v2_locked
    (hF : FourierApprox1e12)
    (hFL : FLK 1)
    (h5 : D1Main.P5)
    (hLP : D8TheoremRpoly10.LandauPageComplex)
    (hNR : D8TheoremRpoly3.NoRealZeroSmallConductor)
    (hMert : MertensExplicit14)
    {L : ℕ} (hL : ⌈Real.exp (500 : ℝ)⌉₊ ≤ L)
    {n : ℕ} (hn : InRange n L)
    (hT : (D8Coverage.Ttot n L : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 20)) :
    (∀ α : ℝ, ‖D8Coverage.Sn n α - D5EveryGRH.Sodd n α‖ ≤ 10 * (2 : ℝ) ^ L * (L : ℝ) ^ (-2 : ℝ)) ∧
    |D5TheoremJ.Jsum n - 2 * (D5EveryGRH.Nodd n : ℝ)| ≤ 10 * (2 : ℝ) ^ L * (L : ℝ) ^ (-2 : ℝ) ∧
    (NonExc n → (2 : ℝ) ^ L / (19 * Real.sqrt L) ≤ D8Coverage.primeSum n) :=
  ⟨prop_f26v2_locked_pointwise hF hFL h5 hLP hNR hMert hL hn hT,
   prop_f26v2_locked_asymp hF hFL h5 hLP hNR hMert hL hn hT,
   fun hne => prop_f26v2_locked_primeSum hF hFL h5 hLP hNR hMert hL hn hne hT⟩

/-! ## Axiom audit -/

#print axioms prop_f26v2_locked_pointwise
#print axioms prop_f26v2_locked_asymp
#print axioms prop_f26v2_locked_primeSum
#print axioms prop_f26v2_locked

end DigitSums.D8Sec8Row1b
