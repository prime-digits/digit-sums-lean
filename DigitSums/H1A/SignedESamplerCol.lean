import Mathlib
import DigitSums.H1A.SignedESamplerTypeI
import DigitSums.H1A.SignedEMobId
/-!
# The collected bound of the signed sampler for `μ` (`SignedESamplerCol`)

`ColumnCS.ColSetting.collected` is the Vaughan bound of `prop:sampler` for `Λ` on one instance `Q`:
`‖Σ_{m odd} Λ(m) E(m)‖ ≤ 2^n · Br(Q) · Z(Q)`.  Here:

* `SignedCollected ν` — the same bound for a weight `ν`, with the loss `36 (n + 3)²` (`μ` needs
  `36 (n + 3)`, from the `τ`-weighted Type I sum; the square leaves room for the `Σ_d 1/d` of the
  square-divisor expansion of `λ`) and the parameter conditions of the Möbius identity (`V = 2^{vE}`,
  Type I rows up to `V² = 2^{2vE}`);
* `collected_mob : SignedCollected weightMob` — from `mob_triangle` (v4.3 eq. mu-identity):
  small term trivial (`vE + W₀ ≤ n`), Type I by `TauI.typeI_total_tau` (coefficient
  `|(m ⋆ m)(a)| ≤ τ(a)`, rows `row_one`/`row_trivial`), Type II by `ColSetting.typeII_total` with
  `α = μ_{>V}`, `β = μ_{>V} ⋆ 1` exactly as the plan says.
-/

namespace SignedE

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler H1ADivisor H1AVaughan
  ColumnCS
open scoped BigOperators

noncomputable section

/-- The bracket of `ColSetting.collected`. -/
def Brk (Q : ColSetting) : ℝ :=
  (Q.P.n : ℝ) +
    2 * (((Q.P.n : ℝ) + 1) * (Q.P.n * Q.P.n * (2 * (colMass Q.P.b Q.P.n Q.Km * (1 + Q.cδ)) +
      (2 ^ (Q.P.F + 1) + 12 * 4 ^ Q.P.b * Q.C1)))) +
    ((Q.P.n : ℝ) + 1) * (((Q.P.n : ℝ) + 2) ^ 3 *
      (2 * (colMass Q.P.b Q.P.n Q.Km * (1 + Q.cδ)) + (2 ^ (Q.P.F + 1) + 4 ^ Q.P.b * 6 * Q.C1)))

/-- **Collected bilinear bound for a weight `ν`** (one instance of the sampler). -/
def SignedCollected (ν : ℕ → ℝ) : Prop :=
  ∀ (Q : ColSetting) (L U uE vE : ℕ), 1 ≤ L →
    (Q.P.E + 1) * Q.P.Wmax + Q.P.F ≤ uE →
    3 * Q.P.l + Q.Lam0 + Q.P.W₀ + Q.P.l + 1 ≤ vE →
    2 * vE + 3 * Q.P.l + Q.Lam0 + 3 * Q.P.W₀ ≤ Q.P.n →
    uE ≤ vE → Q.u ≤ 1 → vE + Q.P.W₀ ≤ Q.P.n →
    ‖∑ m ∈ oddSet Q.P.n L U, ((ν m : ℝ) : ℂ) * Q.E m‖ ≤
      36 * ((Q.P.n : ℝ) + 3) ^ 2 * (2 ^ Q.P.n * Brk Q * Q.Zq)

namespace TauI

variable (Q : ColSetting)

/-- The pieces of `ColSetting.collected`, against `Z = Q.Zq`. -/
lemma pieces (hu1 : Q.u ≤ 1) :
    2 * (Q.M * Q.Bp) + Q.Brest * Q.M0 ≤
      (2 * (colMass Q.P.b Q.P.n Q.Km * (1 + Q.cδ)) + (2 ^ (Q.P.F + 1) + 12 * 4 ^ Q.P.b * Q.C1)) *
        Q.Zq ∧
    Q.M * Real.sqrt (2 * Q.Bp) + Q.M0 * Real.sqrt Q.Trest ≤
      (2 * (colMass Q.P.b Q.P.n Q.Km * (1 + Q.cδ)) + (2 ^ (Q.P.F + 1) + 4 ^ Q.P.b * 6 * Q.C1)) *
        Q.Zq ∧
    Q.M0 * Q.ε ≤ Q.Zq := by
  have hM := Q.hM
  have hM0 := Q.hM0
  have hu0 := Q.hu0
  have hε := eps1_pos Q.P.W₀ Q.Km
  have hZ := Q.Zq_nonneg
  have hC1 := Q.C1_nonneg
  set Cm := colMass Q.P.b Q.P.n Q.Km with hCm
  have hCm1 : 1 ≤ Cm := one_le_colMass _ _ _ (by unfold ColSetting.Km; have := Q.hD; omega)
  set δ' := (2 * (((Q.S + 2 * Q.D : ℕ) : ℝ) * opDelta Q.P)) ^ ((1 : ℝ) / (2 : ℝ) ^ (Q.S + 2 * Q.D))
    with hδ'
  obtain ⟨hd1, hd2⟩ := Q.piece_delta
  have hδ'0 : 0 ≤ δ' := by rw [hδ']; have : 0 < opDelta Q.P := by unfold opDelta; positivity
                           positivity
  have hcδ : (1 : ℝ) ≤ Q.cδ := by exact_mod_cast Q.cδ_pos
  have hBp : Q.Bp = Cm * (Q.u + δ') := by unfold ColSetting.Bp; rw [hCm]; rfl
  have hsu : Q.u ≤ Real.sqrt Q.u := by
    have h := Real.mul_self_sqrt hu0
    have h1 : Real.sqrt Q.u ≤ 1 := by rw [Real.sqrt_le_one]; exact hu1
    have := Real.sqrt_nonneg Q.u
    nlinarith
  have hZ2 : Q.M0 * Q.ε ≤ Q.Zq := by
    unfold ColSetting.Zq; have := mul_nonneg hM (Real.sqrt_nonneg Q.u); have := mul_nonneg hM hε.le
    unfold ColSetting.ε at *; nlinarith
  have hZ1 : Q.M * Real.sqrt Q.u + Q.M * Q.ε ≤ Q.Zq := by
    unfold ColSetting.Zq; have := mul_nonneg hM0 hε.le; unfold ColSetting.ε at *; nlinarith
  have k1 : Q.M * Q.Bp ≤ Cm * (1 + Q.cδ) * Q.Zq := by
    rw [hBp]
    have : Q.M * (Q.u + δ') ≤ (1 + Q.cδ) * Q.Zq := by
      have a1 : Q.M * Q.u ≤ Q.M * Real.sqrt Q.u := mul_le_mul_of_nonneg_left hsu hM
      have a2 : Q.M * δ' ≤ Q.cδ * (Q.M * Q.ε) := by
        have := mul_le_mul_of_nonneg_left (hd1.trans hd2) hM; linarith
      have a3 : 0 ≤ Q.M * Real.sqrt Q.u := by positivity
      have a4 : 0 ≤ Q.M * Q.ε := by unfold ColSetting.ε; positivity
      nlinarith
    have hCm0 : 0 ≤ Cm := by linarith
    calc Q.M * (Cm * (Q.u + δ')) = Cm * (Q.M * (Q.u + δ')) := by ring
      _ ≤ Cm * ((1 + Q.cδ) * Q.Zq) := mul_le_mul_of_nonneg_left this hCm0
      _ = _ := by ring
  have k2 : Q.Brest * Q.M0 ≤ (2 ^ (Q.P.F + 1) + 12 * 4 ^ Q.P.b * Q.C1) * Q.Zq := by
    have e : Q.Brest = (2 ^ (Q.P.F + 1) + 12 * 4 ^ Q.P.b * Q.C1) * (1 / 2 ^ Q.P.W₀) := by
      unfold ColSetting.Brest; ring
    rw [e]
    have h1 := inv_pow_le_eps1 Q.P.W₀ Q.Km
    have : (0 : ℝ) ≤ 2 ^ (Q.P.F + 1) + 12 * 4 ^ Q.P.b * Q.C1 := by positivity
    calc (2 ^ (Q.P.F + 1) + 12 * 4 ^ Q.P.b * Q.C1) * (1 / 2 ^ Q.P.W₀) * Q.M0
        ≤ (2 ^ (Q.P.F + 1) + 12 * 4 ^ Q.P.b * Q.C1) * Q.ε * Q.M0 := by
          unfold ColSetting.ε; gcongr
      _ = (2 ^ (Q.P.F + 1) + 12 * 4 ^ Q.P.b * Q.C1) * (Q.M0 * Q.ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hZ2 this
  have k3 : Q.M * Real.sqrt (2 * Q.Bp) ≤ 2 * (Cm * (1 + Q.cδ)) * Q.Zq := by
    rw [hBp, show 2 * (Cm * (Q.u + δ')) = (2 * Cm) * (Q.u + δ') by ring,
      Real.sqrt_mul (by linarith)]
    have s1 : Real.sqrt (2 * Cm) ≤ 2 * Cm := sqrt_le_self_of_one_le (by linarith)
    have s2 : Real.sqrt (Q.u + δ') ≤ Real.sqrt Q.u + Q.cδ * Q.ε :=
      (sqrt_add_le' _ _ hu0 hδ'0).trans (by linarith)
    have s3 : Q.M * (Real.sqrt Q.u + Q.cδ * Q.ε) ≤ (1 + Q.cδ) * Q.Zq := by
      have a4 : 0 ≤ Q.M * Q.ε := by unfold ColSetting.ε; positivity
      have a3 : 0 ≤ Q.M * Real.sqrt Q.u := by positivity
      nlinarith
    have hs0 : 0 ≤ Real.sqrt (Q.u + δ') := Real.sqrt_nonneg _
    calc Q.M * (Real.sqrt (2 * Cm) * Real.sqrt (Q.u + δ'))
        ≤ Q.M * ((2 * Cm) * (Real.sqrt Q.u + Q.cδ * Q.ε)) := by
          apply mul_le_mul_of_nonneg_left _ hM
          exact mul_le_mul s1 s2 hs0 (by linarith)
      _ = 2 * Cm * (Q.M * (Real.sqrt Q.u + Q.cδ * Q.ε)) := by ring
      _ ≤ 2 * Cm * ((1 + Q.cδ) * Q.Zq) := mul_le_mul_of_nonneg_left s3 (by linarith)
      _ = _ := by ring
  have k4 : Q.M0 * Real.sqrt Q.Trest ≤ (2 ^ (Q.P.F + 1) + 4 ^ Q.P.b * 6 * Q.C1) * Q.Zq := by
    have hc1 : (1 : ℝ) ≤ 2 ^ (Q.P.F + 1) := one_le_pow₀ (by norm_num)
    have hc2 : (1 : ℝ) ≤ 4 ^ Q.P.b * 6 * Q.C1 := by
      rw [Q.C1_eq]
      have : (3 : ℝ) ≤ Q.C1n := by
        unfold ColSetting.C1n; push_cast; nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) (Q.P.F + 3)]
      have : (1 : ℝ) ≤ 4 ^ Q.P.b := one_le_pow₀ (by norm_num)
      nlinarith
    have hy0 : (0 : ℝ) ≤ 1 / 2 ^ Q.P.W₀ := by positivity
    have t1 : Real.sqrt (2 ^ (Q.P.F + 1) / 2 ^ Q.P.W₀) ≤ 2 ^ (Q.P.F + 1) * Q.ε := by
      rw [div_eq_mul_one_div]
      refine (sqrt_mul_le_of_one_le hc1 hy0).trans ?_
      exact mul_le_mul_of_nonneg_left (sqrt_inv_pow_le_eps1 _ _) (by positivity)
    have t2 : Real.sqrt (Real.sqrt (4 ^ Q.P.b * 6 * Q.C1 / 2 ^ Q.P.W₀)) ≤
        4 ^ Q.P.b * 6 * Q.C1 * Q.ε := by
      rw [div_eq_mul_one_div]
      have u1 := sqrt_mul_le_of_one_le hc2 hy0
      have u2 : Real.sqrt (Real.sqrt (4 ^ Q.P.b * 6 * Q.C1 * (1 / 2 ^ Q.P.W₀))) ≤
          Real.sqrt (4 ^ Q.P.b * 6 * Q.C1 * Real.sqrt (1 / 2 ^ Q.P.W₀)) := Real.sqrt_le_sqrt u1
      refine u2.trans ((sqrt_mul_le_of_one_le hc2 (Real.sqrt_nonneg _)).trans ?_)
      exact mul_le_mul_of_nonneg_left (sqrt_sqrt_inv_pow_le_eps1 _ _) (by positivity)
    have hT : Real.sqrt Q.Trest ≤ (2 ^ (Q.P.F + 1) + 4 ^ Q.P.b * 6 * Q.C1) * Q.ε := by
      unfold ColSetting.Trest
      refine (sqrt_add_le' _ _ (by positivity) (by positivity)).trans ?_
      have := add_le_add t1 t2; linarith
    calc Q.M0 * Real.sqrt Q.Trest ≤ Q.M0 * ((2 ^ (Q.P.F + 1) + 4 ^ Q.P.b * 6 * Q.C1) * Q.ε) :=
          mul_le_mul_of_nonneg_left hT hM0
      _ = (2 ^ (Q.P.F + 1) + 4 ^ Q.P.b * 6 * Q.C1) * (Q.M0 * Q.ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hZ2 (by positivity)
  refine ⟨?_, ?_, hZ2⟩
  · have e : (2 * (Cm * (1 + Q.cδ)) + (2 ^ (Q.P.F + 1) + 12 * 4 ^ Q.P.b * Q.C1)) * Q.Zq =
        2 * (Cm * (1 + Q.cδ) * Q.Zq) + (2 ^ (Q.P.F + 1) + 12 * 4 ^ Q.P.b * Q.C1) * Q.Zq := by ring
    rw [e]; linarith
  · have e : (2 * (Cm * (1 + Q.cδ)) + (2 ^ (Q.P.F + 1) + 4 ^ Q.P.b * 6 * Q.C1)) * Q.Zq =
        2 * (Cm * (1 + Q.cδ)) * Q.Zq + (2 ^ (Q.P.F + 1) + 4 ^ Q.P.b * 6 * Q.C1) * Q.Zq := by ring
    rw [e]; linarith

/-- The small-`m` term: `‖Σ_{m ≤ V} c(m) E(m)‖ ≤ V M₀` for `|c| ≤ 1` supported on `[1, V]`. -/
lemma small_term (L U V : ℕ) (c : ℕ → ℝ) (hc : ∀ m, |c m| ≤ 1) (hc0 : ∀ m, V < m → c m = 0) :
    ‖∑ m ∈ oddSet Q.P.n L U, ((c m : ℝ) : ℂ) * Q.E m‖ ≤ (V : ℝ) * Q.M0 := by
  have hM0 := Q.hM0
  refine (norm_sum_le _ _).trans ?_
  have hpt : ∀ m ∈ oddSet Q.P.n L U, ‖((c m : ℝ) : ℂ) * Q.E m‖ ≤
      if 1 ≤ m ∧ m ≤ V then Q.M0 else 0 := by
    intro m hm
    have hm' := hm
    simp only [oddSet, mem_filter, mem_range] at hm'
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    split_ifs with h
    · calc |c m| * ‖Q.E m‖ ≤ 1 * Q.M0 :=
            mul_le_mul (hc m) (Q.hE m (mem_range.2 hm'.1) hm'.2.2.2) (norm_nonneg _) (by norm_num)
        _ = Q.M0 := one_mul _
    · have : V < m := by omega
      rw [hc0 m this]; simp
  refine (sum_le_sum hpt).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hc : (((oddSet Q.P.n L U).filter (fun m => 1 ≤ m ∧ m ≤ V)).card : ℝ) ≤ V := by
    have : (oddSet Q.P.n L U).filter (fun m => 1 ≤ m ∧ m ≤ V) ⊆ Icc 1 V := by
      intro m hm
      exact mem_Icc.2 (mem_filter.1 hm).2
    have := card_le_card this
    rw [Nat.card_Icc, Nat.add_sub_cancel] at this
    exact_mod_cast this
  exact mul_le_mul_of_nonneg_right hc hM0

lemma two_pow_le_eps (v : ℕ) (hv : v + Q.P.W₀ ≤ Q.P.n) :
    (2 : ℝ) ^ v ≤ 2 ^ Q.P.n * Q.ε := by
  have := inv_pow_le_eps1 Q.P.W₀ Q.Km
  have h2 : (2 : ℝ) ^ v * 2 ^ Q.P.W₀ ≤ 2 ^ Q.P.n := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hv
  have h3 : (2 : ℝ) ^ v = 2 ^ Q.P.n * (2 ^ v / 2 ^ Q.P.n) := by field_simp
  rw [h3]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ this
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith

/-- The numerical collection: three bilinear pieces against `36 (n + 3) Br`. -/
lemma collect_num (P Z A1 A2 C n : ℝ) (hn : 1 ≤ n) (hP : 0 ≤ P) (hZ : 0 ≤ Z) (hA1 : 0 ≤ A1)
    (hC : 0 ≤ C) (hCA : 6 * C ≤ A2)
    (s t2 t3 : ℝ) (hs : s ≤ 2 * P * Z)
    (ht2 : t2 ≤ (n + 1) * (n * P * (2 * (n + 3) * (A1 * Z) + 24 * C * (n + 3) ^ 3 * Z)))
    (ht3 : t3 ≤ (n + 1) * ((n + 2) ^ 3 * P * (A2 * Z))) :
    s + t2 + t3 ≤ 36 * (n + 3) * (P * (n + 2 * ((n + 1) * (n * n * A1)) +
      (n + 1) * ((n + 2) ^ 3 * A2)) * Z) := by
  set Br := n + 2 * ((n + 1) * (n * n * A1)) + (n + 1) * ((n + 2) ^ 3 * A2) with hBr
  have hA2 : 0 ≤ A2 := by linarith
  have hT0 : 0 ≤ (n + 1) * ((n + 2) ^ 3 * A2) := by positivity
  have hB20 : 0 ≤ 2 * ((n + 1) * (n * n * A1)) := by positivity
  have hBr1 : 1 ≤ Br := by rw [hBr]; linarith
  have hPZ : 0 ≤ P * Z := mul_nonneg hP hZ
  -- the coefficient inequality
  have c1 : (2 : ℝ) ≤ 2 * (n + 3) * Br := by nlinarith
  have c2 : (n + 1) * n * (2 * (n + 3) * A1) ≤ (n + 3) * Br := by
    have : (n + 1) * n * (2 * (n + 3) * A1) ≤ (n + 3) * (2 * ((n + 1) * (n * n * A1))) := by
      have hnn : n ≤ n * n := by nlinarith
      have h0 : 0 ≤ (n + 1) * (2 * (n + 3) * A1) := by positivity
      nlinarith
    have : (n + 3) * (2 * ((n + 1) * (n * n * A1))) ≤ (n + 3) * Br := by
      apply mul_le_mul_of_nonneg_left _ (by linarith); rw [hBr]; linarith
    linarith
  have c3 : (n + 1) * n * (24 * C * (n + 3) ^ 3) ≤ 32 * (n + 3) * Br := by
    have h1 : (n + 3) ^ 3 ≤ 8 * (n + 2) ^ 3 := by
      have : n + 3 ≤ 2 * (n + 2) := by linarith
      have := pow_le_pow_left₀ (by linarith) this 3
      nlinarith
    have h2 : 24 * C ≤ 4 * A2 := by linarith
    have h3 : (n + 1) * n * (24 * C * (n + 3) ^ 3) ≤ (n + 1) * n * (4 * A2 * (8 * (n + 2) ^ 3)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul h2 h1 (by positivity) (by positivity)
    have h4 : (n + 1) * n * (4 * A2 * (8 * (n + 2) ^ 3)) = 32 * n * ((n + 1) * ((n + 2) ^ 3 * A2)) := by
      ring
    have h5 : 32 * n * ((n + 1) * ((n + 2) ^ 3 * A2)) ≤ 32 * (n + 3) * Br := by
      apply mul_le_mul (by linarith) (by rw [hBr]; linarith) hT0 (by linarith)
    linarith
  have c4 : (n + 1) * ((n + 2) ^ 3 * A2) ≤ (n + 3) * Br := by
    have : (n + 1) * ((n + 2) ^ 3 * A2) ≤ Br := by rw [hBr]; linarith
    nlinarith
  have hcoef : 2 + ((n + 1) * n * (2 * (n + 3) * A1) + (n + 1) * n * (24 * C * (n + 3) ^ 3)) +
      (n + 1) * ((n + 2) ^ 3 * A2) ≤ 36 * (n + 3) * Br := by linarith
  have e : 2 * P * Z + (n + 1) * (n * P * (2 * (n + 3) * (A1 * Z) + 24 * C * (n + 3) ^ 3 * Z)) +
      (n + 1) * ((n + 2) ^ 3 * P * (A2 * Z)) =
      (2 + ((n + 1) * n * (2 * (n + 3) * A1) + (n + 1) * n * (24 * C * (n + 3) ^ 3)) +
        (n + 1) * ((n + 2) ^ 3 * A2)) * (P * Z) := by ring
  have := mul_le_mul_of_nonneg_right hcoef hPZ
  calc s + t2 + t3 ≤ 2 * P * Z + (n + 1) * (n * P * (2 * (n + 3) * (A1 * Z) +
        24 * C * (n + 3) ^ 3 * Z)) + (n + 1) * ((n + 2) ^ 3 * P * (A2 * Z)) := by linarith
    _ ≤ 36 * (n + 3) * Br * (P * Z) := by rw [e]; exact this
    _ = _ := by ring

end TauI

open TauI in
/-- **`SignedCollected` for `μ`** (v4.3 ll. 1027–1061 for `ν = μ`). -/
theorem collected_mob : SignedCollected weightMob := by
  intro Q L U uE vE hL hu hv hI2 huv hu1 hVW
  have hn1 := Q.n_pos
  have hnR : (1 : ℝ) ≤ Q.P.n := by exact_mod_cast hn1
  have hM0 := Q.hM0
  have hM := Q.hM
  have hS : ∀ m ∈ oddSet Q.P.n L U, 1 ≤ m ∧ m ≤ 2 ^ Q.P.n := by
    intro m hm
    simp only [oddSet, mem_filter, mem_range] at hm
    exact ⟨by omega, hm.1.le⟩
  have hT := mob_triangle (2 ^ vE) Q.E (oddSet Q.P.n L U) (2 ^ Q.P.n) hS
  obtain ⟨hp1, hp2, hZ2⟩ := pieces Q hu1
  have hε := eps1_pos Q.P.W₀ Q.Km
  -- small term
  have hsm : 2 * ‖∑ m ∈ oddSet Q.P.n L U, ((muLe (2 ^ vE) m : ℝ) : ℂ) * Q.E m‖ ≤
      2 * 2 ^ Q.P.n * Q.Zq := by
    have h1 := small_term Q L U (2 ^ vE) (fun m => muLe (2 ^ vE) m)
      (fun m => by
        show |(if m ≤ 2 ^ vE then ((ArithmeticFunction.moebius m : ℤ) : ℝ) else 0)| ≤ 1
        split_ifs
        · exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        · simp)
      (fun m hm => by
        show (if m ≤ 2 ^ vE then ((ArithmeticFunction.moebius m : ℤ) : ℝ) else 0) = 0
        rw [if_neg (by omega)])
    have h2 := two_pow_le_eps Q vE hVW
    push_cast at h1
    have h3 : (2 : ℝ) ^ vE * Q.M0 ≤ 2 ^ Q.P.n * Q.Zq := by
      calc (2 : ℝ) ^ vE * Q.M0 ≤ 2 ^ Q.P.n * Q.ε * Q.M0 := mul_le_mul_of_nonneg_right h2 hM0
        _ = 2 ^ Q.P.n * (Q.M0 * Q.ε) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hZ2 (by positivity)
    linarith
  -- Type I
  have hAmax : 2 ^ (2 * vE) ≤ 2 ^ Q.P.n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsmallI : ∀ i, 2 ^ i ≤ 2 ^ (2 * vE) → i + 3 * Q.P.l + Q.Lam0 + Q.P.W₀ ≤ Q.P.n := by
    intro i hi
    have := (Nat.pow_le_pow_iff_right (by norm_num)).1 hi
    omega
  have hal : ∀ a, a ≤ 2 ^ (2 * vE) → a * 2 ^ Q.P.l ≤ 2 ^ Q.P.n := by
    intro a ha
    calc a * 2 ^ Q.P.l ≤ 2 ^ (2 * vE) * 2 ^ Q.P.l := Nat.mul_le_mul_right _ ha
      _ = 2 ^ (2 * vE + Q.P.l) := (pow_add 2 (2 * vE) Q.P.l).symm
      _ ≤ 2 ^ Q.P.n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hTI := typeI_total_tau Q (2 ^ (2 * vE)) hAmax hsmallI
    (fun a => (muLe (2 ^ vE) * muLe (2 ^ vE)) a)
    (fun a => abs_muLe_muLe_le _ a)
    (fun a ha => muLe_muLe_eq_zero (by rw [← pow_add, ← two_mul]; exact ha))
    (fun a => ‖∑ b ∈ col Q.P.n L U a,
      (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) b : ℝ) : ℂ) * Q.E (a * b)‖)
    (fun _ => norm_nonneg _)
    (fun a ha => by simp [col_even_empty _ _ _ _ ha])
    (fun i a _ ho haA hg => Q.row_one i a ho (hal a haA) hg L U)
    (fun a ha1 _ => Q.row_trivial a (by omega) L U
      (fun b => (ArithmeticFunction.zeta : ArithmeticFunction ℝ) b)
      (fun b hb => by
        rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
        split_ifs <;> simp [hnR]))
  have hsq : Q.M0 * Real.sqrt (1 / 2 ^ Q.P.W₀) ≤ Q.Zq :=
    (mul_le_mul_of_nonneg_left (sqrt_inv_pow_le_eps1 _ _) hM0).trans hZ2
  have hTI' : ∑ a ∈ Icc 1 (2 ^ Q.P.n), |(muLe (2 ^ vE) * muLe (2 ^ vE)) a| *
      ‖∑ b ∈ col Q.P.n L U a,
        (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) b : ℝ) : ℂ) * Q.E (a * b)‖ ≤
      ((Q.P.n : ℝ) + 1) * (Q.P.n * 2 ^ Q.P.n * (2 * ((Q.P.n : ℝ) + 3) *
        ((2 * (colMass Q.P.b Q.P.n Q.Km * (1 + Q.cδ)) +
          (2 ^ (Q.P.F + 1) + 12 * 4 ^ Q.P.b * Q.C1)) * Q.Zq) +
        24 * 4 ^ Q.P.b * Q.C1 * ((Q.P.n : ℝ) + 3) ^ 3 * Q.Zq)) := by
    refine hTI.trans ?_
    have hC := Q.C1_nonneg
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left hp1 (by positivity)
    · calc 24 * 4 ^ Q.P.b * Q.C1 * ((Q.P.n : ℝ) + 3) ^ 3 * Q.M0 * Real.sqrt (1 / 2 ^ Q.P.W₀)
          = 24 * 4 ^ Q.P.b * Q.C1 * ((Q.P.n : ℝ) + 3) ^ 3 * (Q.M0 * Real.sqrt (1 / 2 ^ Q.P.W₀)) := by
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)
  -- Type II
  have hTII := Q.typeII_total L U uE vE (fun a => muGt (2 ^ vE) a)
    (fun b => (muGt (2 ^ vE) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b)
    (fun a => (abs_muGt_le_one _ a).trans hnR)
    (fun a ha => muGt_eq_zero (ha.trans (Nat.pow_le_pow_right (by norm_num) huv)))
    (fun b => abs_muGt_zeta_le _ b) (fun b hb => muGt_zeta_eq_zero hb) hu hv
  have hTII' := hTII.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hp2 (by positivity)) (by positivity))
  -- assemble
  refine hT.trans ?_
  have hC := Q.C1_nonneg
  have hcm := one_le_colMass Q.P.b Q.P.n Q.Km (by unfold ColSetting.Km; have := Q.hD; omega)
  have hcδ : (0 : ℝ) ≤ Q.cδ := by positivity
  have h := collect_num (2 ^ Q.P.n) Q.Zq
    (2 * (colMass Q.P.b Q.P.n Q.Km * (1 + Q.cδ)) + (2 ^ (Q.P.F + 1) + 12 * 4 ^ Q.P.b * Q.C1))
    (2 * (colMass Q.P.b Q.P.n Q.Km * (1 + Q.cδ)) + (2 ^ (Q.P.F + 1) + 4 ^ Q.P.b * 6 * Q.C1))
    (4 ^ Q.P.b * Q.C1) Q.P.n hnR (by positivity) Q.Zq_nonneg (by positivity) (by positivity)
    (by have : (0 : ℝ) ≤ 2 * (colMass Q.P.b Q.P.n Q.Km * (1 + Q.cδ)) + 2 ^ (Q.P.F + 1) := by
          positivity
        linarith)
    _ _ _ hsm (by refine hTI'.trans (le_of_eq ?_); ring) hTII'
  have hBr0 : 0 ≤ Brk Q := by
    have hcm0 : (0 : ℝ) ≤ colMass Q.P.b Q.P.n Q.Km := by linarith
    have hX : (0 : ℝ) ≤ 2 * (colMass Q.P.b Q.P.n Q.Km * (1 + Q.cδ)) :=
      mul_nonneg (by norm_num) (mul_nonneg hcm0 (by positivity))
    have hA1 : (0 : ℝ) ≤ 2 * (colMass Q.P.b Q.P.n Q.Km * (1 + Q.cδ)) +
        (2 ^ (Q.P.F + 1) + 12 * 4 ^ Q.P.b * Q.C1) := add_nonneg hX (by positivity)
    have hA2 : (0 : ℝ) ≤ 2 * (colMass Q.P.b Q.P.n Q.Km * (1 + Q.cδ)) +
        (2 ^ (Q.P.F + 1) + 4 ^ Q.P.b * 6 * Q.C1) := add_nonneg hX (by positivity)
    unfold Brk; positivity
  have hPBZ : 0 ≤ 2 ^ Q.P.n * Brk Q * Q.Zq := mul_nonneg (by positivity) Q.Zq_nonneg
  refine h.trans ?_
  have e : 36 * ((Q.P.n : ℝ) + 3) * (2 ^ Q.P.n * ((Q.P.n : ℝ) +
      2 * (((Q.P.n : ℝ) + 1) * (Q.P.n * Q.P.n * (2 * (colMass Q.P.b Q.P.n Q.Km * (1 + Q.cδ)) +
        (2 ^ (Q.P.F + 1) + 12 * 4 ^ Q.P.b * Q.C1)))) +
      ((Q.P.n : ℝ) + 1) * (((Q.P.n : ℝ) + 2) ^ 3 *
        (2 * (colMass Q.P.b Q.P.n Q.Km * (1 + Q.cδ)) + (2 ^ (Q.P.F + 1) + 4 ^ Q.P.b * 6 * Q.C1))))
        * Q.Zq) = 36 * ((Q.P.n : ℝ) + 3) * (2 ^ Q.P.n * Brk Q * Q.Zq) := by
    unfold Brk; ring
  rw [e]
  have h3 : 36 * ((Q.P.n : ℝ) + 3) ≤ 36 * ((Q.P.n : ℝ) + 3) ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_right h3 hPBZ

end

end SignedE

#print axioms SignedE.collected_mob
