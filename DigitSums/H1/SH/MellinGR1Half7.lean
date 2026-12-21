import DigitSums.H1.SH.MellinGR1Half6

/-!
# Q13277, part 7: dyadic shells, the `|t| ≤ 1` piece, and the summed bound

`typeIISum`: the weighted sum `Σ(R,S)` of the Type II theorem for a `t`-set `S`.
`typeII_shell_saving`: dyadic shell `S = {T ≤ |t| ≤ 2T}` (hypothesis `W T ≤ 2π²|P|` discharged by
`mellin_dyadic_l2`).  `typeII_small_saving`: the piece `|t| ≤ 1` (needs `L ≤ π |P|`).
`typeII_kappa_half_summed`: `nR` dyadic `r`-blocks and `nT` dyadic `t`-shells plus the `|t| ≤ 1` piece:
total `≤ nR (nT+1) · 4 C Lg N^{1-c'}` with one `c' > 0` for all blocks.
-/
open Finset MeasureTheory Complex
noncomputable section
namespace DigitSums.H1.SH.R1Half

open Classical in
/-- `Σ(R, S) = ∑_{r ∈ Rs} φ(r)⁻¹ ∑*_{χ mod r} ∑_{ψ mod s} c_ψ ∫_S |F̃(t)| |A(χψ,t)| |B(χψ,t)| dt`. -/
def typeIISum (s M K : ℕ) (Rs : Finset ℕ) (S : Set ℝ) (a b : ℕ → ℂ)
    (c : DirichletCharacter ℂ s → ℝ) (Ft : ℝ → ℂ) : ℝ :=
  ∑ r ∈ Rs, (1 / (Nat.totient r : ℝ)) *
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
      ∑ ψ : DirichletCharacter ℂ s, c ψ * ∫ t in S,
        ‖Ft t‖ * ‖dpoly a M χ ψ t‖ * ‖dpoly b K χ ψ t‖

/-- dyadic `t`-shell -/
def shellSet (T : ℝ) : Set ℝ := {t : ℝ | T ≤ |t| ∧ |t| ≤ 2 * T}

lemma shellSet_meas (T : ℝ) : MeasurableSet (shellSet T) :=
  (measurableSet_le measurable_const (continuous_abs.measurable)).inter
    (measurableSet_le (continuous_abs.measurable) measurable_const)

lemma shellSet_sub {T : ℝ} : shellSet T ⊆ Set.Icc (-(2 * T)) (2 * T) := fun t ⟨_, h2⟩ => by
  constructor <;> linarith [abs_le.1 h2]

set_option maxHeartbeats 1600000 in
open Classical in
theorem typeII_summed_aux (CLS : ℝ) (hCLS : 0 < CLS) (hLS : CoreLam.LSHyp CLS)
    (h1 : C1_LargeSieve)
    {Φ : ℝ → ℂ} (hint : Integrable Φ) (hb : ∀ u, ‖Φ u‖ ≤ 1)
    {L : ℝ} (hL : 0 ≤ L) (hsupp : ∀ u, u ∉ Set.Icc 0 L → Φ u = 0)
    (P : Finset ℝ) (hloc : ∀ x y : ℝ, x ≤ y → (∀ p ∈ P, ¬ (x < p ∧ p ≤ y)) → Φ x = Φ y)
    (hLP : L ≤ Real.pi * P.card)
    (s M K : ℕ) (N U Lg : ℝ) (hs : 1 ≤ s) (hM : 1 ≤ M) (hK : 1 ≤ K)
    (hN : 1 ≤ N) (hU : 0 < U) (hLg : 0 ≤ Lg) (hMK : M ≤ K) (hMKN : (M : ℝ) * K ≤ 2 * N)
    (hUM : U ≤ M) (a b : ℕ → ℂ) (α β : ℝ) (hα : ∑ n ∈ Ioc M (2 * M), ‖a n‖ ^ 2 ≤ α)
    (hβ : ∑ n ∈ Ioc K (2 * K), ‖b n‖ ^ 2 ≤ β) (hαM : α ≤ M * Lg) (hβK : β ≤ K * Lg)
    (c : DirichletCharacter ℂ s → ℝ) (hc0 : ∀ ψ, 0 ≤ c ψ) (hc1 : ∑ ψ, c ψ ^ 2 ≤ 1)
    (Ft : ℝ → ℂ) (hFt : Continuous Ft) (hdom : ∀ t, ‖Ft t‖ ≤ ‖ft Φ t‖)
    {ρ u κ θ c' : ℝ} (e1 : 1 - ρ ≤ 1 - c') (e2 : 3 / 4 + κ / 2 ≤ 1 - c') (e3 : 1 - u / 2 ≤ 1 - c')
    (e4 : 1 / 2 + θ + κ / 2 ≤ 1 - c') (hsK : (s : ℝ) * P.card ≤ N ^ κ) (hUu : N ^ u ≤ U)
    (R : ℕ) (hR : 1 ≤ R) (hRρ : N ^ ρ ≤ R) (hRθ : (R : ℝ) ≤ N ^ θ) (Rs : Finset ℕ)
    (hRs : ∀ r ∈ Rs, R < r ∧ r ≤ 2 * R ∧ Nat.Coprime r s) :
    (∀ T : ℝ, 1 ≤ T → typeIISum s M K Rs (shellSet T) a b c Ft
        ≤ 4 * Real.sqrt (CLS * (16 * (2 * Real.pi * L) + 128 * Real.pi ^ 2)) * Lg * N ^ (1 - c')) ∧
    typeIISum s M K Rs (Set.Icc (-1) 1) a b c Ft
        ≤ 4 * Real.sqrt (CLS * (16 * (2 * Real.pi * L) + 128 * Real.pi ^ 2)) * Lg * N ^ (1 - c') := by
  obtain ⟨hA, hB⟩ := mellin_dyadic_l2 hint hb hL hsupp P hloc
  constructor
  · intro T hT
    have hT0 : 0 < T := by linarith
    have hWT : (∫ t in shellSet T, ‖ft Φ t‖ ^ 2) * T ≤ 2 * Real.pi ^ 2 * P.card := by
      have := hB T hT0
      rw [le_div_iff₀ hT0] at this
      exact this
    exact typeII_kappa_half_saving_of_exp CLS hCLS hLS h1 hint hb hL hsupp P hloc s R M K T N U Lg
      hs hR hM hK hT hN hU hLg hMK hMKN hUM Rs hRs a b α β hα hβ hαM hβK c hc0 hc1 (shellSet_meas T)
      shellSet_sub hWT Ft hFt hdom e1 e2 e3 e4 hRρ hRθ hUu hsK
  · have hsub : Set.Icc (-1 : ℝ) 1 ⊆ Set.Icc (-(2 * 1)) (2 * 1) := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hWT : (∫ t in Set.Icc (-1 : ℝ) 1, ‖ft Φ t‖ ^ 2) * 1 ≤ 2 * Real.pi ^ 2 * P.card := by
      have := hA 1
      simp only [Set.Icc] at this ⊢
      have hP : 2 * Real.pi * L ≤ 2 * Real.pi ^ 2 * P.card := by
        have := mul_le_mul_of_nonneg_left hLP (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        nlinarith
      linarith
    exact typeII_kappa_half_saving_of_exp CLS hCLS hLS h1 hint hb hL hsupp P hloc s R M K 1 N U Lg
      hs hR hM hK le_rfl hN hU hLg hMK hMKN hUM Rs hRs a b α β hα hβ hαM hβK c hc0 hc1 measurableSet_Icc
      hsub hWT Ft hFt hdom e1 e2 e3 e4 hRρ hRθ hUu hsK

set_option maxHeartbeats 1600000 in
open Classical in
/-- **`typeII_kappa_half` (summed form).** `nR` dyadic `r`-blocks `Rs j ⊆ (R_j, 2R_j]` with
`N^ρ ≤ R_j ≤ N^θ`, `nT` dyadic `t`-shells `T_k ≥ 1` and the piece `|t| ≤ 1`: for
`ρ, u > 0`, `κ < min (1-2θ) (1/2)` there is one `c' > 0` with
total `≤ nR (nT+1) · 4 C Lg N^{1-c'}`, `C = √(CLS (32π L + 128π²))`.  This is the statement of
Q13265 Theorem 1 (eq. typeII-summed) for the weight `F̃` dominated by `ft Φ`;
in particular it covers the paper range `κ < min (1-2θ) (1/3)`. -/
theorem typeII_kappa_half_summed (CLS : ℝ) (hCLS : 0 < CLS) (hLS : CoreLam.LSHyp CLS)
    (h1 : C1_LargeSieve)
    {Φ : ℝ → ℂ} (hint : Integrable Φ) (hb : ∀ u, ‖Φ u‖ ≤ 1)
    {L : ℝ} (hL : 0 ≤ L) (hsupp : ∀ u, u ∉ Set.Icc 0 L → Φ u = 0)
    (P : Finset ℝ) (hloc : ∀ x y : ℝ, x ≤ y → (∀ p ∈ P, ¬ (x < p ∧ p ≤ y)) → Φ x = Φ y)
    (hLP : L ≤ Real.pi * P.card)
    (s M K : ℕ) (N U Lg : ℝ) (hs : 1 ≤ s) (hM : 1 ≤ M) (hK : 1 ≤ K)
    (hN : 1 ≤ N) (hU : 0 < U) (hLg : 0 ≤ Lg) (hMK : M ≤ K) (hMKN : (M : ℝ) * K ≤ 2 * N)
    (hUM : U ≤ M) (a b : ℕ → ℂ) (α β : ℝ) (hα : ∑ n ∈ Ioc M (2 * M), ‖a n‖ ^ 2 ≤ α)
    (hβ : ∑ n ∈ Ioc K (2 * K), ‖b n‖ ^ 2 ≤ β) (hαM : α ≤ M * Lg) (hβK : β ≤ K * Lg)
    (c : DirichletCharacter ℂ s → ℝ) (hc0 : ∀ ψ, 0 ≤ c ψ) (hc1 : ∑ ψ, c ψ ^ 2 ≤ 1)
    (Ft : ℝ → ℂ) (hFt : Continuous Ft) (hdom : ∀ t, ‖Ft t‖ ≤ ‖ft Φ t‖)
    {ρ u κ θ : ℝ} (hρ : 0 < ρ) (hu : 0 < u) (hκθ : κ < min (1 - 2 * θ) (1 / 2))
    (hsK : (s : ℝ) * P.card ≤ N ^ κ) (hUu : N ^ u ≤ U)
    (nR nT : ℕ) (Rj : ℕ → ℕ) (Rsj : ℕ → Finset ℕ) (Tk : ℕ → ℝ)
    (hRj : ∀ j < nR, 1 ≤ Rj j ∧ N ^ ρ ≤ Rj j ∧ (Rj j : ℝ) ≤ N ^ θ)
    (hRsj : ∀ j < nR, ∀ r ∈ Rsj j, Rj j < r ∧ r ≤ 2 * Rj j ∧ Nat.Coprime r s)
    (hTk : ∀ k < nT, 1 ≤ Tk k) :
    ∃ c' : ℝ, 0 < c' ∧
      ∑ j ∈ range nR, (∑ k ∈ range nT, typeIISum s M K (Rsj j) (shellSet (Tk k)) a b c Ft
          + typeIISum s M K (Rsj j) (Set.Icc (-1) 1) a b c Ft)
        ≤ nR * (nT + 1) *
          (4 * Real.sqrt (CLS * (16 * (2 * Real.pi * L) + 128 * Real.pi ^ 2)) * Lg * N ^ (1 - c')) := by
  obtain ⟨c', hc', e1, e2, e3, e4⟩ := typeII_exponents_half (θ := θ) hρ hu hκθ
  refine ⟨c', hc', ?_⟩
  set Bd : ℝ := 4 * Real.sqrt (CLS * (16 * (2 * Real.pi * L) + 128 * Real.pi ^ 2)) * Lg * N ^ (1 - c') with hBd
  have hblock : ∀ j ∈ range nR, (∑ k ∈ range nT, typeIISum s M K (Rsj j) (shellSet (Tk k)) a b c Ft
          + typeIISum s M K (Rsj j) (Set.Icc (-1) 1) a b c Ft) ≤ (nT + 1) * Bd := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    obtain ⟨hR1, hRρ, hRθ⟩ := hRj j hj'
    have key := typeII_summed_aux CLS hCLS hLS h1 hint hb hL hsupp P hloc hLP s M K N U Lg hs hM hK hN hU hLg
      hMK hMKN hUM a b α β hα hβ hαM hβK c hc0 hc1 Ft hFt hdom e1 e2 e3 e4 hsK hUu (Rj j) hR1 hRρ hRθ
      (Rsj j) (hRsj j hj')
    have hs1 : ∑ k ∈ range nT, typeIISum s M K (Rsj j) (shellSet (Tk k)) a b c Ft ≤ nT * Bd := by
      calc _ ≤ ∑ k ∈ range nT, Bd := Finset.sum_le_sum fun k hk => key.1 (Tk k) (hTk k (Finset.mem_range.1 hk))
        _ = nT * Bd := by simp
    have := key.2
    nlinarith
  calc _ ≤ ∑ j ∈ range nR, ((nT + 1 : ℝ) * Bd) := Finset.sum_le_sum hblock
    _ = nR * (nT + 1) * Bd := by simp; ring

end DigitSums.H1.SH.R1Half

#print axioms DigitSums.H1.SH.R1Half.typeII_summed_aux
#print axioms DigitSums.H1.SH.R1Half.typeII_kappa_half_summed
