import Mathlib
import DigitSums.H4.IntPairQuadSkeleton
import DigitSums.H4.IntPC_cauchy_step

/-!
# Q8010b node `claimPQ_cauchy_step` (PR l.48, INT §6 ¶5 l.120; pair, `d = 2`)

Port of `IntPC_cauchy_step.lean` (pair, `d ≥ 3`) to `d = 2`. The per-scale, per-label step
`H4.IntP.claimP_cauchy_step_nu` is stated for an arbitrary INT `Ctx` (only `natDegree ≠ 0`, the
band facts `top ≤ p ≤ bot + 4Δν` and eq. (6) at the fixed `(x, M)`), so it is imported and applied
to the label context `(pcs ν K).lab (k_i)` (polynomial `P(k_i x)`, `natDegree = 2` as `k_i ≥ K ≥ 1`).
Input: the d = 2 pair eq. (6) on the support `Q2.W ≠ 0` (`claimPQ_eq6`). `μ/B` do not enter.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPQ

open H4.Int H4.IntP

noncomputable section

theorem claimPQ_cauchy_step_of (h_eq6 : claimPQ_eq6) : claimPQ_cauchy_step := by
  intro b hb P hd hlead γ hγ D u hu m E hE a0 c0 l' ha hc0 CP hCP
  obtain ⟨k0, hk⟩ := h_eq6 b hb P hd hlead γ hγ D u hu m E hE a0 c0 l' ha hc0 CP hCP
  refine ⟨k0, fun k hk0 hl => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk0 hl
  have hm : 1 ≤ m := hE.1
  have hlam : 0 < lam P.natDegree := by
    unfold lam
    rw [hd]; norm_num
  set Δ0 : ℝ := 2 * lam P.natDegree / (m : ℝ) ^ k with hΔ0
  have hΔ0pos : 0 < Δ0 := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  refine ⟨min η0 (Δ0 / 20), lt_min hη0 (by positivity), fun η1 hη1pos hη1lt => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 hη1pos (lt_of_lt_of_le hη1lt (min_le_left _ _))
  have hη1Δ : η1 ≤ Δ0 / 20 := (hη1lt.trans_le (min_le_right _ _)).le
  refine ⟨min χ0 1, lt_min hχ0 one_pos, fun χ hχpos hχlt => ?_⟩
  have eq6 := G χ hχpos (lt_of_lt_of_le hχlt (min_le_left _ _))
  have hχ1 : χ ≤ 1 := (hχlt.trans_le (min_le_right _ _)).le
  intro ν1 bands hbands
  obtain ⟨ν6, h6⟩ := eq6 ν1 bands hbands
  set pp : PPrm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpp
  have hDl : ∀ ν K, Dl P.natDegree (pp.at b ν K) = Δ0 := fun ν K => rfl
  -- the band count is bounded (as in `claim_L_growth_P`)
  set Hmax : ℕ := ⌈4 * (3 * (P.natDegree : ℝ) + 2) / Δ0⌉₊ with hHmax
  have hHb : ∀ ν, ν1 ≤ ν → CP + 1 ≤ ν → ∀ K, Kok b u ν K → (bands ν K).H ≤ Hmax := by
    intro ν hν hCPν K hK
    obtain ⟨hH1, hbot, htop, hcont, hlen⟩ := hbands ν hν K hK
    rw [hDl] at hlen
    have tele : ∀ n, n < (bands ν K).H → ∑ h ∈ Finset.range (n + 1),
        (((bands ν K).top h : ℝ) - (bands ν K).bot h) = (bands ν K).top n - (bands ν K).bot 0 := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [Finset.sum_range_succ, ih (by omega), hcont n (by omega)]
        ring
    have hsum := tele ((bands ν K).H - 1) (by omega)
    rw [show (bands ν K).H - 1 + 1 = (bands ν K).H by omega, htop, hbot] at hsum
    have hlow : ∀ h ∈ Finset.range (bands ν K).H,
        Δ0 * ν / 4 ≤ ((bands ν K).top h : ℝ) - (bands ν K).bot h :=
      fun h hh => (hlen h (Finset.mem_range.1 hh)).1
    have hcn := Finset.card_nsmul_le_sum _ _ _ hlow
    rw [Finset.card_range, nsmul_eq_mul, hsum] at hcn
    have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast (by omega : 1 ≤ ν)
    have hCPr : (CP : ℝ) + 1 ≤ ν := by exact_mod_cast hCPν
    obtain ⟨ht0, ht2⟩ := tv_bounds hb (by omega) (Kok_one_le hb hu hK) hK.2
    have hceil : ((⌈(P.natDegree : ℝ) * (1 + tv b ν K) * ν⌉₊ : ℕ) : ℝ)
        ≤ (P.natDegree : ℝ) * (1 + tv b ν K) * ν + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have htv : (P.natDegree : ℝ) * (1 + tv b ν K) * ν ≤ 3 * (P.natDegree : ℝ) * ν := by
      have : (1 + tv b ν K) ≤ 3 := by linarith
      have h0 : (0 : ℝ) ≤ P.natDegree * ν := by positivity
      nlinarith
    have hA : (0 : ℝ) ≤ ((2 * Aex ν : ℕ) : ℝ) := by positivity
    unfold topP at hcn
    push_cast at hcn hA hceil
    have hCPe : (((pp.at b ν K).CP : ℕ) : ℝ) = CP := rfl
    rw [hCPe] at hcn
    have key : ((bands ν K).H : ℝ) * (Δ0 * ν) ≤ 4 * ((3 * (P.natDegree : ℝ) + 2) * ν) := by
      nlinarith
    have hle : ((bands ν K).H : ℝ) ≤ 4 * (3 * (P.natDegree : ℝ) + 2) / Δ0 := by
      rw [le_div_iff₀ hΔ0pos]
      have hν0 : (0 : ℝ) < ν := by linarith
      nlinarith
    exact Nat.cast_le.1 (hle.trans (Nat.le_ceil _))
  set c40 : ℝ := χ ^ (2 * Hmax + 1) * η1 / 2 with hc40
  have hc40pos : 0 < c40 := by positivity
  refine ⟨c40, hc40pos, fun c4 hc4 hc4lt => ?_⟩
  set d : ℕ := P.natDegree with hdd
  obtain ⟨n1, hn1⟩ := claim_cauchy_step_large b hb c4 (4 * ((d * d ^ (Hmax + 1) : ℕ) : ℝ)) hc4
  obtain ⟨n2, hn2⟩ := claim_cauchy_step_large b hb Δ0 4 hΔ0pos
  obtain ⟨n3, hn3⟩ := claim_cauchy_step_large b hb (Δ0 / 20) 2 (by positivity)
  refine ⟨max (max ν1 ν6) (max (CP + 1) (max n1 (max n2 n3))), fun ν hν K hK => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hν6 : ν6 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνCP : CP + 1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνn1 : n1 ≤ ν := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hν
  have hνn2 : n2 ≤ ν := le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hν
  have hνn3 : n3 ≤ ν := le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hν
  have hHν : (bands ν K).H ≤ Hmax := hHb ν hν1 hνCP K hK
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  have hc40le : c40 ≤ η1 / 2 := by
    have : χ ^ (2 * Hmax + 1) ≤ 1 := pow_le_one₀ hχpos.le hχ1
    rw [hc40]; nlinarith
  intro x hx0 hx1 M hM k1 hk1 k2 hk2 hW ii
  set kk : ℕ := kOf k1 k2 ii with hkkdef
  have hkk : 1 ≤ kk := by
    have h1 : K ≤ k1 := (Finset.mem_Ico.1 hk1).1
    have h2 : K ≤ k2 := (Finset.mem_Ico.1 hk2).1
    simp only [hkkdef, kOf]
    split_ifs <;> omega
  have hdeg : (Pk P kk).natDegree = d := by
    unfold Pk
    rw [natDegree_comp, natDegree_C_mul_X _ (by exact_mod_cast (by omega : kk ≠ 0)), mul_one]
  have E6 := h6 ν hν6 K hK x hx0 hx1 M hM k1 hk1 k2 hk2 hW ii
  obtain ⟨-, -, -, -, hall⟩ := hbands ν hν1 K hK
  refine H4.IntP.claimP_cauchy_step_nu
    ((⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ : PCtx).lab kk) Δ0 hb ?_ c4 hc4 ?_ hΔ0pos hη1pos hη1Δ
    hχpos hχ1 ?_ ?_ ?_ (hn2 ν hνn2) (hn3 ν hνn3) x M E6
  · show (Pk P kk).natDegree ≠ 0
    rw [hdeg]; omega
  · intro h
    obtain ⟨-, -, htp, hpb, -⟩ := hall h.val h.isLt
    exact ⟨htp, hpb⟩
  · intro h
    show 2 * c4 ≤ χ * (χ ^ (2 * (h : ℕ)) * η1)
    have hhC : (h : ℕ) ≤ Hmax := le_trans (Nat.le_of_lt h.isLt) hHν
    have h1 : χ ^ (2 * Hmax + 1) ≤ χ ^ (2 * (h : ℕ) + 1) :=
      pow_le_pow_of_le_one hχpos.le hχ1 (by omega)
    have : χ * (χ ^ (2 * (h : ℕ)) * η1) = χ ^ (2 * (h : ℕ) + 1) * η1 := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_right h1 hη1pos.le
    rw [hc40] at hc4lt
    linarith
  · linarith
  · show 4 * ((((Pk P kk).natDegree * (Pk P kk).natDegree ^ ((bands ν K).H + 1) : ℕ)) : ℝ)
      ≤ ((b : ℝ) ^ ν) ^ c4
    rw [hdeg]
    have hd0 : 1 ≤ d := by omega
    have hKmono : (d * d ^ ((bands ν K).H + 1) : ℕ) ≤ d * d ^ (Hmax + 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd0 (by omega))
    have hKR : (((d * d ^ ((bands ν K).H + 1) : ℕ)) : ℝ) ≤ ((d * d ^ (Hmax + 1) : ℕ) : ℝ) := by
      exact_mod_cast hKmono
    have := hn1 ν hνn1
    linarith

end

end H4.IntPQ
