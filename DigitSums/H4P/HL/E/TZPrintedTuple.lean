import DigitSums.H4P.HL.E.TZPrintedMain

/-!
# `tz18T_of_printed : TZ18_Thm2_6_printed → R9f.TZ18_Thm2_6T`

The tuple form of [TZ18, Thm 2.6] used in the proof of [TZ18, Prop. 3.4] (tex l.820–823), derived
from the printed single-function Theorem 2.6 (see `TZPrintedMain` for the argument).
Parameter choices, for `n = 2^D`:
`η = (ε²/2)^n / (2·3^n)`, `K₁ = ⌈max(K_thr(η), 1)⌉` (printed theorem at accuracy `η`),
`δ' = 3η/K₁`, `δ₂ = ε²/2`, `δ₃ = min(δ', δ₂/4, 1/2)`, `σ₀ = min(δ₃²/18, 1)`,
`p` a polynomial with `|p - clamp| < σ₀` on `[-3, 3]` (Weierstrass),
`n_max = ⌈2/δ₃²⌉ + 1` steps; `K_thr = max` of the size bounds `sz p K₁ n_max`; `A_thr` is the
printed `A_thr(K₁)`, `M_thr` the printed `M_thr(A)`, and `M₀, N` are passed through unchanged.
-/

open Finset

namespace H4P.HL.E.TZPrinted

open H4P.HL.E.R9f.CFZBox (avg abs_avg_le avg_le_avg avg_const_le_one boxDualGen)

set_option maxHeartbeats 1600000 in
/-- **The tuple form of [TZ18, Thm 2.6] from the printed single-function Theorem 2.6.** -/
theorem tz18T_of_printed (hP : TZ18_Thm2_6_printed) : R9f.TZ18_Thm2_6T := by
  intro d r D hd hr hD d₀ hd₀ hd₀d
  obtain ⟨Dthr, hDthr⟩ := hP d r D hd hr hD d₀ hd₀ hd₀d
  refine ⟨Dthr, fun Dstar hDs hDs1 ε hε => ?_⟩
  obtain ⟨η, hη0, hη3⟩ : ∃ η : ℝ, 0 < η ∧ 3 ^ (2 ^ D) * (2 * η) ≤ (ε ^ 2 / 2) ^ (2 ^ D) := by
    refine ⟨(ε ^ 2 / 2) ^ (2 ^ D) / (2 * 3 ^ (2 ^ D)), by positivity, le_of_eq ?_⟩
    field_simp
  obtain ⟨Kthr₁, hK₁⟩ := hDthr Dstar hDs hDs1 η hη0
  set K₁r : ℝ := max Kthr₁ 1 with hK₁r_def
  have hK₁r1 : 1 ≤ K₁r := le_max_right _ _
  obtain ⟨Athr, hA⟩ := hK₁ K₁r (le_max_left _ _) (by linarith)
  set K₁ : ℕ := ⌈K₁r⌉₊ with hK₁_def
  have hK₁r : K₁r ≤ K₁ := Nat.le_ceil _
  have hK₁pos : (0 : ℝ) < K₁ := by linarith
  set δ' : ℝ := 3 * η / K₁ with hδ'_def
  have hδ'0 : 0 < δ' := by positivity
  have hK₁δ : (K₁ : ℝ) * δ' / 3 ≤ η := le_of_eq (by rw [hδ'_def]; field_simp)
  set δ₂ : ℝ := ε ^ 2 / 2 with hδ₂_def
  set δ₃ : ℝ := min (min δ' (δ₂ / 4)) (1 / 2) with hδ₃_def
  have hδ₃ : 0 < δ₃ := lt_min (lt_min hδ'0 (by positivity)) (by norm_num)
  have hδ₃' : δ₃ ≤ δ' := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₃₂ : 4 * δ₃ ≤ δ₂ := by
    have : δ₃ ≤ δ₂ / 4 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hδ₃1 : δ₃ ≤ 1 / 2 := min_le_right _ _
  set σ₀ : ℝ := min (δ₃ ^ 2 / 18) 1 with hσ₀_def
  have hσ0 : 0 < σ₀ := lt_min (by positivity) one_pos
  have hσ1 : σ₀ ≤ 1 := min_le_right _ _
  have hσδ : 18 * σ₀ ≤ δ₃ ^ 2 := by
    have : σ₀ ≤ δ₃ ^ 2 / 18 := min_le_left _ _
    linarith
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-3) 3 clamp1
    continuous_clamp1.continuousOn σ₀ hσ0
  set nmax : ℕ := ⌈2 / δ₃ ^ 2⌉₊ + 1 with hnmax_def
  have hn : 1 < (nmax : ℝ) * (δ₃ ^ 2 / 2) := by
    have h1 : 2 / δ₃ ^ 2 ≤ ⌈2 / δ₃ ^ 2⌉₊ := Nat.le_ceil _
    have h2 : (nmax : ℝ) = ⌈2 / δ₃ ^ 2⌉₊ + 1 := by rw [hnmax_def]; push_cast; ring
    have h3 : (2 / δ₃ ^ 2) * (δ₃ ^ 2 / 2) = 1 := by field_simp
    have h4 : 0 < δ₃ ^ 2 / 2 := by positivity
    rw [h2]; nlinarith
  set Kf : ℕ := max (sz p K₁ nmax).1 (sz p K₁ nmax).2 with hKf_def
  refine ⟨(Kf : ℝ), fun K hK => ⟨Athr, fun A hAA P hPne hPdeg hPcoef => ?_⟩⟩
  obtain ⟨Mthr, hM⟩ := hA A hAA
  refine ⟨Mthr, fun M hMM M₀ hM₀1 hM₀2 N _ hN f hf => ?_⟩
  set L : ℝ := A ^ (-(2 * (Dstar : ℝ))) * M ^ d₀ with hL_def
  set Hs := Fintype.piFinset fun _ : Fin r => R9f.nI M₀ with hHs_def
  set a : (Fin r → ℤ) → Fin D → ℤ := fun h j => MvPolynomial.eval h (P j) with ha_def
  set S : Fin D → Finset ℤ := fun _ => R9f.dI (-M) M with hS_def
  set Fw : ZMod N → ℝ := fun x => avg Hs (fun h => boxDualGen (a h) S f x) with hFw_def
  have hFw : ∀ x, |Fw x| ≤ 1 := by
    intro x
    refine (abs_avg_le _ _).trans ((avg_le_avg fun h _ => ?_).trans (avg_const_le_one _))
    exact R9f.abs_dualT_le_one (a h) S f hf x
  obtain ⟨l, hl, hl2, hT⟩ := energy_final Dstar L (A ^ Dstar) Fw hFw K₁ hδ₃ hδ₃' hδ₃₂ hδ₃1
    hσ0.le hσ1 hσδ p hp nmax hn
  obtain ⟨k, c, kk, q, g, hk, hc, hkk, hq, hg, hev⟩ := repOK_fin (Dstar := Dstar) (L := L) hl
  have hKfK : ∀ m : ℕ, m ≤ Kf → (m : ℝ) ≤ K := fun m hm =>
    (show (m : ℝ) ≤ Kf by exact_mod_cast hm).trans hK
  refine ⟨k, c, kk, q, g, hKfK k (hk.trans (le_max_left _ _)), hc,
    fun i => hKfK (kk i) ((hkk i).trans (le_max_right _ _)), hq, hg, ?_⟩
  -- the approximation
  have hApprox : ∀ v : ZMod N → ℝ, (∀ x, |v x| ≤ 1) →
      ∃ (k : ℕ) (c : Fin k → ℝ) (kk : Fin k → ℕ) (q : (i : Fin k) → Fin (kk i) → ℕ)
        (g : (i : Fin k) → Fin (kk i) → ZMod N → ℝ),
        (k : ℝ) ≤ K₁ ∧ (∀ i, |c i| ≤ 1) ∧ (∀ i, (kk i : ℝ) ≤ K₁) ∧
        (∀ i j, 1 ≤ q i j ∧ (q i j : ℝ) ≤ A ^ Dstar) ∧ (∀ i j x, |g i j x| ≤ 1) ∧
        R9f.L2 (fun x => avg Hs (fun h => boxDualGen (a h) S (fun _ => v) x) -
          ∑ i, c i * ∏ j, R9f.dual (m := Dstar) (fun _ => (q i j : ℤ)) (fun _ => R9f.nI L)
            (g i j) x) ≤ η := by
    intro v hv
    obtain ⟨k', c', kk', q', g', hk', hc', hkk', hq', hg', hlet⟩ :=
      hM P (fun j => ⟨hPne j, hPdeg j⟩) hPcoef M hMM M₀ hM₀1 hM₀2 N hN v hv
    obtain ⟨_, hL2'⟩ := hlet
    exact ⟨k', c', kk', q', g', hk'.trans hK₁r, hc', fun i => (hkk' i).trans hK₁r, hq', hg', hL2'⟩
  have hmain := term_small hD Hs a S f hf L (A ^ Dstar) K₁ hη0.le hδ'0.le hK₁δ hη3 le_rfl hε.le
    hApprox (repEv Dstar L l) hl2 hT
  refine ⟨fun x => ?_, ?_⟩
  · show |∑ i, c i * ∏ j, R9f.dual (m := Dstar) (fun _ => (q i j : ℤ))
      (fun _ => R9f.nI L) (g i j) x| ≤ 2
    rw [← hev x]; exact hl2 x
  · have e : (fun x => avg Hs (fun h => boxDualGen (a h) S f x) - ∑ i, c i * ∏ j,
        R9f.dual (m := Dstar) (fun _ => (q i j : ℤ)) (fun _ => R9f.nI L) (g i j) x) =
        fun x => avg Hs (fun h => boxDualGen (a h) S f x) - repEv Dstar L l x := by
      funext x; rw [hev x]
    show R9f.L2 (fun x => avg Hs (fun h => boxDualGen (a h) S f x) - ∑ i, c i * ∏ j,
        R9f.dual (m := Dstar) (fun _ => (q i j : ℤ)) (fun _ => R9f.nI L) (g i j) x) ≤ ε
    rw [e]; exact hmain

end H4P.HL.E.TZPrinted

#print axioms H4P.HL.E.TZPrinted.tz18T_of_printed
