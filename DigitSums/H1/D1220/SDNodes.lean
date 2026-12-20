import DigitSums.H1.D1220.SDArith

/-!
# D1220 / prop:struct-decomp (row 4.4): `Node_StructDecomp` from the descent's output

Paper 1 v4.3, `prop:struct-decomp` (l.1475-1486), used at l.1522-1545 and l.1790-1815.  The
(b3) node `D1220.B3.Node_StructDecomp b r d` (B3Sampler.lean) is DERIVED here
(`node_structDecomp_of_descent`) from one node, `Node_Descent b r d`, which is the output of the
descent of `cor:base` (Section 3, l.453-1140) run with thresholds `k log n`, `K_0 = k' log n`,
exactly as the proof of prop:struct-decomp (l.1484) quotes it, before part (ii)'s conversion:

* `S2_High` (part (i), open node S2): at most `N_E` high/heavy parts in the grouped-radix sampler
  class with `M_E + M_{0,E} ≤ n^{m_E k+1}` and `u_E ≤ n^{-2(m_E+3)k}`, `0 ≤ m_E ≤ m_max`
  (l.1484, l.1535-1538: `M_E, M_0 ≪ n^{m_i k}`, `u ≤ n^{-cK_i k/2}`, `cK_i/4 > m_i + 3`; the
  implied constants are absorbed by `n ≥ n_1`, the `+1` in the exponent); the bad
  specializations bounded cellwise on exterior-collar cells, `μ ≤ n^{m_max k+1}`, with
  `∑_z μ_z M_z ≤ N n^{1-3k}` (l.1538-1541: expected bad mass `≪ n^{(m_i - cK_i/2)k}` per term).
* `S1_Light` (open node S1): on every descent top cell the light part is a combination of
  one-letter phases `e(∑_s f_s(ε_s)/r')` in radix `B = b^h` with `≤ K_0 ≤ k' log n` middle defects
  and mass `≤ n^{C_l k}` (`DescentOneLetterShape`, l.884-914 and l.1484 "On each fine cell, the
  light part has mass `n^{O(k)}` in exceptional one-letter phases ..."), denominator
  `r' = r'_b r_0`, `r'_b ∣ B^g`, `(r_0, b) = 1`, and `r_0 ∣ R_0` with `R_0` FIXED before `n, k`
  and `rad(R_0) ∣ r` (l.856, l.877-882: denominators divide `lcm(P, B^u)`, `P = M N_0`, a common
  multiple over the finite parameter choices; `M` and `N_0` are built from primes of `r` only).

What is proved (no sorry, no axioms):
* the conversion of part (ii)'s cylinders to the (b3) `TwCyl`/`TermWF` format (SDCyl.lean),
* the exponent bookkeeping, the choice `k = ⌈A'⌉ + 1`, and the trivial point-cylinder
  decomposition for `n < max(n_1, 3)` (SDArith.lean, SDCyl.lean),
* `node_structDecomp_of_descent : Node_Descent b r d → Node_StructDecomp b r d`.
-/

namespace D1220.SD

open scoped BigOperators Classical
open Finset D1220.B3

/-- **S2 (prop:struct-decomp (i))**: high and heavy-defect parts in the sampler class with the
paper's per-step bounds, and the bad specializations bounded cellwise.  Each high part is
`(E, M_E, M_{0,E}, u_E, m_E)`. -/
def S2_High (b h n nB b0 D S NE : ℕ) (w κs k mmax : ℝ) (cl : ℕ)
    (Es : List ((ℕ → ℂ) × ℝ × ℝ × ℝ × ℝ)) (l' : ℕ) (μ : ℕ → ℕ → ℝ) (Eb : ℕ → ℂ) : Prop :=
  Es.length ≤ NE ∧
  (∀ e ∈ Es, SamplerClass b h n nB b0 D S w κs e.2.1 e.2.2.1 e.2.2.2.1 e.1 ∧
    0 ≤ e.2.1 ∧ 0 ≤ e.2.2.1 ∧ 0 ≤ e.2.2.2.1 ∧ 0 ≤ e.2.2.2.2 ∧ e.2.2.2.2 ≤ mmax ∧
    e.2.1 + e.2.2.1 ≤ (n : ℝ) ^ (e.2.2.2.2 * k + 1) ∧
    e.2.2.2.1 ≤ (n : ℝ) ^ (-(2 * (e.2.2.2.2 + 3) * k))) ∧
  2 * l' ≤ n ∧ l' ≤ cl ∧ CellBad b n l' μ Eb ∧ (∀ τ ρ, μ τ ρ ≤ (n : ℝ) ^ (mmax * k + 1)) ∧
  cellMass b n l' μ ≤ ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (1 - 3 * k)

/-- **S1 (the descent's light branch)**: on every descent top cell (letters `[0,L0) ∪ [L1,nB)` of
radix `b^h` fixed, inside the collar `cl` of the (b3) top cells), the light part `Tl` is a
combination of one-letter phases with `≤ K_0 ≤ k' log n` middle defects, mass `≤ n^{C_l k}`,
denominator `r_b r_0` with `r_b ∣ b^{hg}`, `(r_0,b) = 1`, `r_0 ∣ R_0`. -/
def S1_Light (b h g n nB R0 cl : ℕ) (k k' Cl : ℝ) (Tl : ℕ → ℂ) : Prop :=
  ∃ (L0 L1 rb r0 K0 : ℕ) (Mass : ℝ),
    rb ∣ b ^ (h * g) ∧ 0 < rb ∧ Nat.Coprime r0 b ∧ 0 < r0 ∧ r0 ∣ R0 ∧
    L0 ≤ L1 ∧ L1 ≤ nB ∧ h * L0 ≤ cl ∧ n ≤ h * L1 + cl ∧
    (K0 : ℝ) ≤ k' * Real.log n ∧ 0 ≤ Mass ∧ Mass ≤ (n : ℝ) ^ (Cl * k) ∧
    DigitSums.H1.StructDecomp.DescentOneLetterShape b h n nB L0 L1 (rb * r0) K0 Mass Tl

/-- **`Node_Descent` (open; S1 + S2)**: the output of the descent of `cor:base` with thresholds
`k log n` and `K_0 = k' log n` on the top shell, as quoted in the proof of prop:struct-decomp
(l.1484) and at l.1522-1541.  Parameter order as in `Node_StructDecomp` (l.1525-1535): `ε`, then
`D, κ`, then the sampler width `w`, then `h, S, b_0, N_E` and the fixed denominators `g, R_0`
and `m_max`, then `k`; then `k'` (large in terms of `k`, so that the heavy part's
`e^{-cK_0}` fits the same form), the light-mass exponent `C_l` and the threshold `n_1`. -/
def Node_Descent (b r d : ℕ) : Prop :=
  2 ≤ b → 2 ≤ r → 1 ≤ d →
  ∀ ε : ℝ, 0 < ε → ε < 1 / 100 →
  ∃ (D : ℕ) (κs : ℝ), 2 ≤ D ∧ 0 < κs ∧ κs < 1 / 4 ∧
  ∀ w : ℝ, 0 < w → w < 1 →
  ∃ (h S b0 NE g R0 : ℕ) (mmax : ℝ), 1 ≤ h ∧ 0 ≤ mmax ∧ (∀ p : ℕ, p.Prime → p ∣ R0 → p ∣ r) ∧
  ∀ k : ℕ, 1 ≤ k →
  ∃ (k' Cl : ℝ) (n1 : ℕ), 0 ≤ k' ∧ 0 ≤ Cl ∧
    ∀ (n : ℕ), n1 ≤ n → 1 ≤ n → ∀ (nv : ℕ), n ≤ nv →
    ∀ (t : ℕ) (Q : MvPolynomial (Fin nv) ℤ) (Qs : Fin t → MvPolynomial (Fin nv) ℤ)
      (vs : Fin t → ℤ), Q.totalDegree ≤ d → (∀ j, (Qs j).totalDegree ≤ d) →
    ∃ (nB : ℕ) (Es : List ((ℕ → ℂ) × ℝ × ℝ × ℝ × ℝ)) (l' : ℕ) (μ : ℕ → ℕ → ℝ) (Eb : ℕ → ℂ)
      (Tl : ℕ → ℂ),
      S2_High b h n nB b0 D S NE w κs k mmax (collar b ε n) Es l' μ Eb ∧
      S1_Light b h g n nB R0 (collar b ε n) k k' Cl Tl ∧
      ∀ m, b ^ (n - 1) ≤ m → m < b ^ n →
        SpecB1B5.polyCellTest b r nv t Q Qs vs m = (Es.map (fun e => e.1 m)).sum + Eb m + Tl m

/-- The light part on one top cell, from S1 via part (ii) (`struct_decomp_ii_allWidths_of_oneLetter`)
and the conversion `cell_list_of_partII`. -/
theorem light_cells {b r h g n nB R0 : ℕ} {ε k k' Cl Kc : ℝ} {Tl : ℕ → ℂ} (hb : 2 ≤ b)
    (hε : 0 < ε) (hn : 3 ≤ n) (hk' : 0 ≤ k') (hR0p : ∀ p : ℕ, p.Prime → p ∣ R0 → p ∣ r)
    (hKc : (((h * (g + 2) : ℕ) : ℝ) * (k' + 2)) ≤ Kc) (hh : 1 ≤ h)
    (hS1 : S1_Light b h g n nB R0 (collar b ε n) k k' Cl Tl) :
    ∃ T : List (ℂ × TwCyl), (∀ p ∈ T, p.2.WF b r n (collar b ε n) (Kc * Real.log n)) ∧
      (∀ τ ρ : ℕ, ((T.filter (fun p => decide (p.2.top = τ ∧ p.2.rz = ρ))).map
        (fun p => ‖p.1‖)).sum ≤ (n : ℝ) ^ (Kc * Real.log b + Cl * k)) ∧
      ∀ m < b ^ n, termEval b n (collar b ε n) T m = Tl m := by
  obtain ⟨L0, L1, rb, r0, K0, Mass, hrb, hrb0, hcop, hr0, hr0R, hL, hL1, hc0, hc1, hK0, hM0, hM,
    hDesc⟩ := hS1
  set c := collar b ε n with hc
  have hb0 : 0 < b := by omega
  have h2c : 2 * c ≤ n := two_collar_le hb hε hn
  have hcn : c ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  -- the counts
  set K1 := h * K0 + h * g * (K0 + 1) with hK1def
  have hK0' := K0_bound (by omega) hk' hK0
  have hhg : (1 : ℝ) ≤ ((h * (g + 2) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have hK1 : (K1 : ℝ) ≤ Kc * Real.log n := by
    have e1 : K1 ≤ h * (g + 2) * (K0 + 1) := by rw [hK1def]; nlinarith
    calc (K1 : ℝ) ≤ ((h * (g + 2) * (K0 + 1) : ℕ) : ℝ) := by exact_mod_cast e1
      _ = ((h * (g + 2) : ℕ) : ℝ) * ((K0 + 1 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ((h * (g + 2) : ℕ) : ℝ) * ((k' + 2) * Real.log n) :=
          mul_le_mul_of_nonneg_left hK0' (by positivity)
      _ = (((h * (g + 2) : ℕ) : ℝ) * (k' + 2)) * Real.log n := by ring
      _ ≤ Kc * Real.log n := mul_le_mul_of_nonneg_right hKc hlog0
  have hTr : ((K0 + 1 : ℕ) : ℝ) ≤ Kc * Real.log n := by
    calc ((K0 + 1 : ℕ) : ℝ) ≤ (k' + 2) * Real.log n := hK0'
      _ ≤ (((h * (g + 2) : ℕ) : ℝ) * (k' + 2)) * Real.log n := by
          apply mul_le_mul_of_nonneg_right _ hlog0; nlinarith
      _ ≤ Kc * Real.log n := mul_le_mul_of_nonneg_right hKc hlog0
  have hr' : ∀ p : ℕ, p.Prime → p ∣ rb * r0 → p ∣ b * r := by
    intro p hp hpd
    rcases (Nat.Prime.dvd_mul hp).1 hpd with h1 | h1
    · exact dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow (dvd_trans h1 hrb)) r
    · exact dvd_mul_of_dvd_right (hR0p p hp (dvd_trans h1 hr0R)) b
  have hbig := light_bound (b := b) (K1 := K1) (by omega) hn1 hK1 hM0 hM
  refine assemble_cells hb0 hcn (le_trans (by positivity) hbig) fun τ hτ ρ hρ => ?_
  obtain ⟨Lc, h1, h2, h3⟩ := cell_list_of_partII (r := r) (K := Kc * Real.log n) (Mass := Mass)
    (Tf := Tl) hb0 h2c hτ hρ hr' hK1 hTr (by
      obtain ⟨ι, hι, coeff, C, e1, e2, _, e4⟩ :=
        DigitSums.H1.StructDecomp.struct_decomp_ii_allWidths_of_oneLetter (κ' := kappaQ1 b ε)
          (by omega) hrb hrb0 hcop hr0 hL hL1 hcn hc0 hc1 hDesc (cellW b n c τ ρ)
      exact ⟨ι, hι, coeff, C, e1, e2, e4⟩)
  exact ⟨Lc, h1, le_trans h2 hbig, h3⟩

/-- **`Node_StructDecomp` from the descent's output.** -/
theorem node_structDecomp_of_descent {b r d : ℕ} (hN : Node_Descent b r d) :
    Node_StructDecomp b r d := by
  intro hb hr hd ε hε0 hε1
  obtain ⟨D, κs, hD, hκ0, hκ1, hW⟩ := hN hb hr hd ε hε0 hε1
  refine ⟨D, κs, hD, hκ0, hκ1, fun w hw0 hw1 => ?_⟩
  obtain ⟨h, S, b0, NE, g, R0, mmax, hh, hmmax, hR0p, hK⟩ := hW w hw0 hw1
  refine ⟨h, S, b0, NE, hh, fun A' hA' => ?_⟩
  set k : ℕ := ⌈A'⌉₊ + 1 with hkdef
  obtain ⟨k', Cl, n1, hk', hCl, hn⟩ := hK k (by omega)
  have hkA : A' + 1 ≤ (k : ℝ) := by
    rw [hkdef]; push_cast; linarith [Nat.le_ceil A']
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  set Nst : ℕ := max n1 3 with hNst
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Kc : ℝ := ((h * (g + 2) : ℕ) : ℝ) * (k' + 2) + Nst / Real.log 2 with hKcdef
  have hKc1 : ((h * (g + 2) : ℕ) : ℝ) * (k' + 2) ≤ Kc := by
    rw [hKcdef]; have : (0 : ℝ) ≤ Nst / Real.log 2 := by positivity
    linarith
  have hKc2 : (Nst : ℝ) ≤ Kc * Real.log 2 := by
    have : (0 : ℝ) ≤ ((h * (g + 2) : ℕ) : ℝ) * (k' + 2) := by positivity
    rw [hKcdef, add_mul, div_mul_cancel₀ _ hlog2.ne']
    nlinarith
  have hKc0 : 0 ≤ Kc := by
    have : (0 : ℝ) ≤ Nst / Real.log 2 := by positivity
    have : (0 : ℝ) ≤ ((h * (g + 2) : ℕ) : ℝ) * (k' + 2) := by positivity
    linarith
  have hClk : 0 ≤ Cl * k := mul_nonneg hCl hk0
  refine ⟨Kc, Kc * Real.log b + Cl * k, mmax * k + 1, ?_⟩
  intro n hn1 nv hnv t Q Qs vs hQ hQs
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hb0 : 0 < b := by omega
  by_cases hbig : Nst ≤ n
  · -- the descent range
    have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hbig
    obtain ⟨nB, Es, l', μ, Eb, Tl, hS2, hS1, hid⟩ :=
      hn n (le_trans (le_max_left _ _) hbig) hn1 nv hnv t Q Qs vs hQ hQs
    obtain ⟨T, hT1, hT2, hT3⟩ := light_cells (r := r) (Kc := Kc) hb hε0 hn3 hk' hR0p hKc1 hh hS1
    obtain ⟨hlen, hE, hl'2, hl'c, hbad, hμ, hcm⟩ := hS2
    refine ⟨nB, Es.map (fun e => (e.1, e.2.1, e.2.2.1, e.2.2.2.1)), l', μ, Eb, T, ?_, ?_, hl'2,
      hl'c, hbad, ?_, ?_, ⟨hT1, hT2⟩, ?_⟩
    · rw [List.length_map]; exact hlen
    · intro e he
      simp only [List.mem_map] at he
      obtain ⟨e0, he0, rfl⟩ := he
      obtain ⟨hSC, hM0, hM00, hu0, hm0, hmm, hMM, hu⟩ := hE e0 he0
      refine ⟨hSC, hM0, hM00, hu0, ?_, ?_⟩
      · exact high_bound hn1 hM0 hu0 (by linarith) hu hkA hk0 hm0
      · exact le_trans hMM (rpow_mono_exp hn1 (by nlinarith))
    · intro τ ρ; exact le_trans (hμ τ ρ) le_rfl
    · refine le_trans hcm (mul_le_mul_of_nonneg_left (rpow_mono_exp hn1 (by linarith))
        (Nat.cast_nonneg _))
    · intro m hm1 hm2
      rw [hid m hm1 hm2, hT3 m hm2, List.map_map]
      rfl
  · -- bounded `n`: point cylinders
    push_neg at hbig
    have hc1 := collar_pos hb hε0 hn1 (ε := ε)
    have hcn := collar_le hb hε0 hn1 (ε := ε)
    have hKn : ((n - 1 : ℕ) : ℝ) ≤ Kc * Real.log n := by
      rcases Nat.lt_or_ge n 2 with h1 | h2
      · have : n = 1 := by omega
        subst this; simp
      · have hl : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast h2)
        have : ((n - 1 : ℕ) : ℝ) ≤ Nst := by exact_mod_cast (by omega : n - 1 ≤ Nst)
        nlinarith
    obtain ⟨T, hT1, hT2, hT3⟩ := point_decomp (r := r) (K := Kc * Real.log n)
      (SpecB1B5.polyCellTest b r nv t Q Qs vs) hb0 hc1 hcn
      (norm_polyCellTest_le b r nv t Q Qs vs) hKn
    refine ⟨0, [], 0, fun _ _ => 0, fun _ => 0, T, by simp, by simp, by omega, by omega,
      ⟨fun _ _ => le_rfl, fun _ _ _ => by simp⟩, fun _ _ => by positivity, ?_, ⟨hT1, ?_⟩, ?_⟩
    · simp only [cellMass, zero_mul, sum_const_zero]; positivity
    · intro τ ρ
      exact le_trans (hT2 τ ρ) (small_mass_bound (by omega) hn1 hc1 hbig hKc2 hClk)
    · intro m _ hm2
      rw [hT3 m hm2]; simp

end D1220.SD
