import Mathlib
import DigitSums.H1.D1220.EBArcs
import DigitSums.H1.D1220.EBTwist

/-!
# D1220.EB — the concrete minor-arc total from an *untwisted* minor-arc bound

`minorTot_le`: if (a) the major-arc weight satisfies `0 ≤ W ≤ 1` at the sample points,
(b) the *untwisted* prime sum `S(β) = Σ_{y<N} Λ(y) e(yβ)` is `≤ B` at every shifted minor
frequency `β = −k/N + c/q̃` (`W(k/N) < 1`, `c mod q̃`, `1 < q̃ ≤ D`), and (c) the discrete `L¹`
norm `N⁻¹ Σ_k |F(k/N)| ≤ L`, then `minorTot ≤ D^{3/2} B L`.

The twist by `λ mod q̃` is removed by the Gauss-sum reduction `EBTwist.twist_le_of_unif`
(paper l. 1423 gap: see `EBTwist`).  Hypothesis (b) is exactly the form in which Vinogradov's
estimate [IK Thm 13.6] / [digitsII (3.5)] is stated (untwisted), applied at level `P/q̃`
(`EBTwist.shift_minor`).  `bourgainMinorC_of` then gives `Lit_BourgainMinorC` (`C0 = 2C`)
from `B ≤ N P^{-15/32} n^C` and `L ≤ (M_f/N) P^{1/8} n^C` (`P = e^{n/10000}`): the exponent is
`3/32 − 15/32 + 4/32 = −1/4`, i.e. `e^{−n/40000} ≤ e^{−n/80000}`.
-/

open Finset
open scoped BigOperators Classical

noncomputable section

namespace D1220.EB

open DigitSums.H1.EndBlock

lemma ee_eq_eAdd (x : ℝ) : ee x = eAdd x := rfl

/-- `Λ` as complex weights. -/
def vM : ℕ → ℂ := fun y => (ArithmeticFunction.vonMangoldt y : ℂ)

lemma Glam_eq {d : ℕ} (N : ℕ) (lam : DirichletCharacter ℂ d) (α : ℝ) :
    Glam N lam α = ∑ m ∈ range N, vM m * lam m * eAdd (m * α) := by
  unfold Glam FT vM; rfl

/-- Per-character minor-arc bound via the Gauss-sum reduction. -/
theorem norm_minorPart_le (w : ℝ → ℝ) {b : ℕ} (hb : 1 ≤ b) (n : ℕ) (C : TwCyl) {d : ℕ} [NeZero d]
    (lam : DirichletCharacter ℂ d) (hlam : lam.IsPrimitive) (B L : ℝ)
    (hW : ∀ k < b ^ n, 0 ≤ majW w (Pn n) (b ^ n) ((k : ℝ) / (b ^ n : ℕ)) ∧
      majW w (Pn n) (b ^ n) ((k : ℝ) / (b ^ n : ℕ)) ≤ 1)
    (hV : ∀ k < b ^ n, majW w (Pn n) (b ^ n) ((k : ℝ) / (b ^ n : ℕ)) < 1 → ∀ c : ZMod d,
      ‖expSum vM (b ^ n) (-((k : ℝ) / (b ^ n : ℕ)) + (c.val : ℝ) / d)‖ ≤ B)
    (hL : ((b ^ n : ℕ) : ℝ)⁻¹ * ∑ k ∈ range (b ^ n),
      ‖FT (C.g b) (b ^ n) ((k : ℝ) / (b ^ n : ℕ))‖ ≤ L) (hB : 0 ≤ B) :
    ‖minorPart w b n C lam‖ ≤ Real.sqrt d * B * L := by
  set N := b ^ n with hNdef
  have hN : 0 < N := pow_pos (by omega) n
  have hNr : (0 : ℝ) < (N : ℕ) := by exact_mod_cast hN
  unfold minorPart
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hterm : ∀ k ∈ range N,
      ‖((1 - majW w (Pn n) N ((k : ℝ) / (N : ℕ)) : ℝ) : ℂ) *
        (FT (C.g b) N ((k : ℝ) / (N : ℕ)) * Glam N lam (-((k : ℝ) / (N : ℕ))))‖ ≤
      Real.sqrt d * B * ‖FT (C.g b) N ((k : ℝ) / (N : ℕ))‖ := by
    intro k hk
    have hk' := mem_range.1 hk
    obtain ⟨hW0, hW1⟩ := hW k hk'
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rcases eq_or_lt_of_le hW1 with heq | hlt
    · rw [heq, sub_self, abs_zero, zero_mul]; positivity
    · have hG : ‖Glam N lam (-((k : ℝ) / (N : ℕ)))‖ ≤ Real.sqrt d * B := by
        rw [Glam_eq]
        exact twist_le_of_unif hlam vM N _ B (hV k hk' hlt)
      have h1 : |1 - majW w (Pn n) N ((k : ℝ) / (N : ℕ))| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      calc |1 - majW w (Pn n) N ((k : ℝ) / (N : ℕ))| *
            (‖FT (C.g b) N ((k : ℝ) / (N : ℕ))‖ * ‖Glam N lam (-((k : ℝ) / (N : ℕ)))‖)
          ≤ 1 * (‖FT (C.g b) N ((k : ℝ) / (N : ℕ))‖ * (Real.sqrt d * B)) := by gcongr
        _ = _ := by ring
  calc ((N : ℕ) : ℝ)⁻¹ * ‖∑ k ∈ range N, ((1 - majW w (Pn n) N ((k : ℝ) / (N : ℕ)) : ℝ) : ℂ) *
        (FT (C.g b) N ((k : ℝ) / (N : ℕ)) * Glam N lam (-((k : ℝ) / (N : ℕ))))‖
      ≤ ((N : ℕ) : ℝ)⁻¹ * ∑ k ∈ range N, Real.sqrt d * B * ‖FT (C.g b) N ((k : ℝ) / (N : ℕ))‖ := by
        gcongr
        exact (norm_sum_le _ _).trans (sum_le_sum hterm)
    _ = Real.sqrt d * B * (((N : ℕ) : ℝ)⁻¹ * ∑ k ∈ range N, ‖FT (C.g b) N ((k : ℝ) / (N : ℕ))‖) := by
        rw [← mul_sum]; ring
    _ ≤ Real.sqrt d * B * L := by gcongr

/-- **Minor-arc total** from the untwisted bound: `minorTot ≤ D · √D · B · L`. -/
theorem minorTot_le (w : ℝ → ℝ) {b : ℕ} (hb : 1 ≤ b) (n W0 : ℕ) (C : TwCyl) (B L : ℝ)
    (hB : 0 ≤ B) (hL0 : 0 ≤ L)
    (hW : ∀ k < b ^ n, 0 ≤ majW w (Pn n) (b ^ n) ((k : ℝ) / (b ^ n : ℕ)) ∧
      majW w (Pn n) (b ^ n) ((k : ℝ) / (b ^ n : ℕ)) ≤ 1)
    (hV : ∀ d ∈ Icc 2 (Dn n), ∀ k < b ^ n, majW w (Pn n) (b ^ n) ((k : ℝ) / (b ^ n : ℕ)) < 1 →
      ∀ c < d, ‖expSum vM (b ^ n) (-((k : ℝ) / (b ^ n : ℕ)) + (c : ℝ) / d)‖ ≤ B)
    (hL : ((b ^ n : ℕ) : ℝ)⁻¹ * ∑ k ∈ range (b ^ n),
      ‖FT (C.g b) (b ^ n) ((k : ℝ) / (b ^ n : ℕ))‖ ≤ L) :
    minorTot w b n W0 C ≤ (Dn n : ℝ) * Real.sqrt (Dn n) * B * L := by
  unfold minorTot arcTot
  have hterm : ∀ d ∈ (Icc 2 (Dn n)).filter (fun d => Nat.Coprime d W0),
      ((d.totient : ℝ))⁻¹ * ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter
        (fun ψ => ψ.IsPrimitive), ‖minorPart w b n C ψ‖ ≤ Real.sqrt (Dn n) * B * L := by
    intro d hd
    have hdI := (mem_filter.1 hd).1
    have hd2 := (mem_Icc.1 hdI)
    have : NeZero d := ⟨by omega⟩
    have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
    have hpsi : ∀ ψ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter (fun ψ => ψ.IsPrimitive),
        ‖minorPart w b n C ψ‖ ≤ Real.sqrt (Dn n) * B * L := by
      intro ψ hψ
      refine (norm_minorPart_le w hb n C ψ (mem_filter.1 hψ).2 B L hW ?_ hL hB).trans ?_
      · intro k hk hk1 c
        exact hV d hdI k hk hk1 c.val (ZMod.val_lt c)
      · have : Real.sqrt d ≤ Real.sqrt (Dn n) :=
          Real.sqrt_le_sqrt (by exact_mod_cast hd2.2)
        gcongr
    calc ((d.totient : ℝ))⁻¹ * ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter
          (fun ψ => ψ.IsPrimitive), ‖minorPart w b n C ψ‖
        ≤ ((d.totient : ℝ))⁻¹ * ((d.totient : ℝ) * (Real.sqrt (Dn n) * B * L)) := by
          gcongr
          refine (sum_le_sum hpsi).trans ?_
          rw [sum_const, nsmul_eq_mul]
          gcongr
          exact_mod_cast card_prim_le d
      _ = Real.sqrt (Dn n) * B * L := by field_simp
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hc : ((Icc 2 (Dn n)).filter (fun d => Nat.Coprime d W0)).card ≤ Dn n := by
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Icc]; omega
  have : ((((Icc 2 (Dn n)).filter (fun d => Nat.Coprime d W0)).card : ℕ) : ℝ) ≤ (Dn n : ℝ) := by
    exact_mod_cast hc
  calc (((Icc 2 (Dn n)).filter (fun d => Nat.Coprime d W0)).card : ℝ) *
        (Real.sqrt (Dn n) * B * L) ≤ (Dn n : ℝ) * (Real.sqrt (Dn n) * B * L) := by
        gcongr
    _ = _ := by ring

/-- **Lit_BourgainMinorC from explicit untwisted inputs.**  With
`B = N e^{−15n/320000} n^C` (Vinogradov at level `P^{15/16}`) and
`L = (M_f/N) e^{n/80000} n^C` (lem:base-digits(i) + sampling), `minorTot ≤ M_f e^{−n/80000} n^{2C}`. -/
theorem bourgainMinorC_of (w : ℝ → ℝ) {b : ℕ} (hb : 1 ≤ b) (n W0 : ℕ) (C : TwCyl) (Cc : ℝ)
    (hW : ∀ k < b ^ n, 0 ≤ majW w (Pn n) (b ^ n) ((k : ℝ) / (b ^ n : ℕ)) ∧
      majW w (Pn n) (b ^ n) ((k : ℝ) / (b ^ n : ℕ)) ≤ 1)
    (hV : ∀ d ∈ Icc 2 (Dn n), ∀ k < b ^ n, majW w (Pn n) (b ^ n) ((k : ℝ) / (b ^ n : ℕ)) < 1 →
      ∀ c < d, ‖expSum vM (b ^ n) (-((k : ℝ) / (b ^ n : ℕ)) + (c : ℝ) / d)‖ ≤
        ((b ^ n : ℕ) : ℝ) * Real.exp (-(15 * (n : ℝ)) / 320000) * (n : ℝ) ^ Cc)
    (hL : ((b ^ n : ℕ) : ℝ)⁻¹ * ∑ k ∈ range (b ^ n),
      ‖FT (C.g b) (b ^ n) ((k : ℝ) / (b ^ n : ℕ))‖ ≤
        Mf b n C / ((b ^ n : ℕ) : ℝ) * Real.exp ((n : ℝ) / 80000) * (n : ℝ) ^ Cc) :
    Lit_BourgainMinorC w b n W0 C (2 * Cc) := by
  have hN : (0 : ℝ) < ((b ^ n : ℕ) : ℝ) := by exact_mod_cast pow_pos (by omega : 0 < b) n
  have hMf : 0 ≤ Mf b n C := Nat.cast_nonneg _
  have h := minorTot_le w hb n W0 C _ _ (by positivity) (by positivity) hW hV hL
  unfold Lit_BourgainMinorC
  refine h.trans ?_
  set E := Real.exp ((n : ℝ) / 160000)
  have hD : (Dn n : ℝ) ≤ E := Dn_le n
  have hD0 : (0 : ℝ) ≤ Dn n := Nat.cast_nonneg _
  have hsD : Real.sqrt (Dn n) ≤ Real.sqrt E := Real.sqrt_le_sqrt hD
  have hsE : Real.sqrt E = Real.exp ((n : ℝ) / 320000) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]
    congr 1; ring
  have hnC : 0 ≤ (n : ℝ) ^ Cc := by positivity
  have hn2 : (n : ℝ) ^ (2 * Cc) = (n : ℝ) ^ Cc * (n : ℝ) ^ Cc := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      by_cases hc : Cc = 0
      · simp [hc]
      · simp [Real.zero_rpow hc, Real.zero_rpow (mul_ne_zero two_ne_zero hc)]
    · rw [← Real.rpow_add (by exact_mod_cast hpos)]; ring_nf
  calc (Dn n : ℝ) * Real.sqrt (Dn n) *
        (((b ^ n : ℕ) : ℝ) * Real.exp (-(15 * (n : ℝ)) / 320000) * (n : ℝ) ^ Cc) *
        (Mf b n C / ((b ^ n : ℕ) : ℝ) * Real.exp ((n : ℝ) / 80000) * (n : ℝ) ^ Cc)
      ≤ E * Real.exp ((n : ℝ) / 320000) *
        (((b ^ n : ℕ) : ℝ) * Real.exp (-(15 * (n : ℝ)) / 320000) * (n : ℝ) ^ Cc) *
        (Mf b n C / ((b ^ n : ℕ) : ℝ) * Real.exp ((n : ℝ) / 80000) * (n : ℝ) ^ Cc) := by
        rw [← hsE]; gcongr
    _ = Mf b n C * (Real.exp ((n : ℝ) / 160000) * Real.exp ((n : ℝ) / 320000) *
          Real.exp (-(15 * (n : ℝ)) / 320000) * Real.exp ((n : ℝ) / 80000)) *
          ((n : ℝ) ^ Cc * (n : ℝ) ^ Cc) := by
        field_simp
        ring
    _ = Mf b n C * Real.exp (-(n : ℝ) / 40000) * (n : ℝ) ^ (2 * Cc) := by
        rw [hn2, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 3; ring
    _ ≤ Mf b n C * Real.exp (-(n : ℝ) / 80000) * (n : ℝ) ^ (2 * Cc) := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
        have he : Real.exp (-(n : ℝ) / 40000) ≤ Real.exp (-(n : ℝ) / 80000) := by
          rw [Real.exp_le_exp]; linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hMf) (by positivity)

end D1220.EB

namespace D1220.EB

open DigitSums.H1.EndBlock

/-- `0 ≤ W ≤ 1` at the sample points (major arcs are disjoint for large `n`). -/
def Node_ArcsUnit (w : ℝ → ℝ) (b n : ℕ) : Prop :=
  ∀ k < b ^ n, 0 ≤ majW w (Pn n) (b ^ n) ((k : ℝ) / (b ^ n : ℕ)) ∧
    majW w (Pn n) (b ^ n) ((k : ℝ) / (b ^ n : ℕ)) ≤ 1

/-- Vinogradov [IK Thm 13.6] / [digitsII (3.5)] for the *untwisted* `S(β) = Σ Λ(y) e(yβ)`,
at the shifted minor frequencies (level `P/q̃ ≥ P^{15/16}`, `EBTwist.shift_minor`). -/
def Lit_VinogradovShift (w : ℝ → ℝ) (b n : ℕ) (Cc : ℝ) : Prop :=
  ∀ d ∈ Icc 2 (Dn n), ∀ k < b ^ n, majW w (Pn n) (b ^ n) ((k : ℝ) / (b ^ n : ℕ)) < 1 →
    ∀ c < d, ‖expSum vM (b ^ n) (-((k : ℝ) / (b ^ n : ℕ)) + (c : ℝ) / d)‖ ≤
      ((b ^ n : ℕ) : ℝ) * Real.exp (-(15 * (n : ℝ)) / 320000) * (n : ℝ) ^ Cc

/-- Sampled `L¹` bound of the cylinder's Fourier transform (lem:base-digits(i) + the sampling
inequality of lem:base-digits(ii)'s proof). -/
def Node_SampledL1 (b n : ℕ) (C : TwCyl) (Cc : ℝ) : Prop :=
  ((b ^ n : ℕ) : ℝ)⁻¹ * ∑ k ∈ range (b ^ n), ‖FT (C.g b) (b ^ n) ((k : ℝ) / (b ^ n : ℕ))‖ ≤
    Mf b n C / ((b ^ n : ℕ) : ℝ) * Real.exp ((n : ℝ) / 80000) * (n : ℝ) ^ Cc

/-- `NodesHypA` with the minor-arc node split into its three concrete inputs. -/
def NodesHypM : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∃ κs : ℝ, 0 < κs ∧ ∃ w : ℝ → ℝ, IsBump w ∧
    ∀ r0 W0 : ℕ, 1 ≤ r0 → Nat.Coprime r0 b → RadMultiple b r0 W0 →
    ∃ Cc C1 C2 T0 : ℝ, 0 ≤ Cc ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧ 0 ≤ T0 ∧
    ∀ K E : ℝ, 0 < K → 0 < E → ∃ CK : ℝ, 0 ≤ CK ∧ ∃ n0 : ℕ,
      ∀ n : ℕ, n0 ≤ n → 1 ≤ n → ∀ κ : ℝ, κ ≤ κs → ∀ C : TwCyl, IsTwEndBlock b n κ r0 C →
        Node_ArcsUnit w b n ∧ Lit_VinogradovShift w b n Cc ∧ Node_SampledL1 b n C Cc ∧
        ∃ (d : CMData) (m' : ℕ) (G : ℕ → TwCyl), (∀ u, IsSubcell b n r0 m' (G u)) ∧
          (∀ u v, SameInterior n m' (G u) (G v)) ∧ d.Bstar = BstarFam b r0 n m' G ∧
          Node_MajorSplit d w b n W0 C ∧ Node_Freeze d n (Mf b n C) (2 * Cc) ∧
          Node_aBound d n C1 ∧ Lit_LeafGood d n K CK ∧ Node_Inner d n (Mf b n C) C2 T0 ∧
          Lit_BadConductor d n E

theorem nodesHypA_of_M (h : NodesHypM) : NodesHypA := by
  intro b hb
  obtain ⟨κs, hκs, w, hw, h1⟩ := h b hb
  refine ⟨κs, hκs, w, hw, fun r0 W0 hr0 hcop hW => ?_⟩
  obtain ⟨Cc, C1, C2, T0, hCc, hC1, hC2, hT0, h2⟩ := h1 r0 W0 hr0 hcop hW
  refine ⟨2 * Cc, C1, C2, T0, by positivity, hC1, hC2, hT0, fun K E hK hE => ?_⟩
  obtain ⟨CK, hCK, n0, h3⟩ := h2 K E hK hE
  refine ⟨CK, hCK, n0, fun n hn hn1 κ hκ C hC => ?_⟩
  obtain ⟨hA, hV, hL, rest⟩ := h3 n hn hn1 κ hκ C hC
  exact ⟨bourgainMinorC_of w (by omega) n W0 C Cc hA hV hL, rest⟩

/-- **Rows 4.3 and 4.2 from the refined nodes** (minor arcs reduced to the untwisted
Vinogradov bound, the sampled `L¹` bound and `0 ≤ W ≤ 1`). -/
theorem rows_of_nodesM (hdig : ∀ b r0 : ℕ, 2 ≤ b → Node_DigitalConcrete b r0) (h : NodesHypM) :
    Spec_BaseEndblockChar ∧ Spec_BaseEndblock :=
  rows_of_nodesA hdig (nodesHypA_of_M h)

end D1220.EB
