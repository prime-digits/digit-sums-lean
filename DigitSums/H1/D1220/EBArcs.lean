import Mathlib
import DigitSums.H1.D1220.EBPackage

/-!
# D1220.EB — the concrete circle-method split of the character sum (paper l. 1420–1426)

Paper 1 v4.3, proof of prop:base-endblock: `P = exp(n/10000)`, smooth major arcs of radius
`P/(vN)` around reduced `a/v` (`v ≤ P`) with bump `w(vN(α − a/v)/P)`,
`1_{[−1,1]} ≤ w ≤ 1_{[−2,2]}`.

We use the *discrete* circle method at the `N`-th roots of unity (`N = b^n`): for `f, h`
supported on `[0,N)`,
  `Σ_{m<N} f(m) h(m) = N⁻¹ Σ_{k<N} F(k/N) H(−k/N)`   (`dft_mul`),
`F(α) = Σ_{m<N} f(m) e(mα)`.  (This replaces `∫_0^1` by the Riemann sum at `k/N`, which is
exact here because both supports lie in `[0,N)`.)  The major-arc weight is the paper's
`W(α) = Σ_{v≤P} Σ_{0≤a≤v, (a,v)=1} w(vN(α − a/v)/P)` for an arbitrary bump `w`, and

  `S(λ) := Σ_{m<N} Λ(m) f(m) λ(m) = Major(λ) + Minor(λ)`   (`split_exact`)

with `Major(λ) = N⁻¹ Σ_k W(k/N) F(k/N) G_λ(−k/N)`, `Minor(λ) = N⁻¹ Σ_k (1−W(k/N)) …`,
`G_λ(α) = Σ_{y<N} Λ(y) λ(y) e(yα)`.  This is an identity about the paper's objects, so the
minor-arc node can no longer be met by an arbitrary choice: `Lit_BourgainMinorC` below is
stated on the concrete `minorTot`.  `charLHS_le_arcs : charLHS ≤ minorTot + majorTot` is proved.

The refined package `NodesHypA` pins `minor := minorTot` and replaces `Node_Split` by
`Node_MajorSplit : majorTot ≤ freeze + Σ_η a_η Inner(η)` (the character expansion
[digitsII (4.2)–(4.8)] plus freezing); `rows_of_nodesA` gives rows 4.3/4.2 from it.
-/

open Finset
open scoped BigOperators Classical

noncomputable section

namespace D1220.EB

open DigitSums.H1.EndBlock

/-! ### Discrete orthogonality and the DFT product formula -/

lemma ee_int_mul (k : ℕ) (j : ℤ) (M : ℕ) :
    ee ((k : ℝ) * (j : ℝ) / M) = Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / M) ^ k := by
  unfold ee
  rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring

/-- `Σ_{k<M} e(kj/M) = M·[M ∣ j]`. -/
lemma sum_ee_orth (M : ℕ) (hM : 0 < M) (j : ℤ) :
    ∑ k ∈ range M, ee ((k : ℝ) * (j : ℝ) / M) = if (M : ℤ) ∣ j then (M : ℂ) else 0 := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  set ζ := Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / M) with hζ
  simp_rw [ee_int_mul]
  have hζM : ζ ^ M = 1 := by
    rw [hζ, ← Complex.exp_natCast_mul]
    have : (M : ℂ) * (2 * Real.pi * Complex.I * (j : ℂ) / M) = (j : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp
    rw [this]; exact Complex.exp_int_mul_two_pi_mul_I j
  split_ifs with hdvd
  · obtain ⟨t, ht⟩ := hdvd
    have h1 : ζ = 1 := by
      rw [hζ]
      have : 2 * Real.pi * Complex.I * (j : ℂ) / M = (t : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [ht]; push_cast; field_simp
      rw [this]; exact Complex.exp_int_mul_two_pi_mul_I t
    have h1' : Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / M) = 1 := h1
    rw [h1']; simp
  · have h1 : ζ ≠ 1 := by
      intro h
      rw [hζ, Complex.exp_eq_one_iff] at h
      obtain ⟨t, ht⟩ := h
      apply hdvd
      refine ⟨t, ?_⟩
      have h2 : (j : ℂ) = (M : ℂ) * t := by
        field_simp at ht
        linear_combination ht
      exact_mod_cast h2
    rw [geom_sum_eq h1, hζM, sub_self, zero_div]

/-- Fourier transform `F(α) = Σ_{m<N} f(m) e(mα)`. -/
def FT (f : ℕ → ℂ) (N : ℕ) (α : ℝ) : ℂ := ∑ m ∈ range N, f m * ee ((m : ℝ) * α)

/-- **Discrete Parseval/product formula**: `N Σ_{m<N} f h = Σ_{k<N} F(k/N) H(−k/N)`. -/
theorem dft_mul (f h : ℕ → ℂ) (N : ℕ) (hN : 0 < N) :
    (N : ℂ) * ∑ m ∈ range N, f m * h m =
      ∑ k ∈ range N, FT f N ((k : ℝ) / N) * FT h N (-((k : ℝ) / N)) := by
  unfold FT
  simp_rw [sum_mul_sum]
  rw [sum_comm]
  have hrow : ∀ m ∈ range N, ∑ k ∈ range N, ∑ y ∈ range N,
      f m * ee ((m : ℝ) * ((k : ℝ) / N)) * (h y * ee ((y : ℝ) * -((k : ℝ) / N))) =
      ∑ y ∈ range N, f m * h y * ∑ k ∈ range N, ee ((k : ℝ) * (((m : ℤ) - y : ℤ) : ℝ) / N) := by
    intro m _
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have : ee ((m : ℝ) * ((k : ℝ) / N)) * ee ((y : ℝ) * -((k : ℝ) / N)) =
        ee ((k : ℝ) * (((m : ℤ) - y : ℤ) : ℝ) / N) := by
      unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← this]; ring
  rw [sum_congr rfl hrow, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [sum_eq_single m]
  · rw [sum_ee_orth N hN]; simp; ring
  · intro y hy hym
    rw [sum_ee_orth N hN, ite_eq_right_iff.2 (fun h => absurd h ?_), mul_zero]
    rintro ⟨t, ht⟩
    have hm' := mem_range.1 hm; have hy' := mem_range.1 hy
    have : t = 0 := by
      by_contra ht0
      have h1 : (N : ℤ) ≤ |(N : ℤ) * t| := by
        rw [abs_mul, abs_of_pos (by exact_mod_cast hN : (0 : ℤ) < N)]
        exact le_mul_of_one_le_right (by omega) (Int.one_le_abs ht0)
      rw [← ht] at h1
      have : |(m : ℤ) - y| < N := by rw [abs_lt]; constructor <;> omega
      omega
    subst this; apply hym; omega
  · intro h; exact absurd h (by simpa using hm)

/-! ### The paper's major-arc weight and the exact split -/

/-- `P = exp(n/10000)` (integer part). -/
def Pn (n : ℕ) : ℕ := ⌊Real.exp ((n : ℝ) / 10000)⌋₊

/-- Major-arc weight `W(α) = Σ_{1≤v≤P} Σ_{0≤a≤v,(a,v)=1} w(vN(α − a/v)/P)`. -/
def majW (w : ℝ → ℝ) (P N : ℕ) (α : ℝ) : ℝ :=
  ∑ v ∈ Icc 1 P, ∑ a ∈ (Icc 0 v).filter (fun a => Nat.Coprime a v),
    w ((v : ℝ) * N * (α - (a : ℝ) / v) / P)

/-- `G_λ(α) = Σ_{y<N} Λ(y) λ(y) e(yα)`. -/
def Glam {d : ℕ} (N : ℕ) (lam : DirichletCharacter ℂ d) (α : ℝ) : ℂ :=
  FT (fun y => (ArithmeticFunction.vonMangoldt y : ℂ) * lam (y : ZMod d)) N α

/-- Major-arc part of `S(λ)` at the paper's parameters. -/
def majorPart (w : ℝ → ℝ) (b n : ℕ) (C : TwCyl) {d : ℕ} (lam : DirichletCharacter ℂ d) : ℂ :=
  ((b ^ n : ℕ) : ℂ)⁻¹ * ∑ k ∈ range (b ^ n),
    (majW w (Pn n) (b ^ n) ((k : ℝ) / (b ^ n : ℕ)) : ℂ) *
      (FT (C.g b) (b ^ n) ((k : ℝ) / (b ^ n : ℕ)) * Glam (b ^ n) lam (-((k : ℝ) / (b ^ n : ℕ))))

/-- Minor-arc part of `S(λ)` at the paper's parameters. -/
def minorPart (w : ℝ → ℝ) (b n : ℕ) (C : TwCyl) {d : ℕ} (lam : DirichletCharacter ℂ d) : ℂ :=
  ((b ^ n : ℕ) : ℂ)⁻¹ * ∑ k ∈ range (b ^ n),
    ((1 - majW w (Pn n) (b ^ n) ((k : ℝ) / (b ^ n : ℕ)) : ℝ) : ℂ) *
      (FT (C.g b) (b ^ n) ((k : ℝ) / (b ^ n : ℕ)) * Glam (b ^ n) lam (-((k : ℝ) / (b ^ n : ℕ))))

/-- **Split (exact identity)**: `S(λ) = Major(λ) + Minor(λ)`, for every bump `w`. -/
theorem split_exact (w : ℝ → ℝ) {b : ℕ} (hb : 1 ≤ b) (n : ℕ) (C : TwCyl) {d : ℕ}
    (lam : DirichletCharacter ℂ d) :
    charSum (LamF b C) (b ^ n) lam = majorPart w b n C lam + minorPart w b n C lam := by
  have hN : 0 < b ^ n := pow_pos (by omega) n
  have hN' : ((b ^ n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold majorPart minorPart
  rw [← mul_add, ← sum_add_distrib]
  have h2 : ∀ k ∈ range (b ^ n),
      (majW w (Pn n) (b ^ n) ((k : ℝ) / (b ^ n : ℕ)) : ℂ) *
        (FT (C.g b) (b ^ n) ((k : ℝ) / (b ^ n : ℕ)) * Glam (b ^ n) lam (-((k : ℝ) / (b ^ n : ℕ)))) +
      ((1 - majW w (Pn n) (b ^ n) ((k : ℝ) / (b ^ n : ℕ)) : ℝ) : ℂ) *
        (FT (C.g b) (b ^ n) ((k : ℝ) / (b ^ n : ℕ)) * Glam (b ^ n) lam (-((k : ℝ) / (b ^ n : ℕ)))) =
      FT (C.g b) (b ^ n) ((k : ℝ) / (b ^ n : ℕ)) * Glam (b ^ n) lam (-((k : ℝ) / (b ^ n : ℕ))) := by
    intro k _; push_cast; ring
  rw [sum_congr rfl h2]
  unfold Glam
  rw [← dft_mul _ _ _ hN, ← mul_assoc, inv_mul_cancel₀ hN', one_mul]
  unfold charSum LamF
  refine sum_congr rfl fun m _ => ?_
  ring

/-- Totals over `1 < q̃ ≤ D`, `(q̃,W0) = 1`, primitive `λ mod q̃`, weighted by `φ(q̃)⁻¹`. -/
def arcTot (part : ∀ {d : ℕ}, DirichletCharacter ℂ d → ℂ) (n W0 : ℕ) : ℝ :=
  ∑ d ∈ (Icc 2 (Dn n)).filter (fun d => Nat.Coprime d W0),
    ((d.totient : ℝ))⁻¹ * ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter
      (fun ψ => ψ.IsPrimitive), ‖part ψ‖

/-- Concrete minor-arc total. -/
def minorTot (w : ℝ → ℝ) (b n W0 : ℕ) (C : TwCyl) : ℝ :=
  arcTot (fun lam => minorPart w b n C lam) n W0

/-- Concrete major-arc total. -/
def majorTot (w : ℝ → ℝ) (b n W0 : ℕ) (C : TwCyl) : ℝ :=
  arcTot (fun lam => majorPart w b n C lam) n W0

/-- `charLHS ≤ minorTot + majorTot` (triangle inequality on `split_exact`). -/
theorem charLHS_le_arcs (w : ℝ → ℝ) {b : ℕ} (hb : 1 ≤ b) (n W0 : ℕ) (C : TwCyl) :
    charLHS b n W0 C ≤ minorTot w b n W0 C + majorTot w b n W0 C := by
  unfold charLHS minorTot majorTot arcTot primSum
  rw [← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  rw [← mul_add, ← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun ψ _ => ?_) (by positivity)
  rw [split_exact w hb n C ψ, add_comm]
  exact norm_add_le _ _

/-! ### Refined nodes and package (minor arcs pinned to the concrete `minorTot`) -/

/-- Admissible bump: `1_{[−1,1]} ≤ w ≤ 1_{[−2,2]}` (smoothness is used only inside the nodes). -/
def IsBump (w : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ x, |x| ≤ 1 → w x = 1) ∧ (∀ x, 2 < |x| → w x = 0)

/-- [digitsII (3.5)–(3.7)] + lem:base-digits(i) (+ the Gauss-sum twist `EBTwist.twist_le`),
stated on the concrete minor-arc total. -/
def Lit_BourgainMinorC (w : ℝ → ℝ) (b n W0 : ℕ) (C : TwCyl) (C0 : ℝ) : Prop :=
  minorTot w b n W0 C ≤ Mf b n C * Real.exp (-(n : ℝ) / 80000) * (n : ℝ) ^ C0

/-- Character expansion of the major arcs + freezing + grouping by `η`
([digitsII (4.2)–(4.8)], l. 1426–1447). -/
def Node_MajorSplit (d : CMData) (w : ℝ → ℝ) (b n W0 : ℕ) (C : TwCyl) : Prop :=
  majorTot w b n W0 C ≤ d.freeze + ∑ η ∈ d.etas, d.a η * d.inner η

/-- `NodesHypD` with the minor arcs concrete: `minor := minorTot` for a bump `w`. -/
def NodesHypA : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∃ κs : ℝ, 0 < κs ∧ ∃ w : ℝ → ℝ, IsBump w ∧
    ∀ r0 W0 : ℕ, 1 ≤ r0 → Nat.Coprime r0 b → RadMultiple b r0 W0 →
    ∃ C0 C1 C2 T0 : ℝ, 0 ≤ C0 ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧ 0 ≤ T0 ∧
    ∀ K E : ℝ, 0 < K → 0 < E → ∃ CK : ℝ, 0 ≤ CK ∧ ∃ n0 : ℕ,
      ∀ n : ℕ, n0 ≤ n → 1 ≤ n → ∀ κ : ℝ, κ ≤ κs → ∀ C : TwCyl, IsTwEndBlock b n κ r0 C →
        Lit_BourgainMinorC w b n W0 C C0 ∧
        ∃ (d : CMData) (m' : ℕ) (G : ℕ → TwCyl), (∀ u, IsSubcell b n r0 m' (G u)) ∧
          (∀ u v, SameInterior n m' (G u) (G v)) ∧ d.Bstar = BstarFam b r0 n m' G ∧
          Node_MajorSplit d w b n W0 C ∧ Node_Freeze d n (Mf b n C) C0 ∧
          Node_aBound d n C1 ∧ Lit_LeafGood d n K CK ∧ Node_Inner d n (Mf b n C) C2 T0 ∧
          Lit_BadConductor d n E

/-- The refined package implies the old one (with `minor := minorTot`). -/
theorem nodesHypD_of_A (h : NodesHypA) : NodesHypD := by
  intro b hb
  obtain ⟨κs, hκs, w, _, h1⟩ := h b hb
  refine ⟨κs, hκs, fun r0 W0 hr0 hcop hW => ?_⟩
  obtain ⟨C0, C1, C2, T0, hC0, hC1, hC2, hT0, h2⟩ := h1 r0 W0 hr0 hcop hW
  refine ⟨C0, C1, C2, T0, hC0, hC1, hC2, hT0, fun K E hK hE => ?_⟩
  obtain ⟨CK, hCK, n0, h3⟩ := h2 K E hK hE
  refine ⟨CK, hCK, n0, fun n hn hn1 κ hκ C hC => ?_⟩
  obtain ⟨hmin, d, m', G, hG, hS, hB, hmaj, hfr, ha, hgood, hin, hbad⟩ := h3 n hn hn1 κ hκ C hC
  refine ⟨{ d with minor := minorTot w b n W0 C }, m', G, hG, hS, hB, ?_, hmin, hfr, ha, hgood,
    hin, hbad⟩
  show charLHS b n W0 C ≤ minorTot w b n W0 C + d.freeze + ∑ η ∈ d.etas, d.a η * d.inner η
  have := charLHS_le_arcs w (b := b) (by omega) n W0 C
  unfold Node_MajorSplit at hmaj
  linarith

/-- **Rows 4.3 and 4.2 from the refined nodes** (minor arcs concrete). -/
theorem rows_of_nodesA (hdig : ∀ b r0 : ℕ, 2 ≤ b → Node_DigitalConcrete b r0) (h : NodesHypA) :
    Spec_BaseEndblockChar ∧ Spec_BaseEndblock :=
  rows_of_nodesD hdig (nodesHypD_of_A h)

end D1220.EB
