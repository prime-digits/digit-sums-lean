import Mathlib
import DigitSums.H1.D1220.EBElem

/-!
# D1220.EB — assembly of prop:base-endblock-char from its named nodes

Paper 1 v4.3, proof of prop:base-endblock, l. 1416–1453 (prop:base-endblock-char, l. 1455, is
"the bound `Σ ≪ M_f n^{-A-2}` established directly in the proof").  The circle-method proof
produces, for each cylinder, a finite family of primitive characters `η` (indexed here by `ℕ`)
with major-arc prime sums `a_η`, grouped digit sums `Inner(η)` and `b`-coprime `W_0`-coprime
conductor parts `s_o(η)`, plus minor-arc and freezing errors.  The named nodes:

* `Node_Split` — circle-method decomposition, major-arc character expansion as in
  [digitsII (4.2)–(4.8)], freezing on blocks of length `b^{⌊n/2⌋}`, and grouping by `η`
  (l. 1431–1447, 1471): `Σ ≤ minor + freeze + Σ_η a_η Inner(η)`.
* `Lit_BourgainMinor` — [digitsII (3.5)–(3.7), Lemma 2] with lem:base-digits (i):
  minor `≤ M_f D² P^{-3/8} n^{C0} = M_f e^{-n/80000} n^{C0}`.
* `Node_Freeze` — freezing cost `M_f D P³ N^{-1/2} n^{C0} ≤ M_f e^{-n/80000} n^{C0}`.
* `Node_aBound` — `0 ≤ a_η ≤ C1 n`.
* `Lit_LeafGood` — eq:eb-leaf-good, from [digitsII (4.25)–(4.27)] (log-free zero density):
  `Σ_{η good} a_η ≤ n^{1-K/2}`, `#{η bad} ≤ 1 + n^{K/2}`.
* `Node_Inner` — subcells + conductor count (`W_η(Q) ≤ τ(Q)`, l. 1468–1469):
  `Inner(η) ≤ M_f (n^{C2} τ(r_0) [s_o(η)>1] / φ(s_o(η)) + 4 n² B*)`.
* `Node_Digital` — eq:eb-digital-base: `0 ≤ B* ≤ exp(-c √n)`.
* `Lit_BadConductor` — [Chang Thm 10] + [SZ, SZbanks] + [digitsII (4.38)]/[HK Lemma 5]:
  a bad `η` with `s_o(η) > 1` has `φ(s_o(η))⁻¹ ≤ n^{-E}` (`E = 1/(3ε)`).

`assembly_bound` (pure inequality) is proved; `Lit_LeafGood` carries its implied constant `CK`.
Packaging (`char_of_nodes`) is in `EBPackage`; concrete literature statements in `EBLit`.

Source check (20 Dec 2026, arxiv.org): digitsII = arXiv:1307.0398v1 (only version).
(3.5) is Vinogradov's estimate [IK Thm 13.6] for the *untwisted* `S(α) = Σ Λ(k) e(kα)`, base 2;
the paper applies it to `Σ Λ(m) λ(m) e(mα)` per primitive `λ mod q̃ ≤ D` and base `b` — the
twist is not covered by the cited text.  digitsII's "Lemma 2" is `2^r ∫|f̂| < 2^{Cρ log(1/ρ) n − n}`
(2.6), for binary digit indicators; the paper replaces it by lem:base-digits(i).
(4.25) = `Σ_{q≤Q} Σ^* N(α,T;χ) ≪ (TQ)^{8(1−α)}` for `B < T < N^{1/100}`, citing [Bom, Thm 14]
(not on arXiv; unread).  (4.27) takes `T = B^5`; the paper takes `T = P^{12}`.
(4.38) is the Gallagher–Iwaniec bound via [HK, Lemma 5] for `2^m` conductors.
-/

open Finset
open scoped BigOperators Classical

noncomputable section

namespace D1220.EB

/-- Circle-method data for one cylinder (η indexed by `ℕ`). -/
structure CMData where
  etas : Finset ℕ
  a : ℕ → ℝ
  inner : ℕ → ℝ
  good : ℕ → Prop
  so : ℕ → ℕ
  minor : ℝ
  freeze : ℝ
  Bstar : ℝ

variable (d : CMData)

def Node_Split (charL : ℝ) : Prop :=
  charL ≤ d.minor + d.freeze + ∑ η ∈ d.etas, d.a η * d.inner η

def Lit_BourgainMinor (n : ℕ) (Mf C0 : ℝ) : Prop :=
  d.minor ≤ Mf * Real.exp (-(n : ℝ) / 80000) * (n : ℝ) ^ C0

def Node_Freeze (n : ℕ) (Mf C0 : ℝ) : Prop :=
  d.freeze ≤ Mf * Real.exp (-(n : ℝ) / 80000) * (n : ℝ) ^ C0

def Node_aBound (n : ℕ) (C1 : ℝ) : Prop :=
  ∀ η ∈ d.etas, 0 ≤ d.a η ∧ d.a η ≤ C1 * n

/-- eq:eb-leaf-good with its implied constant `CK` (which may depend on `K`, `b`, `r0`, `W0`). -/
def Lit_LeafGood (n : ℕ) (K CK : ℝ) : Prop :=
  (∑ η ∈ d.etas.filter (fun η => d.good η), d.a η ≤ CK * (n : ℝ) ^ (1 - K / 2)) ∧
    ((d.etas.filter (fun η => ¬ d.good η)).card : ℝ) ≤ CK * (1 + (n : ℝ) ^ (K / 2))

def Node_Inner (n : ℕ) (Mf C2 T0 : ℝ) : Prop :=
  ∀ η ∈ d.etas, 0 ≤ d.inner η ∧
    d.inner η ≤ Mf * ((if 1 < d.so η then (n : ℝ) ^ C2 * T0 / (d.so η).totient else 0) +
      4 * (n : ℝ) ^ (2 : ℝ) * d.Bstar)

def Node_Digital (n : ℕ) (c : ℝ) : Prop :=
  0 ≤ d.Bstar ∧ d.Bstar ≤ Real.exp (-c * Real.sqrt n)

def Lit_BadConductor (n : ℕ) (E : ℝ) : Prop :=
  ∀ η ∈ d.etas, ¬ d.good η → 1 < d.so η → (((d.so η).totient : ℝ))⁻¹ ≤ (n : ℝ) ^ (-E)

/-- All nodes for one cylinder. -/
def AllNodes (n : ℕ) (Mf charL C0 C1 C2 T0 c K CK E : ℝ) : Prop :=
  Node_Split d charL ∧ Lit_BourgainMinor d n Mf C0 ∧ Node_Freeze d n Mf C0 ∧
    Node_aBound d n C1 ∧ Lit_LeafGood d n K CK ∧ Node_Inner d n Mf C2 T0 ∧ Node_Digital d n c ∧
    Lit_BadConductor d n E

/-- **Assembly inequality** (paper l. 1471–1477). -/
theorem assembly_bound (n : ℕ) (hn : 1 ≤ n) (Mf charL C0 C1 C2 T0 c K CK E : ℝ)
    (hMf : 0 ≤ Mf) (hT0 : 0 ≤ T0) (hC1 : 0 ≤ C1)
    (h : AllNodes d n Mf charL C0 C1 C2 T0 c K CK E) :
    charL ≤ Mf * (2 * Real.exp (-(n : ℝ) / 80000) * (n : ℝ) ^ C0 +
      CK * (n : ℝ) ^ (1 - K / 2) * ((n : ℝ) ^ C2 * T0 + 4 * (n : ℝ) ^ (2 : ℝ) *
        Real.exp (-c * Real.sqrt n)) +
      CK * (1 + (n : ℝ) ^ (K / 2)) * (C1 * n) * ((n : ℝ) ^ C2 * T0 * (n : ℝ) ^ (-E) +
        4 * (n : ℝ) ^ (2 : ℝ) * Real.exp (-c * Real.sqrt n))) := by
  obtain ⟨hS, hmin, hfr, ha, ⟨hgood, hbad⟩, hin, ⟨hB0, hB⟩, hcond⟩ := h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set e := Real.exp (-c * Real.sqrt n)
  set G := (n : ℝ) ^ C2 * T0 + 4 * (n : ℝ) ^ (2 : ℝ) * e
  set Bd := (n : ℝ) ^ C2 * T0 * (n : ℝ) ^ (-E) + 4 * (n : ℝ) ^ (2 : ℝ) * e
  have hn2 : 0 ≤ (n : ℝ) ^ (2 : ℝ) := by positivity
  have hnC2 : 0 ≤ (n : ℝ) ^ C2 := by positivity
  -- each inner term
  have hinG : ∀ η ∈ d.etas, d.inner η ≤ Mf * G := by
    intro η hη
    obtain ⟨-, hle⟩ := hin η hη
    refine hle.trans (mul_le_mul_of_nonneg_left ?_ hMf)
    have h4 : 4 * (n : ℝ) ^ (2 : ℝ) * d.Bstar ≤ 4 * (n : ℝ) ^ (2 : ℝ) * e :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    have h1 : (if 1 < d.so η then (n : ℝ) ^ C2 * T0 / (d.so η).totient else 0) ≤
        (n : ℝ) ^ C2 * T0 := by
      split_ifs with hs
      · have hφ : (1 : ℝ) ≤ (d.so η).totient := by
          exact_mod_cast Nat.totient_pos.2 (by omega : 0 < d.so η)
        exact div_le_self (by positivity) hφ
      · positivity
    linarith
  have hinB : ∀ η ∈ d.etas, ¬ d.good η → d.inner η ≤ Mf * Bd := by
    intro η hη hg
    obtain ⟨-, hle⟩ := hin η hη
    refine hle.trans (mul_le_mul_of_nonneg_left ?_ hMf)
    have h4 : 4 * (n : ℝ) ^ (2 : ℝ) * d.Bstar ≤ 4 * (n : ℝ) ^ (2 : ℝ) * e :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    have h1 : (if 1 < d.so η then (n : ℝ) ^ C2 * T0 / (d.so η).totient else 0) ≤
        (n : ℝ) ^ C2 * T0 * (n : ℝ) ^ (-E) := by
      split_ifs with hs
      · rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (hcond η hη hg hs) (by positivity)
      · positivity
    linarith
  have hsplit : ∑ η ∈ d.etas, d.a η * d.inner η =
      ∑ η ∈ d.etas.filter (fun η => d.good η), d.a η * d.inner η +
        ∑ η ∈ d.etas.filter (fun η => ¬ d.good η), d.a η * d.inner η :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have hgsum : ∑ η ∈ d.etas.filter (fun η => d.good η), d.a η * d.inner η ≤
      CK * (n : ℝ) ^ (1 - K / 2) * (Mf * G) := by
    calc ∑ η ∈ d.etas.filter (fun η => d.good η), d.a η * d.inner η
        ≤ ∑ η ∈ d.etas.filter (fun η => d.good η), d.a η * (Mf * G) := by
          refine sum_le_sum fun η hη => ?_
          have hη' := (mem_filter.1 hη).1
          exact mul_le_mul_of_nonneg_left (hinG η hη') (ha η hη').1
      _ = (∑ η ∈ d.etas.filter (fun η => d.good η), d.a η) * (Mf * G) := by rw [sum_mul]
      _ ≤ CK * (n : ℝ) ^ (1 - K / 2) * (Mf * G) := by
          have : 0 ≤ Mf * G := by positivity
          exact mul_le_mul_of_nonneg_right hgood this
  have hbsum : ∑ η ∈ d.etas.filter (fun η => ¬ d.good η), d.a η * d.inner η ≤
      CK * (1 + (n : ℝ) ^ (K / 2)) * ((C1 * n) * (Mf * Bd)) := by
    have hBd : 0 ≤ Mf * Bd := by positivity
    calc ∑ η ∈ d.etas.filter (fun η => ¬ d.good η), d.a η * d.inner η
        ≤ ∑ η ∈ d.etas.filter (fun η => ¬ d.good η), (C1 * n) * (Mf * Bd) := by
          refine sum_le_sum fun η hη => ?_
          obtain ⟨hη', hg⟩ := mem_filter.1 hη
          obtain ⟨ha0, ha1⟩ := ha η hη'
          have hi0 := (hin η hη').1
          exact mul_le_mul ha1 (hinB η hη' hg) hi0 (by positivity)
      _ = ((d.etas.filter (fun η => ¬ d.good η)).card : ℝ) * ((C1 * n) * (Mf * Bd)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ CK * (1 + (n : ℝ) ^ (K / 2)) * ((C1 * n) * (Mf * Bd)) :=
          mul_le_mul_of_nonneg_right hbad (by positivity)
  have hmf : d.minor + d.freeze ≤ Mf * (2 * Real.exp (-(n : ℝ) / 80000) * (n : ℝ) ^ C0) := by
    unfold Lit_BourgainMinor at hmin; unfold Node_Freeze at hfr; linarith
  unfold Node_Split at hS
  calc charL ≤ d.minor + d.freeze + ∑ η ∈ d.etas, d.a η * d.inner η := hS
    _ ≤ Mf * (2 * Real.exp (-(n : ℝ) / 80000) * (n : ℝ) ^ C0) +
          (CK * (n : ℝ) ^ (1 - K / 2) * (Mf * G) +
            CK * (1 + (n : ℝ) ^ (K / 2)) * ((C1 * n) * (Mf * Bd))) := by
        rw [hsplit]; linarith
    _ = _ := by ring

/-- `x^B ≤ K exp(c √x)` for `x ≥ 1`. -/
theorem poly_le_exp_sqrt (B c : ℝ) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 ≤ x → x ^ B ≤ K * Real.exp (c * Real.sqrt x) := by
  set a : ℝ := c / (4 * B + 1) with ha
  have ha0 : 0 < a := by positivity
  refine ⟨Real.exp ((4 * B + 1) * (1 / (4 * a))), Real.exp_pos _, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hs1 : 1 ≤ Real.sqrt x := by rw [Real.one_le_sqrt]; exact hx
  have hs0 : 0 ≤ Real.sqrt x := by linarith
  -- log x = 2 log √x ≤ 2 · 2 (√x)^{1/2} = 4 x^{1/4}, and x^{1/4} = √(√x) ≤ a √x + 1/(4a)
  have hlog : Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
    have h1 := Real.log_le_rpow_div hs0 (by norm_num : (0 : ℝ) < 1 / 2)
    have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
      rw [Real.log_sqrt hx0.le]; ring
    rw [h2, Real.sqrt_eq_rpow (Real.sqrt x)]; linarith
  have hq := sqrt_le_lin (Real.sqrt x) a hs0 ha0
  have hBl : B * Real.log x ≤ (4 * B + 1) * Real.sqrt (Real.sqrt x) := by
    have : B * Real.log x ≤ B * (4 * Real.sqrt (Real.sqrt x)) := mul_le_mul_of_nonneg_left hlog hB
    have h0 : 0 ≤ Real.sqrt (Real.sqrt x) := Real.sqrt_nonneg _
    nlinarith
  have hA : (4 * B + 1) * Real.sqrt (Real.sqrt x) ≤
      (4 * B + 1) * (a * Real.sqrt x + 1 / (4 * a)) := mul_le_mul_of_nonneg_left hq (by positivity)
  have hax : (4 * B + 1) * (a * Real.sqrt x) = c * Real.sqrt x := by rw [ha]; field_simp
  rw [Real.rpow_def_of_pos hx0, ← Real.exp_add, Real.exp_le_exp]
  nlinarith

end D1220.EB
