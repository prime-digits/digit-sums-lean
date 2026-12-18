import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.PeriodCount
import DigitSums.H1.Q2SmallDen

/-!
# (Q2), step 4: the diagonal `T = T'`

Source: `/tmp/final/P1.tex` (final text of Paper 1), proof of (Q2) in `thm:quarter`, ll. 2297–2301:
"For `T = T'` after expanding, `‖qT‖ ≪ X/K` is necessary and at most one grid point is possible.
For `r ≥ K/(20X)` the number of `q` is `≪ (1 + Q/r)(1 + rX/K) ≪ X(Q/K + r/K)`. … For `r ≤ Q` use
the period count just given. For `r ≍ R > Q`, fix `q` first. The reduced `T` are spaced by
`≫ R^{-2}`, hence at most `O(Q(1 + XR²/W))` lie in the grid windows, each with
`M_T² ≤ N^{o(1)}/R²`. Their squared mass is `≪ N^{o(1)}(Q/R² + X/K) ≪ N^{o(1)} X/K` because
`Q² ≫ W` … Sum over dyadic `R`, `q` and `h` with weight `1/q`."

Setting (as in `Q2SmallDen`). After enlarging to the full grid `t = k/q`, `k < q`, and expanding
the square, the diagonal is
`Σ_q wt(q) Σ_{h ∈ H(q)} Σ_{k<q} Σ_{T = u/r, r ≥ R₀} ‖m r u (qh)‖² ‖G (qh) (T + k/q)‖²`
(`diagGrid`), where `‖m r u l‖ ≤ M r u` (the paper's `M_T`), `G l x = 0` for `‖x‖ > η`,
`‖G‖ ≤ Bw`, `q` runs over `Qs ⊆ [1, Q₁]` (the support of `Φ(q/Q)`, `Q₁ = 3Q`), and
`wt(q) · #H(q) ≤ c₀` (in the paper `wt(q) = Φ(q/Q)/q`, `#H(q) ≪ K`, so `c₀ ≪ K/Q = W/Q²`).

Main results.
* `period_count_upto`: the period count `#{q ≤ Q₁ : ‖qu/r‖ ≤ δ} ≤ (1 + Q₁/r)(1 + 2rδ)` for any
  set of `q ∈ [1, Q₁]` (the proved `period_count` is for `q ∼ Q`).
* `card_window_le`: reduced fractions `u/r` with `r ≤ 2R` in a window `‖u/r + c‖ ≤ η` number at
  most `1 + 8ηR²` (the spacing `≫ R⁻²`).
* `q2_diagonal`: if `2Q₁η < 1`, `M r u ≤ C_m / r`, `Rs ⊆ [1, R_m]` and `R_m ≤ Q₁ 2^L`, then
  the diagonal is `≤ c₀ Bw² ((1 + Q₁/R₀ + 4Q₁²η) Σ_{r,u} M r u² + C_m² (2 + 8 Q₁² η L))`.
* `q2_diagonal_scaled`: the same in the paper's scales, `≤ c₁ Bw² X (133 Σ M² + C_m² (2 + 144 L))`
  for `Q₁ = 3Q`, `η = 2X/W`, `R₀ = K/(20X)`, `c₀ ≤ c₁ W/Q²`, `W ≤ Q² X`, `24 Q X < W`.
  With `Bw ≪ W`, `Σ M² ≤ N^{o(1)}`, `C_m ≤ N^{o(1)}` and `L ≪ log N` this is the paper's
  `≪ W² X N^{o(1)}`.

Rigor: proved in Lean (standard axioms).
-/

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

/-- The diagonal `T = T'` of the expanded square, on the full grid `k/q`, `k < q`, for reduced
frequencies `u/r`, `r ∈ Rs`, `r ≥ R₀`. -/
def diagGrid (Rs : Finset ℕ) (R0 : ℝ) (m : ℕ → ℕ → ℤ → ℂ) (G : ℤ → ℝ → ℂ) (q : ℕ) (l : ℤ) : ℝ :=
  ∑ k ∈ range q, ∑ r ∈ Rs.filter (fun r : ℕ => R0 ≤ (r : ℝ)),
    ∑ u ∈ (range r).filter (fun u => Nat.Coprime u r),
      ‖m r u l‖ ^ 2 * ‖G l ((u : ℝ) / r + (k : ℝ) / q)‖ ^ 2

namespace Q2DiagonalAux

open Q2SmallDenAux

/-- At most one grid point `k/q` in a window of radius `η` when `2qη < 1`. -/
lemma card_k_le_one (q : ℕ) (hq : 1 ≤ q) (η x : ℝ) (hη : 2 * q * η < 1) :
    ((range q).filter (fun k : ℕ => Spec.dnint (x + (k : ℝ) / q) ≤ η)).card ≤ 1 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [Finset.mem_filter, Finset.mem_range] at ha hb
  have h1 : Spec.dnint ((((a : ℤ) - b : ℤ) : ℝ) / q) ≤ 2 * η := by
    have := dnint_sub_le (x + (a : ℝ) / q) (x + (b : ℝ) / q)
    have he : x + (a : ℝ) / q - (x + (b : ℝ) / q) = (((a : ℤ) - b : ℤ) : ℝ) / q := by
      push_cast; ring
    rw [he] at this; linarith
  have h2 : Spec.dnint ((((a : ℤ) - b : ℤ) : ℝ) / q) < 1 / q := by
    rw [lt_div_iff₀ hq0]
    have : 2 * η * q < 1 := by linarith
    nlinarith
  have h3 := int_of_dnint_lt _ q hq h2
  have h4 : ((a : ℤ) - b) = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h3
    simp only [Int.natAbs_natCast]
    omega
  omega

/-- A grid point in the window forces `‖q x‖ ≤ q η`. -/
lemma dnint_mul_of_window (q k : ℕ) (hq : 1 ≤ q) (η x : ℝ)
    (h : Spec.dnint (x + (k : ℝ) / q) ≤ η) : Spec.dnint ((q : ℝ) * x) ≤ q * η := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have he : (q : ℝ) * (x + (k : ℝ) / q) = (q : ℝ) * x + ((k : ℤ) : ℝ) := by
    push_cast; field_simp
  have := dnint_nat_mul_le q (x + (k : ℝ) / q)
  rw [he, dnint_add_int] at this
  exact this.trans (mul_le_mul_of_nonneg_left h hq0.le)

/-- Distinct reduced fractions in `[0,1)` are `1/(rr')`-separated modulo one. -/
lemma sep (r u r' u' : ℕ) (hr : 1 ≤ r) (hr' : 1 ≤ r') (hu : u < r) (hu' : u' < r')
    (hc : Nat.Coprime u r) (hc' : Nat.Coprime u' r') (hne : (r, u) ≠ (r', u')) :
    1 / ((r * r' : ℕ) : ℝ) ≤ Spec.dnint ((u : ℝ) / r - (u' : ℝ) / r') := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hr0' : (0 : ℝ) < r' := by exact_mod_cast hr'
  have he : (u : ℝ) / r - (u' : ℝ) / r' = (((u * r' : ℕ) : ℤ) - ((u' * r : ℕ) : ℤ) : ℤ) /
      ((r * r' : ℕ) : ℝ) := by
    push_cast; field_simp
  rw [he]
  apply dnint_div_ge _ _ (Nat.one_le_iff_ne_zero.2 (by positivity))
  rintro ⟨z, hz⟩
  have hb1 : u * r' < r * r' := Nat.mul_lt_mul_of_pos_right hu (by omega)
  have hb2 : u' * r < r * r' := by
    rw [mul_comm r r']; exact Nat.mul_lt_mul_of_pos_right hu' (by omega)
  have hz0 : z = 0 := by
    have hpos : (0 : ℤ) < ((r * r' : ℕ) : ℤ) := by exact_mod_cast (by positivity : 0 < r * r')
    have h1 : ((r * r' : ℕ) : ℤ) * z < ((r * r' : ℕ) : ℤ) := by
      rw [← hz]; push_cast; omega
    have h2 : -((r * r' : ℕ) : ℤ) < ((r * r' : ℕ) : ℤ) * z := by
      rw [← hz]; push_cast; omega
    have h3 : z < 1 := by
      by_contra hcon; have := not_lt.1 hcon; nlinarith
    have h4 : -1 < z := by
      by_contra hcon; have := not_lt.1 hcon; nlinarith
    omega
  rw [hz0, mul_zero, sub_eq_zero] at hz
  have hz' : u * r' = u' * r := by exact_mod_cast hz
  have hrr : r ∣ r' := by
    have : r ∣ u * r' := ⟨u', by rw [hz']; ring⟩
    exact Nat.Coprime.dvd_of_dvd_mul_left hc.symm this
  have hrr' : r' ∣ r := by
    have : r' ∣ u' * r := ⟨u, by rw [← hz']; ring⟩
    exact Nat.Coprime.dvd_of_dvd_mul_left hc'.symm this
  have hreq : r = r' := Nat.dvd_antisymm hrr hrr'
  subst hreq
  have : u = u' := Nat.eq_of_mul_eq_mul_right (by omega) hz'
  exact hne (by rw [this])

/-- Reduced fractions `u/r`, `r ≤ 2R`, in one window `‖u/r + c‖ ≤ η`: at most `1 + 8ηR²`. -/
lemma card_window_le (S : Finset ℕ) (R η c : ℝ) (hR : 0 < R) (hη : 0 ≤ η)
    (hS : ∀ r ∈ S, 1 ≤ r ∧ (r : ℝ) ≤ 2 * R) :
    (∑ r ∈ S, (((range r).filter (fun u => Nat.Coprime u r)).filter
        (fun u : ℕ => Spec.dnint ((u : ℝ) / r + c) ≤ η)).card : ℝ) ≤ 8 * η * R ^ 2 + 1 := by
  set P := S.sigma (fun r => ((range r).filter (fun u => Nat.Coprime u r)).filter
        (fun u : ℕ => Spec.dnint ((u : ℝ) / r + c) ≤ η)) with hP
  have hcard : P.card = ∑ r ∈ S, (((range r).filter (fun u => Nat.Coprime u r)).filter
        (fun u : ℕ => Spec.dnint ((u : ℝ) / r + c) ≤ η)).card := Finset.card_sigma _ _
  set φ : (Σ _ : ℕ, ℕ) → ℝ := fun p => ((p.2 : ℝ) / p.1 + c) - round ((p.2 : ℝ) / p.1 + c)
    with hφ
  set s : ℝ := 4 * R ^ 2 with hs
  have hs0 : 0 < s := by positivity
  set f : (Σ _ : ℕ, ℕ) → ℕ := fun p => ⌊(φ p + η) * s⌋₊ with hf
  have hφb : ∀ p ∈ P, |φ p| ≤ η := by
    intro p hp
    simp only [hP, Finset.mem_sigma, Finset.mem_filter] at hp
    exact hp.2.2
  have hmaps : Set.MapsTo f P (range (⌊8 * η * R ^ 2⌋₊ + 1)) := by
    intro p hp
    have hb := abs_le.1 (hφb p hp)
    simp only [Finset.coe_range, Set.mem_Iio, hf]
    apply Nat.lt_succ_of_le
    apply Nat.floor_le_floor
    have : (φ p + η) * s ≤ (2 * η) * s := mul_le_mul_of_nonneg_right (by linarith) hs0.le
    rw [hs] at this; linarith
  have hinj : Set.InjOn f P := by
    intro p hp p' hp' hpp
    rw [Finset.mem_coe] at hp hp'
    by_contra hne
    have hb := abs_le.1 (hφb p hp)
    have hb' := abs_le.1 (hφb p' hp')
    have hx0 : 0 ≤ (φ p + η) * s := mul_nonneg (by linarith) hs0.le
    have hx0' : 0 ≤ (φ p' + η) * s := mul_nonneg (by linarith) hs0.le
    have hclose : |(φ p + η) * s - (φ p' + η) * s| < 1 := by
      have e1 := Nat.floor_le hx0
      have e2 := Nat.lt_floor_add_one ((φ p + η) * s)
      have e3 := Nat.floor_le hx0'
      have e4 := Nat.lt_floor_add_one ((φ p' + η) * s)
      simp only [hf] at hpp
      rw [hpp] at e1 e2
      rw [abs_lt]; constructor <;> linarith
    have hclose' : |φ p - φ p'| < 1 / s := by
      rw [lt_div_iff₀ hs0]
      have : (φ p + η) * s - (φ p' + η) * s = (φ p - φ p') * s := by ring
      rw [this, abs_mul, abs_of_pos hs0] at hclose; exact hclose
    simp only [hP, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hp hp'
    obtain ⟨r, u⟩ := p
    obtain ⟨r', u'⟩ := p'
    simp only at hp hp' hclose'
    have hr := hS r hp.1
    have hr' := hS r' hp'.1
    have hne' : (r, u) ≠ (r', u') := by
      intro h; apply hne; simp only [Prod.mk.injEq] at h; rw [h.1, h.2]
    have hsep := sep r u r' u' hr.1 hr'.1 hp.2.1.1 hp'.2.1.1 hp.2.1.2 hp'.2.1.2 hne'
    have hd : Spec.dnint (φ ⟨r, u⟩ - φ ⟨r', u'⟩) = Spec.dnint ((u : ℝ) / r - (u' : ℝ) / r') := by
      have : φ ⟨r, u⟩ - φ ⟨r', u'⟩ = ((u : ℝ) / r - (u' : ℝ) / r') +
          ((-(round ((u : ℝ) / r + c)) + round ((u' : ℝ) / r' + c) : ℤ) : ℝ) := by
        simp only [hφ]; push_cast; ring
      rw [this, dnint_add_int]
    have hrr : ((r * r' : ℕ) : ℝ) ≤ s := by
      push_cast
      have := mul_le_mul hr.2 hr'.2 (by positivity) (by linarith)
      rw [hs]; nlinarith
    have hpos : (0 : ℝ) < ((r * r' : ℕ) : ℝ) := by
      have := hr.1; have := hr'.1; positivity
    have h1 : 1 / s ≤ 1 / ((r * r' : ℕ) : ℝ) := one_div_le_one_div_of_le hpos hrr
    have h2 := dnint_le_abs (φ ⟨r, u⟩ - φ ⟨r', u'⟩)
    rw [hd] at h2
    linarith
  have hle := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Finset.card_range] at hle
  rw [← Nat.cast_sum, ← hcard]
  have h3 : ((P.card : ℕ) : ℝ) ≤ (⌊8 * η * R ^ 2⌋₊ : ℝ) + 1 := by exact_mod_cast hle
  have h4 : (⌊8 * η * R ^ 2⌋₊ : ℝ) ≤ 8 * η * R ^ 2 := Nat.floor_le (by positivity)
  linarith

/-- Period count for `q ∈ [1, Q₁]`: `#{q : ‖qu/r‖ ≤ δ} ≤ (1 + Q₁/r)(1 + 2rδ)`. -/
lemma period_count_upto (Q1 δ : ℝ) (hQ1 : 0 ≤ Q1) (hδ : 0 ≤ δ) (Qs : Finset ℕ)
    (hQs : ∀ q ∈ Qs, 1 ≤ q ∧ (q : ℝ) ≤ Q1) (u r : ℕ) (hr : 1 ≤ r) (hcop : Nat.Coprime u r) :
    ((Qs.filter (fun q : ℕ => Spec.dnint ((q : ℝ) * u / r) ≤ δ)).card : ℝ)
      ≤ (1 + Q1 / r) * (1 + 2 * r * δ) := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  set S := (range r).filter (fun j : ℕ => Spec.dnint ((j : ℝ) / r) ≤ δ) with hS
  set b := ⌊Q1⌋₊
  set F := Qs.filter (fun q : ℕ => Spec.dnint ((q : ℝ) * u / r) ≤ δ) with hF
  have hmaps : ∀ q ∈ F, q * u % r ∈ S := by
    intro q hq
    rw [hF, mem_filter] at hq
    rw [hS, mem_filter, mem_range]
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    rw [← PeriodCount_aux_dn q u r hr]; exact hq.2
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  have hb : ∀ j ∈ S, (F.filter (fun q => q * u % r = j)).card ≤ (b - 0 - 1) / r + 1 := by
    intro j _
    refine le_trans (Finset.card_le_card ?_) (PeriodCount_aux_fibre 0 b u r hr hcop j)
    intro q hq
    simp only [hF, mem_filter, mem_Ioc] at hq ⊢
    have := hQs q hq.1.1
    exact ⟨⟨by omega, Nat.le_floor this.2⟩, hq.2⟩
  have h1 : F.card ≤ S.card * ((b - 0 - 1) / r + 1) := by
    rw [hfib]
    calc _ ≤ ∑ j ∈ S, ((b - 0 - 1) / r + 1) := Finset.sum_le_sum hb
      _ = _ := by simp
  have h2 : (((b - 0 - 1) / r : ℕ) : ℝ) ≤ Q1 / r := by
    refine le_trans (Nat.cast_div_le) ?_
    apply div_le_div_of_nonneg_right _ hrpos.le
    have hb2 : (b : ℝ) ≤ Q1 := Nat.floor_le hQ1
    have : ((b - 0 - 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast (by omega : b - 0 - 1 ≤ b)
    linarith
  have h3 : ((S.card : ℕ) : ℝ) ≤ 1 + 2 * r * δ := PeriodCount_aux_S r hr δ hδ
  have h4 : (F.card : ℝ) ≤ S.card * (((b - 0 - 1) / r : ℕ) + 1 : ℝ) := by exact_mod_cast h1
  calc (F.card : ℝ) ≤ S.card * (((b - 0 - 1) / r : ℕ) + 1 : ℝ) := h4
    _ ≤ (1 + 2 * r * δ) * (1 + Q1 / r) := by
        apply mul_le_mul h3 (by linarith) (by positivity) (by positivity)
    _ = _ := by ring

/-- Every `r ∈ (Q₁, Q₁ 2^L]` lies in a dyadic block `(Q₁ 2^i, Q₁ 2^{i+1}]`, `i < L`. -/
lemma cover (A : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ r, 0 ≤ f r) (Q1 : ℝ) (L : ℕ)
    (hA : ∀ r ∈ A, Q1 < r ∧ (r : ℝ) ≤ Q1 * 2 ^ L) :
    ∑ r ∈ A, f r ≤ ∑ i ∈ range L,
      ∑ r ∈ A.filter (fun r : ℕ => Q1 * 2 ^ i < r ∧ (r : ℝ) ≤ Q1 * 2 ^ (i + 1)), f r := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro r hr
  obtain ⟨h1, h2⟩ := hA r hr
  have hex : ∃ j : ℕ, (r : ℝ) ≤ Q1 * 2 ^ (j + 1) := by
    rcases Nat.eq_zero_or_pos L with h0 | hpos
    · rw [h0] at h2; simp at h2; linarith
    · exact ⟨L - 1, by rwa [Nat.sub_add_cancel hpos]⟩
  classical
  set i := Nat.find hex with hi
  have hspec : (r : ℝ) ≤ Q1 * 2 ^ (i + 1) := Nat.find_spec hex
  have hlow : Q1 * 2 ^ i < r := by
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · rw [h0]; simpa using h1
    · have hmin := Nat.find_min hex (show i - 1 < i by omega)
      rw [Nat.sub_add_cancel hpos] at hmin
      exact not_le.1 hmin
  have hiL : i < L := by
    by_contra hc
    have hLi : L ≤ i := not_lt.1 hc
    rcases Nat.eq_zero_or_pos L with h0 | hpos
    · rw [h0] at h2; simp at h2; linarith
    · have := Nat.find_min' hex (show (r : ℝ) ≤ Q1 * 2 ^ (L - 1 + 1) by
        rwa [Nat.sub_add_cancel hpos])
      omega
  have hterm := Finset.single_le_sum (f := fun j => if Q1 * 2 ^ j < r ∧ (r : ℝ) ≤ Q1 * 2 ^ (j + 1)
      then f r else 0) (fun j _ => by split_ifs; exacts [hf r, le_rfl]) (Finset.mem_range.2 hiL)
  have hite : (if Q1 * 2 ^ i < r ∧ (r : ℝ) ≤ Q1 * 2 ^ (i + 1) then f r else 0) = f r := by
    split_ifs with hc
    · rfl
    · exact absurd ⟨hlow, hspec⟩ hc
  rw [hite] at hterm
  exact hterm

/-- Large denominators `r > Q₁`, one modulus `q`: by dyadic blocks and spacing,
`Σ_{k<q} Σ_{r>Q₁} Σ*_u M² [‖u/r + k/q‖ ≤ η] ≤ q C_m² (2/Q₁² + 8ηL)`. -/
lemma large_part (q : ℕ) (Q1 η Cm Rm : ℝ) (L : ℕ) (Rs : Finset ℕ) (M : ℕ → ℕ → ℝ)
    (hQ1 : 0 < Q1) (hη : 0 ≤ η) (hM : ∀ r u, 0 ≤ M r u)
    (hRs : ∀ r ∈ Rs, 1 ≤ r ∧ (r : ℝ) ≤ Rm) (hL : Rm ≤ Q1 * 2 ^ L)
    (hMC : ∀ r ∈ Rs, Q1 < r → ∀ u, Nat.Coprime u r → M r u ≤ Cm / r) :
    ∑ k ∈ range q, ∑ r ∈ Rs.filter (fun r : ℕ => Q1 < r),
      ∑ u ∈ (range r).filter (fun u => Nat.Coprime u r),
        (if Spec.dnint ((u : ℝ) / r + (k : ℝ) / q) ≤ η then M r u ^ 2 else 0)
      ≤ q * (Cm ^ 2 * (2 / Q1 ^ 2 + 8 * η * L)) := by
  have hCm2 : 0 ≤ Cm ^ 2 := sq_nonneg _
  have hq : (q : ℝ) * (Cm ^ 2 * (2 / Q1 ^ 2 + 8 * η * L)) =
      ∑ k ∈ range q, Cm ^ 2 * (2 / Q1 ^ 2 + 8 * η * L) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hq]
  apply Finset.sum_le_sum
  intro k _
  set c : ℝ := (k : ℝ) / q
  set f : ℕ → ℝ := fun r => ∑ u ∈ (range r).filter (fun u => Nat.Coprime u r),
      (if Spec.dnint ((u : ℝ) / r + c) ≤ η then M r u ^ 2 else 0) with hf
  have hf0 : ∀ r, 0 ≤ f r := fun r => Finset.sum_nonneg (fun u _ => by
    split_ifs; exacts [sq_nonneg _, le_rfl])
  have hcov := cover (Rs.filter (fun r : ℕ => Q1 < r)) f hf0 Q1 L (by
    intro r hr
    rw [Finset.mem_filter] at hr
    exact ⟨hr.2, (hRs r hr.1).2.trans hL⟩)
  refine hcov.trans ?_
  have hblock : ∀ i ∈ range L, ∑ r ∈ (Rs.filter (fun r : ℕ => Q1 < r)).filter
      (fun r : ℕ => Q1 * 2 ^ i < r ∧ (r : ℝ) ≤ Q1 * 2 ^ (i + 1)), f r
        ≤ Cm ^ 2 * 8 * η + Cm ^ 2 / Q1 ^ 2 * (1 / 4) ^ i := by
    intro i _
    set R : ℝ := Q1 * 2 ^ i with hR
    have hR0 : 0 < R := by positivity
    set B := (Rs.filter (fun r : ℕ => Q1 < r)).filter
      (fun r : ℕ => Q1 * 2 ^ i < r ∧ (r : ℝ) ≤ Q1 * 2 ^ (i + 1)) with hB
    have hBs : ∀ r ∈ B, 1 ≤ r ∧ (r : ℝ) ≤ 2 * R := by
      intro r hr
      simp only [hB, Finset.mem_filter] at hr
      refine ⟨(hRs r hr.1.1).1, ?_⟩
      have := hr.2.2; rw [pow_succ] at this; rw [hR]; linarith
    have hstep : ∀ r ∈ B, f r ≤ Cm ^ 2 / R ^ 2 * ((((range r).filter
        (fun u => Nat.Coprime u r)).filter
        (fun u : ℕ => Spec.dnint ((u : ℝ) / r + c) ≤ η)).card : ℝ) := by
      intro r hr
      simp only [hB, Finset.mem_filter] at hr
      have hrR : R < r := hr.2.1
      have hr0 : (0 : ℝ) < r := hR0.trans hrR
      simp only [hf]
      rw [← Finset.sum_filter]
      rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro u hu
      have huc : Nat.Coprime u r := (Finset.mem_filter.1 (Finset.mem_filter.1 hu).1).2
      have h1 := hMC r hr.1.1 hr.1.2 u huc
      have h2 : Cm / r ≤ |Cm| / R := by
        calc Cm / r ≤ |Cm| / r := div_le_div_of_nonneg_right (le_abs_self _) hr0.le
          _ ≤ |Cm| / R := div_le_div_of_nonneg_left (abs_nonneg _) hR0 hrR.le
      have h3 : M r u ^ 2 ≤ (|Cm| / R) ^ 2 := pow_le_pow_left₀ (hM r u) (h1.trans h2) 2
      rw [div_pow, sq_abs] at h3
      exact h3
    calc ∑ r ∈ B, f r ≤ ∑ r ∈ B, Cm ^ 2 / R ^ 2 * ((((range r).filter
          (fun u => Nat.Coprime u r)).filter
          (fun u : ℕ => Spec.dnint ((u : ℝ) / r + c) ≤ η)).card : ℝ) := Finset.sum_le_sum hstep
      _ = Cm ^ 2 / R ^ 2 * ∑ r ∈ B, ((((range r).filter
          (fun u => Nat.Coprime u r)).filter
          (fun u : ℕ => Spec.dnint ((u : ℝ) / r + c) ≤ η)).card : ℝ) := by rw [Finset.mul_sum]
      _ ≤ Cm ^ 2 / R ^ 2 * (8 * η * R ^ 2 + 1) :=
          mul_le_mul_of_nonneg_left (card_window_le B R η c hR0 hη hBs) (by positivity)
      _ = Cm ^ 2 * 8 * η + Cm ^ 2 / Q1 ^ 2 * (1 / 4) ^ i := by
          have hR2 : R ^ 2 = Q1 ^ 2 * 4 ^ i := by
            rw [hR, mul_pow, ← pow_mul, mul_comm i 2, pow_mul]; norm_num
          rw [hR2, one_div_pow]; field_simp
  refine (Finset.sum_le_sum hblock).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
  have hgeom : ∑ i ∈ range L, (1 / 4 : ℝ) ^ i ≤ 2 := by
    have := geom_sum_Ico_le_of_lt_one (x := (1 / 4 : ℝ)) (m := 0) (n := L) (by norm_num)
      (by norm_num)
    rw [Finset.range_eq_Ico]
    norm_num at this ⊢
    linarith
  have : Cm ^ 2 / Q1 ^ 2 * ∑ i ∈ range L, (1 / 4 : ℝ) ^ i ≤ Cm ^ 2 / Q1 ^ 2 * 2 :=
    mul_le_mul_of_nonneg_left hgeom (by positivity)
  have e : Cm ^ 2 * (2 / Q1 ^ 2 + 8 * η * L) =
      (L : ℝ) * (Cm ^ 2 * 8 * η) + Cm ^ 2 / Q1 ^ 2 * 2 := by
    ring
  rw [e]
  linarith

/-- Small denominators `R₀ ≤ r ≤ Q₁`, one frequency `u/r`: the grid points over all `q` number at
most `1 + Q₁/R₀ + 4Q₁²η` (at most one per `q`, and the period count). -/
lemma small_part (Qs : Finset ℕ) (Q1 η R0 : ℝ) (hQ1 : 0 ≤ Q1) (hη : 0 ≤ η)
    (hQs : ∀ q ∈ Qs, 1 ≤ q ∧ (q : ℝ) ≤ Q1) (hQη : 2 * Q1 * η < 1) (hR0 : 0 < R0)
    (r u : ℕ) (hr : 1 ≤ r) (hcop : Nat.Coprime u r) (hR0r : R0 ≤ r) (hrQ : (r : ℝ) ≤ Q1) :
    ∑ q ∈ Qs, ((((range q).filter
        (fun k : ℕ => Spec.dnint ((u : ℝ) / r + (k : ℝ) / q) ≤ η)).card : ℕ) : ℝ)
      ≤ 1 + Q1 / R0 + 4 * Q1 ^ 2 * η := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hstep : ∀ q ∈ Qs, ((((range q).filter
        (fun k : ℕ => Spec.dnint ((u : ℝ) / r + (k : ℝ) / q) ≤ η)).card : ℕ) : ℝ)
      ≤ if Spec.dnint ((q : ℝ) * u / r) ≤ Q1 * η then 1 else 0 := by
    intro q hq
    obtain ⟨hq1, hqQ⟩ := hQs q hq
    have h2q : 2 * (q : ℝ) * η < 1 := by
      have := mul_le_mul_of_nonneg_right hqQ hη; nlinarith
    have hc := card_k_le_one q hq1 η ((u : ℝ) / r) h2q
    split_ifs with hd
    · exact_mod_cast hc
    · have hz : ((range q).filter
          (fun k : ℕ => Spec.dnint ((u : ℝ) / r + (k : ℝ) / q) ≤ η)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k _ hk
        apply hd
        have := dnint_mul_of_window q k hq1 η _ hk
        rw [← mul_div_assoc] at this
        exact this.trans (mul_le_mul_of_nonneg_right hqQ hη)
      rw [hz]; simp
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  refine (period_count_upto Q1 (Q1 * η) hQ1 (by positivity) Qs hQs u r hr hcop).trans ?_
  have h1 : Q1 / r ≤ Q1 / R0 := div_le_div_of_nonneg_left hQ1 hR0 hR0r
  have h2 : 2 * r * (Q1 * η) ≤ 2 * Q1 * (Q1 * η) := by
    have := mul_le_mul_of_nonneg_right hrQ (by positivity : 0 ≤ 2 * (Q1 * η)); nlinarith
  have e : (1 + Q1 / r) * (1 + 2 * r * (Q1 * η)) =
      1 + Q1 / r + 2 * r * (Q1 * η) + 2 * Q1 ^ 2 * η := by
    field_simp; ring
  rw [e]
  nlinarith

end Q2DiagonalAux

open Q2DiagonalAux in
/-- **(Q2), the diagonal `T = T'`** (`/tmp/final/P1.tex` ll. 2297–2301).
For `q ∈ Qs ⊆ [1, Q₁]`, weights with `wt(q) · #H(q) ≤ c₀`, a kernel `G` vanishing for `‖x‖ > η` and
bounded by `Bw`, coefficients `‖m r u l‖ ≤ M r u` over reduced `u/r`, `r ∈ Rs ⊆ [1, R_m]`, with
`2Q₁η < 1`, `M r u ≤ C_m/r` for `r > Q₁`, and `R_m ≤ Q₁ 2^L`:
`Σ_q Σ_{h∈H(q)} wt(q) Σ_{k<q} Σ_{u/r, r ≥ R₀} ‖m r u (qh)‖² ‖G (qh) (u/r + k/q)‖²
  ≤ c₀ Bw² ((1 + Q₁/R₀ + 4Q₁²η) Σ_{r,u} M r u² + C_m² (2 + 8Q₁²ηL))`.
The first term is the period count for `r ≤ Q₁` (at most one grid point per `q`), the second the
spacing argument for `r > Q₁` over dyadic blocks.

Rigor: proved in Lean (standard axioms). -/
theorem q2_diagonal (Qs : Finset ℕ) (Hs : ℕ → Finset ℤ) (wt : ℕ → ℝ)
    (Q1 η R0 Bw Cm Rm c0 : ℝ) (L : ℕ) (Rs : Finset ℕ) (m : ℕ → ℕ → ℤ → ℂ) (M : ℕ → ℕ → ℝ)
    (G : ℤ → ℝ → ℂ) (hQ1 : 0 < Q1) (hQs : ∀ q ∈ Qs, 1 ≤ q ∧ (q : ℝ) ≤ Q1)
    (hwt : ∀ q ∈ Qs, 0 ≤ wt q) (hc0n : 0 ≤ c0) (hc0 : ∀ q ∈ Qs, wt q * (Hs q).card ≤ c0)
    (hη : 0 ≤ η) (hQη : 2 * Q1 * η < 1) (hR0 : 0 < R0)
    (hRs : ∀ r ∈ Rs, 1 ≤ r ∧ (r : ℝ) ≤ Rm) (hL : Rm ≤ Q1 * 2 ^ L)
    (hG0 : ∀ l x, η < Spec.dnint x → G l x = 0) (hGB : ∀ l x, ‖G l x‖ ≤ Bw)
    (hm : ∀ r u l, ‖m r u l‖ ≤ M r u)
    (hMC : ∀ r ∈ Rs, Q1 < r → ∀ u, Nat.Coprime u r → M r u ≤ Cm / r) :
    ∑ q ∈ Qs, ∑ h ∈ Hs q, wt q * diagGrid Rs R0 m G q ((q : ℤ) * h)
      ≤ c0 * Bw ^ 2 * ((1 + Q1 / R0 + 4 * Q1 ^ 2 * η) *
          ∑ r ∈ Rs, ∑ u ∈ (range r).filter (fun u => Nat.Coprime u r), M r u ^ 2
        + Cm ^ 2 * (2 + 8 * Q1 ^ 2 * η * L)) := by
  have hBw : 0 ≤ Bw := (norm_nonneg _).trans (hGB 0 0)
  have hM : ∀ r u, 0 ≤ M r u := fun r u => (norm_nonneg _).trans (hm r u 0)
  set U : ℕ → Finset ℕ := fun r => (range r).filter (fun u => Nat.Coprime u r) with hU
  set w : ℕ → ℕ → ℕ → ℕ → ℝ := fun q k r u =>
    if Spec.dnint ((u : ℝ) / r + (k : ℝ) / q) ≤ η then M r u ^ 2 else 0 with hw
  have hw0 : ∀ q k r u, 0 ≤ w q k r u := fun q k r u => by
    simp only [hw]; split_ifs; exacts [sq_nonneg _, le_rfl]
  set Dk : ℕ → ℝ := fun q => ∑ k ∈ range q, ∑ r ∈ Rs.filter (fun r : ℕ => R0 ≤ (r : ℝ)),
    ∑ u ∈ U r, w q k r u with hDk
  have hDk0 : ∀ q, 0 ≤ Dk q := fun q => Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hw0 _ _ _ _)))
  -- step A: pointwise
  have stepA : ∀ q l, diagGrid Rs R0 m G q l ≤ Bw ^ 2 * Dk q := by
    intro q l
    unfold diagGrid
    simp only [hDk, Finset.mul_sum]
    apply Finset.sum_le_sum; intro k _
    apply Finset.sum_le_sum; intro r _
    apply Finset.sum_le_sum; intro u _
    simp only [hw]
    split_ifs with hd
    · rw [mul_comm (Bw ^ 2)]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hm r u l) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (hGB _ _) 2) (sq_nonneg _) (sq_nonneg _)
    · rw [hG0 l _ (not_le.1 hd)]; simp
  -- step B: the weights
  have stepB : ∑ q ∈ Qs, ∑ h ∈ Hs q, wt q * diagGrid Rs R0 m G q ((q : ℤ) * h)
      ≤ c0 * Bw ^ 2 * ∑ q ∈ Qs, Dk q := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro q hq
    calc ∑ h ∈ Hs q, wt q * diagGrid Rs R0 m G q ((q : ℤ) * h)
        ≤ ∑ h ∈ Hs q, wt q * (Bw ^ 2 * Dk q) := Finset.sum_le_sum (fun h _ =>
          mul_le_mul_of_nonneg_left (stepA q _) (hwt q hq))
      _ = (wt q * (Hs q).card) * (Bw ^ 2 * Dk q) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ c0 * (Bw ^ 2 * Dk q) := mul_le_mul_of_nonneg_right (hc0 q hq)
          (mul_nonneg (sq_nonneg _) (hDk0 q))
      _ = c0 * Bw ^ 2 * Dk q := by ring
  refine stepB.trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hc0n (sq_nonneg _))
  set F := Rs.filter (fun r : ℕ => R0 ≤ (r : ℝ)) with hF
  set F1 := F.filter (fun r : ℕ => (r : ℝ) ≤ Q1) with hF1
  set F2 := F.filter (fun r : ℕ => ¬ (r : ℝ) ≤ Q1) with hF2
  set S2 := ∑ r ∈ Rs, ∑ u ∈ U r, M r u ^ 2 with hS2
  have hsplit : ∀ q, Dk q = ∑ k ∈ range q, ∑ r ∈ F1, ∑ u ∈ U r, w q k r u
      + ∑ k ∈ range q, ∑ r ∈ F2, ∑ u ∈ U r, w q k r u := by
    intro q
    simp only [hDk]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _
    exact (Finset.sum_filter_add_sum_filter_not F _ _).symm
  simp only [hsplit, Finset.sum_add_distrib]
  -- part 1: `R₀ ≤ r ≤ Q₁`
  have part1 : ∑ q ∈ Qs, ∑ k ∈ range q, ∑ r ∈ F1, ∑ u ∈ U r, w q k r u
      ≤ (1 + Q1 / R0 + 4 * Q1 ^ 2 * η) * S2 := by
    have e : ∑ q ∈ Qs, ∑ k ∈ range q, ∑ r ∈ F1, ∑ u ∈ U r, w q k r u
        = ∑ r ∈ F1, ∑ u ∈ U r, M r u ^ 2 * ∑ q ∈ Qs, ((((range q).filter
          (fun k : ℕ => Spec.dnint ((u : ℝ) / r + (k : ℝ) / q) ≤ η)).card : ℕ) : ℝ) := by
      have e1 : ∀ q, ∑ k ∈ range q, ∑ r ∈ F1, ∑ u ∈ U r, w q k r u
          = ∑ r ∈ F1, ∑ u ∈ U r, ∑ k ∈ range q, w q k r u := by
        intro q
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro r _
        exact Finset.sum_comm
      simp only [e1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro q _
      simp only [hw]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [e, hS2, Finset.mul_sum]
    have hsubF : F1 ⊆ Rs := fun r hr => (Finset.mem_filter.1 (Finset.mem_filter.1 hr).1).1
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsubF (fun r _ _ =>
        mul_nonneg (by positivity) (Finset.sum_nonneg (fun u _ => sq_nonneg (M r u)))))
    apply Finset.sum_le_sum; intro r hr
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro u hu
    simp only [hF1, hF, Finset.mem_filter] at hr
    have huc : Nat.Coprime u r := (Finset.mem_filter.1 hu).2
    have hsp := small_part Qs Q1 η R0 hQ1.le hη hQs hQη hR0 r u (hRs r hr.1.1).1 huc hr.1.2 hr.2
    rw [mul_comm (1 + Q1 / R0 + 4 * Q1 ^ 2 * η)]
    exact mul_le_mul_of_nonneg_left hsp (sq_nonneg _)
  -- part 2: `r > Q₁`
  have part2 : ∑ q ∈ Qs, ∑ k ∈ range q, ∑ r ∈ F2, ∑ u ∈ U r, w q k r u
      ≤ Cm ^ 2 * (2 + 8 * Q1 ^ 2 * η * L) := by
    have hX : 0 ≤ Cm ^ 2 * (2 / Q1 ^ 2 + 8 * η * L) := by positivity
    calc _ ≤ ∑ q ∈ Qs, (q : ℝ) * (Cm ^ 2 * (2 / Q1 ^ 2 + 8 * η * L)) := by
          apply Finset.sum_le_sum; intro q _
          refine le_trans ?_ (large_part q Q1 η Cm Rm L Rs M hQ1 hη hM hRs hL hMC)
          apply Finset.sum_le_sum; intro k _
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro r hr
            simp only [hF2, hF, Finset.mem_filter] at hr ⊢
            exact ⟨hr.1.1, not_le.1 hr.2⟩
          · intro r _ _
            exact Finset.sum_nonneg (fun u _ => hw0 _ _ _ _)
      _ ≤ ∑ q ∈ Qs, Q1 * (Cm ^ 2 * (2 / Q1 ^ 2 + 8 * η * L)) := by
          apply Finset.sum_le_sum; intro q hq
          exact mul_le_mul_of_nonneg_right (hQs q hq).2 hX
      _ = (Qs.card : ℝ) * (Q1 * (Cm ^ 2 * (2 / Q1 ^ 2 + 8 * η * L))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Q1 * (Q1 * (Cm ^ 2 * (2 / Q1 ^ 2 + 8 * η * L))) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hsub : Qs ⊆ Finset.Icc 1 ⌊Q1⌋₊ := by
            intro q hq
            rw [Finset.mem_Icc]
            exact ⟨(hQs q hq).1, Nat.le_floor (hQs q hq).2⟩
          have h1 := Finset.card_le_card hsub
          rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
          exact (Nat.cast_le.2 h1).trans (Nat.floor_le hQ1.le)
      _ = Cm ^ 2 * (2 + 8 * Q1 ^ 2 * η * L) := by field_simp
  linarith

/-- **(Q2), the diagonal in the paper's scales** (`/tmp/final/P1.tex` ll. 2297–2301).
Take `Q₁ = 3Q` (the support of `Φ(q/Q)`), window `η = 2X/W`, threshold `R₀ = K/(20X)` with
`K = W/Q`, weights `wt(q) #H(q) ≤ c₁ W/Q²`, and assume `12 Q X < W` (so at most one grid point
per `q`) and `W ≤ Q² X` (the paper's `Q² ≫ W`). Then the diagonal is
`≤ c₁ Bw² X (133 Σ_{r,u} M r u² + C_m² (2 + 144 L))`.
With `Bw ≪ W`, `Σ M_T² ≤ N^{o(1)}`, `M_T ≤ N^{o(1)}/den T` and `L ≪ log N`, this is the paper's
`O(W² X N^{o(1)})`.

Rigor: proved in Lean (standard axioms). -/
theorem q2_diagonal_scaled (Qs : Finset ℕ) (Hs : ℕ → Finset ℤ) (wt : ℕ → ℝ)
    (Q W X Bw Cm Rm c1 : ℝ) (L : ℕ) (Rs : Finset ℕ) (m : ℕ → ℕ → ℤ → ℂ) (M : ℕ → ℕ → ℝ)
    (G : ℤ → ℝ → ℂ) (hQ : 0 < Q) (hX : 0 < X) (hW : 0 < W) (hWQ : W ≤ Q ^ 2 * X)
    (hQX : 12 * Q * X < W) (hQs : ∀ q ∈ Qs, 1 ≤ q ∧ (q : ℝ) ≤ 3 * Q)
    (hwt : ∀ q ∈ Qs, 0 ≤ wt q) (hc1 : 0 ≤ c1)
    (hc0 : ∀ q ∈ Qs, wt q * (Hs q).card ≤ c1 * W / Q ^ 2)
    (hRs : ∀ r ∈ Rs, 1 ≤ r ∧ (r : ℝ) ≤ Rm) (hL : Rm ≤ 3 * Q * 2 ^ L)
    (hG0 : ∀ l x, 2 * X / W < Spec.dnint x → G l x = 0) (hGB : ∀ l x, ‖G l x‖ ≤ Bw)
    (hm : ∀ r u l, ‖m r u l‖ ≤ M r u)
    (hMC : ∀ r ∈ Rs, 3 * Q < r → ∀ u, Nat.Coprime u r → M r u ≤ Cm / r) :
    ∑ q ∈ Qs, ∑ h ∈ Hs q, wt q * diagGrid Rs (W / (20 * Q * X)) m G q ((q : ℤ) * h)
      ≤ c1 * Bw ^ 2 * X * (133 * ∑ r ∈ Rs, ∑ u ∈ (range r).filter (fun u => Nat.Coprime u r),
          M r u ^ 2 + Cm ^ 2 * (2 + 144 * L)) := by
  have hM : ∀ r u, 0 ≤ M r u := fun r u => (norm_nonneg _).trans (hm r u 0)
  have hη : 0 ≤ 2 * X / W := by positivity
  have hQη : 2 * (3 * Q) * (2 * X / W) < 1 := by
    rw [show 2 * (3 * Q) * (2 * X / W) = 12 * Q * X / W by ring, div_lt_one hW]; exact hQX
  have h := q2_diagonal Qs Hs wt (3 * Q) (2 * X / W) (W / (20 * Q * X)) Bw Cm Rm (c1 * W / Q ^ 2)
    L Rs m M G (by positivity) hQs hwt (by positivity) hc0 hη hQη (by positivity) hRs hL hG0 hGB
    hm hMC
  refine h.trans ?_
  set S2 := ∑ r ∈ Rs, ∑ u ∈ (range r).filter (fun u => Nat.Coprime u r), M r u ^ 2
  have hS2 : 0 ≤ S2 := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  set a : ℝ := Q ^ 2 * X / W with ha
  have ha1 : 1 ≤ a := by rw [ha, le_div_iff₀ hW]; linarith
  have e1 : 1 + 3 * Q / (W / (20 * Q * X)) + 4 * (3 * Q) ^ 2 * (2 * X / W) = 1 + 132 * a := by
    rw [ha]; field_simp; ring
  have e2 : 2 + 8 * (3 * Q) ^ 2 * (2 * X / W) * L = 2 + 144 * a * L := by
    rw [ha]; field_simp; ring
  rw [e1, e2]
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have i1 : (1 + 132 * a) * S2 ≤ 133 * a * S2 := mul_le_mul_of_nonneg_right (by linarith) hS2
  have i2 : Cm ^ 2 * (2 + 144 * a * L) ≤ a * (Cm ^ 2 * (2 + 144 * L)) := by
    have : 2 + 144 * a * L ≤ a * (2 + 144 * L) := by nlinarith
    calc Cm ^ 2 * (2 + 144 * a * L) ≤ Cm ^ 2 * (a * (2 + 144 * L)) :=
          mul_le_mul_of_nonneg_left this (sq_nonneg _)
      _ = a * (Cm ^ 2 * (2 + 144 * L)) := by ring
  have hc : c1 * W / Q ^ 2 * a = c1 * X := by rw [ha]; field_simp
  calc c1 * W / Q ^ 2 * Bw ^ 2 * ((1 + 132 * a) * S2 + Cm ^ 2 * (2 + 144 * a * L))
      ≤ c1 * W / Q ^ 2 * Bw ^ 2 * (133 * a * S2 + a * (Cm ^ 2 * (2 + 144 * L))) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (c1 * W / Q ^ 2 * a) * Bw ^ 2 * (133 * S2 + Cm ^ 2 * (2 + 144 * L)) := by ring
    _ = c1 * Bw ^ 2 * X * (133 * S2 + Cm ^ 2 * (2 + 144 * L)) := by rw [hc]; ring

end DigitSums.H1
