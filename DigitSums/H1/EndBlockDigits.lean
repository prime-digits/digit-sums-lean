import Mathlib
import DigitSums.H1.EndBlockCore

/-!
# Paper 1 v4.3, Lemma `lem:base-digits` (i) and (iii)

Twisted cylinders `g = 1_Z ∏_{t≤T} e(u_t x_{R_t}/r_0)` on `m` base-`b` digits (`TwCyl`), their
normalized transform `V_g(ϑ) = (#Z)⁻¹ ∑_{x<b^m} g(x) e(xϑ)` (`TwCyl.V`), and

* `TwCyl.base_digits_i`   — `∫_0^1 |V_g| ≤ b^{p-m} ∏_J (3 + |J| log b)`;
* `TwCyl.base_digits_iii` — `|V_g(a/u)| ≤ (1-c_b)^ν`, `c_b = 2(b-1)/b^4`.

Unconditional; no `sorry`.
-/

namespace DigitSums.H1.EndBlock
open scoped BigOperators
open Complex Real Finset MeasureTheory

/-! ## The single-digit saving (Lemma `lem:base-digits`(iii), analytic part) -/

/-- Distance to the nearest integer, `‖x‖ = |x - round x|`. -/
noncomputable def distInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

/-- The constant `c_b = 2(b-1)/b^4`. -/
noncomputable def cb (b : ℕ) : ℝ := 2 * ((b : ℝ) - 1) / (b : ℝ) ^ 4

/-- Lagrange identity: `∑_{j,k} |z_j - z_k|² = 2n ∑ |z_j|² - 2|∑ z_j|²`. -/
lemma lagrange_sum (n : ℕ) (z : ℕ → ℂ) :
    ∑ j ∈ range n, ∑ k ∈ range n, Complex.normSq (z j - z k) =
      2 * n * ∑ j ∈ range n, Complex.normSq (z j) -
        2 * Complex.normSq (∑ j ∈ range n, z j) := by
  simp_rw [Complex.normSq_sub]
  have h1 : ∑ j ∈ range n, ∑ k ∈ range n, (z j * (starRingEnd ℂ) (z k)).re =
      Complex.normSq (∑ j ∈ range n, z j) := by
    have : Complex.normSq (∑ j ∈ range n, z j) =
        ((∑ j ∈ range n, z j) * (starRingEnd ℂ) (∑ j ∈ range n, z j)).re := by
      rw [Complex.mul_conj, Complex.ofReal_re]
    rw [this, map_sum, Finset.sum_mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [Complex.re_sum]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum, h1]
  ring

/-- Adjacent pairs inside the full double sum. -/
lemma double_sum_ge_adjacent (n : ℕ) (t : ℕ → ℕ → ℝ) (ht : ∀ j k, 0 ≤ t j k) :
    ∑ j ∈ range (n - 1), (t j (j + 1) + t (j + 1) j) ≤ ∑ j ∈ range n, ∑ k ∈ range n, t j k := by
  rw [← Finset.sum_product' (f := fun j k => t j k), Finset.sum_add_distrib]
  set A := (range (n - 1)).image (fun j => (j, j + 1))
  set B := (range (n - 1)).image (fun j => (j + 1, j))
  have hA : ∑ j ∈ range (n - 1), t j (j + 1) = ∑ p ∈ A, t p.1 p.2 := by
    rw [Finset.sum_image]; intro x _ y _ h; simpa using congrArg Prod.fst h
  have hB : ∑ j ∈ range (n - 1), t (j + 1) j = ∑ p ∈ B, t p.1 p.2 := by
    rw [Finset.sum_image]; intro x _ y _ h; simpa using congrArg Prod.snd h
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hpA
    obtain ⟨y, _, hy⟩ := Finset.mem_image.1 hpB
    simp only [Prod.mk.injEq] at hy
    omega
  rw [hA, hB, ← Finset.sum_union hdisj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    rcases Finset.mem_union.1 hp with h | h
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
      simp only [Finset.mem_product, Finset.mem_range] at hx ⊢; omega
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
      simp only [Finset.mem_product, Finset.mem_range] at hx ⊢; omega
  · intro p _ _; exact ht _ _

/-- `|∑_{j<n} e(jy)|² ≤ n² - 4(n-1) sin²(πy)`. -/
lemma normSq_geom_le (n : ℕ) (y : ℝ) :
    Complex.normSq (∑ j ∈ range n, ee ((j : ℝ) * y)) ≤
      (n : ℝ) ^ 2 - 4 * ((n : ℝ) - 1) * Real.sin (Real.pi * y) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp; positivity
  have hL := lagrange_sum n (fun j => ee ((j : ℝ) * y))
  have hnorm1 : ∀ j : ℕ, Complex.normSq (ee ((j : ℝ) * y)) = 1 := by
    intro j; rw [← Complex.sq_norm, norm_ee, one_pow]
  have hadj : ∀ j : ℕ, Complex.normSq (ee ((j : ℝ) * y) - ee (((j + 1 : ℕ) : ℝ) * y)) =
      4 * Real.sin (Real.pi * y) ^ 2 := by
    intro j
    rw [← Complex.sq_norm, show ee (((j + 1 : ℕ) : ℝ) * y) = ee ((j : ℝ) * y) * ee y by
      rw [← ee_add]; congr 1; push_cast; ring,
      show ee ((j : ℝ) * y) - ee ((j : ℝ) * y) * ee y = -(ee ((j : ℝ) * y) * (ee y - 1)) by ring,
      norm_neg, norm_mul, norm_ee, one_mul, norm_ee_sub_one]
    rw [mul_pow, sq_abs]; ring
  have hadj' : ∀ j : ℕ, Complex.normSq (ee (((j + 1 : ℕ) : ℝ) * y) - ee ((j : ℝ) * y)) =
      4 * Real.sin (Real.pi * y) ^ 2 := by
    intro j; rw [← hadj j, ← Complex.normSq_neg]; ring_nf
  have hge := double_sum_ge_adjacent n
    (fun j k => Complex.normSq (ee ((j : ℝ) * y) - ee ((k : ℝ) * y)))
    (fun j k => Complex.normSq_nonneg _)
  simp only [hadj, hadj'] at hge
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hge
  rw [hL] at hge
  simp only [hnorm1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hge
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [hn1] at hge
  nlinarith

/-- `|sin(πy)| ≥ 2‖y‖`. -/
lemma abs_sin_ge_distInt (y : ℝ) : 2 * distInt y ≤ |Real.sin (Real.pi * y)| := by
  set t := y - (round y : ℝ) with ht
  have hsin : Real.sin (Real.pi * y) = (-1) ^ (round y) * Real.sin (Real.pi * t) := by
    rw [← Real.sin_add_int_mul_pi]; congr 1; rw [ht]; ring
  rw [hsin, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have htb : |t| ≤ 1 / 2 := abs_sub_round y
  unfold distInt; rw [← ht]
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h] at htb ⊢
    have := sin_pi_ge h (by linarith)
    rw [min_eq_left (by linarith)] at this
    rw [abs_of_nonneg (by linarith)]; exact this
  · rw [abs_of_nonpos h] at htb ⊢
    have := sin_pi_ge (w := -t) (by linarith) (by linarith)
    rw [min_eq_left (by linarith), show Real.pi * -t = -(Real.pi * t) by ring, Real.sin_neg] at this
    rw [abs_of_nonpos (by linarith)]; linarith

/-- **The single-digit saving**: if `‖y‖ ≥ 1/(2b)` then `|D_1(y)| ≤ 1 - c_b`. -/
lemma norm_D1_le {b : ℕ} (hb : 2 ≤ b) {y : ℝ} (hy : 1 / (2 * (b : ℝ)) ≤ distInt y) :
    ‖DL b 1 y‖ ≤ 1 - cb b := by
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hbpos : (0 : ℝ) < b := by linarith
  have hsin : 1 / (b : ℝ) ^ 2 ≤ Real.sin (Real.pi * y) ^ 2 := by
    have h1 := abs_sin_ge_distInt y
    have h2 : 1 / (b : ℝ) ≤ |Real.sin (Real.pi * y)| := by
      calc 1 / (b : ℝ) = 2 * (1 / (2 * (b : ℝ))) := by field_simp
        _ ≤ 2 * distInt y := by linarith
        _ ≤ _ := h1
    have := pow_le_pow_left₀ (by positivity) h2 2
    rwa [sq_abs, div_pow, one_pow] at this
  have hS := normSq_geom_le b y
  have hD2 : ‖DL b 1 y‖ ^ 2 ≤ 1 - 2 * cb b := by
    unfold DL; rw [pow_one, pow_one, norm_mul, norm_inv, Complex.norm_natCast, mul_pow,
      Complex.sq_norm]
    have : ((b : ℝ))⁻¹ ^ 2 * Complex.normSq (∑ y_1 ∈ range b, ee ((y_1 : ℝ) * y)) ≤
        ((b : ℝ))⁻¹ ^ 2 * ((b : ℝ) ^ 2 - 4 * ((b : ℝ) - 1) * (1 / (b : ℝ) ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : 0 ≤ (b : ℝ) - 1 := by linarith
      nlinarith
    refine le_trans this (le_of_eq ?_)
    unfold cb; field_simp; ring
  have hcb : cb b ≤ 1 := by
    unfold cb
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg ((b : ℝ) - 2), sq_nonneg (b : ℝ)]
  have hcb0 : 0 ≤ cb b := by
    unfold cb; exact div_nonneg (by linarith) (by positivity)
  have h3 : ‖DL b 1 y‖ ^ 2 ≤ (1 - cb b) ^ 2 := by nlinarith
  by_contra hcon
  push Not at hcon
  nlinarith [norm_nonneg (DL b 1 y)]


lemma distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := abs_sub_round x

lemma distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

/-- If `‖w‖ < 1/(2b)` then `‖bw‖ = b‖w‖`. -/
lemma distInt_mul_of_small {b : ℕ} (hb : 1 ≤ b) {w : ℝ} (hw : distInt w < 1 / (2 * (b : ℝ))) :
    distInt ((b : ℝ) * w) = (b : ℝ) * distInt w := by
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  set n := round w
  set δ := w - (n : ℝ) with hδ
  have hδb : |(b : ℝ) * δ| < 1 / 2 := by
    rw [abs_mul, abs_of_pos hbpos]
    have : distInt w = |δ| := rfl
    rw [this] at hw
    calc (b : ℝ) * |δ| < (b : ℝ) * (1 / (2 * (b : ℝ))) := by gcongr
      _ = 1 / 2 := by field_simp
  have hround : round ((b : ℝ) * w) = (b : ℤ) * n := by
    have h1 : (b : ℝ) * w = (b : ℝ) * δ + (((b : ℤ) * n : ℤ) : ℝ) := by
      rw [hδ]; push_cast; ring
    rw [h1, round_add_intCast, round_eq_zero_iff.2, zero_add]
    rw [abs_lt] at hδb
    exact ⟨by linarith, by linarith⟩
  unfold distInt
  rw [hround]
  have : (b : ℝ) * w - (((b : ℤ) * n : ℤ) : ℝ) = (b : ℝ) * δ := by rw [hδ]; push_cast; ring
  rw [this, abs_mul, abs_of_pos hbpos]

/-- Some `s < l` has `‖b^s z‖ ≥ 1/(2b)`, provided `b^{l-1}‖z‖ ≥ 1`. -/
lemma exists_good_shift {b : ℕ} (hb : 2 ≤ b) {z : ℝ} {l : ℕ} (hl : 1 ≤ l)
    (hz : 1 ≤ (b : ℝ) ^ (l - 1) * distInt z) :
    ∃ s < l, 1 / (2 * (b : ℝ)) ≤ distInt ((b : ℝ) ^ s * z) := by
  by_contra hcon
  push Not at hcon
  have hb1 : 1 ≤ b := by omega
  have key : ∀ s, s < l → distInt ((b : ℝ) ^ s * z) = (b : ℝ) ^ s * distInt z := by
    intro s
    induction s with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      have h1 := ih (by omega)
      have h2 := hcon s (by omega)
      rw [pow_succ, mul_comm ((b : ℝ) ^ s) (b : ℝ), mul_assoc, distInt_mul_of_small hb1 h2, h1]
      ring
  have h := key (l - 1) (by omega)
  have hhalf := distInt_le_half ((b : ℝ) ^ (l - 1) * z)
  linarith

/-- `‖N/M‖ ≥ 1/M` when `M ∤ N`. -/
lemma distInt_ge_of_not_dvd {N M : ℤ} (hM : 0 < M) (hdvd : ¬ M ∣ N) :
    1 / (M : ℝ) ≤ distInt ((N : ℝ) / M) := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  unfold distInt
  set r := round ((N : ℝ) / M)
  have hne : N - r * M ≠ 0 := by
    intro h; apply hdvd; exact ⟨r, by linarith⟩
  have h1 : (1 : ℝ) ≤ |((N - r * M : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
  have h2 : (N : ℝ) / M - r = ((N - r * M : ℤ) : ℝ) / M := by
    push_cast; field_simp
  rw [h2, abs_div, abs_of_pos hMR]
  exact div_le_div_of_nonneg_right h1 hMR.le


/-! ## Twisted cylinders in the paper's form -/

/-- A twisted cylinder `g = 1_Z ∏_{t<T} e(u_t x_{R_t}/r_0)` on base-`b` digit strings:
prescribed positions `Z` with digits `dv`, intervals `R_t = [st t, st t + len t)` with
twists `u_t`, and denominator `r_0`. -/
structure TwCyl where
  Z : Finset ℕ
  dv : ℕ → ℕ
  T : ℕ
  st : Fin T → ℕ
  len : Fin T → ℕ
  u : Fin T → ℤ
  r0 : ℕ

namespace TwCyl

variable (C : TwCyl)

/-- `s ∈ R_t`. -/
def inR (t : Fin C.T) (s : ℕ) : Prop := C.st t ≤ s ∧ s < C.st t + C.len t

instance (t : Fin C.T) : DecidablePred (C.inR t) := fun s => by unfold inR; infer_instance

/-- `x_{R_t}(x) = ∑_{s<|R_t|} ε_{i+s}(x) b^s` for `R_t = [i, i+|R_t|)`. -/
def xR (b : ℕ) (t : Fin C.T) (x : ℕ) : ℕ :=
  ∑ k ∈ range (C.len t), dig b (C.st t + k) x * b ^ k

/-- The cylinder `g(x) = 1_Z(x) ∏_t e(u_t x_{R_t}(x)/r_0)`. -/
noncomputable def g (b : ℕ) (x : ℕ) : ℂ :=
  (if inZ b C.Z C.dv x then 1 else 0) *
    ∏ t : Fin C.T, ee ((C.u t : ℝ) * (C.xR b t x : ℝ) / (C.r0 : ℝ))

/-- `V_g(ϑ) = (#Z)⁻¹ ∑_{x<b^m} g(x) e(xϑ)`. -/
noncomputable def V (b m : ℕ) (ϑ : ℝ) : ℂ :=
  ((cardZ b m C.Z C.dv : ℂ))⁻¹ * ∑ x ∈ range (b ^ m), C.g b x * ee ((x : ℝ) * ϑ)

/-- The intervals `R_t` are pairwise disjoint. -/
def Disj : Prop := ∀ t t' : Fin C.T, t ≠ t' → ∀ s, ¬ (C.inR t s ∧ C.inR t' s)

/-- Phase at position `s`: `θ_s = u_t b^{s-i}/r_0` if `s ∈ R_t = [i,·)`, else `0`. -/
noncomputable def θ (b : ℕ) (s : ℕ) : ℝ :=
  ∑ t : Fin C.T, if C.inR t s then (C.u t : ℝ) * (b : ℝ) ^ (s - C.st t) / C.r0 else 0

/-- Segment-compatible block lists: `pres` blocks on prescribed positions, `seg L φ` blocks
on runs of `L ≥ 1` free positions lying inside one `R_t = [i,·)` (then `φ = u_t b^{i_J-i}/r_0`)
or inside none (then `φ = 0`). The maximal segments `J` of the paper form one such list. -/
def TCompat (b : ℕ) : ℕ → List Blk → Prop
  | _, [] => True
  | i, .pres :: bs => i ∈ C.Z ∧ TCompat b (i + 1) bs
  | i, .seg L φ :: bs =>
      1 ≤ L ∧ (∀ k < L, i + k ∉ C.Z) ∧
      ((∃ t : Fin C.T, C.st t ≤ i ∧ i + L ≤ C.st t + C.len t ∧
          φ = (C.u t : ℝ) * (b : ℝ) ^ (i - C.st t) / C.r0) ∨
        ((∀ t : Fin C.T, ∀ k < L, ¬ C.inR t (i + k)) ∧ φ = 0)) ∧
      TCompat b (i + L) bs

/-- A block `[i, i+l)` of consecutive positions inside a single segment. -/
def InsideSeg (m : ℕ) (i l : ℕ) : Prop :=
  (∀ k < l, i + k < m ∧ i + k ∉ C.Z) ∧
    ((∃ t : Fin C.T, C.st t ≤ i ∧ i + l ≤ C.st t + C.len t) ∨
      (∀ t : Fin C.T, ∀ k < l, ¬ C.inR t (i + k)))

lemma θ_of_inR {b : ℕ} (hd : C.Disj) {t : Fin C.T} {s : ℕ} (hs : C.inR t s) :
    C.θ b s = (C.u t : ℝ) * (b : ℝ) ^ (s - C.st t) / C.r0 := by
  unfold θ
  rw [Finset.sum_eq_single t]
  · rw [if_pos hs]
  · intro t' _ ht'; rw [if_neg]; exact fun h => hd t' t ht' s ⟨h, hs⟩
  · intro h; exact absurd (Finset.mem_univ t) h

lemma θ_of_not_inR {b : ℕ} {s : ℕ} (hs : ∀ t, ¬ C.inR t s) : C.θ b s = 0 := by
  unfold θ; exact Finset.sum_eq_zero fun t _ => if_neg (hs t)

lemma pcompat_of_tcompat {b : ℕ} (hd : C.Disj) :
    ∀ (bs : List Blk) (i : ℕ), C.TCompat b i bs → PCompat b C.Z (C.θ b) i bs
  | [], _, _ => trivial
  | .pres :: bs, i, h => ⟨h.1, pcompat_of_tcompat hd bs (i + 1) h.2⟩
  | .seg L φ :: bs, i, h => by
      obtain ⟨hL, hfree, hcase, hrest⟩ := h
      refine ⟨hL, fun k hk => ⟨hfree k hk, ?_⟩, pcompat_of_tcompat hd bs (i + L) hrest⟩
      rcases hcase with ⟨t, h1, h2, rfl⟩ | ⟨hnone, rfl⟩
      · rw [θ_of_inR C hd (t := t) ⟨by omega, by omega⟩,
          show i + k - C.st t = k + (i - C.st t) by omega, pow_add]
        ring
      · rw [θ_of_not_inR C (hnone · k hk), mul_zero]

lemma ee_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ee (∑ i ∈ s, f i) = ∏ i ∈ s, ee (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ee_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, ee_add, ih]

lemma xR_eq {b m : ℕ} (hb : 1 ≤ b) (t : Fin C.T) {x : ℕ} (hx : x < b ^ m) :
    (C.xR b t x : ℝ) = ∑ s ∈ range m,
      if C.inR t s then (dig b s x : ℝ) * (b : ℝ) ^ (s - C.st t) else 0 := by
  set M := C.st t + C.len t + m
  have hL : (C.xR b t x : ℝ) = ∑ s ∈ range M,
      if C.inR t s then (dig b s x : ℝ) * (b : ℝ) ^ (s - C.st t) else 0 := by
    rw [← Finset.sum_filter]
    have hf : (range M).filter (C.inR t) = Ico (C.st t) (C.st t + C.len t) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, inR]; omega
    rw [hf, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    unfold xR; push_cast
    refine Finset.sum_congr rfl fun k _ => by rw [Nat.add_sub_cancel_left]
  rw [hL]
  symm
  apply Finset.sum_subset
  · intro s hs; simp only [Finset.mem_range] at hs ⊢; omega
  · intro s _ hs
    simp only [Finset.mem_range, not_lt] at hs
    rw [dig_eq_zero_of_ge hb hx hs]; simp

lemma phase_eq {b m : ℕ} (hb : 1 ≤ b) {x : ℕ} (hx : x < b ^ m) :
    ∑ t : Fin C.T, (C.u t : ℝ) * (C.xR b t x : ℝ) / (C.r0 : ℝ) =
      ∑ s ∈ range m, (dig b s x : ℝ) * C.θ b s := by
  simp_rw [C.xR_eq hb _ hx, θ, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> ring

/-- `V_g` is the per-position transform with phases `θ`. -/
lemma V_eq_Vp {b m : ℕ} (hb : 1 ≤ b) (ϑ : ℝ) : C.V b m ϑ = Vp b m C.Z C.dv (C.θ b) ϑ := by
  unfold V Vp
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  unfold g
  rw [← ee_finset_sum, C.phase_eq hb (Finset.mem_range.1 hx)]
  split_ifs <;> simp

end TwCyl


namespace TwCyl
variable (C : TwCyl)

/-- **Lemma `lem:base-digits`(i).** Paper: "`∫_0^1|V_g| ≤ b^{p-m} ∏_J(3+|J| log b)`", where `g`
is a twisted cylinder on `m` digits with `p` prescribed positions and `J` runs over its
segments. Here the segments are any block list compatible with `g` (`TCompat`: pres blocks on
the prescribed positions, segments inside one `R_t` or none); the paper's maximal segments are
one such list, and `segW` gives `3 + |J| log b` on segments and `1` on prescribed positions. -/
theorem base_digits_i {b m : ℕ} (hb : 2 ≤ b) (hZ : C.Z ⊆ range m)
    (hdv : ∀ s ∈ C.Z, C.dv s < b) (hd : C.Disj) (bs : List Blk) (hbs : C.TCompat b 0 bs)
    (hlen : totLen bs = m) :
    ∫ ϑ in (0 : ℝ)..1, ‖C.V b m ϑ‖ ≤
      (b : ℝ) ^ C.Z.card / (b : ℝ) ^ m * (bs.map (segW b)).prod := by
  have hb1 : 1 ≤ b := by omega
  simp_rw [C.V_eq_Vp hb1]
  exact integral_Vp_le hb hZ hdv (C.θ b) bs (C.pcompat_of_tcompat hd bs 0 hbs) hlen

end TwCyl

lemma cb_nonneg {b : ℕ} (hb : 2 ≤ b) : 0 ≤ cb b := by
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  unfold cb; exact div_nonneg (by linarith) (by positivity)

lemma cb_le_one {b : ℕ} (hb : 2 ≤ b) : cb b ≤ 1 := by
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  unfold cb
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg ((b : ℝ) - 2), sq_nonneg (b : ℝ)]

/-- Products of factors in `[0,1]` only grow when restricted to a subset. -/
lemma prod_le_prod_subset {A B : Finset ℕ} (hBA : B ⊆ A) (f : ℕ → ℝ)
    (h0 : ∀ s ∈ A, 0 ≤ f s) (h1 : ∀ s ∈ A, f s ≤ 1) : ∏ s ∈ A, f s ≤ ∏ s ∈ B, f s := by
  rw [← Finset.prod_sdiff hBA]
  have hB : 0 ≤ ∏ s ∈ B, f s := Finset.prod_nonneg fun s hs => h0 s (hBA hs)
  have hC : ∏ s ∈ A \ B, f s ≤ 1 :=
    Finset.prod_le_one₀ (fun s hs => h0 s (Finset.sdiff_subset hs))
      (fun s hs => h1 s (Finset.sdiff_subset hs))
  calc (∏ s ∈ A \ B, f s) * ∏ s ∈ B, f s ≤ 1 * ∏ s ∈ B, f s :=
        mul_le_mul_of_nonneg_right hC hB
    _ = _ := one_mul _

/-- Generic saving: if each of `|S|` disjoint blocks contains a free position whose factor is
`≤ c ≤ 1`, the free product is `≤ c^{|S|}`. -/
lemma Pfree_le_pow {b m : ℕ} (hb : 1 ≤ b) (Z : Finset ℕ) (θ : ℕ → ℝ) (ϑ : ℝ) {c : ℝ}
    (S : Finset ℕ) (σ : ℕ → ℕ) (hσm : ∀ i ∈ S, σ i < m) (hσZ : ∀ i ∈ S, σ i ∉ Z)
    (hσinj : Set.InjOn σ S)
    (hσc : ∀ i ∈ S, ‖DL b 1 ((b : ℝ) ^ (σ i) * ϑ + θ (σ i))‖ ≤ c) :
    Pfree b Z θ ϑ 0 m ≤ c ^ S.card := by
  unfold Pfree
  have hsub : S.image σ ⊆ Ico 0 m := by
    intro s hs; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hs
    exact Finset.mem_Ico.2 ⟨Nat.zero_le _, hσm i hi⟩
  have hf0 : ∀ s, 0 ≤ (if s ∈ Z then (1 : ℝ) else ‖DL b 1 ((b : ℝ) ^ s * ϑ + θ s)‖) := by
    intro s; split_ifs <;> positivity
  have hf1 : ∀ s, (if s ∈ Z then (1 : ℝ) else ‖DL b 1 ((b : ℝ) ^ s * ϑ + θ s)‖) ≤ 1 := by
    intro s; split_ifs
    · exact le_rfl
    · exact norm_DL_le_one hb 1 _
  calc ∏ s ∈ Ico 0 m, (if s ∈ Z then (1 : ℝ) else ‖DL b 1 ((b : ℝ) ^ s * ϑ + θ s)‖)
      ≤ ∏ s ∈ S.image σ, (if s ∈ Z then (1 : ℝ) else ‖DL b 1 ((b : ℝ) ^ s * ϑ + θ s)‖) :=
        prod_le_prod_subset hsub _ (fun s _ => hf0 s) (fun s _ => hf1 s)
    _ = ∏ i ∈ S, (if σ i ∈ Z then (1 : ℝ) else ‖DL b 1 ((b : ℝ) ^ (σ i) * ϑ + θ (σ i))‖) :=
        Finset.prod_image hσinj
    _ ≤ ∏ _i ∈ S, c := by
        apply Finset.prod_le_prod₀
        · intro i _; exact hf0 (σ i)
        · intro i hi; rw [if_neg (hσZ i hi)]; exact hσc i hi
    _ = c ^ S.card := Finset.prod_const c

namespace TwCyl
variable (C : TwCyl)

/-- **Lemma `lem:base-digits`(iii).** Paper: "Let `u>1`, `(u,b)=1`, `u ∤ r_0`, `(a,u)=1` and
`l ≥ log_b(u r_0)+2`. Then `|V_g(a/u)| ≤ (1-c_b)^ν`, `c_b = 2(b-1)/b^4`, where `ν` is the number
of disjoint blocks of `l` consecutive positions inside single segments." Here `ν = |S|` for any
family `S` of starting points of pairwise disjoint such blocks. -/
theorem base_digits_iii {b m : ℕ} (hb : 2 ≤ b) (hZ : C.Z ⊆ range m)
    (hdv : ∀ s ∈ C.Z, C.dv s < b) (hd : C.Disj) {u : ℕ} (hu : 1 < u) (hub : Nat.Coprime u b)
    (hur : ¬ u ∣ C.r0) {a : ℤ} (ha : Int.gcd a u = 1) {l : ℕ}
    (hl : Real.logb b ((u : ℝ) * C.r0) + 2 ≤ l)
    (S : Finset ℕ) (hS : ∀ i ∈ S, C.InsideSeg m i l)
    (hSd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i + l ≤ j ∨ j + l ≤ i) :
    ‖C.V b m ((a : ℝ) / u)‖ ≤ (1 - cb b) ^ S.card := by
  have hb1 : 1 ≤ b := by omega
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hr0 : C.r0 ≠ 0 := by rintro h; exact hur (h ▸ dvd_zero u)
  have hr0R : (1 : ℝ) ≤ C.r0 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hr0
  have huR : (2 : ℝ) ≤ u := by exact_mod_cast hu
  set M : ℕ := u * C.r0 with hMdef
  have hMR : (2 : ℝ) ≤ (M : ℝ) := by rw [hMdef]; push_cast; nlinarith
  -- `M b^2 ≤ b^l` and `l ≥ 2`
  have hlog_pos : 0 < Real.logb b (M : ℝ) := Real.logb_pos (by linarith) (by linarith)
  have hl2 : 2 ≤ l := by
    have : (2 : ℝ) < l := by rw [hMdef] at hlog_pos; push_cast at hlog_pos; linarith
    exact_mod_cast this.le
  have hMle : (M : ℝ) ≤ (b : ℝ) ^ (l - 2) := by
    have h1 : Real.logb b (M : ℝ) ≤ ((l - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hl2]; rw [hMdef]; push_cast; linarith
    rw [Real.logb_le_iff_le_rpow (by linarith) (by linarith), Real.rpow_natCast] at h1
    exact h1
  -- per-block good position
  have hgood : ∀ i ∈ S, ∃ k < l,
      ‖DL b 1 ((b : ℝ) ^ (i + k) * ((a : ℝ) / u) + C.θ b (i + k))‖ ≤ 1 - cb b := by
    intro i hi
    obtain ⟨hfree, hcase⟩ := hS i hi
    -- unified phase description
    obtain ⟨c, e, hθ⟩ : ∃ (c : ℤ) (e : ℕ), ∀ k < l,
        C.θ b (i + k) = (b : ℝ) ^ k * ((c : ℝ) * (b : ℝ) ^ e / C.r0) := by
      rcases hcase with ⟨t, h1, h2⟩ | hnone
      · refine ⟨C.u t, i - C.st t, fun k hk => ?_⟩
        rw [C.θ_of_inR hd (t := t) ⟨by omega, by omega⟩,
          show i + k - C.st t = k + (i - C.st t) by omega, pow_add]
        ring
      · refine ⟨0, 0, fun k hk => ?_⟩
        rw [C.θ_of_not_inR (hnone · k hk)]; simp
    set z : ℝ := (b : ℝ) ^ i * ((a : ℝ) / u) + (c : ℝ) * (b : ℝ) ^ e / C.r0 with hz
    set N : ℤ := (b : ℤ) ^ i * a * C.r0 + c * (b : ℤ) ^ e * u with hN
    have hzN : z = (N : ℝ) / ((M : ℤ) : ℝ) := by
      rw [hz, hN, hMdef]; push_cast; field_simp
    have hndvd : ¬ ((M : ℤ) ∣ N) := by
      intro hdvd
      apply hur
      have hu1 : (u : ℤ) ∣ N := dvd_trans ⟨C.r0, by rw [hMdef]; push_cast; ring⟩ hdvd
      have hu2 : (u : ℤ) ∣ (b : ℤ) ^ i * a * C.r0 := by
        have : (u : ℤ) ∣ c * (b : ℤ) ^ e * u := dvd_mul_left _ _
        have h3 := dvd_sub hu1 this
        rwa [hN, add_sub_cancel_right] at h3
      have hcop1 : IsCoprime (u : ℤ) ((b : ℤ) ^ i) := by
        rw [Int.isCoprime_iff_gcd_eq_one]
        have := Nat.Coprime.pow_right i hub
        rw [← Nat.cast_pow, Int.gcd_natCast_natCast]; exact this
      have hcop2 : IsCoprime (u : ℤ) a := by
        rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact ha
      have h4 : (u : ℤ) ∣ a * C.r0 := by
        rw [mul_assoc] at hu2; exact hcop1.dvd_of_dvd_mul_left hu2
      have h5 : (u : ℤ) ∣ (C.r0 : ℤ) := hcop2.dvd_of_dvd_mul_left h4
      exact_mod_cast h5
    have hMpos : (0 : ℤ) < (M : ℤ) := by
      have : (2 : ℝ) ≤ ((M : ℤ) : ℝ) := by push_cast; exact hMR
      exact_mod_cast (by linarith : (0 : ℝ) < ((M : ℤ) : ℝ))
    have hdz := distInt_ge_of_not_dvd hMpos hndvd
    rw [← hzN] at hdz
    push_cast at hdz
    have hshift : 1 ≤ (b : ℝ) ^ (l - 1) * distInt z := by
      have hMpos' : (0 : ℝ) < M := by linarith
      have h1 : (b : ℝ) ^ (l - 1) = (b : ℝ) * (b : ℝ) ^ (l - 2) := by
        rw [← pow_succ']; congr 1; omega
      have h2 : (b : ℝ) * M ≤ (b : ℝ) ^ (l - 1) := by
        rw [h1]; exact mul_le_mul_of_nonneg_left hMle (by linarith)
      calc (1 : ℝ) ≤ b := by linarith
        _ = (b : ℝ) * M * (1 / (M : ℝ)) := by field_simp
        _ ≤ (b : ℝ) ^ (l - 1) * distInt z := by
            apply mul_le_mul h2 hdz (by positivity) (by positivity)
    obtain ⟨k, hk, hgk⟩ := exists_good_shift hb (by omega) hshift
    refine ⟨k, hk, ?_⟩
    have hpos : (b : ℝ) ^ (i + k) * ((a : ℝ) / u) + C.θ b (i + k) = (b : ℝ) ^ k * z := by
      rw [hθ k hk, hz, pow_add]; ring
    rw [hpos]
    exact norm_D1_le hb hgk
  choose! κ hκl hκ using hgood
  rw [C.V_eq_Vp hb1, norm_Vp_eq hb1 hZ hdv]
  refine Pfree_le_pow hb1 C.Z (C.θ b) _ S (fun i => i + κ i)
    (fun i hi => ((hS i hi).1 (κ i) (hκl i hi)).1)
    (fun i hi => ((hS i hi).1 (κ i) (hκl i hi)).2) ?_ (fun i hi => hκ i hi)
  intro i hi j hj hij
  by_contra hne
  have h1 := hκl i hi
  have h2 := hκl j hj
  simp only at hij
  rcases hSd i hi j hj hne with h | h <;> omega

end TwCyl

end DigitSums.H1.EndBlock
