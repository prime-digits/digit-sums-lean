import Mathlib
import DigitSums.H1.RedMB8
import DigitSums.H1.RedMB12c
import DigitSums.H1.RedMCutoffDecay

/-!
# B-11 of `prop:both`: the reduction of (B2) to (B3), with `S_X`, `S_Y` and the tails

Source: Paper 1 v3.0 (`inputs-final-papers/v3.0/Paper1-v3.0.tex`), proof of `prop:both`,
ll. 2181–2199 ("The four lifts"):

> Open the square with `y, y'` and set `n = q₂(Y_{y'} − Y_y)` by centered lift. Again `|n| ≪ W`.
> Put `t = X_x + Y_y (mod 1)`. The four lifts contributing to the product can be written
> `t, t + z/q₁, t + n/q₂, t + z/q₁ + n/q₂` using the lift of `t` near zero, since `L` tends to
> infinity. The alternating phase in `K(x',y) K̄(x,y) K̄(x',y') K(x,y')` is exactly
> `e(α v z (y' − y) − α p n (x' − x))`. The remaining product of four smooth cutoffs is a periodic
> function of `t` with Fourier coefficients `≪_J L^{-1}(1 + |j|/L)^{-J}`, uniformly in the lifts
> and the moduli. For fixed `z, n` its coefficients are independent of all four vertices. Hence
> after taking absolute values of the separated sums we can work with positive bounds. Up to
> negligible tails the target is to save a power on
> `(L²/A⁴) E Σ_{|z|,|n| ≪ W} Σ_{|j| ≤ N^ε L} |S_X(j,z,n) S_Y(j,n,z)|` (B3), where
> `S_X = Σ*_{x,x'} ψ(x/A)ψ(x'/A) 1_{u b_{q₁}(x̄' − x̄) = z (q₁)} e(j X_x − α p n (x' − x))` and `S_Y`
> is exactly the analogous sum with the roles exchanged and the linear phase reversed.

## What is proved

Input: the right side of B-8 (`RedMB8.b8_B2`), i.e. for one sample
`Σ_{x,x'} ψ(x)ψ(x') |Σ_y ψ(y) K(x',y) \overline{K(x,y)}|²`, with B-8's kernel
`K(x,y) = b8K V s a X_x Y_y x y = Σ_{k∈ℤ} V(s(X_x+Y_y+k)) e(a(x−y)(X_x+Y_y+k))`, `s = l/B`,
`a = α l`, `X_x = b8xVal q₁ β₁ x`, `Y_y = b8xVal q₂ β₂ y` (`β₁ = u b_{q₁}`, `β₂ = w b_{q₂}`).
Output: (B3) in the shape consumed by `RedMB12c.b3_from_b4`, with
`S_X(j,z,n) = SXg q₁ X (b11cX ψ α p n) β₁ z j` and `S_Y(j,n,z) = SXg q₂ Y (b11cY ψ α v z) β₂ n j`
(the `RedMB12c` mode sums), whose pair weights `b11cX = ψψ e(−αpn(x'−x))`,
`b11cY = ψψ e(αvz(y'−y))` absorb the cutoffs and the linear phases and are `1`-bounded
(`norm_b11cX_le`, `norm_b11cY_le`), as `b4_assembled` / `b4_units` require.

* `b11_K_eq` (l. 2181, "using the lift of `t` near zero"): if `2c_V < s`, the sum over `k` in
  `K(x,y)` has the single term `k = −round(X_x+Y_y)`: `K = V(sτ) e(a(x−y)τ)`, `τ = b11tau(X_x+Y_y)`
  the centered representative.
* `b11_four_core`, `b11_four_lift` (ll. 2181–2186): if `4c_V < s`, then for ALL vertices
  `K(x',y) K̄(x,y) K̄(x',y') K(x,y') = Φ_{z,n}(τ) e(αvz(y'−y) − αpn(x'−x))`, an exact identity, with
  `z = zl q₁ β₁ x x'`, `n = zl q₂ β₂ y y'` the centered lifts (`ZMod.valMinAbs`) and
  `Φ_{z,n}(t) = V(st)V(s(t+z/q₁))V(s(t+n/q₂))V(s(t+z/q₁+n/q₂))` (`b11Phi`).
* `b11Phi_ne_zero` (l. 2181, "`|n| ≪ W`"): `Φ_{z,n} ≢ 0` forces `|z| ≤ 2c_V q₁/s`, `|n| ≤ 2c_V q₂/s`.
* `b11_fourier` (ll. 2187–2189, the Fourier expansion and its tail): Poisson summation
  (`Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable`) with the decay of B-10
  (`RedMCutoffDecay.cutoff_prod_decay`, used with `J + 2`): there is `C = C(V, J)` with, for all
  `s > 2c_V`, all lifts, all `J₀ ≥ 1` and all `T`,
  `|ĉ_{z,n}(j)| ≤ C/s` and `|Φ_{z,n}(τ(T)) − Σ_{|j| ≤ J₀} ĉ_{z,n}(j) e(jT)| ≤ C s^{J+1}/J₀^J`,
  where `ĉ_{z,n}(j) = 𝓕[Φ_{z,n}](j)` does not depend on the vertices.
* `b11_assemble`: the separation of variables and the absolute values (l. 2189–2190), abstractly.
* `b11_B3` (**main**, one sample): with the same constant `C = C(V, J)`,
  `Σ_{x,x'∈X} ψψ |Σ_{y∈Y} ψ K(x',y) K̄(x,y)|²
     ≤ (C/s) Σ_{|z|≤Z₀} Σ_{|n|≤N₀} Σ_{|j|≤J₀} |S_X(j,z,n)| |S_Y(j,n,z)| + C s^{J+1} J₀^{-J} |X|²|Y|²`
  for any `Z₀ ≥ ⌊2c_V q₁/s⌋` with `2Z₀ < q₁` and `N₀ ≥ ⌊2c_V q₂/s⌋` with `2N₀ < q₂` (the text's
  `|z|, |n| ≪ W`), `4c_V < s`, `l = q₁v = q₂p`, `a = αl`, `0 ≤ ψ ≤ 1`. All offsets `z, n` and all
  modes `j`, zero included, remain.
* `b11_B3_avg` (**main**, averaged): the same after the expectation over samples, as a single
  weighted sum `Σ_{i} w'_i |F_X(i)| |F_Y(i)|` over `i = (ω, z, n, j)` with weights
  `w'_i = w_ω C/s_ω ≥ 0`: literally the left side of `RedMB12c.b3_from_b4`, plus the tail
  `C J₀^{-J} Σ_ω w_ω s_ω^{J+1} |X_ω|²|Y_ω|²`.

## Explicit losses (the `≪_J` and the "negligible tails" of the text)

* Fourier coefficients: `|ĉ(j)| ≤ C/s` (no `N^{o(1)}`), `C = C(V, J)` only.
* Tail `|j| > J₀`: `C s^{J+1} J₀^{-J}` per quadruple of vertices, `≤ C s^{J+1} J₀^{-J} |X|²|Y|²` in
  all. With `s ≍ L`, `J₀ = N^ε L`, `|X|, |Y| ≪ A`, after the normalization `L³/A⁴` of (B2) this
  is `≪ L^4 N^{-εJ}`, negligible for `J > 4/ε` (since `L ≤ N`); this choice is left to B-17.
* The normalization `L²/A⁴` of (B3) versus `L³/A⁴` of (B2): the factor `C/s` with `s ≍ L`.

## Remarks on the text

* The text's lift `z = q₁(X_{x'} − X_x)` is a function of the pair only; the identity of the four
  lifts needs `4c_V < s` (all four arguments within `c_V/s` of the integers, `c_V/s < 1/4`), which
  is "`L` tends to infinity" made explicit. No other condition is needed: the identity is exact
  for all vertices, including those off the support (both sides vanish there).
* The text's "Fourier coefficients … of a periodic function of `t`" is used via Poisson
  summation: the periodization of `Φ_{z,n}` (support in `[−c_V/s, c_V/s]`) evaluated at
  `t = X_x + Y_y` is `Φ_{z,n}(τ)`, and its Fourier coefficients are `𝓕Φ_{z,n}(j)`.
* No gap found in ll. 2181–2199. The vertex sets of `S_X`, `S_Y` here are B-8's enlarged sets
  `X_p`, `Y'`; `b4_assembled` also needs them to be units in an interval (B-17's bookkeeping).

Rigor: proved in Lean (standard axioms).
-/

open Finset Real MeasureTheory
open scoped BigOperators ComplexConjugate FourierTransform

noncomputable section

namespace DigitSums.H1.RedM

set_option linter.unusedSectionVars false

/-! ### Exponentials -/

lemma b11_e_add (x y : ℝ) : Spec.e (x + y) = Spec.e x * Spec.e y := by
  unfold Spec.e; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma b11_e_conj (x : ℝ) : conj (Spec.e x) = Spec.e (-x) := by
  unfold Spec.e; rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; push_cast; ring

lemma b11_norm_e (x : ℝ) : ‖Spec.e x‖ = 1 := by
  unfold Spec.e
  rw [show 2 * (Real.pi : ℂ) * Complex.I * x = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma b11_e_int (k : ℤ) : Spec.e k = 1 := by
  unfold Spec.e
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma b11_fourier_eq (n : ℤ) (x : ℝ) :
    fourier n (x : UnitAddCircle) = Spec.e (n * x) := by
  rw [fourier_coe_apply]; unfold Spec.e; congr 1; push_cast; ring

/-! ### The centered representative -/

/-- The centered representative `τ(T) = T − round T ∈ [−1/2, 1/2]` of `T mod 1`. -/
def b11tau (T : ℝ) : ℝ := T - round T

lemma abs_b11tau_le (T : ℝ) : |b11tau T| ≤ 1 / 2 := abs_sub_round T

lemma b11_int_eq_zero (k : ℤ) (h : |(k : ℝ)| < 1) : k = 0 := by
  rw [← Int.cast_abs] at h
  have : |k| < 1 := by exact_mod_cast h
  exact Int.abs_lt_one_iff.mp this

/-- Two representatives of one class mod `1` with `|r| + |r'| < 1` are equal. -/
lemma b11_eq_of_int (r r' : ℝ) (k : ℤ) (hk : r' = r + k) (h : |r| + |r'| < 1) : r = r' := by
  have hk1 : |(k : ℝ)| < 1 := by
    have : (k : ℝ) = r' - r := by linarith
    rw [this]; exact (abs_sub _ _).trans_lt (by linarith)
  rw [b11_int_eq_zero k hk1] at hk; simp at hk; exact hk.symm

lemma b11tau_shift (T : ℝ) (m : ℤ) : ∃ k : ℤ, b11tau (T + m) = b11tau T + k := by
  refine ⟨m + round T - round (T + m), ?_⟩
  unfold b11tau; push_cast; ring

/-- Far from the centered representative: `|T + k| ≥ 1/2` for `k ≠ −round T`. -/
lemma b11_far (T : ℝ) (k : ℤ) (hk : k ≠ -round T) : 1 / 2 ≤ |T + k| := by
  have hm : k + round T ≠ 0 := by intro h; apply hk; linarith
  have h1 : (1 : ℝ) ≤ |((k + round T : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm
  have e : T + k = b11tau T + ((k + round T : ℤ) : ℝ) := by unfold b11tau; push_cast; ring
  rw [e]
  have := abs_b11tau_le T
  have h2 : |((k + round T : ℤ) : ℝ)| ≤ |b11tau T + ((k + round T : ℤ) : ℝ)| + |b11tau T| := by
    calc |((k + round T : ℤ) : ℝ)| = |(b11tau T + ((k + round T : ℤ) : ℝ)) - b11tau T| := by
          congr 1; ring
      _ ≤ _ := abs_sub _ _
  linarith

/-- `V(s r) ≠ 0` forces `|r| ≤ c_V/s`. -/
lemma b11_win (V : ℝ → ℝ) (cV s : ℝ) (hs : 0 < s) (hV : ∀ r, cV < |r| → V r = 0) (r : ℝ)
    (h : V (s * r) ≠ 0) : |r| ≤ cV / s := by
  by_contra hc
  push Not at hc
  apply h; apply hV
  rw [abs_mul, abs_of_pos hs]
  rw [div_lt_iff₀ hs] at hc; linarith

/-! ### The kernel has a single term (l. 2181) -/

/-- **Single term of the kernel** (l. 2181, "using the lift of `t` near zero"): for `2c_V < s`,
`K(x, y) = V(sτ) e(a(x − y)τ)` with `τ = b11tau(X_x + Y_y)`. -/
theorem b11_K_eq (V : ℝ → ℝ) (cV s : ℝ) (hs : 0 < s) (hcs : 2 * cV < s)
    (hV : ∀ r, cV < |r| → V r = 0) (a Xx Yy : ℝ) (x y : ℤ) :
    b8K V s a Xx Yy x y = (V (s * b11tau (Xx + Yy)) : ℂ) *
      Spec.e (a * ((x : ℝ) - y) * b11tau (Xx + Yy)) := by
  unfold b8K
  rw [tsum_eq_single (-round (Xx + Yy))]
  · have : Xx + Yy + (((-round (Xx + Yy) : ℤ)) : ℝ) = b11tau (Xx + Yy) := by
      unfold b11tau; push_cast; ring
    rw [this]
  · intro k hk
    have h1 := b11_far (Xx + Yy) k hk
    have : V (s * (Xx + Yy + k)) = 0 := by
      apply hV; rw [abs_mul, abs_of_pos hs]; nlinarith
    rw [this]; simp

/-! ### The four lifts and the alternating phase (ll. 2181–2186) -/

/-- The single-term kernel `V(sτ) e(a(x − y)τ)`, `τ = b11tau(X + Y)`. -/
def b11Kf (V : ℝ → ℝ) (s a X Y x y : ℝ) : ℂ :=
  (V (s * b11tau (X + Y)) : ℂ) * Spec.e (a * (x - y) * b11tau (X + Y))

/-- The product of the four cutoffs `Φ(t) = V(st) V(s(t+dz)) V(s(t+dn)) V(s(t+dz+dn))`. -/
def b11Phi (V : ℝ → ℝ) (s dz dn t : ℝ) : ℝ :=
  V (s * t) * V (s * (t + dz)) * V (s * (t + dn)) * V (s * (t + dz + dn))

lemma b11Kf_prod (V : ℝ → ℝ) (s a X X' Y Y' x x' y y' : ℝ) :
    b11Kf V s a X' Y x' y * conj (b11Kf V s a X Y x y) * conj (b11Kf V s a X' Y' x' y')
        * b11Kf V s a X Y' x y'
      = ((V (s * b11tau (X' + Y)) * V (s * b11tau (X + Y)) * V (s * b11tau (X' + Y'))
          * V (s * b11tau (X + Y')) : ℝ) : ℂ) *
        Spec.e (a * (x' - y) * b11tau (X' + Y) - a * (x - y) * b11tau (X + Y)
          - a * (x' - y') * b11tau (X' + Y') + a * (x - y') * b11tau (X + Y')) := by
  unfold b11Kf
  simp only [map_mul, Complex.conj_ofReal, b11_e_conj]
  rw [show a * (x' - y) * b11tau (X' + Y) - a * (x - y) * b11tau (X + Y)
      - a * (x' - y') * b11tau (X' + Y') + a * (x - y') * b11tau (X + Y')
      = a * (x' - y) * b11tau (X' + Y) + -(a * (x - y) * b11tau (X + Y))
      + -(a * (x' - y') * b11tau (X' + Y')) + a * (x - y') * b11tau (X + Y') by ring]
  rw [b11_e_add, b11_e_add, b11_e_add]
  push_cast; ring

/-- **Four lifts, abstract form** (ll. 2181–2186). If `4c_V < s`, `X' − X ≡ dz`, `Y' − Y ≡ dn`
(mod `1`) with `|dz|, |dn| ≤ 1/2`, then for all `x, x', y, y'`
`K(x',y) K̄(x,y) K̄(x',y') K(x,y') = Φ(τ) e(a dz (y' − y) − a dn (x' − x))`, `τ = b11tau(X + Y)`. -/
theorem b11_four_core (V : ℝ → ℝ) (cV s : ℝ) (hs : 0 < s) (hc0 : 0 ≤ cV) (h4 : 4 * cV < s)
    (hV : ∀ r, cV < |r| → V r = 0) (a X X' Y Y' x x' y y' dz dn : ℝ)
    (hdz : |dz| ≤ 1 / 2) (hdn : |dn| ≤ 1 / 2)
    (kz : ∃ k : ℤ, X' - X = dz + k) (kn : ∃ k : ℤ, Y' - Y = dn + k) :
    b11Kf V s a X' Y x' y * conj (b11Kf V s a X Y x y) * conj (b11Kf V s a X' Y' x' y')
        * b11Kf V s a X Y' x y'
      = (b11Phi V s dz dn (b11tau (X + Y)) : ℂ) *
        Spec.e (a * dz * (y' - y) - a * dn * (x' - x)) := by
  rw [b11Kf_prod]
  obtain ⟨kz, hkz⟩ := kz
  obtain ⟨kn, hkn⟩ := kn
  set t := b11tau (X + Y) with ht
  set r10 := b11tau (X' + Y) with hr10
  set r01 := b11tau (X + Y') with hr01
  set r11 := b11tau (X' + Y') with hr11
  set w := cV / s with hw
  have hw0 : 0 ≤ w := div_nonneg hc0 hs.le
  have hw4 : w < 1 / 4 := by rw [hw, div_lt_iff₀ hs]; linarith
  -- the classes mod 1
  have c10 : r10 = (t + dz) + ((kz + round (X + Y) - round (X' + Y) : ℤ) : ℝ) := by
    simp only [hr10, ht, b11tau]; push_cast; linarith
  have c01 : r01 = (t + dn) + ((kn + round (X + Y) - round (X + Y') : ℤ) : ℝ) := by
    simp only [hr01, ht, b11tau]; push_cast; linarith
  have c11 : r11 = (t + dz + dn) + ((kz + kn + round (X + Y) - round (X' + Y') : ℤ) : ℝ) := by
    simp only [hr11, ht, b11tau]; push_cast; linarith
  have bt := abs_b11tau_le (X + Y)
  have b10 := abs_b11tau_le (X' + Y)
  have b01 := abs_b11tau_le (X + Y')
  have b11 := abs_b11tau_le (X' + Y')
  have win := b11_win V cV s hs hV
  have key : (V (s * r10) ≠ 0 ∧ V (s * t) ≠ 0 ∧ V (s * r11) ≠ 0 ∧ V (s * r01) ≠ 0) ∨
      (V (s * t) ≠ 0 ∧ V (s * (t + dz)) ≠ 0 ∧ V (s * (t + dn)) ≠ 0 ∧ V (s * (t + dz + dn)) ≠ 0) →
      r10 = t + dz ∧ r01 = t + dn ∧ r11 = t + dz + dn := by
    rintro (⟨h10, h0, h11, h01⟩ | ⟨h0, hz, hn, hzn⟩)
    · have a10 := win _ h10
      have a0 := win _ h0
      have a11 := win _ h11
      have a01 := win _ h01
      have e10 : r10 = t + dz := by
        refine (b11_eq_of_int (t + dz) r10 _ c10 ?_).symm
        have : |t + dz| ≤ |t| + |dz| := abs_add_le _ _
        linarith
      have e01 : r01 = t + dn := by
        refine (b11_eq_of_int (t + dn) r01 _ c01 ?_).symm
        have : |t + dn| ≤ |t| + |dn| := abs_add_le _ _
        linarith
      refine ⟨e10, e01, ?_⟩
      refine (b11_eq_of_int (t + dz + dn) r11 _ c11 ?_).symm
      have : t + dz + dn = r10 + r01 - t := by rw [e10, e01]; ring
      have h3 : |r10 + r01 - t| ≤ |r10| + |r01| + |t| := by
        calc |r10 + r01 - t| ≤ |r10 + r01| + |t| := abs_sub _ _
          _ ≤ |r10| + |r01| + |t| := by linarith [abs_add_le r10 r01]
      rw [this]; linarith
    · have a0 := win _ h0
      have az := win _ hz
      have an := win _ hn
      have azn := win _ hzn
      exact ⟨(b11_eq_of_int (t + dz) r10 _ c10 (by linarith)).symm,
        (b11_eq_of_int (t + dn) r01 _ c01 (by linarith)).symm,
        (b11_eq_of_int (t + dz + dn) r11 _ c11 (by linarith)).symm⟩
  by_cases hE : (V (s * r10) ≠ 0 ∧ V (s * t) ≠ 0 ∧ V (s * r11) ≠ 0 ∧ V (s * r01) ≠ 0) ∨
      (V (s * t) ≠ 0 ∧ V (s * (t + dz)) ≠ 0 ∧ V (s * (t + dn)) ≠ 0 ∧ V (s * (t + dz + dn)) ≠ 0)
  · obtain ⟨e10, e01, e11⟩ := key hE
    rw [e10, e01, e11]
    unfold b11Phi
    congr 1
    · push_cast; ring
    · congr 1; ring
  · have h1 : V (s * r10) * V (s * t) * V (s * r11) * V (s * r01) = 0 := by
      by_contra h
      simp only [mul_eq_zero, not_or] at h
      exact hE (Or.inl ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩)
    have h2 : b11Phi V s dz dn t = 0 := by
      by_contra h
      simp only [b11Phi, mul_eq_zero, not_or] at h
      exact hE (Or.inr ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩)
    rw [h1, h2]; simp

/-! ### Centered lifts and the specialization to B-8's kernel -/

/-- The centered lift `z ∈ (−q/2, q/2]` of `β(x̄' − x̄) mod q` (l. 2170: "`z = q₁(X_{x'} − X_x)`
with centered lift"). -/
def b11zl (q : ℕ) (β x x' : ℤ) : ℤ :=
  ((β : ZMod q) * (((x' : ZMod q))⁻¹ - ((x : ZMod q))⁻¹)).valMinAbs

lemma b11zl_cast (q : ℕ) (β x x' : ℤ) :
    ((b11zl q β x x' : ℤ) : ZMod q) = (β : ZMod q) * (((x' : ZMod q))⁻¹ - ((x : ZMod q))⁻¹) :=
  ZMod.coe_valMinAbs _

lemma b11zl_abs (q : ℕ) [NeZero q] (β x x' : ℤ) : |((b11zl q β x x' : ℤ) : ℝ)| ≤ q / 2 := by
  have h := ZMod.natAbs_valMinAbs_le ((β : ZMod q) * (((x' : ZMod q))⁻¹ - ((x : ZMod q))⁻¹))
  have h1 : (((b11zl q β x x').natAbs : ℕ) : ℝ) ≤ ((q / 2 : ℕ) : ℝ) := by exact_mod_cast h
  rw [Nat.cast_natAbs, Int.cast_abs] at h1
  exact h1.trans (by
    have := Nat.cast_div_le (α := ℝ) (m := q) (n := 2)
    simpa using this)

lemma b11zl_div_abs (q : ℕ) [NeZero q] (β x x' : ℤ) :
    |((b11zl q β x x' : ℤ) : ℝ) / q| ≤ 1 / 2 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [abs_div, abs_of_pos hq, div_le_iff₀ hq]
  linarith [b11zl_abs q β x x']

/-- `X_{x'} − X_x ≡ z/q (mod 1)` for the centered lift `z` (l. 2170). -/
lemma b11zl_diff (q : ℕ) [NeZero q] (β x x' : ℤ) :
    ∃ k : ℤ, b8xVal q β x' - b8xVal q β x = ((b11zl q β x x' : ℤ) : ℝ) / q + k := by
  set r := (β : ZMod q) * ((x : ZMod q))⁻¹
  set r' := (β : ZMod q) * ((x' : ZMod q))⁻¹
  have hc : (((r'.val : ℤ) - r.val - b11zl q β x x' : ℤ) : ZMod q) = 0 := by
    push_cast
    rw [b11zl_cast]
    simp only [ZMod.natCast_val, ZMod.cast_id', id, r, r']
    ring
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hc
  refine ⟨k, ?_⟩
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hk' : ((r'.val : ℝ) - r.val - b11zl q β x x') = q * k := by exact_mod_cast hk
  unfold b8xVal
  field_simp
  linarith

/-- Inside the window `|z| ≤ Z₀ < q/2`, the congruence `z ≡ β(x̄' − x̄) (mod q)` of `S_X` is the
equality `z = ` centered lift. -/
lemma b11zl_cond (q : ℕ) [NeZero q] (β x x' z : ℤ) (Z0 : ℕ) (hz : |z| ≤ Z0) (hZ : 2 * Z0 < q) :
    (z : ZMod q) = (β : ZMod q) * (((x' : ZMod q))⁻¹ - ((x : ZMod q))⁻¹) ↔
      b11zl q β x x' = z := by
  unfold b11zl
  rw [ZMod.valMinAbs_spec]
  have h2 : z * 2 ∈ Set.Ioc (-(q : ℤ)) q := by
    rw [abs_le] at hz
    have : (2 * Z0 : ℤ) < q := by exact_mod_cast hZ
    constructor <;> linarith [hz.1, hz.2]
  constructor
  · intro h; exact ⟨h.symm, h2⟩
  · intro h; exact h.1.symm

/-- **Four lifts and the alternating phase for B-8's kernel** (ll. 2181–2186). With
`l = q₁ v = q₂ p`, `a = α l`, `4c_V < s`, for ALL `x, x', y, y'`:
`K(x',y) K̄(x,y) K̄(x',y') K(x,y') = Φ_{z/q₁, n/q₂}(τ) · e(αvz(y' − y) − αpn(x' − x))`, where
`K(x,y) = b8K V s a X_x Y_y x y`, `z = b11zl q₁ β₁ x x'`, `n = b11zl q₂ β₂ y y'`,
`τ = b11tau(X_x + Y_y)`. -/
theorem b11_four_lift (V : ℝ → ℝ) (cV s : ℝ) (hs : 0 < s) (hc0 : 0 ≤ cV) (h4 : 4 * cV < s)
    (hV : ∀ r, cV < |r| → V r = 0) (q1 q2 : ℕ) [NeZero q1] [NeZero q2] (β1 β2 p v : ℤ)
    (α a : ℝ) (ha1 : a = α * ((q1 : ℝ) * v)) (ha2 : a = α * ((q2 : ℝ) * p)) (x x' y y' : ℤ) :
    b8K V s a (b8xVal q1 β1 x') (b8xVal q2 β2 y) x' y
        * conj (b8K V s a (b8xVal q1 β1 x) (b8xVal q2 β2 y) x y)
        * conj (b8K V s a (b8xVal q1 β1 x') (b8xVal q2 β2 y') x' y')
        * b8K V s a (b8xVal q1 β1 x) (b8xVal q2 β2 y') x y'
      = (b11Phi V s ((b11zl q1 β1 x x' : ℝ) / q1) ((b11zl q2 β2 y y' : ℝ) / q2)
            (b11tau (b8xVal q1 β1 x + b8xVal q2 β2 y)) : ℂ) *
        Spec.e (α * v * b11zl q1 β1 x x' * ((y' : ℝ) - y)
          - α * p * b11zl q2 β2 y y' * ((x' : ℝ) - x)) := by
  have h2 : 2 * cV < s := by linarith
  have hK : ∀ (X Y : ℝ) (u w : ℤ), b8K V s a X Y u w = b11Kf V s a X Y u w :=
    fun X Y u w => b11_K_eq V cV s hs h2 hV a X Y u w
  simp only [hK]
  rw [b11_four_core V cV s hs hc0 h4 hV a _ _ _ _ _ _ _ _ _ _ (b11zl_div_abs q1 β1 x x')
    (b11zl_div_abs q2 β2 y y') (b11zl_diff q1 β1 x x') (b11zl_diff q2 β2 y y')]
  congr 2
  have hq1 : (q1 : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q1
  have hq2 : (q2 : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q2
  have e1 : a * ((b11zl q1 β1 x x' : ℝ) / q1) = α * v * b11zl q1 β1 x x' := by
    rw [ha1]; field_simp
  have e2 : a * ((b11zl q2 β2 y y' : ℝ) / q2) = α * p * b11zl q2 β2 y y' := by
    rw [ha2]; field_simp
  rw [e1, e2]

/-- `Φ_{dz,dn} ≢ 0` forces `|dz|, |dn| ≤ 2c_V/s` (l. 2181, "`|n| ≪ W`"). -/
lemma b11Phi_ne_zero (V : ℝ → ℝ) (cV s : ℝ) (hs : 0 < s) (hV : ∀ r, cV < |r| → V r = 0)
    (dz dn t : ℝ) (h : b11Phi V s dz dn t ≠ 0) : |dz| ≤ 2 * (cV / s) ∧ |dn| ≤ 2 * (cV / s) := by
  simp only [b11Phi, ne_eq, mul_eq_zero, not_or] at h
  have a0 := b11_win V cV s hs hV _ h.1.1.1
  have az := b11_win V cV s hs hV _ h.1.1.2
  have an := b11_win V cV s hs hV _ h.1.2
  constructor
  · calc |dz| = |(t + dz) - t| := by congr 1; ring
      _ ≤ |t + dz| + |t| := abs_sub _ _
      _ ≤ 2 * (cV / s) := by linarith
  · calc |dn| = |(t + dn) - t| := by congr 1; ring
      _ ≤ |t + dn| + |t| := abs_sub _ _
      _ ≤ 2 * (cV / s) := by linarith

/-! ### The Fourier expansion of the four cutoffs and its tail (ll. 2187–2189) -/

/-- The product of the four cutoffs as a function `ℝ → ℂ`, in the form of B-10
(`cutoff_prod_decay`): `t ↦ ∏_{i<4} V(s(t + a_i))`, `a = (0, dz, dn, dz + dn)`. -/
def b11G (V : ℝ → ℝ) (s dz dn : ℝ) : ℝ → ℂ :=
  fun t => ∏ i : Fin 4, ((V (s * (t + (![0, dz, dn, dz + dn] : Fin 4 → ℝ) i)) : ℝ) : ℂ)

lemma b11G_eq (V : ℝ → ℝ) (s dz dn t : ℝ) : b11G V s dz dn t = (b11Phi V s dz dn t : ℂ) := by
  simp only [b11G, b11Phi]
  rw [Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, add_zero]
  push_cast
  simp only [add_assoc, Function.comp_apply, Fin.succ_zero_eq_one, Matrix.cons_val_one,
    Matrix.cons_val_zero, Fin.succ_one_eq_two]
  rfl

/-- **Fourier expansion of the four cutoffs, with explicit tail** (ll. 2187–2189). Let `V` be
smooth, `V = 0` off `[−c_V, c_V]`. For every `J` there is `C = C(V, J) ≥ 0` such that for all
`s > 2c_V` and all lifts `dz, dn`: the coefficients `ĉ(j) = 𝓕[Φ_{dz,dn}](j)` satisfy
`|ĉ(j)| ≤ C/s`, and for every `J₀ ≥ 1` and every real `T`,
`|Φ_{dz,dn}(τ(T)) − Σ_{|j| ≤ J₀} ĉ(j) e(jT)| ≤ C s^{J+1}/J₀^J`, `τ(T) = T − round T`. -/
theorem b11_fourier (V : ℝ → ℝ) (hV : ∀ n : ℕ, ContDiff ℝ n V) (cV : ℝ) (hc0 : 0 ≤ cV)
    (hVs : ∀ r, cV < |r| → V r = 0) (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → 2 * cV < s → ∀ dz dn : ℝ,
      (∀ j : ℤ, ‖𝓕 (b11G V s dz dn) j‖ ≤ C / s) ∧
      ∀ J0 : ℕ, 1 ≤ J0 → ∀ T : ℝ,
        ‖(b11Phi V s dz dn (b11tau T) : ℂ)
            - ∑ j ∈ Icc (-(J0 : ℤ)) J0, 𝓕 (b11G V s dz dn) j * Spec.e (j * T)‖
          ≤ C * s ^ (J + 1) / (J0 : ℝ) ^ J := by
  set Vc : ℝ → ℂ := fun r => ((V r : ℝ) : ℂ) with hVc_def
  have hVc : ∀ n : ℕ, ContDiff ℝ n Vc := fun n => Complex.ofRealCLM.contDiff.comp (hV n)
  have hR : Function.support Vc ⊆ Set.Icc (-cV) cV := by
    intro r hr
    have hr' : V r ≠ 0 := by
      intro h0; apply hr; simp [hVc_def, h0]
    by_contra hc
    apply hr'; apply hVs
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hc
    rcases hc with hc | hc
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; exact hc
  obtain ⟨C1, hC1⟩ := cutoff_prod_decay (k := 4) (by norm_num) Vc hVc cV hc0 hR (J + 2)
  have hC10 : 0 ≤ C1 := by
    have := hC1 1 one_pos (fun _ => 0) 0
    have h0 : 0 ≤ ‖𝓕 (fun t => ∏ i : Fin 4, Vc (1 * (t + (fun _ => (0 : ℝ)) i))) (0 : ℝ)‖
        * (1 + |(0 : ℝ) / 1| ^ (J + 2)) := by positivity
    simpa using h0.trans this
  set Z2 : ℝ := ∑' j : ℤ, 1 / (j : ℝ) ^ 2 with hZ2
  have hsum2 : Summable fun j : ℤ => 1 / (j : ℝ) ^ 2 :=
    Real.summable_one_div_int_pow.mpr one_lt_two
  have hZ20 : 0 ≤ Z2 := tsum_nonneg fun j => by positivity
  refine ⟨C1 * (1 + Z2), by positivity, fun s hs hcs dz dn => ?_⟩
  set G := b11G V s dz dn with hG
  have hdec : ∀ ξ : ℝ, ‖𝓕 G ξ‖ * (1 + |ξ / s| ^ (J + 2)) ≤ C1 / s := fun ξ =>
    hC1 s hs ![0, dz, dn, dz + dn] ξ
  have hcoef : ∀ ξ : ℝ, ‖𝓕 G ξ‖ ≤ C1 / s := fun ξ =>
    (le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_right (by positivity))).trans
      (hdec ξ)
  have hdec2 : ∀ ξ : ℝ, ‖𝓕 G ξ‖ * |ξ| ^ (J + 2) ≤ C1 * s ^ (J + 1) := by
    intro ξ
    have hsP : 0 < s ^ (J + 2) := by positivity
    have h1 : ‖𝓕 G ξ‖ * (|ξ| ^ (J + 2) / s ^ (J + 2)) ≤ C1 / s := by
      refine le_trans ?_ (hdec ξ)
      rw [abs_div, abs_of_pos hs, div_pow]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
    have e : ‖𝓕 G ξ‖ * |ξ| ^ (J + 2) = ‖𝓕 G ξ‖ * (|ξ| ^ (J + 2) / s ^ (J + 2)) * s ^ (J + 2) := by
      field_simp
    rw [e]
    calc ‖𝓕 G ξ‖ * (|ξ| ^ (J + 2) / s ^ (J + 2)) * s ^ (J + 2) ≤ C1 / s * s ^ (J + 2) :=
          mul_le_mul_of_nonneg_right h1 hsP.le
      _ = C1 * s ^ (J + 1) := by field_simp; ring
  -- tail bound for a nonzero integer frequency
  have hjbound : ∀ (j : ℤ) (M : ℝ), 1 ≤ M → M ≤ |(j : ℝ)| →
      ‖𝓕 G j‖ ≤ C1 * s ^ (J + 1) / M ^ J * (1 / (j : ℝ) ^ 2) := by
    intro j M hM hMj
    have hj0 : (0 : ℝ) < |(j : ℝ)| := lt_of_lt_of_le one_pos (hM.trans hMj)
    have hpos : 0 < M ^ J * (j : ℝ) ^ 2 := by
      have : (0 : ℝ) < (j : ℝ) ^ 2 := by rw [← sq_abs]; positivity
      positivity
    have hle : M ^ J * (j : ℝ) ^ 2 ≤ |(j : ℝ)| ^ (J + 2) := by
      rw [pow_add, ← sq_abs (j : ℝ)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hMj J) (by positivity)
    have h2 := hdec2 j
    rw [show C1 * s ^ (J + 1) / M ^ J * (1 / (j : ℝ) ^ 2)
        = C1 * s ^ (J + 1) / (M ^ J * (j : ℝ) ^ 2) by field_simp]
    rw [le_div_iff₀ hpos]
    calc ‖𝓕 G j‖ * (M ^ J * (j : ℝ) ^ 2) ≤ ‖𝓕 G j‖ * |(j : ℝ)| ^ (J + 2) :=
          mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      _ ≤ _ := h2
  refine ⟨fun j => (hcoef j).trans (div_le_div_of_nonneg_right
    (le_mul_of_one_le_right hC10 (by linarith)) hs.le), fun J0 hJ0 T => ?_⟩
  -- summability of the coefficients
  set g : ℤ → ℝ := fun j => C1 / s * (if j = 0 then 1 else 0)
    + C1 * s ^ (J + 1) / (1 : ℝ) ^ J * (1 / (j : ℝ) ^ 2) with hg
  have hgs : Summable g := by
    refine Summable.add ?_ (hsum2.mul_left _)
    exact ((hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable).mul_left _
  have hbd : ∀ j : ℤ, ‖𝓕 G j‖ ≤ g j := by
    intro j
    by_cases hj : j = 0
    · subst hj
      simp only [hg, ite_true]
      have : (0 : ℝ) ≤ C1 * s ^ (J + 1) / (1 : ℝ) ^ J * (1 / ((0 : ℤ) : ℝ) ^ 2) := by
        simp
      have := hcoef ((0 : ℤ) : ℝ)
      push_cast at this ⊢
      simp only [one_pow, div_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        div_zero, mul_zero, add_zero, mul_one]
      exact this
    · simp only [hg, hj, ite_false, mul_zero, zero_add]
      refine hjbound j 1 le_rfl ?_
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hj
  have hFs : Summable fun j : ℤ => 𝓕 G j := Summable.of_norm_bounded hgs hbd
  -- Poisson summation
  have hcont : Continuous G := by
    refine continuous_finsetProd _ fun i _ => Complex.continuous_ofReal.comp ?_
    exact (hV 0).continuous.comp (continuous_const.mul (continuous_id.add continuous_const))
  have hev : G =ᶠ[Filter.cocompact ℝ] (fun _ => (0 : ℂ)) := by
    refine Filter.mem_cocompact.2 ⟨Set.Icc (-(cV / s)) (cV / s), isCompact_Icc, fun t ht => ?_⟩
    show G t = 0
    refine Finset.prod_eq_zero (i := 0) (mem_univ _) ?_
    have : V (s * t) = 0 := by
      apply hVs
      rw [abs_mul, abs_of_pos hs]
      rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at ht
      have : cV / s < |t| := by
        rcases ht with ht | ht
        · rw [abs_of_neg (by linarith [div_nonneg hc0 hs.le])]; linarith
        · rw [abs_of_pos (by linarith [div_nonneg hc0 hs.le])]; exact ht
      rw [div_lt_iff₀ hs] at this; linarith
    simp [this]
  have hO : G =O[Filter.cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) :=
    hev.isBigO.trans (Asymptotics.isBigO_zero _ _)
  have hP := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hcont one_lt_two hO hFs T
  have hL : ∑' n : ℤ, G (T + n) = (b11Phi V s dz dn (b11tau T) : ℂ) := by
    rw [tsum_eq_single (-round T)]
    · rw [hG, b11G_eq]; congr 2
    · intro k hk
      have h1 := b11_far T k hk
      refine Finset.prod_eq_zero (i := 0) (mem_univ _) ?_
      have : V (s * (T + k)) = 0 := by
        apply hVs; rw [abs_mul, abs_of_pos hs]; nlinarith
      simp [this]
  rw [hL] at hP
  simp only [b11_fourier_eq] at hP
  rw [hP]
  -- the tail
  set f : ℤ → ℂ := fun j => 𝓕 G j * Spec.e (j * T) with hf
  have hfn : ∀ j, ‖f j‖ = ‖𝓕 G j‖ := fun j => by rw [hf]; simp only [norm_mul, b11_norm_e, mul_one]
  have hfs : Summable fun j => ‖f j‖ := by
    simp only [hfn]; exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd hgs
  have hfs' : Summable f := hfs.of_norm
  set S := Icc (-(J0 : ℤ)) J0 with hS
  have hsplit := hfs'.sum_add_tsum_compl (s := S)
  have hdiff : ∑' j, f j - ∑ j ∈ S, f j = ∑' j : ↑((S : Set ℤ)ᶜ), f j := by
    rw [← hsplit]; ring
  rw [hdiff]
  set B : ℝ := C1 * s ^ (J + 1) / (J0 : ℝ) ^ J with hB
  have hB0 : 0 ≤ B := by positivity
  have hJ0r : (1 : ℝ) ≤ J0 := by exact_mod_cast hJ0
  have htail : ∀ j : ↑((S : Set ℤ)ᶜ), ‖f j‖ ≤ B * (1 / ((j : ℤ) : ℝ) ^ 2) := by
    intro ⟨j, hj⟩
    rw [hfn]
    refine hjbound j J0 hJ0r ?_
    have hj' : j ∉ S := hj
    rw [hS, Finset.mem_Icc, not_and_or, not_le, not_le] at hj'
    rw [← Int.cast_abs]
    have : (J0 : ℤ) ≤ |j| := by
      rcases hj' with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    exact_mod_cast this
  have hb2 : Summable fun j : ↑((S : Set ℤ)ᶜ) => B * (1 / ((j : ℤ) : ℝ) ^ 2) :=
    (hsum2.mul_left B).subtype _
  calc ‖∑' j : ↑((S : Set ℤ)ᶜ), f j‖ ≤ ∑' j : ↑((S : Set ℤ)ᶜ), ‖f j‖ :=
        norm_tsum_le_tsum_norm (hfs.subtype _)
    _ ≤ ∑' j : ↑((S : Set ℤ)ᶜ), B * (1 / ((j : ℤ) : ℝ) ^ 2) :=
        Summable.tsum_le_tsum htail (hfs.subtype _) hb2
    _ ≤ ∑' j : ℤ, B * (1 / (j : ℝ) ^ 2) :=
        Summable.tsum_subtype_le (fun j : ℤ => B * (1 / (j : ℝ) ^ 2)) _
          (fun j => by positivity) (hsum2.mul_left B)
    _ = B * Z2 := tsum_mul_left
    _ ≤ C1 * (1 + Z2) * s ^ (J + 1) / (J0 : ℝ) ^ J := by
        rw [hB]
        have : C1 * s ^ (J + 1) / (J0 : ℝ) ^ J * Z2
            ≤ C1 * s ^ (J + 1) / (J0 : ℝ) ^ J * (1 + Z2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        calc _ ≤ C1 * s ^ (J + 1) / (J0 : ℝ) ^ J * (1 + Z2) := this
          _ = _ := by ring

/-! ### Separation of variables and absolute values (ll. 2187–2190), abstractly -/

lemma b11_swap (Xs Ys Zs Ns S : Finset ℤ) (F : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℂ) :
    ∑ x ∈ Xs, ∑ x' ∈ Xs, ∑ y ∈ Ys, ∑ y' ∈ Ys, ∑ z ∈ Zs, ∑ n ∈ Ns, ∑ j ∈ S, F x x' y y' z n j
      = ∑ z ∈ Zs, ∑ n ∈ Ns, ∑ j ∈ S, ∑ x ∈ Xs, ∑ x' ∈ Xs, ∑ y ∈ Ys, ∑ y' ∈ Ys,
          F x x' y y' z n j := by
  calc _ = ∑ w ∈ Xs ×ˢ Xs ×ˢ Ys ×ˢ Ys, ∑ u ∈ Zs ×ˢ Ns ×ˢ S,
          F w.1 w.2.1 w.2.2.1 w.2.2.2 u.1 u.2.1 u.2.2 := by simp only [Finset.sum_product]
    _ = ∑ u ∈ Zs ×ˢ Ns ×ˢ S, ∑ w ∈ Xs ×ˢ Xs ×ˢ Ys ×ˢ Ys,
          F w.1 w.2.1 w.2.2.1 w.2.2.2 u.1 u.2.1 u.2.2 := Finset.sum_comm
    _ = _ := by simp only [Finset.sum_product]

lemma b11_sum_ite (S : Finset ℤ) (p : Prop) [Decidable p] (f : ℤ → ℂ) :
    ∑ j ∈ S, (if p then f j else 0) = if p then ∑ j ∈ S, f j else 0 := by
  split_ifs <;> simp

/-- A mode sum with the lift condition as an equality of centered lifts:
`Σ_{x,x'} 1_{zf(x,x') = z} w(x,x') f(x)`. -/
def b11SA (Xs : Finset ℤ) (zf : ℤ → ℤ → ℤ) (w : ℤ → ℤ → ℂ) (f : ℤ → ℂ) (z : ℤ) : ℂ :=
  ∑ x ∈ Xs, ∑ x' ∈ Xs, if zf x x' = z then w x x' * f x else 0

/-- **Separation of variables** (ll. 2187–2190, abstract form). Suppose the quadruple products
are `P = Φ_{z₀,n₀}(x,y) · e_Y(z₀; y,y') e_X(n₀; x,x')` with `z₀ = zf(x,x')`, `n₀ = nf(y,y')`,
`|e_X|, |e_Y| ≤ 1`, `Φ_{z,n} ≢ 0` only for `z ∈ Z`, `n ∈ N`, and
`|Φ_{z,n}(x,y) − Σ_{j∈S} c_{z,n}(j) f_X(j,x) f_Y(j,y)| ≤ η`. Then for weights in `[0, 1]`:
`|Σ_{x,x',y,y'} ψψψψ P| ≤ Σ_{z∈Z} Σ_{n∈N} Σ_{j∈S} |c_{z,n}(j)| |S_X(j,z,n)| |S_Y(j,n,z)|
  + η |X|²|Y|²`, `S_X(j,z,n) = Σ_{x,x'} 1_{z₀=z} ψψ e_X(n) f_X(j,·)`,
`S_Y(j,n,z) = Σ_{y,y'} 1_{n₀=n} ψψ e_Y(z) f_Y(j,·)`. -/
theorem b11_assemble (Xs Ys Zs Ns S : Finset ℤ) (ψx ψy : ℤ → ℝ)
    (hψx : ∀ x, 0 ≤ ψx x ∧ ψx x ≤ 1) (hψy : ∀ y, 0 ≤ ψy y ∧ ψy y ≤ 1)
    (zf nf : ℤ → ℤ → ℤ) (Φ : ℤ → ℤ → ℤ → ℤ → ℂ) (ex ey : ℤ → ℤ → ℤ → ℂ)
    (fx fy : ℤ → ℤ → ℂ) (c : ℤ → ℤ → ℤ → ℂ) (η : ℝ)
    (hex : ∀ n x x', ‖ex n x x'‖ ≤ 1) (hey : ∀ z y y', ‖ey z y y'‖ ≤ 1)
    (hvan : ∀ z n x y, Φ z n x y ≠ 0 → z ∈ Zs ∧ n ∈ Ns)
    (hF : ∀ z n x y, ‖Φ z n x y - ∑ j ∈ S, c z n j * (fx j x * fy j y)‖ ≤ η)
    (P : ℤ → ℤ → ℤ → ℤ → ℂ)
    (hP : ∀ x x' y y', P x x' y y' = Φ (zf x x') (nf y y') x y * (ey (zf x x') y y' * ex (nf y y') x x')) :
    ‖∑ x ∈ Xs, ∑ x' ∈ Xs, ∑ y ∈ Ys, ∑ y' ∈ Ys,
        ((ψx x * ψx x' * (ψy y * ψy y') : ℝ) : ℂ) * P x x' y y'‖
      ≤ ∑ z ∈ Zs, ∑ n ∈ Ns, ∑ j ∈ S, ‖c z n j‖ *
          (‖b11SA Xs zf (fun x x' => ((ψx x * ψx x' : ℝ) : ℂ) * ex n x x') (fx j) z‖ *
            ‖b11SA Ys nf (fun y y' => ((ψy y * ψy y' : ℝ) : ℂ) * ey z y y') (fy j) n‖)
        + η * ((Xs.card : ℝ) ^ 2 * (Ys.card : ℝ) ^ 2) := by
  classical
  have hη : 0 ≤ η := (norm_nonneg _).trans (hF 0 0 0 0)
  set A : ℤ → ℤ → ℤ → ℤ → ℤ → ℂ := fun n j z x x' =>
    if zf x x' = z then ((ψx x * ψx x' : ℝ) : ℂ) * ex n x x' * fx j x else 0 with hA
  set B : ℤ → ℤ → ℤ → ℤ → ℤ → ℂ := fun z j n y y' =>
    if nf y y' = n then ((ψy y * ψy y' : ℝ) : ℂ) * ey z y y' * fy j y else 0 with hB
  set M : ℤ → ℤ → ℤ → ℤ → ℂ := fun x x' y y' =>
    ∑ z ∈ Zs, ∑ n ∈ Ns, ∑ j ∈ S, c z n j * (A n j z x x' * B z j n y y') with hM
  set Q : ℤ → ℤ → ℤ → ℤ → ℂ := fun x x' y y' =>
    ((ψx x * ψx x' * (ψy y * ψy y') : ℝ) : ℂ) * P x x' y y' with hQ
  -- the main term, per quadruple
  have hMq : ∀ x x' y y', M x x' y y' = if zf x x' ∈ Zs then (if nf y y' ∈ Ns then
      ∑ j ∈ S, c (zf x x') (nf y y') j * ((((ψx x * ψx x' : ℝ) : ℂ) * ex (nf y y') x x' * fx j x)
        * (((ψy y * ψy y' : ℝ) : ℂ) * ey (zf x x') y y' * fy j y)) else 0) else 0 := by
    intro x x' y y'
    have step : ∀ z n j, c z n j * (A n j z x x' * B z j n y y') =
        if zf x x' = z then (if nf y y' = n then c z n j *
          ((((ψx x * ψx x' : ℝ) : ℂ) * ex n x x' * fx j x)
            * (((ψy y * ψy y' : ℝ) : ℂ) * ey z y y' * fy j y)) else 0) else 0 := by
      intro z n j; simp only [hA, hB]; split_ifs <;> simp
    simp only [hM, step, b11_sum_ite]
    rw [Finset.sum_ite_eq]
    by_cases h1 : zf x x' ∈ Zs
    · simp only [h1, ↓reduceIte, Finset.sum_ite_eq]
    · simp only [h1, ↓reduceIte]
  -- the error, per quadruple
  have hEq : ∀ x x' y y', ‖Q x x' y y' - M x x' y y'‖ ≤ η := by
    intro x x' y y'
    rw [hMq]
    have hψ : ‖((ψx x * ψx x' * (ψy y * ψy y') : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (mul_nonneg (hψx x).1 (hψx x').1) (mul_nonneg (hψy y).1 (hψy y').1))]
      have h1 : ψx x * ψx x' ≤ 1 * 1 :=
        mul_le_mul (hψx x).2 (hψx x').2 (hψx x').1 zero_le_one
      have h2 : ψy y * ψy y' ≤ 1 * 1 :=
        mul_le_mul (hψy y).2 (hψy y').2 (hψy y').1 zero_le_one
      have h3 := mul_le_mul h1 h2 (mul_nonneg (hψy y).1 (hψy y').1) (by norm_num)
      linarith
    by_cases hin : zf x x' ∈ Zs ∧ nf y y' ∈ Ns
    · simp only [hin.1, hin.2, ↓reduceIte]
      have e : Q x x' y y' - ∑ j ∈ S, c (zf x x') (nf y y') j *
          ((((ψx x * ψx x' : ℝ) : ℂ) * ex (nf y y') x x' * fx j x)
            * (((ψy y * ψy y' : ℝ) : ℂ) * ey (zf x x') y y' * fy j y))
          = ((ψx x * ψx x' * (ψy y * ψy y') : ℝ) : ℂ) *
            (Φ (zf x x') (nf y y') x y - ∑ j ∈ S, c (zf x x') (nf y y') j * (fx j x * fy j y))
            * (ey (zf x x') y y' * ex (nf y y') x x') := by
        simp only [hQ, hP, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun j _ => ?_
          push_cast; ring
      rw [e, norm_mul, norm_mul, norm_mul]
      have h3 := hF (zf x x') (nf y y') x y
      have h4 := hey (zf x x') y y'
      have h5 := hex (nf y y') x x'
      calc _ ≤ 1 * η * (1 * 1) := by gcongr
        _ = η := by ring
    · have h0 : Φ (zf x x') (nf y y') x y = 0 := by
        by_contra h; exact hin (hvan _ _ _ _ h)
      have hQ0 : Q x x' y y' = 0 := by simp only [hQ, hP, h0]; simp
      rw [hQ0]
      rw [not_and_or] at hin
      rcases hin with h | h
      · simp only [h, ↓reduceIte]; simpa using hη
      · split_ifs <;> simpa using hη
  -- the main term, summed
  have hMsum : ∑ x ∈ Xs, ∑ x' ∈ Xs, ∑ y ∈ Ys, ∑ y' ∈ Ys, M x x' y y'
      = ∑ z ∈ Zs, ∑ n ∈ Ns, ∑ j ∈ S, c z n j *
          (b11SA Xs zf (fun x x' => ((ψx x * ψx x' : ℝ) : ℂ) * ex n x x') (fx j) z *
            b11SA Ys nf (fun y y' => ((ψy y * ψy y' : ℝ) : ℂ) * ey z y y') (fy j) n) := by
    simp only [hM]
    rw [b11_swap]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun n _ =>
      Finset.sum_congr rfl fun j _ => ?_
    have hSA : b11SA Xs zf (fun x x' => ((ψx x * ψx x' : ℝ) : ℂ) * ex n x x') (fx j) z
        = ∑ x ∈ Xs, ∑ x' ∈ Xs, A n j z x x' := rfl
    have hSB : b11SA Ys nf (fun y y' => ((ψy y * ψy y' : ℝ) : ℂ) * ey z y y') (fy j) n
        = ∑ y ∈ Ys, ∑ y' ∈ Ys, B z j n y y' := rfl
    rw [hSA, hSB, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  have hsplit : ∑ x ∈ Xs, ∑ x' ∈ Xs, ∑ y ∈ Ys, ∑ y' ∈ Ys, Q x x' y y'
      = ∑ x ∈ Xs, ∑ x' ∈ Xs, ∑ y ∈ Ys, ∑ y' ∈ Ys, M x x' y y'
        + ∑ x ∈ Xs, ∑ x' ∈ Xs, ∑ y ∈ Ys, ∑ y' ∈ Ys, (Q x x' y y' - M x x' y y') := by
    simp only [← Finset.sum_add_distrib]; simp
  show ‖∑ x ∈ Xs, ∑ x' ∈ Xs, ∑ y ∈ Ys, ∑ y' ∈ Ys, Q x x' y y'‖ ≤ _
  rw [hsplit, hMsum]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_mul]
  · refine (norm_sum_le _ _).trans ?_
    calc ∑ x ∈ Xs, ‖∑ x' ∈ Xs, ∑ y ∈ Ys, ∑ y' ∈ Ys, (Q x x' y y' - M x x' y y')‖
        ≤ ∑ x ∈ Xs, ∑ x' ∈ Xs, ∑ y ∈ Ys, ∑ y' ∈ Ys, η := by
          refine Finset.sum_le_sum fun x _ => (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun x' _ => (norm_sum_le _ _).trans
              (Finset.sum_le_sum fun y _ => (norm_sum_le _ _).trans
                (Finset.sum_le_sum fun y' _ => hEq x x' y y')))
      _ = η * ((Xs.card : ℝ) ^ 2 * (Ys.card : ℝ) ^ 2) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring

/-! ### The mode sums `S_X`, `S_Y` of (B3) as `RedMB12c.SXg` -/

/-- Pair weight of `S_X` (l. 2194): `c(x,x') = ψ(x)ψ(x') e(−αpn(x' − x))`. -/
def b11cX (ψ : ℤ → ℝ) (α : ℝ) (p n : ℤ) (x x' : ℤ) : ℂ :=
  ((ψ x * ψ x' : ℝ) : ℂ) * Spec.e (-(α * p * n * ((x' : ℝ) - x)))

/-- Pair weight of `S_Y` (l. 2196, "the linear phase reversed"): `c(y,y') = ψ(y)ψ(y') e(αvz(y' − y))`. -/
def b11cY (ψ : ℤ → ℝ) (α : ℝ) (v z : ℤ) (y y' : ℤ) : ℂ :=
  ((ψ y * ψ y' : ℝ) : ℂ) * Spec.e (α * v * z * ((y' : ℝ) - y))

lemma b11_norm_psi_le (ψ : ℤ → ℝ) (hψ : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) (x x' : ℤ) :
    ‖((ψ x * ψ x' : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hψ x).1 (hψ x').1)]
  have := mul_le_mul (hψ x).2 (hψ x').2 (hψ x').1 zero_le_one
  linarith

/-- The pair weights of `S_X` are `1`-bounded, as `b4_assembled` requires. -/
lemma norm_b11cX_le (ψ : ℤ → ℝ) (hψ : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) (α : ℝ) (p n x x' : ℤ) :
    ‖b11cX ψ α p n x x'‖ ≤ 1 := by
  unfold b11cX; rw [norm_mul, b11_norm_e, mul_one]; exact b11_norm_psi_le ψ hψ x x'

/-- The pair weights of `S_Y` are `1`-bounded. -/
lemma norm_b11cY_le (ψ : ℤ → ℝ) (hψ : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) (α : ℝ) (v z y y' : ℤ) :
    ‖b11cY ψ α v z y y'‖ ≤ 1 := by
  unfold b11cY; rw [norm_mul, b11_norm_e, mul_one]; exact b11_norm_psi_le ψ hψ y y'

/-- `e(j X_x) = ψ_q(j β x̄)` for `X_x = b8xVal q β x`. -/
lemma b11_e_psi (q : ℕ) [NeZero q] (β x j : ℤ) :
    Spec.e (j * b8xVal q β x) = psi q ((j : ZMod q) * (β : ZMod q) * ((x : ZMod q))⁻¹) := by
  set r := (β : ZMod q) * ((x : ZMod q))⁻¹ with hr
  have e1 : (j : ZMod q) * (β : ZMod q) * ((x : ZMod q))⁻¹ = (((j * r.val : ℤ)) : ZMod q) := by
    push_cast; rw [ZMod.natCast_zmod_val, hr]; ring
  rw [e1]
  simp only [psi, ZMod.stdAddChar_coe]
  unfold Spec.e b8xVal
  congr 1
  rw [← hr]
  push_cast
  ring

/-- The mode sum with the centered-lift condition is `RedMB12c.SXg` inside the window
`|z| ≤ Z₀`, `2Z₀ < q`. -/
lemma b11SA_eq_SXg (q : ℕ) [NeZero q] (Xs : Finset ℤ) (β : ℤ) (w : ℤ → ℤ → ℂ) (z j : ℤ)
    (Z0 : ℕ) (hz : |z| ≤ Z0) (hZ : 2 * Z0 < q) :
    b11SA Xs (b11zl q β) w (fun x => Spec.e (j * b8xVal q β x)) z = SXg q Xs w (β : ZMod q) z j := by
  unfold b11SA SXg
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
  dsimp only
  rw [b11_e_psi]
  have hc := b11zl_cond q β x x' z Z0 hz hZ
  by_cases h : b11zl q β x x' = z
  · simp only [h, hc.2 h, ↓reduceIte]
  · have h' : ¬ ((z : ZMod q) = (β : ZMod q) * (((x' : ZMod q))⁻¹ - ((x : ZMod q))⁻¹)) :=
      fun h' => h (hc.1 h')
    simp only [h, h', ↓reduceIte]

/-! ### The main theorems -/

/-- Opening the square (l. 2181): `Σ_{x,x'} ψψ |Σ_y ψ K(x',y) K̄(x,y)|²
= Σ_{x,x',y,y'} ψψψψ K(x',y) K̄(x,y) K̄(x',y') K(x,y')`. -/
lemma b11_expand (Xs Ys : Finset ℤ) (ψx ψy : ℤ → ℝ) (K : ℤ → ℤ → ℂ) :
    (((∑ x ∈ Xs, ∑ x' ∈ Xs, ψx x * ψx x' * ‖b8T Ys ψy K x x'‖ ^ 2 : ℝ)) : ℂ)
      = ∑ x ∈ Xs, ∑ x' ∈ Xs, ∑ y ∈ Ys, ∑ y' ∈ Ys, ((ψx x * ψx x' * (ψy y * ψy y') : ℝ) : ℂ) *
          (K x' y * conj (K x y) * conj (K x' y') * K x y') := by
  push_cast
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
  rw [← Complex.mul_conj' (b8T Ys ψy K x x')]
  unfold b8T
  rw [map_sum, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y' _ => ?_
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]
  ring

/-- **B-11, one sample** (`prop:both`, ll. 2181–2199): the reduction of (B2) to (B3).

Let `V` be smooth, `V = 0` off `[−c_V, c_V]`, `J ∈ ℕ`. There is `C = C(V, J) ≥ 0` such that:
for moduli `q₁, q₂`, multipliers `β₁ = u b_{q₁}`, `β₂ = w b_{q₂}` (integers), `l = q₁v = q₂p`,
`a = αl`, `s > 4c_V` (`s = l/B`), windows `Z₀ ≥ ⌊2c_V q₁/s⌋` with `2Z₀ < q₁` and
`N₀ ≥ ⌊2c_V q₂/s⌋` with `2N₀ < q₂` (`|z|, |n| ≪ W`), `J₀ ≥ 1` (`J₀ = N^ε L` in the text),
vertex sets `X`, `Y` and weights `0 ≤ ψ ≤ 1`, with B-8's kernel
`K(x,y) = b8K V s a X_x Y_y x y`, `X_x = b8xVal q₁ β₁ x`, `Y_y = b8xVal q₂ β₂ y`:

`Σ_{x,x'∈X} ψ(x)ψ(x') |Σ_{y∈Y} ψ(y) K(x',y) K̄(x,y)|²
   ≤ (C/s) Σ_{|z|≤Z₀} Σ_{|n|≤N₀} Σ_{|j|≤J₀} |S_X(j,z,n)| |S_Y(j,n,z)| + C s^{J+1} J₀^{-J} |X|²|Y|²`,

`S_X(j,z,n) = SXg q₁ X (b11cX ψ α p n) β₁ z j`, `S_Y(j,n,z) = SXg q₂ Y (b11cY ψ α v z) β₂ n j`. -/
theorem b11_B3 (V : ℝ → ℝ) (hV : ∀ n : ℕ, ContDiff ℝ n V) (cV : ℝ) (hc0 : 0 ≤ cV)
    (hVs : ∀ r, cV < |r| → V r = 0) (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q1 q2 : ℕ) [NeZero q1] [NeZero q2] (β1 β2 p v : ℤ) (α a s : ℝ),
      0 < s → 4 * cV < s → a = α * ((q1 : ℝ) * v) → a = α * ((q2 : ℝ) * p) →
      ∀ (Z0 N0 J0 : ℕ), ⌊2 * cV * q1 / s⌋₊ ≤ Z0 → 2 * Z0 < q1 →
        ⌊2 * cV * q2 / s⌋₊ ≤ N0 → 2 * N0 < q2 → 1 ≤ J0 →
      ∀ (X Y : Finset ℤ) (ψx ψy : ℤ → ℝ), (∀ x, 0 ≤ ψx x ∧ ψx x ≤ 1) →
        (∀ y, 0 ≤ ψy y ∧ ψy y ≤ 1) →
      ∑ x ∈ X, ∑ x' ∈ X, ψx x * ψx x' *
          ‖b8T Y ψy (fun x y => b8K V s a (b8xVal q1 β1 x) (b8xVal q2 β2 y) x y) x x'‖ ^ 2
        ≤ C / s * ∑ z ∈ Icc (-(Z0 : ℤ)) Z0, ∑ n ∈ Icc (-(N0 : ℤ)) N0, ∑ j ∈ Icc (-(J0 : ℤ)) J0,
            ‖SXg q1 X (b11cX ψx α p n) (β1 : ZMod q1) z j‖ *
              ‖SXg q2 Y (b11cY ψy α v z) (β2 : ZMod q2) n j‖
          + C * s ^ (J + 1) / (J0 : ℝ) ^ J * ((X.card : ℝ) ^ 2 * (Y.card : ℝ) ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := b11_fourier V hV cV hc0 hVs J
  refine ⟨C, hC0, ?_⟩
  intro q1 q2 _ _ β1 β2 p v α a s hs h4 ha1 ha2 Z0 N0 J0 hZ0 hZq hN0 hNq hJ0 X Y ψx ψy hψx hψy
  have h2 : 2 * cV < s := by linarith
  set K : ℤ → ℤ → ℂ := fun x y => b8K V s a (b8xVal q1 β1 x) (b8xVal q2 β2 y) x y with hK
  set LHS := ∑ x ∈ X, ∑ x' ∈ X, ψx x * ψx x' * ‖b8T Y ψy K x x'‖ ^ 2 with hLHS
  have hL0 : 0 ≤ LHS := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun x' _ =>
    mul_nonneg (mul_nonneg (hψx x).1 (hψx x').1) (sq_nonneg _)
  have hLn : LHS = ‖((LHS : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL0]
  -- the window of the lifts
  have hwin : ∀ (q : ℕ) [NeZero q] (W0 : ℕ), ⌊2 * cV * q / s⌋₊ ≤ W0 → ∀ z : ℤ,
      |(z : ℝ) / q| ≤ 2 * (cV / s) → z ∈ Icc (-(W0 : ℤ)) W0 := by
    intro q _ W0 hW0 z hz
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [abs_div, abs_of_pos hq, div_le_iff₀ hq] at hz
    have h1 : ((z.natAbs : ℕ) : ℝ) ≤ 2 * cV * q / s := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      calc |(z : ℝ)| ≤ 2 * (cV / s) * q := hz
        _ = 2 * cV * q / s := by ring
    have h3 : z.natAbs ≤ W0 := (Nat.le_floor h1).trans hW0
    have h4 : |z| ≤ W0 := by rw [Int.abs_eq_natAbs]; exact_mod_cast h3
    rw [abs_le] at h4
    exact Finset.mem_Icc.2 h4
  have hzw : ∀ z : ℤ, z ∈ Icc (-(Z0 : ℤ)) Z0 → |z| ≤ Z0 := fun z hz => by
    rw [Finset.mem_Icc] at hz; exact abs_le.2 hz
  have hnw : ∀ n : ℤ, n ∈ Icc (-(N0 : ℤ)) N0 → |n| ≤ N0 := fun n hn => by
    rw [Finset.mem_Icc] at hn; exact abs_le.2 hn
  have hA := b11_assemble X Y (Icc (-(Z0 : ℤ)) Z0) (Icc (-(N0 : ℤ)) N0) (Icc (-(J0 : ℤ)) J0)
    ψx ψy hψx hψy (b11zl q1 β1) (b11zl q2 β2)
    (fun z n x y => (b11Phi V s ((z : ℝ) / q1) ((n : ℝ) / q2)
      (b11tau (b8xVal q1 β1 x + b8xVal q2 β2 y)) : ℂ))
    (fun n x x' => Spec.e (-(α * p * n * ((x' : ℝ) - x))))
    (fun z y y' => Spec.e (α * v * z * ((y' : ℝ) - y)))
    (fun j x => Spec.e (j * b8xVal q1 β1 x)) (fun j y => Spec.e (j * b8xVal q2 β2 y))
    (fun z n j => 𝓕 (b11G V s ((z : ℝ) / q1) ((n : ℝ) / q2)) j)
    (C * s ^ (J + 1) / (J0 : ℝ) ^ J)
    (fun n x x' => (b11_norm_e _).le) (fun z y y' => (b11_norm_e _).le)
    (fun z n x y h => by
      have h' : b11Phi V s ((z : ℝ) / q1) ((n : ℝ) / q2)
          (b11tau (b8xVal q1 β1 x + b8xVal q2 β2 y)) ≠ 0 := by
        intro h0; apply h; rw [h0]; simp
      obtain ⟨hz, hn⟩ := b11Phi_ne_zero V cV s hs hVs _ _ _ h'
      exact ⟨hwin q1 Z0 hZ0 z hz, hwin q2 N0 hN0 n hn⟩)
    (fun z n x y => by
      have := (hC s hs h2 ((z : ℝ) / q1) ((n : ℝ) / q2)).2 J0 hJ0
        (b8xVal q1 β1 x + b8xVal q2 β2 y)
      convert this using 3
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_add, b11_e_add])
    (fun x x' y y' => K x' y * conj (K x y) * conj (K x' y') * K x y')
    (fun x x' y y' => by
      simp only [hK]
      rw [b11_four_lift V cV s hs hc0 h4 hVs q1 q2 β1 β2 p v α a ha1 ha2 x x' y y']
      rw [sub_eq_add_neg, b11_e_add])
  rw [hLn, hLHS, b11_expand]
  refine hA.trans (add_le_add ?_ le_rfl)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [b11SA_eq_SXg q1 X β1 _ z j Z0 (hzw z hz) hZq,
    b11SA_eq_SXg q2 Y β2 _ n j N0 (hnw n hn) hNq]
  have hc := (hC s hs h2 ((z : ℝ) / q1) ((n : ℝ) / q2)).1 j
  have e1 : SXg q1 X (fun x x' => ((ψx x * ψx x' : ℝ) : ℂ) * Spec.e (-(α * p * n * ((x' : ℝ) - x))))
      (β1 : ZMod q1) z j = SXg q1 X (b11cX ψx α p n) (β1 : ZMod q1) z j := rfl
  have e2 : SXg q2 Y (fun y y' => ((ψy y * ψy y' : ℝ) : ℂ) * Spec.e (α * v * z * ((y' : ℝ) - y)))
      (β2 : ZMod q2) n j = SXg q2 Y (b11cY ψy α v z) (β2 : ZMod q2) n j := rfl
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_right hc (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- **B-11, averaged form for `b3_from_b4`** (`prop:both`, ll. 2181–2199). With the constant
`C = C(V, J)` of `b11_B3`, for samples `ω ∈ Ω` with weights `w_ω ≥ 0` (the expectation `E` of
(B2), not necessarily a probability measure) and per-sample data as in `b11_B3`:

`E Σ_{x,x'} ψψ |Σ_y ψ K_ω(x',y) K̄_ω(x,y)|²
   ≤ Σ_{i = (ω,z,n,j)} (w_ω C/s_ω) |S_X(i)| |S_Y(i)| + C J₀^{-J} E[s^{J+1} |X|²|Y|²]`,

`i` ranging over `Ω.sigma (fun ω => [−Z₀(ω), Z₀(ω)] × [−N₀(ω), N₀(ω)] × [−J₀, J₀])`. The first
term is literally the left side `Σ_{i∈s} w_i |F_X i| |F_Y i|` of `RedMB12c.b3_from_b4`, with
weights `w_i = w_ω C/s_ω ≥ 0` (the text's `L²/A⁴` versus `L³/A⁴`: `C/s_ω` with `s_ω = l/B ≍ L`). -/
theorem b11_B3_avg {ι : Type*} (V : ℝ → ℝ) (hV : ∀ n : ℕ, ContDiff ℝ n V) (cV : ℝ)
    (hc0 : 0 ≤ cV) (hVs : ∀ r, cV < |r| → V r = 0) (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Finset ι) (w : ι → ℝ), (∀ ω ∈ Ω, 0 ≤ w ω) →
      ∀ (q1 q2 : ι → ℕ) [∀ ω, NeZero (q1 ω)] [∀ ω, NeZero (q2 ω)]
        (β1 β2 p v : ι → ℤ) (α : ℝ) (a s : ι → ℝ),
      (∀ ω ∈ Ω, 0 < s ω) → (∀ ω ∈ Ω, 4 * cV < s ω) →
      (∀ ω ∈ Ω, a ω = α * ((q1 ω : ℝ) * v ω)) → (∀ ω ∈ Ω, a ω = α * ((q2 ω : ℝ) * p ω)) →
      ∀ (Z0 N0 : ι → ℕ) (J0 : ℕ), (∀ ω ∈ Ω, ⌊2 * cV * q1 ω / s ω⌋₊ ≤ Z0 ω) →
        (∀ ω ∈ Ω, 2 * Z0 ω < q1 ω) → (∀ ω ∈ Ω, ⌊2 * cV * q2 ω / s ω⌋₊ ≤ N0 ω) →
        (∀ ω ∈ Ω, 2 * N0 ω < q2 ω) → 1 ≤ J0 →
      ∀ (X Y : ι → Finset ℤ) (ψx ψy : ℤ → ℝ), (∀ x, 0 ≤ ψx x ∧ ψx x ≤ 1) →
        (∀ y, 0 ≤ ψy y ∧ ψy y ≤ 1) →
      ∑ ω ∈ Ω, w ω * ∑ x ∈ X ω, ∑ x' ∈ X ω, ψx x * ψx x' *
          ‖b8T (Y ω) ψy (fun x y => b8K V (s ω) (a ω) (b8xVal (q1 ω) (β1 ω) x)
            (b8xVal (q2 ω) (β2 ω) y) x y) x x'‖ ^ 2
        ≤ ∑ i ∈ Ω.sigma (fun ω => Icc (-(Z0 ω : ℤ)) (Z0 ω) ×ˢ Icc (-(N0 ω : ℤ)) (N0 ω)
              ×ˢ Icc (-(J0 : ℤ)) J0),
            w i.1 * (C / s i.1) *
              |‖SXg (q1 i.1) (X i.1) (b11cX ψx α (p i.1) i.2.2.1) (β1 i.1 : ZMod (q1 i.1))
                  i.2.1 i.2.2.2‖| *
              |‖SXg (q2 i.1) (Y i.1) (b11cY ψy α (v i.1) i.2.1) (β2 i.1 : ZMod (q2 i.1))
                  i.2.2.1 i.2.2.2‖|
          + C / (J0 : ℝ) ^ J * ∑ ω ∈ Ω, w ω * (s ω ^ (J + 1) *
              (((X ω).card : ℝ) ^ 2 * ((Y ω).card : ℝ) ^ 2)) := by
  obtain ⟨C, hC0, hC⟩ := b11_B3 V hV cV hc0 hVs J
  refine ⟨C, hC0, ?_⟩
  intro Ω w hw q1 q2 _ _ β1 β2 p v α a s hs h4 ha1 ha2 Z0 N0 J0 hZ0 hZq hN0 hNq hJ0 X Y ψx ψy
    hψx hψy
  rw [Finset.sum_sigma, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω hω => ?_
  have h := hC (q1 ω) (q2 ω) (β1 ω) (β2 ω) (p ω) (v ω) α (a ω) (s ω) (hs ω hω) (h4 ω hω)
    (ha1 ω hω) (ha2 ω hω) (Z0 ω) (N0 ω) J0 (hZ0 ω hω) (hZq ω hω) (hN0 ω hω) (hNq ω hω) hJ0
    (X ω) (Y ω) ψx ψy hψx hψy
  have hw0 := hw ω hω
  calc _ ≤ w ω * (C / s ω * ∑ z ∈ Icc (-(Z0 ω : ℤ)) (Z0 ω), ∑ n ∈ Icc (-(N0 ω : ℤ)) (N0 ω),
          ∑ j ∈ Icc (-(J0 : ℤ)) J0,
            ‖SXg (q1 ω) (X ω) (b11cX ψx α (p ω) n) (β1 ω : ZMod (q1 ω)) z j‖ *
              ‖SXg (q2 ω) (Y ω) (b11cY ψy α (v ω) z) (β2 ω : ZMod (q2 ω)) n j‖
          + C * s ω ^ (J + 1) / (J0 : ℝ) ^ J * (((X ω).card : ℝ) ^ 2 * ((Y ω).card : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left h hw0
    _ = _ := by
        rw [Finset.sum_product, mul_add]
        congr 1
        · rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_product, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_norm, abs_norm]; ring
        · ring

/-! ### Axioms -/

#print axioms b11_K_eq
#print axioms b11_four_lift
#print axioms b11_fourier
#print axioms b11_assemble
#print axioms b11_B3
#print axioms b11_B3_avg

end DigitSums.H1.RedM
