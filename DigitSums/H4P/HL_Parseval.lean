import DigitSums.H4P.SpecHL

/-!
# HL_Parseval — blueprint node T7a (the exact Fourier identity in `lem:parseval-collapse`)

Paper: `notes/duet/inputs-h4-paper/H4-reframed-v3-r10362.tex` (v3), proof of
`lem:parseval-collapse`, lines 338–349:
* line 339–343: "Expanding `1_{n≡v (q)} = q^{-1}∑_a e(a(n-v)/q)` and applying Parseval in
  `v mod q`, the left-hand side of `eq:parseval-bound` equals
  `∑_{a mod q} (X')^{-2} ∑_{u,y∈ℤ} |(N')^{-1} ∑_n ψ((n-u)/N') f(n) e(an/q) f(n+y)|²`";
* lines 344–349: with `g_a(n) = f(n)e(an/q)`, `ĝ_a(α) = f̂(α - a/q)`, "the exact Fourier identity"
  `(X')^{-2}∑_{u,y∈ℤ}|(N')^{-1}∑_n ψ((n-u)/N') g_a(n) f(n+y)|²
     = (X')^{-2} ∬_{𝕋²} |f̂(α-a/q)|² |f̂(β)|² K_{N'}(β-α) dα dβ`,
  `K_{N'}(ξ) = |(N')^{-1}∑_m ψ(m/N') e(mξ)|²`.

Conventions (forced by `ĝ_a(α) = f̂(α - a/q)`): `f̂(α) = ∑_n f(n) e(-nα)` (`fhat`); `𝕋 = [0,1]`
(interval integrals `∫ in 0..1`). Sums over `u, y ∈ ℤ` are finite sums over any finite sets
`U, Y` containing every `u, y` with a nonzero term (all other terms vanish because `f` and
`m ↦ ψ(m/N')` are finitely supported: hypotheses `hU`, `hY`).

What is proved (PROVED, complete proofs):
* `parseval_residue` — Parseval in `v mod q` (any finitely supported complex `c`):
  `(1/q) ∑_{v mod q} |q ∑_{n≡v} c(n)|² = ∑_{a=0}^{q-1} |∑_n c(n) e(an/q)|²`.
* `fourier_identity` — the exact Fourier identity for complex `g, f, Ψ`:
  `∑_{u∈U}∑_{y∈Y} |∑_n Ψ(n-u) g(n) f(n+y)|² = ∬ |ĝ(α)|² |f̂(-β)|² |Ψ̌(α-β)|²`, where
  `Ψ̌(ξ) = ∑_m Ψ(m)e(mξ)`.
* `fourier_identity_real` — the paper's form: for real `f` and real `Ψ`,
  `|f̂(-β)| = |f̂(β)|` and `|Ψ̌(α-β)| = |Ψ̌(β-α)|`, giving `∬ |ĝ(α)|²|f̂(β)|² K(β-α)`.
* `parseval_collapse_identity` — lines 339–349 assembled: for real `f` supported on a finite
  set `S`, real `ψ`, `N' ≠ 0`, `q ≥ 1`, with `Y ⊇ S - S`:
  `(X')^{-2} ∑_{y∈Y}∑_{u∈U} q^{-1}∑_{v mod q} |(q/N')∑_{n≡v (q)} ψ((n-u)/N') f(n)f(n+y)|²
     = ∑_{a=0}^{q-1} (X')^{-2} ∬ |f̂(α-a/q)|² |f̂(β)|² K_{N'}(β-α)`.
* `parseval_collapse_le` — the same with `≤` for an arbitrary finite `y`-range.

FINDING (minor, PROVED): the left side of `eq:parseval-bound` (line 331) sums over `|y| < X'`,
while the first display of the proof (line 341) sums over all `y ∈ ℤ`. Since `f` is supported on
`(X', 3X']`, `f(n)f(n+y)` can be nonzero for `X' ≤ |y| < 2X'`, so "equals" at line 339 holds
only as "`≤`" (`parseval_collapse_le`); the upper bound `eq:parseval-bound` is unaffected.
Example: `X' = 1`, `f = 1` on `{2, 3}` (i.e. `(1,3]`), `q = 1`, `ψ ≥ 0` with `ψ > 0` near `0`;
the `y = 1` term (`|y| = X'`, excluded on the left) is positive.
-/

open Finset Complex
open scoped ComplexConjugate

namespace H4P.HL

open H4P.SpecHL

/-! ### The additive character `e` -/

theorem e_add' (s t : ℝ) : e (s + t) = e s * e t := by
  unfold e; push_cast; rw [← Complex.exp_add]; ring_nf

theorem e_zero' : e 0 = 1 := by simp [e]

theorem conj_e (t : ℝ) : conj (e t) = e (-t) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast; ring

theorem norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  rw [show (2 * Real.pi * I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem e_int_mul (n : ℤ) : e n = 1 := by
  unfold e
  rw [show (2 * Real.pi * I * ((n : ℝ) : ℂ)) = (n : ℂ) * (2 * Real.pi * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

theorem continuous_e : Continuous e := by
  unfold e; fun_prop

theorem e_nat_mul (a : ℕ) (t : ℝ) : e (a * t) = e t ^ a := by
  unfold e
  rw [← Complex.exp_natCast_mul]; push_cast; ring_nf

/-! ### Finite orthogonality: `∑_{a=0}^{q-1} e(ak/q) = q·1_{q ∣ k}` -/

theorem sum_e_div (q : ℕ) (hq : 0 < q) (k : ℤ) :
    ∑ a ∈ range q, e ((a : ℝ) * k / q) = if (q : ℤ) ∣ k then (q : ℂ) else 0 := by
  have hq' : (q : ℝ) ≠ 0 := by positivity
  have hpow : ∀ a : ℕ, e ((a : ℝ) * k / q) = e ((k : ℝ) / q) ^ a := fun a => by
    rw [← e_nat_mul]; ring_nf
  simp only [hpow]
  split_ifs with hdvd
  · obtain ⟨j, rfl⟩ := hdvd
    have : e ((q : ℝ) * (j : ℝ) / q) = 1 := by
      rw [mul_div_cancel_left₀ _ hq']; exact e_int_mul j
    push_cast
    simp [this]
  · have hne : e ((k : ℝ) / q) ≠ 1 := by
      intro h1
      unfold e at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      apply hdvd
      refine ⟨n, ?_⟩
      have h2 : ((k : ℝ) / q : ℂ) = (n : ℂ) := by
        have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        apply mul_left_cancel₀ hpi
        rw [show (2 * ↑Real.pi * I * ((n : ℂ))) = (n : ℂ) * (2 * Real.pi * I) by ring]
        rw [← hn]; push_cast; ring
      have h3 : (k : ℝ) / q = n := by exact_mod_cast h2
      have h4 : (k : ℝ) = q * n := by field_simp at h3; linarith
      exact_mod_cast h4
    rw [geom_sum_eq hne, ← e_nat_mul]
    rw [show ((q : ℕ) : ℝ) * ((k : ℝ) / q) = ((k : ℤ) : ℝ) by field_simp, e_int_mul]
    simp

/-! ### Parseval in `v mod q` -/

theorem ofReal_norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem ofReal_norm_sq' (z : ℂ) : ((‖z‖ : ℝ) : ℂ) ^ 2 = z * conj z := by
  rw [← Complex.ofReal_pow, ofReal_norm_sq]

/-- **Parseval in `v mod q`** (v3 lines 339–343): for finitely supported `c : ℤ → ℂ`,
`(1/q) ∑_{v ∈ ℤ/qℤ} |q ∑_{n ≡ v} c(n)|² = ∑_{a=0}^{q-1} |∑_n c(n) e(an/q)|²`. -/
theorem parseval_residue (q : ℕ) [NeZero q] (S : Finset ℤ) (c : ℤ → ℂ) :
    (1 / (q : ℝ)) * ∑ v : ZMod q, ‖(q : ℂ) * ∑ n ∈ S.filter (fun n : ℤ => (n : ZMod q) = v), c n‖ ^ 2 =
      ∑ a ∈ range q, ‖∑ n ∈ S, c n * e ((a : ℝ) * n / q)‖ ^ 2 := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  apply Complex.ofReal_injective
  push_cast
  simp only [ofReal_norm_sq', map_mul, map_sum, Complex.conj_natCast, conj_e]
  -- right side
  have hR : ∀ a ∈ range q, (∑ n ∈ S, c n * e ((a : ℝ) * n / q)) *
      (∑ n ∈ S, conj (c n) * e (-((a : ℝ) * n / q))) =
      ∑ n₁ ∈ S, ∑ n₂ ∈ S, c n₁ * conj (c n₂) * e ((a : ℝ) * ((n₁ - n₂ : ℤ) : ℝ) / q) := by
    intro a _
    rw [sum_mul_sum]
    refine sum_congr rfl fun n₁ _ => sum_congr rfl fun n₂ _ => ?_
    rw [show (a : ℝ) * ((n₁ - n₂ : ℤ) : ℝ) / q = (a : ℝ) * n₁ / q + -((a : ℝ) * n₂ / q) by
      push_cast; ring, e_add']
    ring
  rw [sum_congr rfl hR, sum_comm]
  simp_rw [sum_comm (s := range q) (t := S)]
  simp_rw [← mul_sum, sum_e_div q hq]
  -- left side
  have hL : ∀ v : ZMod q, (q : ℂ) * (∑ n ∈ S.filter (fun n : ℤ => (n : ZMod q) = v), c n) *
      ((q : ℂ) * ∑ n ∈ S.filter (fun n : ℤ => (n : ZMod q) = v), conj (c n)) =
      (q : ℂ) ^ 2 * ∑ n₁ ∈ S, ∑ n₂ ∈ S,
        (if (n₁ : ZMod q) = v ∧ (n₂ : ZMod q) = v then c n₁ * conj (c n₂) else 0) := by
    intro v
    rw [sum_filter, sum_filter, mul_mul_mul_comm, sum_mul_sum, ← sq]
    congr 1
    refine sum_congr rfl fun n₁ _ => sum_congr rfl fun n₂ _ => ?_
    rw [ite_zero_mul_ite_zero]
  simp_rw [hL, ← mul_sum]
  rw [sum_comm]
  simp_rw [sum_comm (s := (Finset.univ : Finset (ZMod q))) (t := S)]
  have hv : ∀ n₁ n₂ : ℤ, ∑ v : ZMod q,
      (if (n₁ : ZMod q) = v ∧ (n₂ : ZMod q) = v then c n₁ * conj (c n₂) else 0) =
      if (q : ℤ) ∣ n₁ - n₂ then c n₁ * conj (c n₂) else 0 := by
    intro n₁ n₂
    by_cases h : (n₁ : ZMod q) = n₂
    · have h' : (q : ℤ) ∣ n₁ - n₂ := by
        rw [← dvd_neg, neg_sub]; exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h
      rw [if_pos h']
      simp_rw [← h, and_self]
      rw [sum_ite_eq]; simp
    · have h' : ¬ (q : ℤ) ∣ n₁ - n₂ := by
        intro hd; apply h
        rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ← dvd_neg, neg_sub]; exact hd
      rw [if_neg h']
      refine sum_eq_zero fun v _ => if_neg ?_
      rintro ⟨h1, h2⟩; exact h (h1.trans h2.symm)
  simp_rw [hv]
  rw [one_div, ← mul_assoc, sq, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hq.ne'),
    one_mul, mul_sum]
  refine sum_congr rfl fun n₁ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n₂ _ => ?_
  split_ifs <;> ring

/-! ### Orthogonality on `𝕋 = [0,1]` -/

/-- `δ(z) = 1_{z = 0}`. -/
def dlt (z : ℤ) : ℂ := if z = 0 then 1 else 0

theorem integral_e_int (A : ℤ) : ∫ x in (0 : ℝ)..1, e ((A : ℝ) * x) = dlt A := by
  unfold dlt
  split_ifs with hA
  · subst hA; simp [e_zero']
  · have hc : (2 * Real.pi * I * (A : ℂ)) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hA]
    have : (fun x : ℝ => e ((A : ℝ) * x)) = fun x : ℝ => Complex.exp ((2 * Real.pi * I * A) * x) := by
      funext x; unfold e; push_cast; ring_nf
    rw [this, integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * Real.pi * I * A * ((1 : ℝ) : ℂ)) = 1 := by
      rw [show (2 * Real.pi * I * (A : ℂ) * ((1 : ℝ) : ℂ)) = (A : ℂ) * (2 * Real.pi * I) by
        push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I A
    rw [h1]; simp

theorem intervalIntegrable_e_mul (c : ℂ) (A : ℝ) (B : ℝ) :
    IntervalIntegrable (fun x : ℝ => c * e (A * x + B)) MeasureTheory.volume 0 1 := by
  apply Continuous.intervalIntegrable
  exact continuous_const.mul (continuous_e.comp (by fun_prop))

/-- `∫₀¹∫₀¹ ∑_i c_i e(A_i α + B_i β) dβ dα = ∑_i c_i δ(A_i) δ(B_i)`. -/
theorem integral2_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (A B : ι → ℤ) :
    ∫ α in (0 : ℝ)..1, ∫ β in (0 : ℝ)..1, ∑ i ∈ s, c i * e ((A i : ℝ) * α + (B i : ℝ) * β) =
      ∑ i ∈ s, c i * (dlt (A i) * dlt (B i)) := by
  have hin : ∀ α : ℝ, ∫ β in (0 : ℝ)..1, ∑ i ∈ s, c i * e ((A i : ℝ) * α + (B i : ℝ) * β) =
      ∑ i ∈ s, (c i * dlt (B i)) * e ((A i : ℝ) * α) := by
    intro α
    rw [intervalIntegral.integral_finsetSum fun i _ => by
      simpa [add_comm] using intervalIntegrable_e_mul (c i) (B i) ((A i : ℝ) * α)]
    refine sum_congr rfl fun i _ => ?_
    simp_rw [e_add', ← mul_assoc]
    rw [intervalIntegral.integral_const_mul, integral_e_int]
    ring
  simp_rw [hin]
  rw [intervalIntegral.integral_finsetSum fun i _ => by
    simpa using intervalIntegrable_e_mul (c i * dlt (B i)) (A i) 0]
  refine sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_e_int]
  ring

/-! ### `|∑ a_n e(nt)|²` in difference form -/

theorem normSq_trig (S : Finset ℤ) (a : ℤ → ℂ) (t : ℝ) :
    ((‖∑ n ∈ S, a n * e ((n : ℝ) * t)‖ : ℝ) : ℂ) ^ 2 =
      ∑ p ∈ S ×ˢ S, a p.1 * conj (a p.2) * e (((p.1 - p.2 : ℤ) : ℝ) * t) := by
  rw [ofReal_norm_sq', map_sum, sum_mul_sum, sum_product]
  refine sum_congr rfl fun n₁ _ => sum_congr rfl fun n₂ _ => ?_
  rw [map_mul, conj_e, show (((n₁ - n₂ : ℤ) : ℝ) * t) = (n₁ : ℝ) * t + -((n₂ : ℝ) * t) by
    push_cast; ring, e_add']
  ring

/-- Sum of a function vanishing off `S` over the shifted range `c - U ⊇ S`. -/
theorem sum_sub_window {M : Type*} [AddCommMonoid M] (S U : Finset ℤ) (c : ℤ) (φ : ℤ → M)
    (hφ : ∀ z, z ∉ S → φ z = 0) (hU : ∀ z ∈ S, c - z ∈ U) :
    ∑ u ∈ U, φ (c - u) = ∑ z ∈ S, φ z := by
  rw [← sum_image (s := U) (g := fun u => c - u) (f := φ)
    (fun a _ b _ hab => by simpa using hab)]
  symm
  refine sum_subset (fun z hz => mem_image.2 ⟨c - z, hU z hz, by ring⟩) ?_
  intro z _ hz
  exact hφ z hz

/-- Sum of a function vanishing off `S` over the shifted range `c + Y ⊇ S`. -/
theorem sum_add_window {M : Type*} [AddCommMonoid M] (S Y : Finset ℤ) (c : ℤ) (φ : ℤ → M)
    (hφ : ∀ z, z ∉ S → φ z = 0) (hY : ∀ z ∈ S, z - c ∈ Y) :
    ∑ y ∈ Y, φ (c + y) = ∑ z ∈ S, φ z := by
  rw [← sum_image (s := Y) (g := fun y => c + y) (f := φ)
    (fun a _ b _ hab => by simpa using hab)]
  symm
  refine sum_subset (fun z hz => mem_image.2 ⟨z - c, hY z hz, by ring⟩) ?_
  intro z _ hz
  exact hφ z hz

/-- Diagonal collapse: `∑_{(k₁,k₂)∈S²} a(k₁) conj(a(k₂)) 1_{k₁-k₂=t} = ∑_{k∈S} a(k) conj(a(k-t))`
for `a` vanishing off `S`. -/
theorem diag_sum (S : Finset ℤ) (a : ℤ → ℂ) (ha : ∀ z, z ∉ S → a z = 0) (t : ℤ) :
    ∑ p ∈ S ×ˢ S, a p.1 * conj (a p.2) * dlt (p.1 - p.2 - t) =
      ∑ k ∈ S, a k * conj (a (k - t)) := by
  rw [sum_product]
  refine sum_congr rfl fun k _ => ?_
  have : ∀ k₂ ∈ S, a k * conj (a k₂) * dlt (k - k₂ - t) =
      if k - t = k₂ then a k * conj (a (k - t)) else 0 := by
    intro k₂ _
    unfold dlt
    by_cases h : k - t = k₂
    · subst h; simp
    · rw [if_neg h, if_neg (by omega)]; ring
  rw [sum_congr rfl this, sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [ha _ h, map_zero, mul_zero]

/-- `f̂(α) = ∑_n f(n) e(-nα)` (the paper's convention, forced by `ĝ_a(α) = f̂(α - a/q)`). -/
noncomputable def fhat (S : Finset ℤ) (f : ℤ → ℂ) (α : ℝ) : ℂ :=
  ∑ n ∈ S, f n * e (-((n : ℝ) * α))

/-- `Ψ̌(ξ) = ∑_m Ψ(m) e(mξ)` (so that `K_{N'}(ξ) = |Ψ̌(ξ)|²` for `Ψ(m) = ψ(m/N')/N'`). -/
noncomputable def kerhat (S : Finset ℤ) (Ψ : ℤ → ℂ) (ξ : ℝ) : ℂ :=
  ∑ m ∈ S, Ψ m * e ((m : ℝ) * ξ)

/-- **The exact Fourier identity** (v3 lines 344–348), general complex form: for `f` vanishing
off `Sf`, `Ψ` vanishing off `SΨ`, and finite `U ⊇ Sg - SΨ`, `Y ⊇ Sf - Sg`,
`∑_{u∈U}∑_{y∈Y} |∑_{n∈Sg} Ψ(n-u) g(n) f(n+y)|² = ∫₀¹∫₀¹ |ĝ(α)|² |f̂(-β)|² |Ψ̌(α-β)|² dβ dα`. -/
theorem fourier_identity (Sg Sf SΨ U Y : Finset ℤ) (g f Ψ : ℤ → ℂ)
    (hf : ∀ z, z ∉ Sf → f z = 0) (hΨ : ∀ z, z ∉ SΨ → Ψ z = 0)
    (hU : ∀ n ∈ Sg, ∀ k ∈ SΨ, n - k ∈ U) (hY : ∀ n ∈ Sg, ∀ m ∈ Sf, m - n ∈ Y) :
    ∑ u ∈ U, ∑ y ∈ Y, ‖∑ n ∈ Sg, Ψ (n - u) * g n * f (n + y)‖ ^ 2 =
      ∫ α in (0 : ℝ)..1, ∫ β in (0 : ℝ)..1,
        ‖fhat Sg g α‖ ^ 2 * ‖fhat Sf f (-β)‖ ^ 2 * ‖kerhat SΨ Ψ (α - β)‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [← intervalIntegral.integral_ofReal]
  push_cast
  -- common value
  set CΨ : ℤ → ℂ := fun t => ∑ k ∈ SΨ, Ψ k * conj (Ψ (k - t)) with hCΨ
  set Cf : ℤ → ℂ := fun t => ∑ m ∈ Sf, f m * conj (f (m - t)) with hCf
  -- left side
  have hL : ∑ u ∈ U, ∑ y ∈ Y, ((‖∑ n ∈ Sg, Ψ (n - u) * g n * f (n + y)‖ : ℝ) : ℂ) ^ 2 =
      ∑ p ∈ Sg ×ˢ Sg, g p.1 * conj (g p.2) * (CΨ (p.1 - p.2) * Cf (p.1 - p.2)) := by
    simp_rw [ofReal_norm_sq', map_sum, sum_mul_sum]
    rw [sum_product]
    -- move the `n₁, n₂` sums outside
    have e1 : ∀ u ∈ U, ∑ y ∈ Y, ∑ n₁ ∈ Sg, ∑ n₂ ∈ Sg,
        Ψ (n₁ - u) * g n₁ * f (n₁ + y) * conj (Ψ (n₂ - u) * g n₂ * f (n₂ + y)) =
        ∑ n₁ ∈ Sg, ∑ n₂ ∈ Sg, g n₁ * conj (g n₂) *
          ((Ψ (n₁ - u) * conj (Ψ (n₁ - u - (n₁ - n₂)))) *
            ∑ y ∈ Y, f (n₁ + y) * conj (f (n₁ + y - (n₁ - n₂)))) := by
      intro u _
      rw [sum_comm]
      refine sum_congr rfl fun n₁ _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun n₂ _ => ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      have h1 : n₁ - u - (n₁ - n₂) = n₂ - u := by ring
      have h2 : n₁ + y - (n₁ - n₂) = n₂ + y := by ring
      rw [h1, h2, map_mul, map_mul]
      ring
    rw [sum_congr rfl e1, sum_comm]
    refine sum_congr rfl fun n₁ hn₁ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun n₂ _ => ?_
    simp_rw [← mul_sum, ← sum_mul]
    congr 1
    congr 1
    · exact sum_sub_window SΨ U n₁ (fun z => Ψ z * conj (Ψ (z - (n₁ - n₂))))
        (fun z hz => by simp [hΨ z hz]) (fun z hz => hU n₁ hn₁ z hz)
    · exact sum_add_window Sf Y n₁ (fun z => f z * conj (f (z - (n₁ - n₂))))
        (fun z hz => by simp [hf z hz]) (fun z hz => hY n₁ hn₁ z hz)
  rw [hL]
  -- right side: expand the integrand
  have hpt : ∀ α β : ℝ,
      ((‖fhat Sg g α‖ : ℝ) : ℂ) ^ 2 * ((‖fhat Sf f (-β)‖ : ℝ) : ℂ) ^ 2 *
        ((‖kerhat SΨ Ψ (α - β)‖ : ℝ) : ℂ) ^ 2 =
      ∑ i ∈ (Sg ×ˢ Sg) ×ˢ ((Sf ×ˢ Sf) ×ˢ (SΨ ×ˢ SΨ)),
        (g i.1.1 * conj (g i.1.2) * (f i.2.1.1 * conj (f i.2.1.2)) *
          (Ψ i.2.2.1 * conj (Ψ i.2.2.2))) *
        e ((((i.2.2.1 - i.2.2.2) - (i.1.1 - i.1.2) : ℤ) : ℝ) * α +
          (((i.2.1.1 - i.2.1.2) - (i.2.2.1 - i.2.2.2) : ℤ) : ℝ) * β) := by
    intro α β
    have h1 : fhat Sg g α = ∑ n ∈ Sg, g n * e ((n : ℝ) * (-α)) := by
      unfold fhat; simp_rw [mul_neg]
    have h2 : fhat Sf f (-β) = ∑ n ∈ Sf, f n * e ((n : ℝ) * β) := by
      unfold fhat; simp_rw [mul_neg, neg_neg]
    rw [h1, h2, kerhat, normSq_trig, normSq_trig, normSq_trig]
    rw [Finset.sum_product (s := Sg ×ˢ Sg) (t := (Sf ×ˢ Sf) ×ˢ (SΨ ×ˢ SΨ)), sum_mul, sum_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [Finset.sum_product (s := Sf ×ˢ Sf) (t := SΨ ×ˢ SΨ), Finset.mul_sum (Sf ×ˢ Sf), sum_mul]
    refine sum_congr rfl fun q _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun r _ => ?_
    dsimp only
    rw [show ((((r.1 - r.2) - (p.1 - p.2) : ℤ) : ℝ) * α +
        (((q.1 - q.2) - (r.1 - r.2) : ℤ) : ℝ) * β) =
        ((p.1 - p.2 : ℤ) : ℝ) * (-α) + ((q.1 - q.2 : ℤ) : ℝ) * β + ((r.1 - r.2 : ℤ) : ℝ) * (α - β)
        by push_cast; ring, e_add', e_add']
    ring
  simp_rw [hpt]
  rw [integral2_sum]
  rw [Finset.sum_product (s := Sg ×ˢ Sg) (t := (Sf ×ˢ Sf) ×ˢ (SΨ ×ˢ SΨ))]
  refine sum_congr rfl fun p _ => ?_
  rw [Finset.sum_product (s := Sf ×ˢ Sf) (t := SΨ ×ˢ SΨ)]
  dsimp only
  -- factor the `(m₁,m₂)` and `(k₁,k₂)` sums
  have hfac : ∀ q ∈ Sf ×ˢ Sf, ∀ r ∈ SΨ ×ˢ SΨ,
      g p.1 * conj (g p.2) * (f q.1 * conj (f q.2)) * (Ψ r.1 * conj (Ψ r.2)) *
        (dlt ((r.1 - r.2) - (p.1 - p.2)) * dlt ((q.1 - q.2) - (r.1 - r.2))) =
      g p.1 * conj (g p.2) * ((f q.1 * conj (f q.2) * dlt (q.1 - q.2 - (p.1 - p.2))) *
        (Ψ r.1 * conj (Ψ r.2) * dlt (r.1 - r.2 - (p.1 - p.2)))) := by
    intro q _ r _
    have : dlt ((r.1 - r.2) - (p.1 - p.2)) * dlt ((q.1 - q.2) - (r.1 - r.2)) =
        dlt (q.1 - q.2 - (p.1 - p.2)) * dlt (r.1 - r.2 - (p.1 - p.2)) := by
      unfold dlt
      by_cases h : r.1 - r.2 - (p.1 - p.2) = 0
      · have e : q.1 - q.2 - (r.1 - r.2) = 0 ↔ q.1 - q.2 - (p.1 - p.2) = 0 := by omega
        simp only [h, if_true, e]; ring
      · simp only [h, if_false, zero_mul, mul_zero]
    rw [this]; ring
  rw [sum_congr rfl fun q hq => sum_congr rfl fun r hr => hfac q hq r hr]
  simp_rw [← mul_sum, ← sum_mul]
  rw [diag_sum Sf f hf, diag_sum SΨ Ψ hΨ]
  ring

/-! ### The paper's real form -/

theorem conj_fhat_real (S : Finset ℤ) (f : ℤ → ℝ) (β : ℝ) :
    conj (fhat S (fun n => (f n : ℂ)) β) = fhat S (fun n => (f n : ℂ)) (-β) := by
  unfold fhat
  rw [map_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [map_mul, Complex.conj_ofReal, conj_e]
  congr 2; ring

theorem conj_kerhat_real (S : Finset ℤ) (Ψ : ℤ → ℝ) (ξ : ℝ) :
    conj (kerhat S (fun n => (Ψ n : ℂ)) ξ) = kerhat S (fun n => (Ψ n : ℂ)) (-ξ) := by
  unfold kerhat
  rw [map_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [map_mul, Complex.conj_ofReal, conj_e]
  congr 2; ring

/-- **The exact Fourier identity, paper's form** (v3 lines 344–348): for real `f` (vanishing off
`Sf`) and real `Ψ` (vanishing off `SΨ`),
`∑_{u,y} |∑_n Ψ(n-u) g(n) f(n+y)|² = ∬ |ĝ(α)|² |f̂(β)|² |Ψ̌(β-α)|² dβ dα`. -/
theorem fourier_identity_real (Sg Sf SΨ U Y : Finset ℤ) (g : ℤ → ℂ) (f Ψ : ℤ → ℝ)
    (hf : ∀ z, z ∉ Sf → f z = 0) (hΨ : ∀ z, z ∉ SΨ → Ψ z = 0)
    (hU : ∀ n ∈ Sg, ∀ k ∈ SΨ, n - k ∈ U) (hY : ∀ n ∈ Sg, ∀ m ∈ Sf, m - n ∈ Y) :
    ∑ u ∈ U, ∑ y ∈ Y, ‖∑ n ∈ Sg, (Ψ (n - u) : ℂ) * g n * (f (n + y) : ℂ)‖ ^ 2 =
      ∫ α in (0 : ℝ)..1, ∫ β in (0 : ℝ)..1,
        ‖fhat Sg g α‖ ^ 2 * ‖fhat Sf (fun n => (f n : ℂ)) β‖ ^ 2 *
          ‖kerhat SΨ (fun n => (Ψ n : ℂ)) (β - α)‖ ^ 2 := by
  rw [fourier_identity Sg Sf SΨ U Y g (fun n => (f n : ℂ)) (fun n => (Ψ n : ℂ))
    (fun z hz => by simp [hf z hz]) (fun z hz => by simp [hΨ z hz]) hU hY]
  refine intervalIntegral.integral_congr fun α _ =>
    intervalIntegral.integral_congr fun β _ => ?_
  rw [← conj_fhat_real, Complex.norm_conj, show α - β = -(β - α) by ring, ← conj_kerhat_real,
    Complex.norm_conj]

theorem sq_eq_norm_sq_of_eq (r : ℝ) (z : ℂ) (h : z = r) : r ^ 2 = ‖z‖ ^ 2 := by
  rw [h, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- `Ψ(k) = ψ(k/N')/N'`. -/
noncomputable def Ψr (N' : ℝ) (ψ : ℝ → ℝ) (k : ℤ) : ℝ := ψ (k / N') / N'

/-- `K_{N'}(ξ) = |(N')^{-1} ∑_m ψ(m/N') e(mξ)|²` (v3 line 349); `SΨ` is a finite set off which
`m ↦ ψ(m/N')` vanishes. -/
noncomputable def KN (SΨ : Finset ℤ) (ψ : ℝ → ℝ) (N' : ℝ) (ξ : ℝ) : ℝ :=
  ‖(1 / (N' : ℂ)) * ∑ m ∈ SΨ, (ψ (m / N') : ℂ) * e ((m : ℝ) * ξ)‖ ^ 2

/-- The left side of `eq:parseval-bound` (v3 line 331), with the `y`-sum over a finite set `Y`
and the `u ∈ ℤ` sum over a finite set `U` (terms outside `U` vanish under `hU`). -/
noncomputable def parsevalLHS (S U Y : Finset ℤ) (f : ℤ → ℝ) (ψ : ℝ → ℝ) (N' : ℝ) (q : ℕ)
    [NeZero q] (X' : ℝ) : ℝ :=
  (1 / X' ^ 2) * ∑ y ∈ Y, ∑ u ∈ U, (1 / (q : ℝ)) * ∑ v : ZMod q,
    ((q : ℝ) / N' * ∑ n ∈ S.filter (fun n : ℤ => (n : ZMod q) = v),
      ψ ((n - u) / N') * f n * f (n + y)) ^ 2

theorem parsevalLHS_nonneg_terms (S U : Finset ℤ) (f : ℤ → ℝ) (ψ : ℝ → ℝ) (N' : ℝ) (q : ℕ)
    [NeZero q] (y : ℤ) :
    0 ≤ ∑ u ∈ U, (1 / (q : ℝ)) * ∑ v : ZMod q,
      ((q : ℝ) / N' * ∑ n ∈ S.filter (fun n : ℤ => (n : ZMod q) = v),
        ψ ((n - u) / N') * f n * f (n + y)) ^ 2 := by
  positivity

/-- **Lines 339–349 assembled** (`lem:parseval-collapse`, first two displays). For real `f`
vanishing off the finite set `S`, real `ψ` with `ψ(m/N') = 0` for `m ∉ SΨ`, `q ≥ 1`, any real
`X'`, `N'`, any finite `U ⊇ S - SΨ` and any finite `Y ⊇ S - S`:
`(X')^{-2} ∑_{y∈Y}∑_{u∈U} q^{-1} ∑_{v mod q} |(q/N') ∑_{n≡v} ψ((n-u)/N') f(n) f(n+y)|²
  = ∑_{a=0}^{q-1} (X')^{-2} ∬_{[0,1]²} |f̂(α - a/q)|² |f̂(β)|² K_{N'}(β - α) dβ dα`. -/
theorem parseval_collapse_identity (S SΨ U Y : Finset ℤ) (f : ℤ → ℝ)
    (hf : ∀ z, z ∉ S → f z = 0) (ψ : ℝ → ℝ) (N' : ℝ) (hψ : ∀ m : ℤ, m ∉ SΨ → ψ (m / N') = 0)
    (q : ℕ) [NeZero q] (X' : ℝ)
    (hU : ∀ n ∈ S, ∀ k ∈ SΨ, n - k ∈ U) (hY : ∀ n ∈ S, ∀ m ∈ S, m - n ∈ Y) :
    parsevalLHS S U Y f ψ N' q X' =
      ∑ a ∈ range q, (1 / X' ^ 2) * ∫ α in (0 : ℝ)..1, ∫ β in (0 : ℝ)..1,
        ‖fhat S (fun n => (f n : ℂ)) (α - a / q)‖ ^ 2 * ‖fhat S (fun n => (f n : ℂ)) β‖ ^ 2 *
          KN SΨ ψ N' (β - α) := by
  unfold parsevalLHS
  rw [← mul_sum]
  refine congrArg (fun z => (1 / X' ^ 2) * z) ?_
  -- Step 1: Parseval in `v`, for each `(y,u)`.
  have step1 : ∀ y u : ℤ, (1 / (q : ℝ)) * ∑ v : ZMod q,
      ((q : ℝ) / N' * ∑ n ∈ S.filter (fun n : ℤ => (n : ZMod q) = v),
        ψ ((n - u) / N') * f n * f (n + y)) ^ 2 =
      ∑ a ∈ range q, ‖∑ n ∈ S, ((Ψr N' ψ (n - u) : ℝ) : ℂ) *
        ((f n : ℂ) * e ((a : ℝ) * n / q)) * (f (n + y) : ℂ)‖ ^ 2 := by
    intro y u
    have := parseval_residue q S
      (fun n => ((ψ ((n - u) / N') * f n * f (n + y) / N' : ℝ) : ℂ))
    convert this using 2
    · refine sum_congr rfl fun v _ => ?_
      apply sq_eq_norm_sq_of_eq
      push_cast
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun n _ => ?_
      ring
    · refine congrArg (fun z : ℂ => ‖z‖ ^ 2) (sum_congr rfl fun n _ => ?_)
      simp only [Ψr]; push_cast; ring
  simp_rw [step1]
  rw [Finset.sum_comm (s := Y) (t := U)]
  simp_rw [Finset.sum_comm (s := Y) (t := range q)]
  rw [Finset.sum_comm (s := U) (t := range q)]
  refine sum_congr rfl fun a _ => ?_
  rw [fourier_identity_real S S SΨ U Y (fun n => (f n : ℂ) * e ((a : ℝ) * n / q)) f (Ψr N' ψ)
    hf (fun z hz => by simp [Ψr, hψ z hz]) hU hY]
  refine intervalIntegral.integral_congr fun α _ =>
    intervalIntegral.integral_congr fun β _ => ?_
  have hA : fhat S (fun n => (f n : ℂ) * e ((a : ℝ) * n / q)) α =
      fhat S (fun n => (f n : ℂ)) (α - a / q) := by
    unfold fhat
    refine sum_congr rfl fun n _ => ?_
    rw [mul_assoc, ← e_add']
    congr 2; ring
  have hK : ‖kerhat SΨ (fun n => (Ψr N' ψ n : ℂ)) (β - α)‖ ^ 2 = KN SΨ ψ N' (β - α) := by
    unfold KN kerhat Ψr
    refine congrArg (fun z : ℂ => ‖z‖ ^ 2) ?_
    rw [mul_sum]
    refine sum_congr rfl fun m _ => ?_
    push_cast; ring
  rw [hA, hK]

/-- **`≤` form for an arbitrary finite `y`-range** (e.g. `Y' = {|y| < X'}` as on the left of
`eq:parseval-bound`, v3 line 331): the left side is at most the Fourier expression of line 346. -/
theorem parseval_collapse_le (S SΨ U Y' : Finset ℤ) (f : ℤ → ℝ)
    (hf : ∀ z, z ∉ S → f z = 0) (ψ : ℝ → ℝ) (N' : ℝ) (hψ : ∀ m : ℤ, m ∉ SΨ → ψ (m / N') = 0)
    (q : ℕ) [NeZero q] (X' : ℝ) (hU : ∀ n ∈ S, ∀ k ∈ SΨ, n - k ∈ U) :
    parsevalLHS S U Y' f ψ N' q X' ≤
      ∑ a ∈ range q, (1 / X' ^ 2) * ∫ α in (0 : ℝ)..1, ∫ β in (0 : ℝ)..1,
        ‖fhat S (fun n => (f n : ℂ)) (α - a / q)‖ ^ 2 * ‖fhat S (fun n => (f n : ℂ)) β‖ ^ 2 *
          KN SΨ ψ N' (β - α) := by
  set Y := Y' ∪ (S ×ˢ S).image (fun p => p.2 - p.1) with hYdef
  have hY : ∀ n ∈ S, ∀ m ∈ S, m - n ∈ Y := fun n hn m hm =>
    mem_union_right _ (mem_image.2 ⟨(n, m), mem_product.2 ⟨hn, hm⟩, rfl⟩)
  rw [← parseval_collapse_identity S SΨ U Y f hf ψ N' hψ q X' hU hY]
  unfold parsevalLHS
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact sum_le_sum_of_subset_of_nonneg subset_union_left fun y _ _ =>
    parsevalLHS_nonneg_terms S U f ψ N' q y

end H4P.HL

#print axioms H4P.HL.parseval_residue
#print axioms H4P.HL.fourier_identity
#print axioms H4P.HL.fourier_identity_real
#print axioms H4P.HL.parseval_collapse_identity
#print axioms H4P.HL.parseval_collapse_le
