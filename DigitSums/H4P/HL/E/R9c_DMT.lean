import Mathlib

/-!
# Node R9 (Duet E seat r9c): a finite dense model theorem

Paper: H4 v7.3 (`duetE-work/T2/h4v73.tex`), `lem:transfer-T1`, Step 3 (l.343), which runs
[TZ18, Section 3] and in particular uses the dense model theorem [TZ18, Theorem 3.5] (= request I2
of `R9_Requested.lean`, a citation of Reingold–Trevisan–Tulsiani–Vadhan 2008 / Gowers 2010).

This file proves a quantitative finite dense model theorem from scratch (no Input), by the
Hahn–Banach argument of Gowers [*Decompositions, approximate structure, transference, and the
Hahn–Banach theorem*, Bull. LMS 42 (2010), §4] with a Weierstrass polynomial for `t ↦ max(t,0)`:

* `ex g` — the average `E_{x∈X} g(x)` over a finite type.
* `exists_sep` — finite-dimensional separation: if no `f'` with `0 ≤ f' ≤ ρ` fools the finite
  family `(φ_i)` to accuracy `ε`, a combination `∑ c_i φ_i` beats every such `f'` by `ε ∑ |c_i|`.
* `dmt` — **the dense model theorem** (finite family, reference weight `0 ≤ ρ ≤ 1`): for every
  `ε > 0` there are `K, η > 0` (depending on `ε` only) such that if `ν - ρ` has
  `|E (ν - ρ) φ_{i_1} ⋯ φ_{i_k}| ≤ η` for all `k ≤ K` and all indices, then every `0 ≤ f ≤ ν` has a
  model `0 ≤ f' ≤ ρ` with `|E (f - f') φ_i| ≤ ε` for all `i`.
* `dmt_set` — the same for an arbitrary (possibly infinite) set `Φ` of `[-1,1]`-valued functions
  (reduction to a finite `δ`-net of `Φ`).
-/

open Finset

namespace H4P.HL.E.R9c

universe u v

section Ex

variable {X : Type u} [Fintype X]

/-- `E_{x ∈ X} g(x)` (`0` if `X` is empty). -/
noncomputable def ex (g : X → ℝ) : ℝ := (Fintype.card X : ℝ)⁻¹ * ∑ x, g x

theorem ex_add (g h : X → ℝ) : ex (fun x => g x + h x) = ex g + ex h := by
  unfold ex; rw [sum_add_distrib, mul_add]

theorem ex_sub (g h : X → ℝ) : ex (fun x => g x - h x) = ex g - ex h := by
  unfold ex; rw [sum_sub_distrib, mul_sub]

theorem ex_const_mul (a : ℝ) (g : X → ℝ) : ex (fun x => a * g x) = a * ex g := by
  unfold ex; rw [← mul_sum]; ring

theorem ex_mul_const (a : ℝ) (g : X → ℝ) : ex (fun x => g x * a) = ex g * a := by
  unfold ex; rw [← sum_mul]; ring

theorem ex_sum {κ : Type v} (s : Finset κ) (g : κ → X → ℝ) :
    ex (fun x => ∑ k ∈ s, g k x) = ∑ k ∈ s, ex (g k) := by
  unfold ex; rw [sum_comm, mul_sum]

theorem ex_mono {g h : X → ℝ} (hgh : ∀ x, g x ≤ h x) : ex g ≤ ex h := by
  unfold ex
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => hgh x) (by positivity)

theorem abs_ex_le (g : X → ℝ) : |ex g| ≤ ex (fun x => |g x|) := by
  unfold ex
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Fintype.card X : ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)

theorem ex_const [Nonempty X] (a : ℝ) : ex (fun _ : X => a) = a := by
  unfold ex
  rw [sum_const, card_univ, nsmul_eq_mul]
  have : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem ex_nonneg {g : X → ℝ} (hg : ∀ x, 0 ≤ g x) : 0 ≤ ex g := by
  unfold ex; exact mul_nonneg (by positivity) (sum_nonneg fun x _ => hg x)

theorem ex_congr {g h : X → ℝ} (hgh : ∀ x, g x = h x) : ex g = ex h := by
  rw [show g = h from funext hgh]

end Ex

/-! ## Separation -/

section Sep

variable {X : Type u} [Fintype X] {ι : Type v} [Fintype ι]

/-- The box `{f' : 0 ≤ f' ≤ ρ}`. -/
def boxR (ρ : X → ℝ) : Set (X → ℝ) := {f' | ∀ x, 0 ≤ f' x ∧ f' x ≤ ρ x}

/-- The test vector `(E (f - f') φ_i)_i`. -/
noncomputable def tvec (φ : ι → X → ℝ) (f f' : X → ℝ) : ι → ℝ :=
  fun i => ex (fun x => (f x - f' x) * φ i x)

theorem tvec_comb (φ : ι → X → ℝ) (f f1 f2 : X → ℝ) (a b : ℝ) (hab : a + b = 1) :
    tvec φ f (a • f1 + b • f2) = a • tvec φ f f1 + b • tvec φ f f2 := by
  funext i
  simp only [tvec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← ex_const_mul, ← ex_const_mul, ← ex_add]
  refine ex_congr fun x => ?_
  linear_combination (-(f x * φ i x)) * hab

theorem continuous_tvec (φ : ι → X → ℝ) (f : X → ℝ) : Continuous (tvec φ f) := by
  refine continuous_pi fun i => ?_
  simp only [tvec, ex]
  refine continuous_const.mul (continuous_finsetSum _ fun x _ => ?_)
  exact (continuous_const.sub (continuous_apply x)).mul continuous_const

theorem isCompact_boxR (ρ : X → ℝ) : IsCompact (boxR ρ) := by
  have : boxR ρ = Set.Icc 0 ρ := by
    ext f'; simp [boxR, Pi.le_def, forall_and]
  rw [this]
  exact isCompact_Icc

/-- **Separation.** If no `f'` with `0 ≤ f' ≤ ρ` has `|E (f - f') φ_i| ≤ ε` for all `i`, there are
coefficients `c` with `∑ |c_i| > 0` and `∑_i c_i E (f - f') φ_i > ε ∑_i |c_i|` for every such `f'`. -/
theorem exists_sep (φ : ι → X → ℝ) (f ρ : X → ℝ) (hρ : ∀ x, 0 ≤ ρ x) (ε : ℝ) (hεnn : 0 ≤ ε)
    (hno : ¬ ∃ f' : X → ℝ, (∀ x, 0 ≤ f' x ∧ f' x ≤ ρ x) ∧
      ∀ i, |ex (fun x => (f x - f' x) * φ i x)| ≤ ε) :
    ∃ c : ι → ℝ, 0 < ∑ i, |c i| ∧ ∀ f' : X → ℝ, (∀ x, 0 ≤ f' x ∧ f' x ≤ ρ x) →
      ε * ∑ i, |c i| < ∑ i, c i * ex (fun x => (f x - f' x) * φ i x) := by
  classical
  set s : Set (ι → ℝ) := tvec φ f '' boxR ρ with hs
  set t : Set (ι → ℝ) := {w | ∀ i, |w i| ≤ ε} with ht
  have hs1 : Convex ℝ s := by
    rintro _ ⟨f1, hf1, rfl⟩ _ ⟨f2, hf2, rfl⟩ a b ha hb hab
    refine ⟨a • f1 + b • f2, fun x => ?_, tvec_comb φ f f1 f2 a b hab⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    obtain ⟨h1, h1'⟩ := hf1 x
    obtain ⟨h2, h2'⟩ := hf2 x
    constructor
    · positivity
    · calc a * f1 x + b * f2 x ≤ a * ρ x + b * ρ x := by gcongr
        _ = ρ x := by rw [← add_mul, hab, one_mul]
  have hs2 : IsCompact s := (isCompact_boxR ρ).image (continuous_tvec φ f)
  have ht1 : Convex ℝ t := by
    intro w hw w' hw' a b ha hb hab i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |a * w i + b * w' i| ≤ |a * w i| + |b * w' i| := abs_add_le _ _
      _ = a * |w i| + b * |w' i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * ε + b * ε := by gcongr; exacts [hw i, hw' i]
      _ = ε := by rw [← add_mul, hab, one_mul]
  have ht2 : IsClosed t := by
    have : t = ⋂ i, {w : ι → ℝ | |w i| ≤ ε} := by ext w; simp [ht]
    rw [this]
    exact isClosed_iInter fun i => isClosed_le (continuous_abs.comp (continuous_apply i))
      continuous_const
  have hdisj : Disjoint s t := by
    rw [Set.disjoint_left]
    rintro _ ⟨f', hf', rfl⟩ hw
    exact hno ⟨f', hf', fun i => hw i⟩
  obtain ⟨ℓ, u, w, hsu, huw, hwt⟩ := geometric_hahn_banach_compact_closed hs1 hs2 ht1 ht2 hdisj
  set c : ι → ℝ := fun i => -ℓ (Pi.single i 1) with hc
  have hℓ : ∀ z : ι → ℝ, ℓ z = -∑ i, c i * z i := by
    intro z
    conv_lhs => rw [← Finset.univ_sum_single z]
    rw [map_sum]
    simp only [hc, neg_mul, neg_neg, sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [show Pi.single i (z i) = z i • (Pi.single i (1 : ℝ) : ι → ℝ) by
      rw [← Pi.single_smul']; simp, map_smul, smul_eq_mul, mul_comm]
  -- the extreme point of the cube
  set b0 : ι → ℝ := fun i => ε * SignType.sign (c i) with hb0
  have hb0t : b0 ∈ t := by
    intro i
    simp only [hb0]
    rw [abs_mul, abs_of_nonneg hεnn]
    rcases lt_trichotomy (c i) 0 with h | h | h
    · simp [h]
    · simp [h, hεnn]
    · simp [h]
  have hℓb0 : ℓ b0 = -(ε * ∑ i, |c i|) := by
    rw [hℓ, mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp only [hb0]
    rcases lt_trichotomy (c i) 0 with h | h | h
    · simp [h, abs_of_neg h]; ring
    · simp [h]
    · simp [h, abs_of_pos h]; ring
  have key : ∀ f' : X → ℝ, (∀ x, 0 ≤ f' x ∧ f' x ≤ ρ x) →
      ε * ∑ i, |c i| < ∑ i, c i * ex (fun x => (f x - f' x) * φ i x) := by
    intro f' hf'
    have h1 := hsu (tvec φ f f') ⟨f', hf', rfl⟩
    have h2 := hwt b0 hb0t
    rw [hℓ] at h1
    rw [hℓb0] at h2
    simp only [tvec] at h1
    linarith
  refine ⟨c, ?_, key⟩
  by_contra hZ
  push Not at hZ
  have hZ0 : ∑ i, |c i| = 0 := le_antisymm hZ (sum_nonneg fun i _ => abs_nonneg _)
  have hc0 : ∀ i, c i = 0 := by
    intro i
    have := (sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (c i))).mp hZ0 i (mem_univ _)
    exact abs_eq_zero.mp this
  have := key (fun _ => 0) (fun x => ⟨le_refl _, hρ x⟩)
  simp [hc0] at this

end Sep

/-! ## The dense model theorem -/

section DMT

theorem ex_le_of_le {X : Type u} [Fintype X] {g : X → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hg : ∀ x, g x ≤ a) : ex g ≤ a := by
  unfold ex
  rcases Nat.eq_zero_or_pos (Fintype.card X) with h | h
  · rw [h]; simp [ha]
  · have hc : (0 : ℝ) < Fintype.card X := by exact_mod_cast h
    calc (Fintype.card X : ℝ)⁻¹ * ∑ x, g x ≤ (Fintype.card X : ℝ)⁻¹ * ∑ _x : X, a :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => hg x) (by positivity)
      _ = a := by rw [sum_const, card_univ, nsmul_eq_mul]; field_simp

/-- `max(t,0)` is uniformly approximated on `[-1,1]` by polynomials (Weierstrass). -/
theorem exists_poly_pos (δ : ℝ) (hδ : 0 < δ) :
    ∃ p : Polynomial ℝ, ∀ t ∈ Set.Icc (-1 : ℝ) 1, |p.eval t - max t 0| < δ :=
  exists_polynomial_near_of_continuousOn (-1) 1 (fun t => max t 0)
    (continuous_id.max continuous_const).continuousOn δ hδ

/-- `(∑_i a_i)^j = ∑_{c : Fin j → ι} ∏_l a_{c(l)}`. -/
theorem sum_pow_eq {ι : Type v} [Fintype ι] (a : ι → ℝ) (j : ℕ) :
    (∑ i, a i) ^ j = ∑ c : Fin j → ι, ∏ l, a (c l) := by
  classical
  have h1 : (∑ i, a i) ^ j = ∏ _l : Fin j, ∑ i, a i := (Fin.prod_const j _).symm
  rw [h1, Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- The correlation of `w` with the `j`-th power of a normalised combination `∑ c_i φ_i / ∑|c_i|`
is bounded by the worst correlation of `w` with a product of `j` of the `φ_i`. -/
theorem abs_ex_mul_pow_le {X : Type u} [Fintype X] {ι : Type v} [Fintype ι] (φ : ι → X → ℝ)
    (c : ι → ℝ) (w : X → ℝ) (j : ℕ) (η : ℝ) (hZ : 0 < ∑ i, |c i|)
    (h : ∀ c' : Fin j → ι, |ex (fun x => w x * ∏ l, φ (c' l) x)| ≤ η) :
    |ex (fun x => w x * ((∑ i, c i * φ i x) / ∑ i, |c i|) ^ j)| ≤ η := by
  set Z := ∑ i, |c i| with hZdef
  have hexp : ∀ x, w x * ((∑ i, c i * φ i x) / Z) ^ j =
      ∑ c' : Fin j → ι, ((Z ^ j)⁻¹ * ∏ l, c (c' l)) * (w x * ∏ l, φ (c' l) x) := by
    intro x
    rw [div_pow, sum_pow_eq, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    refine sum_congr rfl fun c' _ => ?_
    rw [prod_mul_distrib]; ring
  rw [ex_congr hexp, ex_sum]
  simp_rw [ex_const_mul]
  have hZj : 0 < Z ^ j := pow_pos hZ j
  calc |∑ c' : Fin j → ι, ((Z ^ j)⁻¹ * ∏ l, c (c' l)) * ex (fun x => w x * ∏ l, φ (c' l) x)|
      ≤ ∑ c' : Fin j → ι,
          |((Z ^ j)⁻¹ * ∏ l, c (c' l)) * ex (fun x => w x * ∏ l, φ (c' l) x)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ c' : Fin j → ι, (Z ^ j)⁻¹ * ((∏ l, |c (c' l)|) * η) := by
        refine sum_le_sum fun c' _ => ?_
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hZj), abs_prod, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h c')
          (prod_nonneg fun _ _ => abs_nonneg _)) (by positivity)
    _ = (Z ^ j)⁻¹ * (Z ^ j) * η := by
        rw [← Finset.mul_sum, ← Finset.sum_mul, hZdef, sum_pow_eq]; ring
    _ = η := by field_simp

/-- **Finite dense model theorem.** For every `ε > 0` there are `K ∈ ℕ` and `η > 0` such that:
for every finite `X`, every finite family `φ_i : X → [-1,1]`, every reference weight
`0 ≤ ρ ≤ 1` and every `ν` with `|E (ν - ρ) φ_{i_1} ⋯ φ_{i_k}| ≤ η` for all `k ≤ K` and all
`i_1, …, i_k`, each `0 ≤ f ≤ ν` has a model `0 ≤ f' ≤ ρ` with `|E (f - f') φ_i| ≤ ε` for all `i`.
(Gowers 2010, Thm 4.8 / RTTV 2008, Thm 1.1, in finite quantitative form; `K, η` depend only on
`ε`.) -/
theorem dmt (ε : ℝ) (hε : 0 < ε) : ∃ K : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ (X : Type u) [Fintype X] (ι : Type v) [Fintype ι] (φ : ι → X → ℝ) (ν ρ f : X → ℝ),
      (∀ i x, |φ i x| ≤ 1) → (∀ x, 0 ≤ ρ x ∧ ρ x ≤ 1) → (∀ x, 0 ≤ f x ∧ f x ≤ ν x) →
      (∀ k ≤ K, ∀ c : Fin k → ι, |ex (fun x => (ν x - ρ x) * ∏ l, φ (c l) x)| ≤ η) →
      ∃ f' : X → ℝ, (∀ x, 0 ≤ f' x ∧ f' x ≤ ρ x) ∧
        ∀ i, |ex (fun x => (f x - f' x) * φ i x)| ≤ ε := by
  obtain ⟨p, hp⟩ := exists_poly_pos (ε / 8) (by positivity)
  set B := ∑ j ∈ range (p.natDegree + 1), |p.coeff j| with hBdef
  have hB : 0 ≤ B := sum_nonneg fun j _ => abs_nonneg _
  have hη0 : 0 < min 1 (ε / (4 * (B + 1))) := lt_min one_pos (by positivity)
  refine ⟨p.natDegree, min 1 (ε / (4 * (B + 1))), hη0, ?_⟩
  intro X _ ι _ φ ν ρ f hφ hρ hf hcorr
  set η := min 1 (ε / (4 * (B + 1))) with hηdef
  by_contra hno
  obtain ⟨c, hZ, hc⟩ := exists_sep φ f ρ (fun x => (hρ x).1) ε hε.le hno
  set Z := ∑ i, |c i| with hZdef
  set ψ : X → ℝ := fun x => (∑ i, c i * φ i x) / Z with hψdef
  have hψ : ∀ x, ψ x ∈ Set.Icc (-1 : ℝ) 1 := by
    intro x
    have h1 : |∑ i, c i * φ i x| ≤ Z := by
      calc |∑ i, c i * φ i x| ≤ ∑ i, |c i * φ i x| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, |c i| := by
          refine sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hφ i x)
    have h2 : |ψ x| ≤ 1 := by
      simp only [hψdef]
      rw [abs_div, abs_of_pos hZ, div_le_one hZ]; exact h1
    exact ⟨(abs_le.mp h2).1, (abs_le.mp h2).2⟩
  have hlin : ∀ f' : X → ℝ, ∑ i, c i * ex (fun x => (f x - f' x) * φ i x) =
      Z * ex (fun x => (f x - f' x) * ψ x) := by
    intro f'
    simp_rw [← ex_const_mul]
    rw [← ex_sum]
    refine ex_congr fun x => ?_
    simp only [hψdef]
    have hZne : Z ≠ 0 := hZ.ne'
    rw [show Z * ((f x - f' x) * ((∑ i, c i * φ i x) / Z)) =
        (f x - f' x) * ∑ i, c i * φ i x by field_simp, Finset.mul_sum]
    exact sum_congr rfl fun i _ => by ring
  set f' : X → ℝ := fun x => if 0 < ψ x then ρ x else 0 with hf'def
  have hf'box : ∀ x, 0 ≤ f' x ∧ f' x ≤ ρ x := by
    intro x
    simp only [hf'def]
    split_ifs
    · exact ⟨(hρ x).1, le_refl _⟩
    · exact ⟨le_refl _, (hρ x).1⟩
  have h1 : ε < ex (fun x => (f x - f' x) * ψ x) := by
    have := hc f' hf'box
    rw [hlin] at this
    by_contra hle
    push Not at hle
    nlinarith
  have hν0 : ∀ x, 0 ≤ ν x := fun x => (hf x).1.trans (hf x).2
  have h2 : ex (fun x => (f x - f' x) * ψ x) ≤ ex (fun x => (ν x - ρ x) * max (ψ x) 0) := by
    refine ex_mono fun x => ?_
    simp only [hf'def]
    split_ifs with hpos
    · rw [max_eq_left hpos.le]
      exact mul_le_mul_of_nonneg_right (by linarith [(hf x).2]) hpos.le
    · push Not at hpos
      rw [max_eq_right hpos, mul_zero, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (hf x).1 hpos
  -- mass bound
  have hk0 : |ex (fun x => ν x - ρ x)| ≤ η := by
    have := hcorr 0 (Nat.zero_le _) Fin.elim0
    simpa using this
  have hη1 : η ≤ 1 := min_le_left _ _
  have hexρ : ex ρ ≤ 1 := ex_le_of_le zero_le_one fun x => (hρ x).2
  have hexρ0 : 0 ≤ ex ρ := ex_nonneg fun x => (hρ x).1
  have hexν : ex ν ≤ 2 := by
    have := (abs_le.mp hk0).2
    rw [ex_sub] at this
    linarith
  -- approximation error
  have h3 : |ex (fun x => (ν x - ρ x) * max (ψ x) 0) -
      ex (fun x => (ν x - ρ x) * p.eval (ψ x))| ≤ 3 * (ε / 8) := by
    rw [← ex_sub]
    calc |ex (fun x => (ν x - ρ x) * max (ψ x) 0 - (ν x - ρ x) * p.eval (ψ x))|
        ≤ ex (fun x => |(ν x - ρ x) * max (ψ x) 0 - (ν x - ρ x) * p.eval (ψ x)|) := abs_ex_le _
      _ ≤ ex (fun x => (ν x + ρ x) * (ε / 8)) := by
          refine ex_mono fun x => ?_
          rw [← mul_sub, abs_mul]
          have hνρ : |ν x - ρ x| ≤ ν x + ρ x := by
            rw [abs_le]; constructor <;> linarith [hν0 x, (hρ x).1]
          have hap : |max (ψ x) 0 - p.eval (ψ x)| ≤ ε / 8 := by
            rw [abs_sub_comm]; exact (hp _ (hψ x)).le
          exact mul_le_mul hνρ hap (abs_nonneg _) (by linarith [hν0 x, (hρ x).1])
      _ = (ex ν + ex ρ) * (ε / 8) := by rw [ex_mul_const, ex_add]
      _ ≤ 3 * (ε / 8) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
  -- the polynomial part
  have h4 : |ex (fun x => (ν x - ρ x) * p.eval (ψ x))| ≤ B * η := by
    have hev : ∀ x, (ν x - ρ x) * p.eval (ψ x) =
        ∑ j ∈ range (p.natDegree + 1), p.coeff j * ((ν x - ρ x) * ψ x ^ j) := by
      intro x
      rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
      refine sum_congr rfl fun j _ => ?_
      ring
    rw [ex_congr hev, ex_sum]
    simp_rw [ex_const_mul]
    calc |∑ j ∈ range (p.natDegree + 1), p.coeff j * ex (fun x => (ν x - ρ x) * ψ x ^ j)|
        ≤ ∑ j ∈ range (p.natDegree + 1), |p.coeff j * ex (fun x => (ν x - ρ x) * ψ x ^ j)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ range (p.natDegree + 1), |p.coeff j| * η := by
          refine sum_le_sum fun j hj => ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hjK : j ≤ p.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hj)
          exact abs_ex_mul_pow_le φ c (fun x => ν x - ρ x) j η hZ (hcorr j hjK)
      _ = B * η := by rw [← Finset.sum_mul]
  have hBη : B * η ≤ ε / 4 := by
    calc B * η ≤ (B + 1) * (ε / (4 * (B + 1))) :=
          mul_le_mul (by linarith) (min_le_right _ _) hη0.le (by linarith)
      _ = ε / 4 := by field_simp
  have h5 := (abs_le.mp h3).2
  have h6 := (abs_le.mp h4).2
  linarith

/-- **Dense model theorem for an arbitrary set `Φ` of `[-1,1]`-valued test functions** on a finite
type (reduction of `dmt` to a finite `δ`-net of `Φ`). -/
theorem dmt_set (ε : ℝ) (hε : 0 < ε) : ∃ K : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ (X : Type u) [Fintype X] (Φ : Set (X → ℝ)) (ν ρ f : X → ℝ),
      (∀ φ ∈ Φ, ∀ x, |φ x| ≤ 1) → (∀ x, 0 ≤ ρ x ∧ ρ x ≤ 1) → (∀ x, 0 ≤ f x ∧ f x ≤ ν x) →
      (∀ k ≤ K, ∀ c : Fin k → X → ℝ, (∀ l, c l ∈ Φ) →
        |ex (fun x => (ν x - ρ x) * ∏ l, c l x)| ≤ η) →
      ∃ f' : X → ℝ, (∀ x, 0 ≤ f' x ∧ f' x ≤ ρ x) ∧
        ∀ φ ∈ Φ, |ex (fun x => (f x - f' x) * φ x)| ≤ ε := by
  obtain ⟨K, η, hη, H⟩ := dmt.{u, u} (ε / 2) (by positivity)
  refine ⟨K, min η 1, lt_min hη one_pos, ?_⟩
  intro X _ Φ ν ρ f hΦ hρ hf hcorr
  have hTB : TotallyBounded Φ := by
    refine (isCompact_closedBall (0 : X → ℝ) 1).totallyBounded.subset fun φ hφ => ?_
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro x; rw [Real.norm_eq_abs]; exact hΦ φ hφ x
  obtain ⟨t, htΦ, htfin, hcov⟩ := Metric.finite_approx_of_totallyBounded hTB (ε / 6)
    (by positivity)
  have : Fintype t := htfin.fintype
  obtain ⟨f', hf'box, hf'⟩ := H X t (fun i => i.1) ν ρ f (fun i x => hΦ i.1 (htΦ i.2) x) hρ hf
    (fun k hk c => (hcorr k hk (fun l => (c l).1) (fun l => htΦ (c l).2)).trans
      (min_le_left _ _))
  refine ⟨f', hf'box, fun φ hφ => ?_⟩
  obtain ⟨y, hyt, hy⟩ := Set.mem_iUnion₂.mp (hcov hφ)
  rw [Metric.mem_ball] at hy
  have hpt : ∀ x, |φ x - y x| ≤ ε / 6 := by
    intro x
    have := dist_le_pi_dist φ y x
    rw [Real.dist_eq] at this
    linarith
  have hν0 : ∀ x, 0 ≤ ν x := fun x => (hf x).1.trans (hf x).2
  have hk0 : |ex (fun x => ν x - ρ x)| ≤ 1 := by
    have := (hcorr 0 (Nat.zero_le _) Fin.elim0 (fun l => l.elim0)).trans (min_le_right _ _)
    simpa using this
  have hexρ : ex ρ ≤ 1 := ex_le_of_le zero_le_one fun x => (hρ x).2
  have hexν : ex ν ≤ 2 := by
    have := (abs_le.mp hk0).2
    rw [ex_sub] at this
    linarith
  have hsplit : ex (fun x => (f x - f' x) * φ x) =
      ex (fun x => (f x - f' x) * y x) + ex (fun x => (f x - f' x) * (φ x - y x)) := by
    rw [← ex_add]; exact ex_congr fun x => by ring
  have hy' := hf' ⟨y, hyt⟩
  have herr : |ex (fun x => (f x - f' x) * (φ x - y x))| ≤ ε / 2 := by
    calc |ex (fun x => (f x - f' x) * (φ x - y x))|
        ≤ ex (fun x => |(f x - f' x) * (φ x - y x)|) := abs_ex_le _
      _ ≤ ex (fun x => (ν x + ρ x) * (ε / 6)) := by
          refine ex_mono fun x => ?_
          rw [abs_mul]
          have h1 : |f x - f' x| ≤ ν x + ρ x := by
            rw [abs_le]; constructor <;> linarith [(hf x).1, (hf x).2, (hf'box x).1, (hf'box x).2]
          exact mul_le_mul h1 (hpt x) (abs_nonneg _) (by linarith [hν0 x, (hρ x).1])
      _ = (ex ν + ex ρ) * (ε / 6) := by rw [ex_mul_const, ex_add]
      _ ≤ ε / 2 := by nlinarith
  rw [hsplit]
  calc |ex (fun x => (f x - f' x) * y x) + ex (fun x => (f x - f' x) * (φ x - y x))|
      ≤ |ex (fun x => (f x - f' x) * y x)| + |ex (fun x => (f x - f' x) * (φ x - y x))| :=
        abs_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hy' herr
    _ = ε := by ring

end DMT

end H4P.HL.E.R9c
