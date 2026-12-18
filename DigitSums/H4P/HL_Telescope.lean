import DigitSums.H4P.SpecHL

/-!
# HL_Telescope — blueprint node T3 (telescoping identity + Minkowski in `L²(h ≤ H)`)

Paper: `notes/duet/inputs-h4-paper/H4-reframed-v3-r10362.tex` (v3), Section 3
(`sec:telescoping`), lines 255–279: the intermediate counts `T_{d,k}(X;h)` (lines 257–262), the
truncated singular series `𝔖_{d,W}` (lines 265–269), and the sentence of lines 275–279:
"By the triangle inequality in `L²(h ≤ H)`, it suffices to prove that for every fixed
`k ∈ {2,…,d}`, `eq:telescope-goal`".

What is proved here (PROVED, complete proofs):
* `Tdk_top` : `T_{d,d}(X;h) = T_d(X;h)/X` (the top count is the count of `momentHL`).
* `telescope` : `T_{d,d} - T_{d,1} = ∑_{k=2}^{d} (T_{d,k} - T_{d,k-1})` (exact identity, `d ≥ 1`).
* `minkowski_telescope` : the triangle inequality in `L²(h ≤ H)` (normalised counting measure, R2):
  `‖T_d/X - 𝔖_d‖ ≤ ‖T_{d,1} - 𝔖_{d,W}‖ + ‖𝔖_{d,W} - 𝔖_d‖ + ∑_{k=2}^{d} ‖T_{d,k} - T_{d,k-1}‖`.
* `telescope_reduction` : the logical reduction of lines 275–279 for `s = 2`: if the base step
  holds (`limsup_X ‖T_{d,1} - 𝔖_{d,W}‖² = 0` for all large `w`), if `‖𝔖_{d,W} - 𝔖_d‖² → 0` as
  `w → ∞` (for all large `X`), and if `eq:telescope-goal` holds for every `k ∈ {2,…,d}` (written as
  `∀ ε > 0, ∀ᶠ w, ∀ᶠ X, … ≤ ε`, i.e. `lim_w limsup_X = 0` for a non-negative quantity), then
  `momentHL d 2 X (H X) → 0` for the given scale `H`.

The reduction is stated for an arbitrary scale function `H : ℝ → ℕ`; the three hypotheses are
exactly the three displayed limits of lines 271–279. Nothing about `𝔖_{d,W}` beyond its definition
is used (the identity and the inequality hold for any function in its place).
-/

open Finset Filter Topology

namespace H4P.HL

open H4P.SpecHL

/-- The intermediate count of v3 lines 257–262:
`T_{d,k}(X;h) = X^{-1} ∑_{X<x≤2X} (∏_{j=0}^{k} Λ(x+h^j)) (∏_{j=k+1}^{d} Λ_W(x+h^j))`,
with `W = ∏_{p ≤ w} p` and reading choice R0 (`shift h 0 = 0`). -/
noncomputable def Tdk (d k w : ℕ) (X : ℝ) (h : ℕ) : ℝ :=
  (1 / X) * ∑ x ∈ win X, (∏ j ∈ range (k + 1), vM (x + shift h j)) *
    ∏ j ∈ Ioc k d, LambdaW w (x + shift h j)

/-- The truncated singular series of v3 lines 265–269:
`𝔖_{d,W}(h) = (∏_{p≤w} (1-ν_p(h)/p)/(1-1/p)^{d+1}) (∏_{p>w} (1-ν_{1,p}(h)/p)/(1-1/p)^2)`,
`ν_{1,p}(h) = |{0,h} mod p| = nu 1 h p`. The infinite product is Mathlib's `tprod` (as in `Sd`). -/
noncomputable def SdW (d w h : ℕ) : ℝ :=
  (∏ p ∈ (range (w + 1)).filter Nat.Prime,
      (1 - (nu d h p : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ (d + 1)) *
    ∏' p : {p : Nat.Primes // w < (p : ℕ)},
      (1 - (nu 1 h p : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ 2

/-- `T_{d,d}(X;h) = T_d(X;h)/X`. -/
theorem Tdk_top (d w : ℕ) (X : ℝ) (h : ℕ) : Tdk d d w X h = T d X h / X := by
  simp [Tdk, T, div_eq_inv_mul]

/-- Telescoping over an arbitrary function: `F d - F 1 = ∑_{k=2}^{d} (F k - F (k-1))`. -/
theorem telescope_fun {G : Type*} [AddCommGroup G] (F : ℕ → G) (d : ℕ) (hd : 1 ≤ d) :
    F d - F 1 = ∑ k ∈ Icc 2 d, (F k - F (k - 1)) := by
  induction d, hd using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hsplit : Icc 2 (n + 1) = insert (n + 1) (Icc 2 n) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : n + 1 ∉ Icc 2 n := by simp
    rw [hsplit, sum_insert hnot, ← ih]
    simp only [Nat.add_sub_cancel]
    abel

/-- **Telescoping identity** (v3 lines 275–279): `T_{d,d} - T_{d,1} = ∑_{k=2}^{d}(T_{d,k}-T_{d,k-1})`. -/
theorem telescope (d w : ℕ) (hd : 1 ≤ d) (X : ℝ) (h : ℕ) :
    Tdk d d w X h - Tdk d 1 w X h = ∑ k ∈ Icc 2 d, (Tdk d k w X h - Tdk d (k - 1) w X h) :=
  telescope_fun (fun k => Tdk d k w X h) d hd

/-! ### `L²(h ≤ H)` as a Euclidean norm -/

/-- The vector `(g h)_{1 ≤ h ≤ H}` in `ℓ²`. -/
noncomputable def vecH (H : ℕ) (g : ℕ → ℝ) : EuclideanSpace ℝ (Icc 1 H) :=
  (WithLp.equiv 2 _).symm (fun i => g i)

theorem vecH_add (H : ℕ) (g₁ g₂ : ℕ → ℝ) : vecH H (g₁ + g₂) = vecH H g₁ + vecH H g₂ := rfl

theorem vecH_sum {ι : Type*} (s : Finset ι) (H : ℕ) (G : ι → ℕ → ℝ) :
    vecH H (∑ k ∈ s, G k) = ∑ k ∈ s, vecH H (G k) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, vecH_add, ih]

theorem norm_vecH (H : ℕ) (g : ℕ → ℝ) :
    ‖vecH H g‖ = Real.sqrt (∑ h ∈ Icc 1 H, g h ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp only [vecH, Real.norm_eq_abs, sq_abs]
  exact Finset.sum_coe_sort (Icc 1 H) (fun h => g h ^ 2)

/-- The normalised `L²(h ≤ H)` norm `(H^{-1} ∑_{1≤h≤H} |g(h)|²)^{1/2}` (reading R2). -/
noncomputable def L2n (H : ℕ) (g : ℕ → ℝ) : ℝ := Real.sqrt (avgPow H 2 g)

theorem avgPow_two (H : ℕ) (g : ℕ → ℝ) :
    avgPow H 2 g = (1 / (H : ℝ)) * ∑ h ∈ Icc 1 H, g h ^ 2 := by
  unfold avgPow
  congr 1
  refine sum_congr rfl fun h _ => ?_
  rw [Real.rpow_two, sq_abs]

theorem L2n_eq (H : ℕ) (g : ℕ → ℝ) : L2n H g = Real.sqrt (1 / (H : ℝ)) * ‖vecH H g‖ := by
  rw [L2n, avgPow_two, norm_vecH, Real.sqrt_mul (by positivity)]

theorem L2n_nonneg (H : ℕ) (g : ℕ → ℝ) : 0 ≤ L2n H g := Real.sqrt_nonneg _

theorem L2n_sq (H : ℕ) (g : ℕ → ℝ) : L2n H g ^ 2 = avgPow H 2 g := by
  rw [L2n, Real.sq_sqrt]
  rw [avgPow_two]; positivity

theorem L2n_add_le (H : ℕ) (g₁ g₂ : ℕ → ℝ) : L2n H (g₁ + g₂) ≤ L2n H g₁ + L2n H g₂ := by
  simp only [L2n_eq, vecH_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _)

theorem L2n_sum_le {ι : Type*} (s : Finset ι) (H : ℕ) (G : ι → ℕ → ℝ) :
    L2n H (∑ k ∈ s, G k) ≤ ∑ k ∈ s, L2n H (G k) := by
  simp only [L2n_eq, vecH_sum, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.sqrt_nonneg _)

/-- **Minkowski step** (v3 lines 275–279), for every `d ≥ 1`, `w`, `X`, `H`:
`‖T_d/X - 𝔖_d‖_{L²(h≤H)} ≤ ‖T_{d,1} - 𝔖_{d,W}‖ + ‖𝔖_{d,W} - 𝔖_d‖ + ∑_{k=2}^{d} ‖T_{d,k} - T_{d,k-1}‖`. -/
theorem minkowski_telescope (d w : ℕ) (hd : 1 ≤ d) (X : ℝ) (H : ℕ) :
    L2n H (fun h => T d X h / X - Sd d h) ≤
      L2n H (fun h => Tdk d 1 w X h - SdW d w h) + L2n H (fun h => SdW d w h - Sd d h) +
        ∑ k ∈ Icc 2 d, L2n H (fun h => Tdk d k w X h - Tdk d (k - 1) w X h) := by
  have hpt : (fun h => T d X h / X - Sd d h) =
      ((fun h => Tdk d 1 w X h - SdW d w h) + (fun h => SdW d w h - Sd d h)) +
        ∑ k ∈ Icc 2 d, (fun h => Tdk d k w X h - Tdk d (k - 1) w X h) := by
    funext h
    simp only [Pi.add_apply, Finset.sum_apply]
    rw [← telescope d w hd X h, Tdk_top]
    ring
  rw [hpt]
  refine (L2n_add_le _ _ _).trans ?_
  gcongr
  · exact L2n_add_le _ _ _
  · exact L2n_sum_le _ _ _

/-- **The reduction of v3 lines 271–279, for `s = 2`.** For a scale `H = H(X)` and `d ≥ 1`:
if (base step, line 271–273) `‖T_{d,1} - 𝔖_{d,W}‖² → 0` as `X → ∞` for every large `w`,
(line 275) `‖𝔖_{d,W} - 𝔖_d‖² → 0` as `w → ∞` uniformly for large `X`, and
(`eq:telescope-goal`, line 277) `lim_{w→∞} limsup_{X→∞} ‖T_{d,k} - T_{d,k-1}‖² = 0` for every
`k ∈ {2,…,d}`, then `eq:HL-moment` holds at `s = 2` for this `H`. -/
theorem telescope_reduction (d : ℕ) (hd : 1 ≤ d) (H : ℝ → ℕ)
    (hbase : ∀ᶠ w in atTop,
      Tendsto (fun X => avgPow (H X) 2 (fun h => Tdk d 1 w X h - SdW d w h)) atTop (𝓝 0))
    (hsing : ∀ ε : ℝ, 0 < ε → ∀ᶠ w in atTop, ∀ᶠ X in atTop,
      avgPow (H X) 2 (fun h => SdW d w h - Sd d h) ≤ ε)
    (hgoal : ∀ k ∈ Icc 2 d, ∀ ε : ℝ, 0 < ε → ∀ᶠ w in atTop, ∀ᶠ X in atTop,
      avgPow (H X) 2 (fun h => Tdk d k w X h - Tdk d (k - 1) w X h) ≤ ε) :
    Tendsto (fun X => momentHL d 2 X (H X)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- target: each of the `d + 1` L²-norms is `≤ √δ`, with `(d+1)² δ < ε`
  set n : ℝ := (d : ℝ) + 1 with hn
  have hnpos : 0 < n := by positivity
  set δ : ℝ := ε / (2 * n ^ 2) with hδ
  have hδpos : 0 < δ := by positivity
  -- choose one `w` good for every hypothesis
  have hall : ∀ᶠ w in atTop,
      Tendsto (fun X => avgPow (H X) 2 (fun h => Tdk d 1 w X h - SdW d w h)) atTop (𝓝 0) ∧
      (∀ᶠ X in atTop, avgPow (H X) 2 (fun h => SdW d w h - Sd d h) ≤ δ) ∧
      ∀ k ∈ Icc 2 d, ∀ᶠ X in atTop,
        avgPow (H X) 2 (fun h => Tdk d k w X h - Tdk d (k - 1) w X h) ≤ δ := by
    refine hbase.and ((hsing δ hδpos).and ?_)
    exact (Finset.eventually_all (Icc 2 d)).2 fun k hk => hgoal k hk δ hδpos
  obtain ⟨w, hb, hs, hg⟩ := hall.exists
  have hbX : ∀ᶠ X in atTop, avgPow (H X) 2 (fun h => Tdk d 1 w X h - SdW d w h) ≤ δ :=
    hb.eventually (ge_mem_nhds hδpos)
  have hgX : ∀ᶠ X in atTop, ∀ k ∈ Icc 2 d,
      avgPow (H X) 2 (fun h => Tdk d k w X h - Tdk d (k - 1) w X h) ≤ δ :=
    (Finset.eventually_all (Icc 2 d)).2 hg
  obtain ⟨X₀, hX₀⟩ := (hbX.and (hs.and hgX)).exists_forall_of_atTop
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hX₀ X hX
  have hsq : ∀ g : ℕ → ℝ, avgPow (H X) 2 g ≤ δ → L2n (H X) g ≤ Real.sqrt δ := fun g hg =>
    Real.sqrt_le_sqrt hg
  have hmain := minkowski_telescope d w hd X (H X)
  have hsum : ∑ k ∈ Icc 2 d, L2n (H X) (fun h => Tdk d k w X h - Tdk d (k - 1) w X h) ≤
      ((Icc 2 d).card : ℝ) * Real.sqrt δ := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun k hk => hsq _ (h3 k hk)
  have hcard : ((Icc 2 d).card : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.card_Icc, show d + 1 - 2 = d - 1 by omega, Nat.cast_sub hd]; simp
  have hL : L2n (H X) (fun h => T d X h / X - Sd d h) ≤ n * Real.sqrt δ := by
    have := hsq _ h1; have := hsq _ h2
    rw [hcard] at hsum
    nlinarith
  have hmom : momentHL d 2 X (H X) = L2n (H X) (fun h => T d X h / X - Sd d h) ^ 2 := by
    rw [L2n_sq]; rfl
  have hmnn : 0 ≤ momentHL d 2 X (H X) := by rw [hmom]; positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hmnn, hmom]
  have h0 := L2n_nonneg (H X) (fun h => T d X h / X - Sd d h)
  calc L2n (H X) (fun h => T d X h / X - Sd d h) ^ 2 ≤ (n * Real.sqrt δ) ^ 2 :=
        pow_le_pow_left₀ h0 hL 2
    _ = n ^ 2 * δ := by rw [mul_pow, Real.sq_sqrt hδpos.le]
    _ = ε / 2 := by rw [hδ]; field_simp
    _ < ε := by linarith

end H4P.HL

#print axioms H4P.HL.Tdk_top
#print axioms H4P.HL.telescope
#print axioms H4P.HL.minkowski_telescope
#print axioms H4P.HL.telescope_reduction
