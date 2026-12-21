import Mathlib

/-!
# Q13261Cert: Formal Lean 4 Certificate for the Core Inequalities of Theorem A
(Fejér-Khintchine Anti-Concentration for Dispersed Non-Negative Measures on T)

This file certifies the core combinatorial, algebraic, and analytic inequalities
underlying the GRH-free proof of `(5) + Pointwise Selberg(Z_1) => (4)` in Paper 4:
1. `distinct_tuple_prod_lb`: Sum over ordered distinct r-tuples of non-negative weights
   satisfies `∑_{f : Fin r ↪ Fin N} ∏ j, a (f j) ≥ (S - r * a_max) ^ r`.
2. `subdivision_cauchy_schwarz`: Splitting each of H coarse arcs into M sub-arcs
   satisfies `∑_k (∑_t m k t)^2 ≤ M * ∑_k ∑_t (m k t)^2`.
3. `schur_symmetric_bound`: Symmetric non-negative kernel with row sums ≤ C satisfies
   `∑_{k,l} K k l * x k * x l ≤ C * ∑_k (x k)^2`.
4. `chebyshev_variance_ratio`: On M ≥ 4√r sub-arcs of length L = 1/(M*H),
   the Chebyshev failure ratio `(r * L^2 / 2) / (1 / (2 * H))^2 ≤ 1 / 8`,
   yielding success probability ≥ 7 / 8.
5. `dispersion_gap_half`: From `I_2 ≤ 4 * M * s_2` and `8 * r * M * a_max ≤ I_2`,
   we obtain `s_2 - r * a_max ≥ I_2 / (8 * M)`.
6. `box_to_moment_lb`: Combining `I_{2r} ≥ c * r! * (s_2 - r * a_max)^r` with
   `s_2 - r * a_max ≥ I_2 / (8 * M)` gives `I_{2r} ≥ c * r! * (I_2 / (8 * M))^r`.
7. `pow_four_sub_one_ge`: For `x ≥ 1`, `(x - 1)^4 ≤ x^4 - 1`, used in the uniform
   L^2 truncation bound `‖S_1 - S_1^(w)‖_{L^2} ≪ w^{-1/4}`.
-/

namespace Q13261Cert

open Finset BigOperators

/-- Equivalence splitting an embedding `Fin (r + 1) ↪ Fin N` into its prefix
`g : Fin r ↪ Fin N` and its last image `k ∉ univ.image g`. -/
def embSuccEquiv (r N : ℕ) :
    (Fin (r + 1) ↪ Fin N) ≃ Σ (g : Fin r ↪ Fin N), {k : Fin N // k ∉ Finset.univ.image g} where
  toFun f :=
    ⟨⟨fun j => f j.castSucc, fun _ _ h => Fin.castSucc_injective r (f.injective h)⟩,
     ⟨f (Fin.last r), by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro j hj
        exact Fin.castSucc_ne_last j (f.injective hj)⟩⟩
  invFun p :=
    ⟨Fin.lastCases p.2.1 p.1, by
      intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => rfl
        | cast j' =>
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hij
          exact absurd (Finset.mem_image.mpr ⟨j', Finset.mem_univ j', hij.symm⟩) p.2.2
      | cast i' =>
        induction j using Fin.lastCases with
        | last =>
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hij
          exact absurd (Finset.mem_image.mpr ⟨i', Finset.mem_univ i', hij⟩) p.2.2
        | cast j' =>
          simp only [Fin.lastCases_castSucc] at hij
          exact congrArg Fin.castSucc (p.1.injective hij)⟩
  left_inv f := by
    apply Function.Embedding.ext
    intro i
    induction i using Fin.lastCases with
    | last =>
      change Fin.lastCases (f (Fin.last r)) (fun j => f j.castSucc) (Fin.last r) = f (Fin.last r)
      simp
    | cast j =>
      change Fin.lastCases (f (Fin.last r)) (fun j => f j.castSucc) j.castSucc = f j.castSucc
      simp
  right_inv p := by
    rcases p with ⟨g, ⟨k, hk⟩⟩
    refine Sigma.ext ?_ ?_
    · apply Function.Embedding.ext
      intro j
      change Fin.lastCases k g j.castSucc = g j
      simp
    · refine (Subtype.heq_iff_coe_eq ?_).mpr ?_
      · intro x
        change x ∉ Finset.univ.image (fun j : Fin r => Fin.lastCases k g j.castSucc) ↔
          x ∉ Finset.univ.image g
        simp
      · change Fin.lastCases k g (Fin.last r) = k
        simp

/-- 1. Distinct-tuple product lower bound:
For non-negative weights `a : Fin N → ℝ` bounded above by `a_max ≥ 0`, with total sum
`S = ∑ i, a i`, the sum over all injective maps `f : Fin r ↪ Fin N` of `∏ j, a (f j)`
is at least `(S - r * a_max)^r` whenever `r * a_max ≤ S`. -/
theorem distinct_tuple_prod_lb {N : ℕ} (a : Fin N → ℝ) (a_max : ℝ)
    (ha_nonneg : ∀ i, 0 ≤ a i) (ha_le : ∀ i, a i ≤ a_max) (ha_max_nonneg : 0 ≤ a_max) :
    ∀ r : ℕ, (r : ℝ) * a_max ≤ (∑ i : Fin N, a i) →
      ((∑ i : Fin N, a i) - (r : ℝ) * a_max) ^ r ≤
        ∑ f : Fin r ↪ Fin N, ∏ j : Fin r, a (f j) := by
  intro r
  induction r with
  | zero =>
    intro _
    simp
  | succ r ih =>
    intro hS
    set S : ℝ := ∑ i : Fin N, a i
    have hS_prev : (r : ℝ) * a_max ≤ S := by
      have : (r : ℝ) * a_max ≤ ((r + 1 : ℕ) : ℝ) * a_max := by
        push_cast
        nlinarith
      exact le_trans this hS
    have hsub_nonneg : 0 ≤ S - ((r + 1 : ℕ) : ℝ) * a_max := sub_nonneg.mpr hS
    have hsub_le : S - ((r + 1 : ℕ) : ℝ) * a_max ≤ S - (r : ℝ) * a_max := by
      push_cast
      nlinarith
    have h_equiv :
        ∑ f : Fin (r + 1) ↪ Fin N, ∏ j : Fin (r + 1), a (f j) =
          ∑ g : Fin r ↪ Fin N,
            (∏ j : Fin r, a (g j)) * (∑ k ∈ Finset.univ \ Finset.univ.image g, a k) := by
      rw [Fintype.sum_equiv (embSuccEquiv r N) _
        (fun p => (∏ j : Fin r, a (p.1 j)) * a p.2.1)]
      · rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun g _ => ?_
        dsimp only
        rw [← Finset.mul_sum]
        congr 1
        rw [← Finset.sum_coe_sort (Finset.univ \ Finset.univ.image g)]
        refine Fintype.sum_equiv
          { toFun := fun k => ⟨k.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k.1, k.2⟩⟩
            invFun := fun k => ⟨k.1, (Finset.mem_sdiff.mp k.2).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl } _ _ (fun _ => rfl)
      · intro f
        rw [Fin.prod_univ_castSucc]
        rfl
    rw [h_equiv]
    have h_inner : ∀ g : Fin r ↪ Fin N,
        (∏ j : Fin r, a (g j)) * (S - ((r + 1 : ℕ) : ℝ) * a_max) ≤
          (∏ j : Fin r, a (g j)) * (∑ k ∈ Finset.univ \ Finset.univ.image g, a k) := by
      intro g
      have hprod_nonneg : 0 ≤ ∏ j : Fin r, a (g j) :=
        Finset.prod_nonneg fun j _ => ha_nonneg (g j)
      refine mul_le_mul_of_nonneg_left ?_ hprod_nonneg
      have hsum_split :
          ∑ k ∈ Finset.univ \ Finset.univ.image g, a k = S - ∑ k ∈ Finset.univ.image g, a k := by
        rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ _)]
      rw [hsum_split]
      have himg_le : ∑ k ∈ Finset.univ.image g, a k ≤ (r : ℝ) * a_max := by
        rw [Finset.sum_image (fun x _ y _ hxy => g.injective hxy)]
        calc ∑ j : Fin r, a (g j)
            ≤ ∑ _j : Fin r, a_max := Finset.sum_le_sum fun j _ => ha_le (g j)
          _ = (r : ℝ) * a_max := by simp
      linarith
    calc (S - ((r + 1 : ℕ) : ℝ) * a_max) ^ (r + 1)
        = (S - ((r + 1 : ℕ) : ℝ) * a_max) ^ r * (S - ((r + 1 : ℕ) : ℝ) * a_max) := by
          rw [pow_succ]
      _ ≤ (S - (r : ℝ) * a_max) ^ r * (S - ((r + 1 : ℕ) : ℝ) * a_max) := by
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ hsub_nonneg hsub_le r) hsub_nonneg
      _ ≤ (∑ g : Fin r ↪ Fin N, ∏ j : Fin r, a (g j)) * (S - ((r + 1 : ℕ) : ℝ) * a_max) := by
          exact mul_le_mul_of_nonneg_right (ih hS_prev) hsub_nonneg
      _ = ∑ g : Fin r ↪ Fin N, (∏ j : Fin r, a (g j)) * (S - ((r + 1 : ℕ) : ℝ) * a_max) := by
          rw [Finset.sum_mul]
      _ ≤ ∑ g : Fin r ↪ Fin N,
            (∏ j : Fin r, a (g j)) * (∑ k ∈ Finset.univ \ Finset.univ.image g, a k) := by
          exact Finset.sum_le_sum fun g _ => h_inner g

/-- 2. Subdivision Cauchy-Schwarz inequality:
Splitting each of H coarse arcs into M sub-arcs gives
`∑_k (∑_t m k t)^2 ≤ M * ∑_k ∑_t (m k t)^2`. -/
theorem subdivision_cauchy_schwarz {H M : ℕ} (m : Fin H → Fin M → ℝ) :
    ∑ k : Fin H, (∑ t : Fin M, m k t) ^ 2 ≤
      (M : ℝ) * ∑ k : Fin H, ∑ t : Fin M, (m k t) ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin M))) (f := m k)
  simpa using h

/-- 3. Symmetric Schur test bound:
For a symmetric non-negative kernel `K` with row sums bounded by `C`,
`∑_{k,l} K k l * x k * x l ≤ C * ∑_k (x k)^2`. -/
theorem schur_symmetric_bound {H : ℕ} (K : Fin H → Fin H → ℝ) (x : Fin H → ℝ) (C : ℝ)
    (hK_nonneg : ∀ k l, 0 ≤ K k l) (hK_symm : ∀ k l, K k l = K l k)
    (hK_row : ∀ k, ∑ l : Fin H, K k l ≤ C) :
    ∑ k : Fin H, ∑ l : Fin H, K k l * x k * x l ≤ C * ∑ k : Fin H, (x k) ^ 2 := by
  have h1 : ∀ k l, K k l * x k * x l ≤ K k l * ((x k) ^ 2 + (x l) ^ 2) / 2 := by
    intro k l
    have hsq : 0 ≤ (x k - x l) ^ 2 := sq_nonneg _
    have hxy : x k * x l ≤ ((x k) ^ 2 + (x l) ^ 2) / 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left hxy (hK_nonneg k l)
    linarith
  have h2 : ∑ k : Fin H, ∑ l : Fin H, K k l * x k * x l ≤
      ∑ k : Fin H, ∑ l : Fin H, (K k l * (x k) ^ 2 / 2 + K k l * (x l) ^ 2 / 2) := by
    refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
    linarith [h1 k l]
  have h3 : ∑ k : Fin H, ∑ l : Fin H, K k l * (x l) ^ 2 / 2 =
      ∑ k : Fin H, ∑ l : Fin H, K k l * (x k) ^ 2 / 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hK_symm l k]
  have h4 : ∑ k : Fin H, ∑ l : Fin H, (K k l * (x k) ^ 2 / 2 + K k l * (x l) ^ 2 / 2) =
      ∑ k : Fin H, (∑ l : Fin H, K k l) * (x k) ^ 2 := by
    simp_rw [Finset.sum_add_distrib]
    rw [h3]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => by ring
  calc ∑ k : Fin H, ∑ l : Fin H, K k l * x k * x l
      ≤ ∑ k : Fin H, (∑ l : Fin H, K k l) * (x k) ^ 2 := by linarith [h2, h4]
    _ ≤ ∑ k : Fin H, C * (x k) ^ 2 := by
        refine Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_right (hK_row k) (sq_nonneg (x k))
    _ = C * ∑ k : Fin H, (x k) ^ 2 := by rw [← Finset.mul_sum]

/-- 4. Chebyshev variance ratio bound on `M ≥ 4√r` sub-arcs of length `L = 1/(M*H)`:
the failure probability upper bound `(r * L^2 / 2) / (1 / (2 * H))^2` is at most `1/8`,
so the success probability is at least `7/8`. -/
theorem chebyshev_variance_ratio (r M H : ℝ) (hr : 0 < r) (hH : 0 < H)
    (hM : 16 * r ≤ M ^ 2) :
    let L := 1 / (M * H)
    1 - (r * L ^ 2 / 2) / (1 / (2 * H)) ^ 2 ≥ (7 : ℝ) / 8 := by
  intro L
  have hM2_pos : 0 < M ^ 2 := by linarith
  have hratio : (r * L ^ 2 / 2) / (1 / (2 * H)) ^ 2 = 2 * r / M ^ 2 := by
    dsimp [L]
    field_simp
  rw [hratio]
  have hle : 2 * r / M ^ 2 ≤ (1 : ℝ) / 8 := by
    rw [div_le_div_iff₀ hM2_pos (by norm_num : (0 : ℝ) < 8)]
    linarith
  linarith

/-- 5. Dispersion gap inequality:
From `I_2 ≤ 4 * M * s_2` and `8 * r * M * a_max ≤ I_2`, we get `I_2 / (8 * M) ≤ s_2 - r * a_max`. -/
theorem dispersion_gap_half (I_2 s_2 a_max r M : ℝ) (hM : 0 < M)
    (hI2 : I_2 ≤ 4 * M * s_2) (hdisp : 8 * r * M * a_max ≤ I_2) :
    I_2 / (8 * M) ≤ s_2 - r * a_max := by
  have h8M : 0 < 8 * M := by linarith
  rw [div_le_iff₀ h8M]
  linarith

/-- 6. Moment lower bound assembly from disjoint boxes:
Given `I_{2r} ≥ c * r! * (s_2 - r * a_max)^r` with `c ≥ 0`, `I_2 ≥ 0`, `M > 0`,
`I_2 ≤ 4 * M * s_2`, and `8 * r * M * a_max ≤ I_2`, we obtain
`I_{2r} ≥ c * r! * (I_2 / (8 * M))^r`. -/
theorem box_to_moment_lb (r : ℕ) (c I_2 I_2r s_2 a_max M : ℝ)
    (hc : 0 ≤ c) (hI2_nonneg : 0 ≤ I_2) (hM : 0 < M)
    (hI2 : I_2 ≤ 4 * M * s_2) (hdisp : 8 * (r : ℝ) * M * a_max ≤ I_2)
    (hbox : c * (Nat.factorial r : ℝ) * (s_2 - (r : ℝ) * a_max) ^ r ≤ I_2r) :
    c * (Nat.factorial r : ℝ) * (I_2 / (8 * M)) ^ r ≤ I_2r := by
  have hgap := dispersion_gap_half I_2 s_2 a_max (r : ℝ) M hM hI2 hdisp
  have hdiv_nonneg : 0 ≤ I_2 / (8 * M) := div_nonneg hI2_nonneg (by linarith)
  have hpow : (I_2 / (8 * M)) ^ r ≤ (s_2 - (r : ℝ) * a_max) ^ r :=
    pow_le_pow_left₀ hdiv_nonneg hgap r
  have hfac_nonneg : 0 ≤ c * (Nat.factorial r : ℝ) :=
    mul_nonneg hc (Nat.cast_nonneg _)
  exact le_trans (mul_le_mul_of_nonneg_left hpow hfac_nonneg) hbox

/-- 7. Algebraic inequality for the singular series L^2 truncation bound:
For all `x ≥ 1`, `(x - 1)^4 ≤ x^4 - 1`. -/
theorem pow_four_sub_one_ge (x : ℝ) (hx : 1 ≤ x) :
    (x - 1) ^ 4 ≤ x ^ 4 - 1 := by
  have hu : 0 ≤ x - 1 := sub_nonneg.mpr hx
  have hid : x ^ 4 - 1 - (x - 1) ^ 4 =
      4 * (x - 1) + 6 * (x - 1) ^ 2 + 4 * (x - 1) ^ 3 := by ring
  nlinarith [sq_nonneg (x - 1), pow_nonneg hu 3]

end Q13261Cert
