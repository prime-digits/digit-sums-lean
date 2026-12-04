import DigitSums.FiniteClass3
import DigitSums.Chars

/-!
# The class (3) inequality for linear systems in the finite model (ROADMAP 12.3, U2)

Roadmap: `ROADMAP.md`, Section 12.3 ("Systems"), work package U2.

Let `N = 2^λ`, `A` a `d × t` integer matrix, `n ∈ (ℤ/N)^d` with `A u ≡ n` solvable, `β ∈ ℝ^t`.
`E` is the average of `e(Σ_i β_i s(u_i))` over the solutions `u ∈ (ℤ/N)^t` of `A u ≡ n`
(`Esys`; `s` of the representative in `{0, …, N - 1}`), `P = ∏_i ((1 + e(β_i))/2)^λ` (`Psys`),
`K = {h ∈ (ℤ/N)^d : Aᵀ h ≡ 0}` (`Kset`), and for a set `S` of columns `κ(S)` is the number of
`h` with `(Aᵀ h)_i ≡ 0` for all `i ∈ S` (`kappaS`). Then for any choice, for each column `i`, of
two disjoint sets `S₁(i)`, `S₂(i)` of columns not containing `i`,

  `|E - P| ≤ |K|^{-1} Σ_i (κ(S₁(i)) κ(S₂(i)))^{1/2} |sin π β_i|`   (`class3_systems`).

This is the roadmap's inequality with `κ_i` the value for the chosen pair (the roadmap takes the
least value over pairs of sets of `d` columns, which exist when `t ≥ 2d + 1`; the statement here
holds for every pair of disjoint sets avoiding `i`, of any sizes, so in particular for the
minimizing one). No rank condition and no `t ≥ 2d + 1` is needed for the inequality; they are
what keeps the `κ_i` bounded independently of `λ`. Since `κ(S) ≥ |K|` for every `S`, each
coefficient `κ_i/|K|` is at least `1`: for one equation this gives `Σ_i |sin π β_i|`, weaker than
`min_i |sin π β_i|` of `class3_finite` (U1), which does not follow from this file.

The proof is the roadmap's sketch: `E = |K|^{-1} Σ_h e(h·n/N) ∏_i c_{β_i}(w_i(h))` with
`w = Aᵀ h` (`Esys_eq`; the roadmap's first sketch had `e(-h·n/N)`, the sign is `+`), the
`h ∈ K` give `P`; for `h ∉ K` some `w_{i₀}(h) ≢ 0`, that factor is at most `|sin π β_{i₀}|`, and
`Σ_h ∏_{i ∈ S} |c_{β_i}(w_i(h))|² ≤ κ(S)` because `h ↦ (w_i(h))_{i ∈ S}` has fibers of size at
most `κ(S)` (`sum_fiber_le`); Cauchy–Schwarz over `S₁(i)`, `S₂(i)`.
-/

namespace DigitSums

open Finset

/-! ### The standard additive character of `ℤ/N` -/

/-- `ψ(x) = e(x/N)` on `ℤ/N`. -/
noncomputable def psiN (N : ℕ) (x : ZMod N) : ℂ := ee ((x.val : ℝ) / N)

theorem ee_nat_mod_div {N : ℕ} (hN : 0 < N) (m : ℕ) :
    ee (((m % N : ℕ) : ℝ) / N) = ee ((m : ℝ) / N) := by
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hm : (m : ℝ) = N * ((m / N : ℕ) : ℝ) + ((m % N : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod m N).symm
  have : (m : ℝ) / N = ((m % N : ℕ) : ℝ) / N + ((m / N : ℕ) : ℝ) := by
    rw [hm]; field_simp; ring
  rw [this, ee_add, (ee_eq_one_iff _).2 ⟨((m / N : ℕ) : ℤ), (Int.cast_natCast _).symm⟩, mul_one]

theorem psiN_add {N : ℕ} [NeZero N] (x y : ZMod N) : psiN N (x + y) = psiN N x * psiN N y := by
  unfold psiN
  rw [ZMod.val_add, ee_nat_mod_div (NeZero.pos N), ← ee_add]
  exact congrArg ee (by push_cast; ring)

theorem psiN_zero {N : ℕ} : psiN N 0 = 1 := by simp [psiN]

theorem psiN_sum {N : ℕ} [NeZero N] {ι : Type*} (s : Finset ι) (f : ι → ZMod N) :
    psiN N (∑ i ∈ s, f i) = ∏ i ∈ s, psiN N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [psiN_zero]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, psiN_add, ih]

theorem psiN_mul_val {N : ℕ} [NeZero N] (a b : ZMod N) :
    psiN N (a * b) = ee ((a.val : ℝ) * b.val / N) := by
  unfold psiN
  rw [ZMod.val_mul, ee_nat_mod_div (NeZero.pos N)]
  exact congrArg ee (by push_cast; ring)

theorem psiN_neg_of {N : ℕ} [NeZero N] {x : ZMod N} {a : ℝ} (h : psiN N x = ee a) :
    psiN N (-x) = ee (-a) := by
  have h1 := psiN_add (-x) x
  rw [neg_add_cancel, psiN_zero, h] at h1
  have h2 : ee a * ee (-a) = 1 := by rw [← ee_add, add_neg_cancel, ee_zero]
  linear_combination (-(ee (-a))) * h1 - psiN N (-x) * h2

theorem norm_psiN {N : ℕ} (x : ZMod N) : ‖psiN N x‖ = 1 := norm_ee _

/-- Orthogonality: `Σ_{h ∈ ℤ/N} ψ(h a) = N [a = 0]`. -/
theorem sum_psiN_mul {N : ℕ} [NeZero N] (a : ZMod N) :
    ∑ h : ZMod N, psiN N (h * a) = if a = 0 then (N : ℂ) else 0 := by
  have hN := NeZero.pos N
  rw [← sum_range_zmod (fun h => psiN N (h * a))]
  have e : ∀ k ∈ range N, psiN N ((k : ZMod N) * a) = ee ((k : ℝ) * ((a.val : ℤ) : ℝ) / N) := by
    intro k hk
    rw [psiN_mul_val, ZMod.val_cast_of_lt (mem_range.1 hk)]
    exact congrArg ee (by push_cast; ring)
  rw [sum_congr rfl e, sum_ee_div hN]
  have hiff : (N : ℤ) ∣ (a.val : ℤ) ↔ a = 0 := by
    rw [← ZMod.val_eq_zero]
    constructor
    · intro hd
      exact Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 hd) (ZMod.val_lt a)
    · intro h0; rw [h0]; simp
  simp only [hiff]

/-- Orthogonality in `(ℤ/N)^d`: `Σ_h ψ(h·x) = N^d [x = 0]`. -/
theorem sum_psiN_dot {N d : ℕ} [NeZero N] (x : Fin d → ZMod N) :
    ∑ h : Fin d → ZMod N, psiN N (∑ k, h k * x k) = if x = 0 then (N : ℂ) ^ d else 0 := by
  simp only [psiN_sum]
  rw [← Fintype.prod_sum (fun k a => psiN N (a * x k))]
  simp only [sum_psiN_mul]
  by_cases hx : x = 0
  · simp [hx]
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 hx
    rw [ite_eq_right hx]
    have hk' : x k ≠ 0 := hk
    exact prod_eq_zero (mem_univ k) (by simp [hk'])

/-! ### The system -/

variable {N d t : ℕ}

/-- `(A u)_k = Σ_i A_{k i} u_i`. -/
def Amul (A : Fin d → Fin t → ℤ) (u : Fin t → ZMod N) (k : Fin d) : ZMod N :=
  ∑ i, (A k i : ZMod N) * u i

/-- `w_i(h) = (Aᵀ h)_i = Σ_k A_{k i} h_k`. -/
def wcol (A : Fin d → Fin t → ℤ) (h : Fin d → ZMod N) (i : Fin t) : ZMod N :=
  ∑ k, (A k i : ZMod N) * h k

theorem dot_Amul (A : Fin d → Fin t → ℤ) (h : Fin d → ZMod N) (u : Fin t → ZMod N) :
    ∑ k, h k * Amul A u k = ∑ i, wcol A h i * u i := by
  simp only [Amul, wcol, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro k _
  ring

theorem wcol_sub (A : Fin d → Fin t → ℤ) (h h' : Fin d → ZMod N) (i : Fin t) :
    wcol A (h - h') i = wcol A h i - wcol A h' i := by
  simp only [wcol, Pi.sub_apply, mul_sub, sum_sub_distrib]

/-- The solutions of `A u ≡ n`. -/
def solS [NeZero N] (A : Fin d → Fin t → ℤ) (n : Fin d → ZMod N) : Finset (Fin t → ZMod N) :=
  univ.filter (fun u => Amul A u = n)

/-- `K = {h : Aᵀ h ≡ 0}`. -/
def Kset (N : ℕ) [NeZero N] (A : Fin d → Fin t → ℤ) : Finset (Fin d → ZMod N) :=
  univ.filter (fun h => ∀ i, wcol A h i = 0)

/-- `κ(S)`: the number of `h` with `(Aᵀ h)_i ≡ 0` for all `i ∈ S`. -/
def kappaS (N : ℕ) [NeZero N] (A : Fin d → Fin t → ℤ) (S : Finset (Fin t)) : ℕ :=
  (univ.filter (fun h : Fin d → ZMod N => ∀ i ∈ S, wcol A h i = 0)).card

/-- `E`: the average of `e(Σ_i β_i s(u_i))` over the solutions. -/
noncomputable def Esys [NeZero N] (A : Fin d → Fin t → ℤ) (n : Fin d → ZMod N) (β : Fin t → ℝ) :
    ℂ :=
  (∑ u ∈ solS A n, ee (∑ i, β i * s (u i).val)) / (solS A n).card

/-- `P = ∏_i ((1 + e(β_i))/2)^λ`. -/
noncomputable def Psys (lam : ℕ) (β : Fin t → ℝ) : ℂ := ∏ i, ((1 + ee (β i)) / 2) ^ lam

/-- `c_β` on `ℤ/N`. -/
noncomputable def cZ (N : ℕ) (β : ℝ) (v : ZMod N) : ℂ := cβ N β v.val

theorem ee_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ee (∑ i ∈ s, f i) = ∏ i ∈ s, ee (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, ee_add, ih]

/-- `Σ_{v ∈ ℤ/N} e(β s(v)) ψ(-w v) = N c_β(w)`. -/
theorem sum_char_cZ {N : ℕ} [NeZero N] (β : ℝ) (w : ZMod N) :
    ∑ v : ZMod N, ee (β * s v.val) * psiN N (-(w * v)) = (N : ℂ) * cZ N β w := by
  have hN := NeZero.pos N
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [← sum_range_zmod (fun v => ee (β * s v.val) * psiN N (-(w * v)))]
  unfold cZ cβ
  rw [← mul_assoc, mul_inv_cancel₀ hN', one_mul]
  apply sum_congr rfl; intro r hr
  rw [ZMod.val_cast_of_lt (mem_range.1 hr), psiN_neg_of (psiN_mul_val w (r : ZMod N)),
    ZMod.val_cast_of_lt (mem_range.1 hr), ← ee_add]
  exact congrArg ee (by ring)

/-- The indicator of `A u = n` as an average of characters. -/
theorem ind_Amul [NeZero N] (A : Fin d → Fin t → ℤ) (n : Fin d → ZMod N) (u : Fin t → ZMod N) :
    (if Amul A u = n then (1 : ℂ) else 0) = ((N : ℂ) ^ d)⁻¹ *
      ∑ h : Fin d → ZMod N, psiN N (∑ k, h k * n k) * ∏ i, psiN N (-(wcol A h i * u i)) := by
  have hN' : ((N : ℂ) ^ d) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (NeZero.pos N).ne')
  have e : ∀ h : Fin d → ZMod N, psiN N (∑ k, h k * n k) * ∏ i, psiN N (-(wcol A h i * u i)) =
      psiN N (∑ k, h k * (n - Amul A u) k) := by
    intro h
    rw [← psiN_sum, ← psiN_add]
    congr 1
    simp only [Pi.sub_apply, mul_sub, sum_sub_distrib, dot_Amul, sum_neg_distrib]
    ring
  simp only [e, sum_psiN_dot]
  by_cases hu : Amul A u = n
  · simp only [hu, sub_self, ↓reduceIte]; field_simp
  · have hne : n - Amul A u ≠ 0 := fun h' => hu (sub_eq_zero.1 h').symm
    simp only [hu, hne, ↓reduceIte, mul_zero]

/-- **The Fourier expansion over the solutions.** -/
theorem sum_solS [NeZero N] (A : Fin d → Fin t → ℤ) (n : Fin d → ZMod N) (g : Fin t → ZMod N → ℂ) :
    ∑ u ∈ solS A n, ∏ i, g i (u i) = ((N : ℂ) ^ d)⁻¹ * ∑ h : Fin d → ZMod N,
      psiN N (∑ k, h k * n k) * ∏ i, ∑ v : ZMod N, g i v * psiN N (-(wcol A h i * v)) := by
  rw [solS, sum_filter]
  have hterm : ∀ u : Fin t → ZMod N, (if Amul A u = n then ∏ i, g i (u i) else 0) =
      ((N : ℂ) ^ d)⁻¹ * ∑ h : Fin d → ZMod N, psiN N (∑ k, h k * n k) *
        ∏ i, (g i (u i) * psiN N (-(wcol A h i * u i))) := by
    intro u
    rw [show (if Amul A u = n then ∏ i, g i (u i) else 0) =
        (∏ i, g i (u i)) * (if Amul A u = n then (1 : ℂ) else 0) by split_ifs <;> simp,
      ind_Amul]
    simp only [mul_sum]
    apply sum_congr rfl; intro h _
    rw [prod_mul_distrib]; ring
  rw [sum_congr rfl (fun u _ => hterm u), ← mul_sum, sum_comm]
  congr 1
  apply sum_congr rfl; intro h _
  rw [← mul_sum, Fintype.prod_sum]

/-- `c_0(w) = [w = 0]`. -/
theorem cZ_zero_beta (lam : ℕ) (w : ZMod (2 ^ lam)) :
    cZ (2 ^ lam) 0 w = if w = 0 then 1 else 0 := by
  have hN : 0 < 2 ^ lam := by positivity
  have h := sum_ee_neg hN (ZMod.val_lt w)
  unfold cZ cβ
  have e : ∀ u ∈ range (2 ^ lam), ee (0 * s u - (w.val : ℝ) * u / ((2 ^ lam : ℕ) : ℝ)) =
      (1 : ℂ) * ee (-((w.val : ℝ) * u / ((2 ^ lam : ℕ) : ℝ))) := by
    intro u _; rw [one_mul]; exact congrArg ee (by ring)
  rw [sum_congr rfl e, h]
  simp only [ZMod.val_eq_zero]
  have hN' : ((2 ^ lam : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  split_ifs <;> simp

theorem cZ_zero (lam : ℕ) (β : ℝ) : cZ (2 ^ lam) β 0 = ((1 + ee β) / 2) ^ lam := by
  unfold cZ; rw [ZMod.val_zero, cβ_zero]

theorem norm_cZ_le_sin (lam : ℕ) (β : ℝ) {v : ZMod (2 ^ lam)} (hv : v ≠ 0) :
    ‖cZ (2 ^ lam) β v‖ ≤ |Real.sin (Real.pi * β)| := by
  have h1 : 1 ≤ v.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero v).not.2 hv)
  exact norm_cβ_le lam β h1 (ZMod.val_lt v)

theorem norm_cZ_le_one (lam : ℕ) (β : ℝ) (v : ZMod (2 ^ lam)) : ‖cZ (2 ^ lam) β v‖ ≤ 1 := by
  unfold cZ
  rw [cβ_prod, norm_prod]
  apply prod_le_one₀ (fun j _ => norm_nonneg _)
  intro j _; rw [norm_half_one_add_ee]; exact Real.abs_cos_le_one _

theorem sum_norm_cZ_sq (lam : ℕ) (β : ℝ) : ∑ v : ZMod (2 ^ lam), ‖cZ (2 ^ lam) β v‖ ^ 2 = 1 := by
  rw [← sum_range_zmod (fun v => ‖cZ (2 ^ lam) β v‖ ^ 2), ← sum_norm_cβ_sq lam β]
  apply sum_congr rfl; intro r hr
  unfold cZ; rw [ZMod.val_cast_of_lt (mem_range.1 hr)]

/-! ### The identity -/

section identity

variable {lam : ℕ}

theorem dot_n_of_K {A : Fin d → Fin t → ℤ} {n : Fin d → ZMod (2 ^ lam)}
    (hsolv : ∃ u₀, Amul A u₀ = n) {h : Fin d → ZMod (2 ^ lam)} (hK : h ∈ Kset (2 ^ lam) A) :
    ∑ k, h k * n k = 0 := by
  obtain ⟨u₀, hu₀⟩ := hsolv
  rw [← hu₀, dot_Amul]
  simp only [Kset, mem_filter, mem_univ, true_and] at hK
  simp [hK]

/-- The number of solutions is `N^t |K| / N^d`. -/
theorem card_solS (A : Fin d → Fin t → ℤ) (n : Fin d → ZMod (2 ^ lam))
    (hsolv : ∃ u₀, Amul A u₀ = n) :
    ((solS A n).card : ℂ) =
      ((2 ^ lam : ℕ) : ℂ) ^ t / ((2 ^ lam : ℕ) : ℂ) ^ d * (Kset (2 ^ lam) A).card := by
  have h := sum_solS A n (fun _ _ => (1 : ℂ))
  simp only [prod_const_one, sum_const, nsmul_eq_mul, mul_one, one_mul] at h
  rw [h]
  have e : ∀ hh : Fin d → ZMod (2 ^ lam),
      ∏ i, ∑ v : ZMod (2 ^ lam), psiN (2 ^ lam) (-(wcol A hh i * v))
      = if hh ∈ Kset (2 ^ lam) A then ((2 ^ lam : ℕ) : ℂ) ^ t else 0 := by
    intro hh
    have e1 : ∀ i, ∑ v : ZMod (2 ^ lam), psiN (2 ^ lam) (-(wcol A hh i * v)) =
        if wcol A hh i = 0 then ((2 ^ lam : ℕ) : ℂ) else 0 := by
      intro i
      have h0 := sum_psiN_mul (N := 2 ^ lam) (-(wcol A hh i))
      simp only [neg_eq_zero] at h0
      rw [← h0]
      apply sum_congr rfl; intro v _
      exact congrArg (psiN _) (by ring)
    simp only [e1]
    by_cases hK : hh ∈ Kset (2 ^ lam) A
    · simp only [Kset, mem_filter, mem_univ, true_and] at hK
      simp [hK, Kset]
    · rw [ite_eq_right hK]
      simp only [Kset, mem_filter, mem_univ, true_and, not_forall] at hK
      obtain ⟨i, hi⟩ := hK
      exact prod_eq_zero (mem_univ i) (by simp [hi])
  simp only [e, mul_ite, mul_zero]
  rw [← sum_filter]
  have e2 : ∀ hh ∈ univ.filter (fun hh => hh ∈ Kset (2 ^ lam) A),
      psiN (2 ^ lam) (∑ k, hh k * n k) * ((2 ^ lam : ℕ) : ℂ) ^ t = ((2 ^ lam : ℕ) : ℂ) ^ t := by
    intro hh hh'
    rw [mem_filter] at hh'
    rw [dot_n_of_K hsolv hh'.2, psiN_zero, one_mul]
  rw [sum_congr rfl e2, sum_const, nsmul_eq_mul]
  have : (univ.filter (fun hh => hh ∈ Kset (2 ^ lam) A)) = Kset (2 ^ lam) A := by ext; simp
  rw [this]
  push_cast
  ring

/-- **The identity**: `E = |K|^{-1} Σ_h e(h·n/N) ∏_i c_{β_i}(w_i(h))`. -/
theorem Esys_eq (A : Fin d → Fin t → ℤ) (n : Fin d → ZMod (2 ^ lam))
    (hsolv : ∃ u₀, Amul A u₀ = n) (β : Fin t → ℝ) :
    Esys A n β = ((Kset (2 ^ lam) A).card : ℂ)⁻¹ * ∑ h : Fin d → ZMod (2 ^ lam),
      psiN (2 ^ lam) (∑ k, h k * n k) * ∏ i, cZ (2 ^ lam) (β i) (wcol A h i) := by
  have hN' : ((2 ^ lam : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show 0 < 2 ^ lam by positivity).ne'
  unfold Esys
  rw [card_solS A n hsolv]
  have hsum := sum_solS A n (fun i v => ee (β i * s v.val))
  simp only [sum_char_cZ, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at hsum
  simp only [ee_sum]
  rw [hsum]
  rw [mul_sum, mul_sum, sum_div]
  apply sum_congr rfl; intro h _
  have hK : ((Kset (2 ^ lam) A).card : ℂ) ≠ 0 := by
    have : (0 : Fin d → ZMod (2 ^ lam)) ∈ Kset (2 ^ lam) A := by
      rw [Kset, mem_filter]; exact ⟨mem_univ _, fun i => by simp [wcol]⟩
    exact_mod_cast (card_pos.2 ⟨_, this⟩).ne'
  field_simp

end identity

/-! ### Fibers -/

/-- For nonnegative `F_i`, `Σ_h ∏_{i ∈ S} F_i(w_i(h)) ≤ κ(S) ∏_{i ∈ S} Σ_v F_i(v)`. -/
theorem sum_fiber_le [NeZero N] (A : Fin d → Fin t → ℤ) (S : Finset (Fin t))
    (F : Fin t → ZMod N → ℝ) (hF : ∀ i v, 0 ≤ F i v) :
    ∑ h : Fin d → ZMod N, ∏ i ∈ S, F i (wcol A h i) ≤
      kappaS N A S * ∏ i ∈ S, ∑ v : ZMod N, F i v := by
  classical
  set φ : (Fin d → ZMod N) → (Fin t → ZMod N) := fun h i => if i ∈ S then wcol A h i else 0
  set G : Fin t → ZMod N → ℝ := fun i v => if i ∈ S then F i v else if v = 0 then 1 else 0
  have hG0 : ∀ i v, 0 ≤ G i v := by intro i v; simp only [G]; split_ifs <;> simp [hF]
  have hφ : ∀ h, ∏ i ∈ S, F i (wcol A h i) = ∏ i, G i (φ h i) := by
    intro h
    rw [← prod_subset (subset_univ S)]
    · apply prod_congr rfl; intro i hi; simp [G, φ, hi]
    · intro i _ hi; simp [G, φ, hi]
  have hG : ∏ i ∈ S, ∑ v : ZMod N, F i v = ∑ y : Fin t → ZMod N, ∏ i, G i (y i) := by
    rw [← Fintype.prod_sum, ← prod_subset (subset_univ S)]
    · apply prod_congr rfl; intro i hi; simp [G, hi]
    · intro i _ hi; simp [G, hi]
  -- fibers have at most `κ(S)` elements
  have hfib : ∀ y : Fin t → ZMod N,
      (univ.filter (fun h : Fin d → ZMod N => φ h = y)).card ≤ kappaS N A S := by
    intro y
    by_cases hne : (univ.filter (fun h : Fin d → ZMod N => φ h = y)).Nonempty
    · obtain ⟨h₀, hh₀⟩ := hne
      rw [mem_filter] at hh₀
      unfold kappaS
      apply card_le_card_of_injOn (fun h => h - h₀)
      · intro h hh
        simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hh ⊢
        intro i hi
        have := congrFun hh i
        have h0 := congrFun hh₀.2 i
        simp only [φ, hi, ↓reduceIte] at this h0
        rw [wcol_sub, this, h0, sub_self]
      · intro a _ b _ hab
        simpa using hab
    · rw [not_nonempty_iff_eq_empty.1 hne, card_empty]; exact Nat.zero_le _
  calc ∑ h : Fin d → ZMod N, ∏ i ∈ S, F i (wcol A h i)
      = ∑ h : Fin d → ZMod N, ∏ i, G i (φ h i) := sum_congr rfl (fun h _ => hφ h)
    _ = ∑ y : Fin t → ZMod N, ∑ h ∈ univ.filter (fun h => φ h = y), ∏ i, G i (φ h i) :=
        (sum_fiberwise univ φ _).symm
    _ = ∑ y : Fin t → ZMod N,
          ((univ.filter (fun h : Fin d → ZMod N => φ h = y)).card : ℝ) * ∏ i, G i (y i) := by
        apply sum_congr rfl; intro y _
        rw [sum_congr rfl (fun h hh => by rw [(mem_filter.1 hh).2]), sum_const, nsmul_eq_mul]
    _ ≤ ∑ y : Fin t → ZMod N, (kappaS N A S : ℝ) * ∏ i, G i (y i) := by
        apply sum_le_sum; intro y _
        apply mul_le_mul_of_nonneg_right _ (prod_nonneg (fun i _ => hG0 i _))
        exact_mod_cast hfib y
    _ = kappaS N A S * ∏ i ∈ S, ∑ v : ZMod N, F i v := by rw [← mul_sum, hG]

/-! ### The inequality -/

/-- `Σ_h ∏_{i ∈ S} |c_{β_i}(w_i(h))|² ≤ κ(S)`. -/
theorem sum_prod_sq_le {lam : ℕ} (A : Fin d → Fin t → ℤ) (S : Finset (Fin t)) (β : Fin t → ℝ) :
    ∑ h : Fin d → ZMod (2 ^ lam), (∏ i ∈ S, ‖cZ (2 ^ lam) (β i) (wcol A h i)‖) ^ 2 ≤
      kappaS (2 ^ lam) A S := by
  have := sum_fiber_le A S (fun i v => ‖cZ (2 ^ lam) (β i) v‖ ^ 2) (fun _ _ => by positivity)
  simp only [sum_norm_cZ_sq, prod_const_one, mul_one] at this
  simpa [prod_pow] using this

/-- **The class (3) inequality for a linear system, finite model** (ROADMAP 12.3, U2). -/
theorem class3_systems {lam : ℕ} (A : Fin d → Fin t → ℤ) (n : Fin d → ZMod (2 ^ lam))
    (hsolv : ∃ u₀, Amul A u₀ = n) (β : Fin t → ℝ) (S₁ S₂ : Fin t → Finset (Fin t))
    (hdisj : ∀ i, Disjoint (S₁ i) (S₂ i)) (h₁ : ∀ i, i ∉ S₁ i) (h₂ : ∀ i, i ∉ S₂ i) :
    ‖Esys A n β - Psys lam β‖ ≤ ((Kset (2 ^ lam) A).card : ℝ)⁻¹ *
      ∑ i, Real.sqrt ((kappaS (2 ^ lam) A (S₁ i) : ℝ) * kappaS (2 ^ lam) A (S₂ i)) *
        |Real.sin (Real.pi * β i)| := by
  classical
  set K := Kset (2 ^ lam) A with hKdef
  have hKpos : (0 : ℝ) < K.card := by
    have : (0 : Fin d → ZMod (2 ^ lam)) ∈ K := by
      rw [hKdef, Kset, mem_filter]; exact ⟨mem_univ _, fun i => by simp [wcol]⟩
    exact_mod_cast card_pos.2 ⟨_, this⟩
  set c : (Fin d → ZMod (2 ^ lam)) → Fin t → ℂ := fun h i => cZ (2 ^ lam) (β i) (wcol A h i)
    with hcdef
  -- `E - P = |K|^{-1} Σ_{h ∉ K} ψ(h·n) ∏ c`
  have hEP : Esys A n β - Psys lam β = ((K.card : ℂ))⁻¹ *
      ∑ h ∈ univ.filter (fun h => h ∉ K), psiN (2 ^ lam) (∑ k, h k * n k) * ∏ i, c h i := by
    simp only [hcdef]
    rw [Esys_eq A n hsolv β, ← hKdef, ← sum_filter_add_sum_filter_not univ (fun h => h ∈ K)]
    have hin : ∑ h ∈ univ.filter (fun h => h ∈ K), psiN (2 ^ lam) (∑ k, h k * n k) *
        ∏ i, cZ (2 ^ lam) (β i) (wcol A h i) = (K.card : ℂ) * Psys lam β := by
      have e : ∀ h ∈ univ.filter (fun h => h ∈ K), psiN (2 ^ lam) (∑ k, h k * n k) *
          ∏ i, cZ (2 ^ lam) (β i) (wcol A h i) = Psys lam β := by
        intro h hh
        rw [mem_filter] at hh
        have hw : ∀ i, wcol A h i = 0 := by
          have := hh.2; simp only [hKdef, Kset, mem_filter, mem_univ, true_and] at this
          exact this
        rw [dot_n_of_K hsolv hh.2, psiN_zero, one_mul, Psys]
        apply prod_congr rfl; intro i _; rw [hw i, cZ_zero]
      rw [sum_congr rfl e, sum_const, nsmul_eq_mul,
        show univ.filter (fun h => h ∈ K) = K by ext; simp]
    rw [hin]
    have hK0 : (K.card : ℂ) ≠ 0 := by exact_mod_cast hKpos.ne'
    field_simp
    ring
  rw [hEP, norm_mul, norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hKpos.le)
  -- the sum over `h ∉ K`
  have hnorm : ‖∑ h ∈ univ.filter (fun h => h ∉ K), psiN (2 ^ lam) (∑ k, h k * n k) *
      ∏ i, c h i‖ ≤ ∑ h ∈ univ.filter (fun h => h ∉ K), ∏ i, ‖c h i‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun h _ => ?_))
    rw [norm_mul, norm_psiN, one_mul, norm_prod]
  refine hnorm.trans ?_
  -- union bound over the column `i₀` with `w_{i₀}(h) ≠ 0`
  set F : (Fin d → ZMod (2 ^ lam)) → ℝ := fun h => ∏ i, ‖c h i‖ with hFdef
  have hF0 : ∀ h, 0 ≤ F h := fun h => prod_nonneg (fun i _ => norm_nonneg _)
  have hunion : ∑ h ∈ univ.filter (fun h => h ∉ K), F h ≤
      ∑ i₀, ∑ h ∈ univ.filter (fun h : Fin d → ZMod (2 ^ lam) => wcol A h i₀ ≠ 0), F h := by
    calc ∑ h ∈ univ.filter (fun h => h ∉ K), F h
        ≤ ∑ h ∈ univ.filter (fun h => h ∉ K), ∑ i₀, (if wcol A h i₀ ≠ 0 then F h else 0) := by
          apply sum_le_sum; intro h hh
          rw [mem_filter] at hh
          obtain ⟨i₀, hi₀⟩ : ∃ i₀, wcol A h i₀ ≠ 0 := by
            by_contra hc
            push Not at hc
            exact hh.2 (by simp [hKdef, Kset, hc])
          calc F h = (if wcol A h i₀ ≠ 0 then F h else 0) := by rw [ite_eq_left hi₀]
            _ ≤ ∑ i, (if wcol A h i ≠ 0 then F h else 0) :=
                single_le_sum (f := fun i => if wcol A h i ≠ 0 then F h else 0)
                  (fun i _ => by split_ifs <;> simp [hF0]) (mem_univ i₀)
      _ ≤ ∑ h, ∑ i₀, (if wcol A h i₀ ≠ 0 then F h else 0) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _)
            (fun h _ _ => sum_nonneg (fun i _ => by split_ifs <;> simp [hF0]))
      _ = ∑ i₀, ∑ h, (if wcol A h i₀ ≠ 0 then F h else 0) := sum_comm
      _ = ∑ i₀, ∑ h ∈ univ.filter (fun h : Fin d → ZMod (2 ^ lam) => wcol A h i₀ ≠ 0), F h := by
          simp only [sum_filter]
  refine hunion.trans (sum_le_sum fun i₀ _ => ?_)
  -- one column
  set P₁ : (Fin d → ZMod (2 ^ lam)) → ℝ := fun h => ∏ i ∈ S₁ i₀, ‖c h i‖ with hP₁
  set P₂ : (Fin d → ZMod (2 ^ lam)) → ℝ := fun h => ∏ i ∈ S₂ i₀, ‖c h i‖ with hP₂
  have hpt : ∀ h, wcol A h i₀ ≠ 0 → F h ≤ |Real.sin (Real.pi * β i₀)| * (P₁ h * P₂ h) := by
    intro h hw
    set T := insert i₀ (S₁ i₀ ∪ S₂ i₀)
    have hT : i₀ ∉ S₁ i₀ ∪ S₂ i₀ := by
      rw [mem_union, not_or]; exact ⟨h₁ i₀, h₂ i₀⟩
    have hsplit : F h = (∏ i ∈ univ \ T, ‖c h i‖) * ∏ i ∈ T, ‖c h i‖ :=
      (prod_sdiff (subset_univ T)).symm
    have hrest : ∏ i ∈ univ \ T, ‖c h i‖ ≤ 1 :=
      prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => norm_cZ_le_one lam _ _)
    have hTprod : ∏ i ∈ T, ‖c h i‖ = ‖c h i₀‖ * (P₁ h * P₂ h) := by
      rw [prod_insert hT, prod_union (hdisj i₀)]
    have hi₀ : ‖c h i₀‖ ≤ |Real.sin (Real.pi * β i₀)| := norm_cZ_le_sin lam _ hw
    have hP : 0 ≤ P₁ h * P₂ h :=
      mul_nonneg (prod_nonneg (fun i _ => norm_nonneg _)) (prod_nonneg (fun i _ => norm_nonneg _))
    rw [hsplit, hTprod]
    calc (∏ i ∈ univ \ T, ‖c h i‖) * (‖c h i₀‖ * (P₁ h * P₂ h))
        ≤ 1 * (‖c h i₀‖ * (P₁ h * P₂ h)) :=
          mul_le_mul_of_nonneg_right hrest (mul_nonneg (norm_nonneg _) hP)
      _ ≤ |Real.sin (Real.pi * β i₀)| * (P₁ h * P₂ h) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right hi₀ hP
  have hsq₁ : ∑ h, P₁ h ^ 2 ≤ kappaS (2 ^ lam) A (S₁ i₀) := sum_prod_sq_le A (S₁ i₀) β
  have hsq₂ : ∑ h, P₂ h ^ 2 ≤ kappaS (2 ^ lam) A (S₂ i₀) := sum_prod_sq_le A (S₂ i₀) β
  have hP0 : ∀ h, 0 ≤ P₁ h * P₂ h := fun h =>
    mul_nonneg (prod_nonneg (fun i _ => norm_nonneg _)) (prod_nonneg (fun i _ => norm_nonneg _))
  calc ∑ h ∈ univ.filter (fun h : Fin d → ZMod (2 ^ lam) => wcol A h i₀ ≠ 0), F h
      ≤ ∑ h ∈ univ.filter (fun h : Fin d → ZMod (2 ^ lam) => wcol A h i₀ ≠ 0),
          |Real.sin (Real.pi * β i₀)| * (P₁ h * P₂ h) := by
        apply sum_le_sum; intro h hh; exact hpt h (mem_filter.1 hh).2
    _ ≤ ∑ h, |Real.sin (Real.pi * β i₀)| * (P₁ h * P₂ h) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun h _ _ => mul_nonneg (abs_nonneg _) (hP0 h))
    _ = |Real.sin (Real.pi * β i₀)| * ∑ h, P₁ h * P₂ h := by rw [mul_sum]
    _ ≤ |Real.sin (Real.pi * β i₀)| * (Real.sqrt (∑ h, P₁ h ^ 2) * Real.sqrt (∑ h, P₂ h ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (abs_nonneg _)
    _ ≤ |Real.sin (Real.pi * β i₀)| *
          (Real.sqrt (kappaS (2 ^ lam) A (S₁ i₀)) * Real.sqrt (kappaS (2 ^ lam) A (S₂ i₀))) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact mul_le_mul (Real.sqrt_le_sqrt hsq₁) (Real.sqrt_le_sqrt hsq₂)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt ((kappaS (2 ^ lam) A (S₁ i₀) : ℝ) * kappaS (2 ^ lam) A (S₂ i₀)) *
          |Real.sin (Real.pi * β i₀)| := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring

end DigitSums

#print axioms DigitSums.class3_systems
#print axioms DigitSums.Esys_eq
#print axioms DigitSums.card_solS
