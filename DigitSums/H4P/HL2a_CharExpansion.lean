import DigitSums.H4P.SpecHL

/-!
# HL2a_CharExpansion — blueprint node C2 (character expansion and nonresonance in `cor:digits`)

Paper: `notes/duet/inputs-h4-paper/H4-reframed-v3-r10362.tex` (v3), proof of `cor:digits`,
lines 592–600, first two sentences (line 593):

> Expand each digit-sum congruence indicator `1_{s_{b_j}(P_j(x+h^j)) ≡ a_j (mod m_j)}` into
> characters `(1/m_j) ∑_{t_j=0}^{m_j-1} e(t_j (s_{b_j}(P_j(x+h^j)) - a_j)/m_j)`, where every
> `t_j ≠ 0` is nonresonant since `(m_j, b_j - 1) = 1`. The constant term `t_j = 0` for all
> `j ∈ J` gives the main asymptotic `(∏_{j∈J} m_j^{-1}) 𝔖_d(h) X` […]. For any non-trivial
> character tuple `(t_j)_{j∈J} ≠ 0`, let `J' = {j ∈ J : t_j ≠ 0}` […].

What is PROVED here (complete proofs, no outside input):
* `indicator_eq_char_sum`: for `m ≥ 1` and naturals `s, a`,
  `1[s ≡ a (mod m)] = (1/m) ∑_{t=0}^{m-1} e(t(s-a)/m)` (the expansion, one slot).
* `nonresonant`: `(m, b-1) = 1`, `b ≥ 2`, `1 ≤ t < m` ⟹ `(b-1)·(t/m) ∉ ℤ`, in exactly the form of
  the hypothesis `hγ` of `SpecHL.ur_uniform` / `thm:gelfond-main` with `γ = t/m`.
* `freqCount_char_expansion`: the exact expansion of the multi-slot count `SpecHL.freqCount`
  (all slots `j ∈ J ⊆ {0,…,d}` at once) into a sum, over all character tuples
  `τ ∈ ∏_{j∈J} {0,…,m_j-1}`, of `(∏_{j∈J} m_j^{-1}) · c_τ · T_{d,J'_τ}(X;h)`, where
  `J'_τ = {j ∈ J : τ_j ≠ 0}`, `|c_τ| = 1` (`norm_charCoeff`), and the twisted count `T_{d,J'}`
  (`SpecHL.TJ`, `eq:multislot-T`) carries at `j ∈ J'_τ` the digital character
  `n ↦ e(τ_j s_{b_j}(P_j(n))/m_j)` (`SpecHL.digitChar`).
* `TJ_empty`: the trivial tuple `τ = 0` gives `T_{d,∅}(X;h) = T_d(X;h)/X` (the main term).
* `freqCount_sub_main`: `freqCount - (∏ m_j^{-1}) 𝔖_d(h)` equals
  `(∏ m_j^{-1}) (T_d(X;h)/X - 𝔖_d(h)) + ∑_{τ ≠ 0} (∏ m_j^{-1}) c_τ T_{d,J'_τ}(X;h)`, and every
  `τ ≠ 0` has `J'_τ ≠ ∅` with every frequency `τ_j/m_j`, `j ∈ J'_τ`, nonresonant
  (`nontrivial_tuple_props`).
* `freqCount_discrepancy_le`: the pointwise bound
  `|freqCount - (∏ m_j^{-1}) 𝔖_d(h)| ≤ |T_d(X;h)/X - 𝔖_d(h)| + ∑_{τ ≠ 0} ‖T_{d,J'_τ}(X;h)‖`,
  which is what feeds the `L^s(h ≤ H)` statements of `cor:digits` (Minkowski).

Scope (narrower than the paper's sentence, stated plainly): the claim "the constant term gives
the main asymptotic … by Theorem `thm:main-grh`" is the identification of the `τ = 0` term with
`(∏ m_j^{-1}) T_d(X;h)/X` (PROVED here); the asymptotic itself is `thm:main-grh` (node S2,
not proved here). The `L² → L^s` upgrade (node T0) and the vanishing of the twisted counts
(nodes P1, P2, C1) are not part of this node.

Conventions: those of `SpecHL` (R0: slot `0` has shift `0`; `win X = (X, 2X] ∩ ℕ`).
-/

open Finset

namespace H4P.HL2a

open H4P.SpecHL

open Classical

/-! ### The one-slot expansion -/

theorem e_add (u v : ℝ) : e (u + v) = e u * e v := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem e_zero : e 0 = 1 := by unfold e; simp

theorem norm_e (u : ℝ) : ‖e u‖ = 1 := by
  unfold e
  rw [Complex.norm_exp]
  simp

theorem e_int (z : ℤ) : e z = 1 := by
  unfold e
  have : (2 * (Real.pi : ℂ) * Complex.I * ((z : ℝ) : ℂ)) = (z : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

theorem e_nat_mul (t : ℕ) (u : ℝ) : e (t * u) = e u ^ t := by
  unfold e
  rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring

/-- `e(k/m) = 1` iff `m ∣ k` (for `m ≥ 1`). -/
theorem e_div_eq_one_iff (m : ℕ) (hm : 1 ≤ m) (k : ℤ) :
    e ((k : ℝ) / m) = 1 ↔ (m : ℤ) ∣ k := by
  constructor
  · intro h
    unfold e at h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h1 : (((k : ℝ) / m : ℝ) : ℂ) = (n : ℂ) := by
      have := hn
      rw [show (2 * (Real.pi : ℂ) * Complex.I * (((k : ℝ) / m : ℝ) : ℂ)) =
        (((k : ℝ) / m : ℝ) : ℂ) * (2 * Real.pi * Complex.I) by ring] at this
      exact mul_right_cancel₀ hpi this
    have h2 : (k : ℝ) / m = n := by exact_mod_cast h1
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have h3 : (k : ℝ) = n * m := by field_simp at h2; linarith
    refine ⟨n, ?_⟩
    have : (k : ℝ) = ((n * m : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_injective (α := ℝ) this
    rw [this]; ring
  · rintro ⟨q, rfl⟩
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have : (((m * q : ℤ) : ℝ) / m) = ((q : ℤ) : ℝ) := by push_cast; field_simp
    rw [this, e_int]

/-- Orthogonality: `∑_{t=0}^{m-1} e(tk/m) = m·1[m ∣ k]`. -/
theorem sum_e_div (m : ℕ) (hm : 1 ≤ m) (k : ℤ) :
    ∑ t ∈ range m, e ((t : ℝ) * k / m) = if (m : ℤ) ∣ k then (m : ℂ) else 0 := by
  have hpow : ∀ t : ℕ, e ((t : ℝ) * k / m) = e ((k : ℝ) / m) ^ t := by
    intro t; rw [← e_nat_mul]; congr 1; ring
  simp_rw [hpow]
  split_ifs with hdiv
  · rw [(e_div_eq_one_iff m hm k).2 hdiv]; simp
  · have hne : e ((k : ℝ) / m) ≠ 1 := fun h => hdiv ((e_div_eq_one_iff m hm k).1 h)
    rw [geom_sum_eq hne]
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have : e ((k : ℝ) / m) ^ m = 1 := by
      rw [← e_nat_mul]
      have : ((m : ℝ) * ((k : ℝ) / m)) = ((k : ℤ) : ℝ) := by field_simp
      rw [this, e_int]
    rw [this]; simp

/-- **The expansion (v3 line 593), one slot.** For `m ≥ 1`:
`1[s ≡ a (mod m)] = (1/m) ∑_{t=0}^{m-1} e(t(s - a)/m)`. -/
theorem indicator_eq_char_sum (m : ℕ) (hm : 1 ≤ m) (s a : ℕ) :
    (if s % m = a % m then (1 : ℂ) else 0) =
      (1 / (m : ℂ)) * ∑ t ∈ range m, e ((t : ℝ) * ((s : ℝ) - a) / m) := by
  have h := sum_e_div m hm ((s : ℤ) - a)
  have hcast : ∀ t : ℕ, ((t : ℝ) * (((s : ℤ) - a : ℤ) : ℝ) / m) = (t : ℝ) * ((s : ℝ) - a) / m := by
    intro t; push_cast; ring
  simp_rw [hcast] at h
  rw [h]
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hiff : s % m = a % m ↔ (m : ℤ) ∣ (s : ℤ) - a := by
    rw [← Nat.ModEq, Nat.ModEq.comm, Nat.modEq_iff_dvd]
  by_cases hc : s % m = a % m
  · rw [if_pos hc, if_pos (hiff.1 hc)]; field_simp
  · rw [if_neg hc, if_neg (fun h' => hc (hiff.2 h'))]; simp

/-! ### Nonresonance -/

/-- **Nonresonance (v3 line 593).** If `b ≥ 2`, `(m, b-1) = 1` and `1 ≤ t < m`, then
`(b-1)·γ ∉ ℤ` for `γ = t/m`; this is the hypothesis `hγ` of `SpecHL.ur_uniform`. -/
theorem nonresonant (b m t : ℕ) (hb : 2 ≤ b) (hcop : Nat.Coprime m (b - 1)) (ht1 : 1 ≤ t)
    (ht : t < m) : ∀ z : ℤ, ((b : ℝ) - 1) * ((t : ℝ) / m) ≠ z := by
  intro z hz
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hb1 : ((b : ℝ) - 1) = ((b - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hb1] at hz
  have h1 : (((b - 1) * t : ℕ) : ℝ) = ((z * m : ℤ) : ℝ) := by
    push_cast; field_simp at hz; linarith
  have h2 : (((b - 1) * t : ℕ) : ℤ) = z * m := by exact_mod_cast h1
  have h3 : (m : ℤ) ∣ (((b - 1) * t : ℕ) : ℤ) := ⟨z, by rw [h2]; ring⟩
  have h4 : m ∣ (b - 1) * t := Int.natCast_dvd_natCast.1 h3
  have h5 : m ∣ t := hcop.dvd_of_dvd_mul_left h4
  have := Nat.le_of_dvd (by omega) h5
  omega

/-! ### Character tuples -/

/-- Extension by `0` of a dependent tuple on `J`. -/
def extTuple (J : Finset ℕ) (p : ∀ a ∈ J, ℕ) : ℕ → ℕ :=
  fun j => if h : j ∈ J then p j h else 0

/-- The finite set of character tuples `τ ∈ ∏_{j∈J} {0,…,m_j-1}`, as functions `ℕ → ℕ`
vanishing off `J`. -/
noncomputable def tuples (J : Finset ℕ) (m : ℕ → ℕ) : Finset (ℕ → ℕ) :=
  (J.pi (fun j => range (m j))).image (extTuple J)

theorem mem_tuples {J : Finset ℕ} {m : ℕ → ℕ} {τ : ℕ → ℕ} :
    τ ∈ tuples J m ↔ (∀ j ∈ J, τ j < m j) ∧ ∀ j, j ∉ J → τ j = 0 := by
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := mem_image.1 h
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · simp only [extTuple, dif_pos hj]
      exact mem_range.1 (mem_pi.1 hp j hj)
    · simp [extTuple, hj]
  · rintro ⟨h1, h2⟩
    refine mem_image.2 ⟨fun j _ => τ j, mem_pi.2 fun j hj => mem_range.2 (h1 j hj), ?_⟩
    funext j
    by_cases hj : j ∈ J
    · simp [extTuple, hj]
    · simp [extTuple, hj, h2 j hj]

/-- Distributing a product of finite sums over the tuple set. -/
theorem prod_sum_tuples (J : Finset ℕ) (m : ℕ → ℕ) (f : ℕ → ℕ → ℂ) :
    ∏ j ∈ J, ∑ t ∈ range (m j), f j t = ∑ τ ∈ tuples J m, ∏ j ∈ J, f j (τ j) := by
  rw [prod_sum, tuples, sum_image]
  · refine sum_congr rfl fun p _ => ?_
    rw [← prod_attach J (fun j => f j (extTuple J p j))]
    refine prod_congr rfl fun x _ => ?_
    simp [extTuple, x.2]
  · intro p hp q hq hpq
    funext j hj
    have := congrFun hpq j
    simpa [extTuple, hj] using this

theorem zero_mem_tuples (J : Finset ℕ) (m : ℕ → ℕ) (hm : ∀ j ∈ J, 1 ≤ m j) :
    (fun _ => 0) ∈ tuples J m :=
  mem_tuples.2 ⟨fun j hj => hm j hj, fun _ _ => rfl⟩

/-- The support `J'_τ = {j ∈ J : τ_j ≠ 0}` of a character tuple. -/
def supp (J : Finset ℕ) (τ : ℕ → ℕ) : Finset ℕ := J.filter (fun j => τ j ≠ 0)

/-- The unimodular coefficient `c_τ = ∏_{j∈J} e(-τ_j a_j/m_j)`. -/
noncomputable def charCoeff (J : Finset ℕ) (m a τ : ℕ → ℕ) : ℂ :=
  ∏ j ∈ J, e (-((τ j : ℝ) * (a j : ℝ) / (m j : ℝ)))

theorem norm_charCoeff (J : Finset ℕ) (m a τ : ℕ → ℕ) : ‖charCoeff J m a τ‖ = 1 := by
  unfold charCoeff
  rw [norm_prod]
  exact prod_eq_one fun j _ => norm_e _

/-- The digital characters attached to the tuple `τ` (slot `j` gets frequency `τ_j/m_j`). -/
noncomputable def charOf (P : ℕ → Polynomial ℤ) (b m τ : ℕ → ℕ) : ℕ → ℕ → ℂ :=
  fun j => digitChar (P j) (b j) (m j) (τ j)

theorem norm_digitChar (P : Polynomial ℤ) (b m t n : ℕ) : ‖digitChar P b m t n‖ = 1 :=
  norm_e _

theorem digitChar_zero (P : Polynomial ℤ) (b m n : ℕ) : digitChar P b m 0 n = 1 := by
  simp [digitChar, e_zero]

/-! ### The multi-slot expansion of `freqCount` -/

/-- **The character expansion of `freqCount` (v3 line 593).** For `J ⊆ {0,…,d}` and `m_j ≥ 1`:
`freqCount(X;h) = ∑_{τ} (∏_{j∈J} m_j^{-1}) c_τ T_{d,J'_τ}(X;h)` with the digital characters
`χ_j = e(τ_j s_{b_j}(P_j(·))/m_j)` at `j ∈ J'_τ`. -/
theorem freqCount_char_expansion (d : ℕ) (J : Finset ℕ) (hJd : J ⊆ range (d + 1))
    (P : ℕ → Polynomial ℤ) (b m a : ℕ → ℕ) (hm : ∀ j ∈ J, 1 ≤ m j) (X : ℝ) (h : ℕ) :
    (freqCount d J P b m a X h : ℂ) =
      ∑ τ ∈ tuples J m, ((∏ j ∈ J, (1 / (m j : ℂ))) * charCoeff J m a τ) *
        TJ d (supp J τ) (charOf P b m τ) X h := by
  classical
  -- abbreviations
  set n : ℕ → ℕ → ℕ := fun x j => x + shift h j with hn
  set sv : ℕ → ℕ → ℕ := fun x j => sb (b j) ((P j).eval ((n x j : ℕ) : ℤ)) with hsv
  -- step 1: each indicator product expands
  have hind : ∀ x : ℕ,
      (∏ j ∈ J, if sv x j % m j = a j % m j then (1 : ℂ) else 0) =
        ∑ τ ∈ tuples J m, (∏ j ∈ J, (1 / (m j : ℂ))) * charCoeff J m a τ *
          ∏ j ∈ supp J τ, charOf P b m τ j (n x j) := by
    intro x
    have h1 : ∀ j ∈ J, ((if sv x j % m j = a j % m j then (1 : ℂ) else 0)) =
        ∑ t ∈ range (m j), (1 / (m j : ℂ)) *
          (e (-((t : ℝ) * (a j : ℝ) / (m j : ℝ))) * digitChar (P j) (b j) (m j) t (n x j)) := by
      intro j hj
      rw [indicator_eq_char_sum (m j) (hm j hj), mul_sum]
      refine sum_congr rfl fun t _ => ?_
      congr 1
      rw [digitChar, ← e_add]
      congr 1
      simp only [hsv]
      ring
    have h1' : (∏ j ∈ J, ((if sv x j % m j = a j % m j then (1 : ℂ) else 0))) =
        ∏ j ∈ J, ∑ t ∈ range (m j), (1 / (m j : ℂ)) *
          (e (-((t : ℝ) * (a j : ℝ) / (m j : ℝ))) * digitChar (P j) (b j) (m j) t (n x j)) :=
      prod_congr rfl h1
    rw [h1', prod_sum_tuples]
    refine sum_congr rfl fun τ hτ => ?_
    rw [prod_mul_distrib, prod_mul_distrib, charCoeff]
    have hsupp : ∏ j ∈ J, digitChar (P j) (b j) (m j) (τ j) (n x j) =
        ∏ j ∈ supp J τ, charOf P b m τ j (n x j) := by
      rw [supp, prod_filter]
      refine prod_congr rfl fun j _ => ?_
      by_cases h0 : τ j = 0
      · simp [h0, digitChar_zero]
      · simp [h0, charOf]
    rw [hsupp]; ring
  -- step 2: assemble
  have hite : ∀ (q : Prop) [Decidable q], (((if q then (1 : ℝ) else 0 : ℝ)) : ℂ) =
      if q then (1 : ℂ) else 0 := by
    intro q _; split_ifs <;> simp
  unfold freqCount TJ
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_prod, Complex.ofReal_div,
    Complex.ofReal_one, hite]
  have hTJ : ∀ τ ∈ tuples J m, ∀ x : ℕ,
      (∏ j ∈ range (d + 1), (vM (x + shift h j) : ℂ) *
          (if j ∈ supp J τ then charOf P b m τ j (x + shift h j) else 1)) =
        (∏ j ∈ supp J τ, charOf P b m τ j (n x j)) * ∏ j ∈ range (d + 1), (vM (x + shift h j) : ℂ) := by
    intro τ _ x
    rw [prod_mul_distrib, prod_ite_mem, mul_comm]
    congr 2
    exact inter_eq_right.2 ((filter_subset _ _).trans hJd)
  have lhs : ∀ x ∈ win X,
      ((∏ j ∈ J, if sb (b j) ((P j).eval ((x + shift h j : ℕ) : ℤ)) % m j = a j % m j
          then (1 : ℂ) else 0) * ∏ j ∈ range (d + 1), (vM (x + shift h j) : ℂ)) =
        ∑ τ ∈ tuples J m, (∏ j ∈ J, (1 / (m j : ℂ))) * charCoeff J m a τ *
          ∏ j ∈ range (d + 1), (vM (x + shift h j) : ℂ) *
            (if j ∈ supp J τ then charOf P b m τ j (x + shift h j) else 1) := by
    intro x _
    have := hind x
    simp only [hsv, hn] at this
    rw [this, sum_mul]
    refine sum_congr rfl fun τ hτ => ?_
    rw [hTJ τ hτ x]; ring
  rw [sum_congr rfl lhs, sum_comm, mul_sum]
  refine sum_congr rfl fun τ _ => ?_
  rw [← mul_sum]; ring

/-- The trivial tuple: `T_{d,∅}(X;h) = T_d(X;h)/X` (the main term of v3 line 593). -/
theorem TJ_empty (d : ℕ) (χ : ℕ → ℕ → ℂ) (X : ℝ) (h : ℕ) :
    TJ d ∅ χ X h = ((T d X h / X : ℝ) : ℂ) := by
  unfold TJ T
  push_cast
  simp only [Finset.notMem_empty, if_false, mul_one]
  ring

theorem supp_zero (J : Finset ℕ) : supp J (fun _ => 0) = ∅ := by
  simp [supp]

theorem charCoeff_zero (J : Finset ℕ) (m a : ℕ → ℕ) : charCoeff J m a (fun _ => 0) = 1 := by
  simp [charCoeff, e_zero]

/-- Properties of a nontrivial tuple: `J'_τ` is nonempty, and every slot `j ∈ J'_τ` carries a
nonresonant frequency `τ_j/m_j` (`1 ≤ τ_j < m_j`, `(b_j - 1)τ_j/m_j ∉ ℤ`). -/
theorem nontrivial_tuple_props (J : Finset ℕ) (b m : ℕ → ℕ) (hb : ∀ j ∈ J, 2 ≤ b j)
    (hcop : ∀ j ∈ J, Nat.Coprime (m j) (b j - 1)) (τ : ℕ → ℕ) (hτ : τ ∈ tuples J m)
    (hne : τ ≠ fun _ => 0) :
    (supp J τ).Nonempty ∧
      ∀ j ∈ supp J τ, 1 ≤ τ j ∧ τ j < m j ∧
        ∀ z : ℤ, ((b j : ℝ) - 1) * ((τ j : ℝ) / m j) ≠ z := by
  obtain ⟨hlt, hoff⟩ := mem_tuples.1 hτ
  refine ⟨?_, fun j hj => ?_⟩
  · by_contra hem
    rw [not_nonempty_iff_eq_empty] at hem
    apply hne
    funext j
    by_cases hj : j ∈ J
    · by_contra h0
      have : j ∈ supp J τ := mem_filter.2 ⟨hj, h0⟩
      rw [hem] at this; exact Finset.notMem_empty _ this
    · exact hoff j hj
  · obtain ⟨hjJ, h0⟩ := mem_filter.1 hj
    have h1 : 1 ≤ τ j := Nat.one_le_iff_ne_zero.2 h0
    exact ⟨h1, hlt j hjJ, nonresonant (b j) (m j) (τ j) (hb j hjJ) (hcop j hjJ) h1 (hlt j hjJ)⟩

/-- **Main-term / twisted-term split (v3 line 593).** With `c = ∏_{j∈J} m_j^{-1}`:
`freqCount - c 𝔖_d(h) = c (T_d(X;h)/X - 𝔖_d(h)) + ∑_{τ ≠ 0} c c_τ T_{d,J'_τ}(X;h)`. -/
theorem freqCount_sub_main (d : ℕ) (J : Finset ℕ) (hJd : J ⊆ range (d + 1))
    (P : ℕ → Polynomial ℤ) (b m a : ℕ → ℕ) (hm : ∀ j ∈ J, 1 ≤ m j) (X : ℝ) (h : ℕ) :
    ((freqCount d J P b m a X h - (∏ j ∈ J, (1 / (m j : ℝ))) * Sd d h : ℝ) : ℂ) =
      (((∏ j ∈ J, (1 / (m j : ℝ))) * (T d X h / X - Sd d h) : ℝ) : ℂ) +
        ∑ τ ∈ (tuples J m).erase (fun _ => 0),
          ((∏ j ∈ J, (1 / (m j : ℂ))) * charCoeff J m a τ) *
            TJ d (supp J τ) (charOf P b m τ) X h := by
  have h0 := zero_mem_tuples J m hm
  have hexp := freqCount_char_expansion d J hJd P b m a hm X h
  rw [← add_sum_erase _ _ h0, supp_zero, charCoeff_zero, TJ_empty] at hexp
  push_cast at hexp ⊢
  rw [hexp]; ring

/-- **Pointwise discrepancy bound.** Since `∏ m_j^{-1} ≤ 1` and `|c_τ| = 1`:
`|freqCount - (∏ m_j^{-1}) 𝔖_d(h)| ≤ |T_d(X;h)/X - 𝔖_d(h)| + ∑_{τ ≠ 0} ‖T_{d,J'_τ}(X;h)‖`. -/
theorem freqCount_discrepancy_le (d : ℕ) (J : Finset ℕ) (hJd : J ⊆ range (d + 1))
    (P : ℕ → Polynomial ℤ) (b m a : ℕ → ℕ) (hm : ∀ j ∈ J, 1 ≤ m j) (X : ℝ) (h : ℕ) :
    |freqCount d J P b m a X h - (∏ j ∈ J, (1 / (m j : ℝ))) * Sd d h| ≤
      |T d X h / X - Sd d h| +
        ∑ τ ∈ (tuples J m).erase (fun _ => 0), ‖TJ d (supp J τ) (charOf P b m τ) X h‖ := by
  have hc0 : 0 ≤ ∏ j ∈ J, (1 / (m j : ℝ)) := prod_nonneg fun j _ => by positivity
  have hc1 : ∏ j ∈ J, (1 / (m j : ℝ)) ≤ 1 := by
    refine prod_le_one₀ (fun j _ => by positivity) fun j hj => ?_
    have : (1 : ℝ) ≤ m j := by exact_mod_cast hm j hj
    rw [div_le_one (by linarith)]; exact this
  have key := freqCount_sub_main d J hJd P b m a hm X h
  have hn : |freqCount d J P b m a X h - (∏ j ∈ J, (1 / (m j : ℝ))) * Sd d h| =
      ‖((freqCount d J P b m a X h - (∏ j ∈ J, (1 / (m j : ℝ))) * Sd d h : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hn, key]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc0]
    exact mul_le_of_le_one_left (abs_nonneg _) hc1
  · refine (norm_sum_le _ _).trans (sum_le_sum fun τ _ => ?_)
    rw [norm_mul, norm_mul, norm_charCoeff, mul_one]
    have : ‖∏ j ∈ J, (1 / (m j : ℂ))‖ = ∏ j ∈ J, (1 / (m j : ℝ)) := by
      rw [norm_prod]; refine prod_congr rfl fun j _ => ?_
      rw [norm_div, norm_one, Complex.norm_natCast]
    rw [this]
    exact mul_le_of_le_one_left (norm_nonneg _) hc1

end H4P.HL2a

#print axioms H4P.HL2a.indicator_eq_char_sum
#print axioms H4P.HL2a.nonresonant
#print axioms H4P.HL2a.prod_sum_tuples
#print axioms H4P.HL2a.freqCount_char_expansion
#print axioms H4P.HL2a.TJ_empty
#print axioms H4P.HL2a.nontrivial_tuple_props
#print axioms H4P.HL2a.freqCount_sub_main
#print axioms H4P.HL2a.freqCount_discrepancy_le
