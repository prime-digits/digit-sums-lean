import DigitSums.H1.SpecB7LargeBase

/-!
# D1220 / SB seat: Theorem 1.1(b7) and `cor:small-base-smooth-middle`(b),(c)

Paper 1 v4.3, l.176 (b7) and l.2480-2515 (corollary), proof l.2517-2521.

## Spec check (against the frozen `SpecB7LargeBase`, 19 Dec)
* `Spec_cor_small_base_smooth_middle_b` (Spec 3) matches part (b) (l.2492-2495): `θ ∈ (1/3, 1/2-ε)`,
  `ε ∈ (0,1/100)`, `ε' ∈ (0,(1-2θ)/4)`, `(q,W)=1` with `W = rad(br)`, `P^+(q) ≤ N^{1-2θ-ε'}`,
  `max_{y ≤ N} max_{(a,q)=1} |Δ_{f,F}([1,y];q,a)|` (Δ as l.66), constant uniform in the cell and in
  `t` ("uniformly in t ≥ 0", l.124). Reading choices: the cell lives on `[0, b^L)`, `L = ⌈log_b N⌉`.
* `Spec_cor_small_base_smooth_middle_c` (Spec 4) is WEAKER than part (c) (l.2496-2513): it sums only
  over `N^{1-2θ-ε'}`-smooth `q` with `(q,b)=1`, while (c) sums over the gap-free set
  `𝒬_gf(N,θ,ε')`, including `(q,b) > 1`. Hence `Spec_thm_smooth_moduli_level` (Spec 5 = Spec 3 ∧
  Spec 4) is weaker than the second sentence of (b7) (l.176, "extends ... to 𝒬_gf ... including
  (q,b)>1"). Below, `Spec_c_gf` states (c) faithfully and `Spec_b7_faithful` states (b7).
* All specs take `weightVal` as a parameter; they are the paper's statements for
  `weightVal = B7WireCore.stdWeightVal`.

## Main results of this file
* `smooth_mem_gf`: every `N^{1-2θ-ε'}`-smooth `q ≤ N^θ` lies in `𝒬_gf` (the parenthesis at l.2510),
  with no coprimality assumption.
* `spec4_of_spec_c_gf`: faithful (c) implies the frozen Spec 4.
* `spec5_of_b_c` / `spec5_of_b7_faithful`: (b7) as frozen (Spec 5) from (b) and (c). This is the
  whole of the paper's proof of (b7) (l.176 cites exactly (b),(c); l.2088).
-/

namespace D1220.SB

open SpecB7LargeBase Finset
open scoped Classical

set_option linter.unusedVariables false

/-- The ordered prime factors (with multiplicity) of the `b`-coprime part `q'` of `q`
(`q = q_b q'`, `q_b ∣ b^∞`, `(q',b)=1`). `Nat.primeFactorsList` is sorted nondecreasingly. -/
def coList (b q : ℕ) : List ℕ := q.primeFactorsList.filter (fun p => ¬ p ∣ b)

/-- `q'`, the part of `q` coprime to `b`. -/
def coPart (b q : ℕ) : ℕ := (coList b q).prod

/-- Gap condition on an ordered list `p_1 ≤ … ≤ p_k`: `p_m / ∏_{j<m} p_j ≤ G` for every `m`.
(The decomposition `l = l₁ ++ p :: l₂` says `p = p_m` and `l₁ = (p_1,…,p_{m-1})`.) -/
def GapLE (G : ℝ) (l : List ℕ) : Prop :=
  ∀ (l₁ : List ℕ) (p : ℕ) (l₂ : List ℕ), l = l₁ ++ p :: l₂ → (p : ℝ) / (l₁.prod : ℝ) ≤ G

/-- Membership in `𝒬_gf(N,θ,ε')` (l.2504-2508) for `q ≤ N^θ` (the range is imposed by the sum):
`q' = 1` or `max_m p_m / ∏_{j<m} p_j ≤ (N / q'^2) N^{-ε'}`. -/
def InQgf (N : ℕ) (ε' : ℝ) (b q : ℕ) : Prop :=
  coPart b q = 1 ∨
    GapLE ((N : ℝ) / ((coPart b q : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ (-ε')) (coList b q)

/-- **Faithful statement of `cor:small-base-smooth-middle`(c)** (l.2496-2513), `f ∈ {Λ, μ, λ}`:
power saving for `e(α s_b(n))` summed over all `q ≤ N^θ` in `𝒬_gf(N,θ,ε')`, including `(q,b) > 1`. -/
def Spec_c_gf
    (weightVal : ArithWeight → ℕ → ℝ)
    (b : ℕ) (hb : 2 ≤ b)
    (f : ArithWeight)
    (ε θ ε' α : ℝ)
    (hε : 0 < ε ∧ ε < 1 / 100)
    (hθ : 1 / 3 < θ ∧ θ < 1 / 2 - ε)
    (hε' : 0 < ε' ∧ ε' < (1 - 2 * θ) / 4)
    (hα : ∀ n : ℤ, ((b : ℝ) - 1) * α ≠ n) : Prop :=
  ∃ (c : ℝ), 0 < c ∧ ∃ (C : ℝ), 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
    ∑ q ∈ (Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ))).filter (fun q => InQgf N ε' b q),
      maxAPMod N q (sumAP (weightVal f) (fun n => e (α * (digitSum b n : ℝ)))) ≤
        C * (N : ℝ) ^ (1 - c)

/-- **Faithful statement of Theorem 1.1(b7)** (l.176): part (b) and the faithful part (c). -/
def Spec_b7_faithful
    (weightVal : ArithWeight → ℕ → ℝ)
    (b r d : ℕ) (hb : 2 ≤ b) (hr : 2 ≤ r) (hd : 1 ≤ d)
    (f : ArithWeight)
    (ε θ ε' A₀ α : ℝ)
    (hε : 0 < ε ∧ ε < 1 / 100)
    (hθ : 1 / 3 < θ ∧ θ < 1 / 2 - ε)
    (hε' : 0 < ε' ∧ ε' < (1 - 2 * θ) / 4)
    (hA₀ : 0 < A₀)
    (hα : ∀ n : ℤ, ((b : ℝ) - 1) * α ≠ n) : Prop :=
  Spec_cor_small_base_smooth_middle_b weightVal b r d hb hr hd f ε θ ε' A₀ hε hθ hε' hA₀ ∧
  Spec_c_gf weightVal b hb f ε θ ε' α hε hθ hε' hα

/-! ### Basic facts on `coList` -/

theorem mem_coList {b q p : ℕ} (h : p ∈ coList b q) : p.Prime ∧ p ∣ q ∧ ¬ p ∣ b := by
  unfold coList at h
  rw [List.mem_filter] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨Nat.prime_of_mem_primeFactorsList h1, Nat.dvd_of_mem_primeFactorsList h1, ?_⟩
  simpa using h2

theorem coPart_dvd (b q : ℕ) : coPart b q ∣ q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact dvd_zero _
  · have hs : (coList b q).Sublist q.primeFactorsList := List.filter_sublist
    have h := hs.prod_dvd_prod
    rw [Nat.prod_primeFactorsList hq.ne'] at h
    exact h

theorem coPart_pos (b q : ℕ) : 0 < coPart b q := by
  unfold coPart
  apply List.prod_pos
  intro p hp
  exact (mem_coList hp).1.pos

theorem coPart_coprime (b q : ℕ) : Nat.Coprime (coPart b q) b := by
  unfold coPart
  apply Nat.Coprime.symm
  apply Nat.coprime_list_prod_right_iff.mpr
  intro p hp
  obtain ⟨hpp, -, hpb⟩ := mem_coList hp
  exact ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hpb).symm

/-- Positivity of prefix products of `coList`. -/
theorem one_le_prod_of_prime {l : List ℕ} (hl : ∀ p ∈ l, p.Prime) : (1 : ℝ) ≤ (l.prod : ℝ) := by
  have : 0 < l.prod := List.prod_pos (fun p hp => (hl p hp).pos)
  exact_mod_cast this

/-! ### Every smooth modulus is gap-free (l.2510) -/

/-- If every element of `l` is a prime `≤ P` then `GapLE P l`. -/
theorem gapLE_of_le {P : ℝ} {l : List ℕ} (hl : ∀ p ∈ l, p.Prime ∧ (p : ℝ) ≤ P) : GapLE P l := by
  intro l₁ p l₂ hsplit
  have hp : p ∈ l := by rw [hsplit]; simp
  have hl₁ : ∀ x ∈ l₁, x.Prime := fun x hx => (hl x (by rw [hsplit]; simp [hx])).1
  have h1 := one_le_prod_of_prime hl₁
  have hp0 : (0 : ℝ) ≤ p := by positivity
  calc (p : ℝ) / (l₁.prod : ℝ) ≤ (p : ℝ) / 1 :=
        div_le_div_of_nonneg_left hp0 zero_lt_one h1
    _ = p := by simp
    _ ≤ P := (hl p hp).2

/-- `N^{1-2θ-ε'} ≤ (N / q'^2) N^{-ε'}` when `q' ≤ N^θ`. -/
theorem smooth_bound_le {N : ℕ} (hN : 1 ≤ N) {θ ε' : ℝ} {q' : ℝ} (hq0 : 0 < q')
    (hq : q' ≤ (N : ℝ) ^ θ) :
    (N : ℝ) ^ (1 - 2 * θ - ε') ≤ (N : ℝ) / q' ^ 2 * (N : ℝ) ^ (-ε') := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hsq : q' ^ 2 ≤ (N : ℝ) ^ (2 * θ) := by
    have : q' ^ 2 ≤ ((N : ℝ) ^ θ) ^ 2 := pow_le_pow_left₀ hq0.le hq 2
    calc q' ^ 2 ≤ ((N : ℝ) ^ θ) ^ 2 := this
      _ = (N : ℝ) ^ (2 * θ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; ring_nf
  have hlhs : (N : ℝ) ^ (1 - 2 * θ - ε') = (N : ℝ) / (N : ℝ) ^ (2 * θ) * (N : ℝ) ^ (-ε') := by
    rw [sub_eq_add_neg (1 - 2 * θ), Real.rpow_add hN0, Real.rpow_sub hN0, Real.rpow_one]
  rw [hlhs]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact div_le_div_of_nonneg_left hN0.le (by positivity) hsq

/-- **Proved (l.2510, first claim).** Every `N^{1-2θ-ε'}`-smooth modulus `1 ≤ q ≤ N^θ` lies in
`𝒬_gf(N,θ,ε')`; no coprimality with `b` is needed. -/
theorem smooth_mem_gf {N : ℕ} (hN : 1 ≤ N) {θ ε' : ℝ} {b q : ℕ} (hq1 : 1 ≤ q)
    (hq : (q : ℝ) ≤ (N : ℝ) ^ θ) (hs : isSmooth ((N : ℝ) ^ (1 - 2 * θ - ε')) q) :
    InQgf N ε' b q := by
  right
  have hq' : ((coPart b q : ℕ) : ℝ) ≤ (N : ℝ) ^ θ := by
    have : coPart b q ≤ q := Nat.le_of_dvd (by omega) (coPart_dvd b q)
    exact le_trans (by exact_mod_cast this) hq
  have hpos : (0 : ℝ) < ((coPart b q : ℕ) : ℝ) := by exact_mod_cast coPart_pos b q
  have hP := smooth_bound_le (ε' := ε') hN hpos hq'
  apply gapLE_of_le
  intro p hp
  obtain ⟨hpp, hpq, -⟩ := mem_coList hp
  exact ⟨hpp, le_trans (hs p hpp hpq) hP⟩

/-! ### Faithful (c) implies frozen Spec 4; (b7) assembly -/

theorem maxAPMod_nonneg (N q : ℕ) (term : ℕ → ℕ → ℕ → ℂ) : 0 ≤ maxAPMod N q term := by
  unfold maxAPMod
  exact Finset.le_fold_max _ |>.mpr (Or.inl le_rfl)

/-- **Proved.** The faithful part (c) implies the frozen (weaker) Spec 4. -/
theorem spec4_of_spec_c_gf
    {weightVal : ArithWeight → ℕ → ℝ} {b : ℕ} {hb : 2 ≤ b} {f : ArithWeight}
    {ε θ ε' α : ℝ} {hε : 0 < ε ∧ ε < 1 / 100} {hθ : 1 / 3 < θ ∧ θ < 1 / 2 - ε}
    {hε' : 0 < ε' ∧ ε' < (1 - 2 * θ) / 4} {hα : ∀ n : ℤ, ((b : ℝ) - 1) * α ≠ n}
    (h : Spec_c_gf weightVal b hb f ε θ ε' α hε hθ hε' hα) :
    Spec_cor_small_base_smooth_middle_c weightVal b hb f ε θ ε' α hε hθ hε' hα := by
  obtain ⟨c, hc, C, hC, hN⟩ := h
  refine ⟨c, hc, C, hC, fun N hN2 => le_trans ?_ (hN N hN2)⟩
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    obtain ⟨hqI, -, hsm⟩ := hq
    refine ⟨hqI, ?_⟩
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
    have hqN : q ≤ Nat.floor ((N : ℝ) ^ θ) := (Finset.mem_Icc.mp hqI).2
    have hqR : (q : ℝ) ≤ (N : ℝ) ^ θ :=
      (Nat.le_floor_iff (by positivity)).mp hqN
    exact smooth_mem_gf (by omega) hq1 hqR hsm
  · intro q _ _
    exact maxAPMod_nonneg _ _ _

/-- **(b7) as frozen (Spec 5) from `cor:small-base-smooth-middle`(b) and faithful (c).** -/
theorem spec5_of_b_c
    {weightVal : ArithWeight → ℕ → ℝ} {b r d : ℕ} {hb : 2 ≤ b} {hr : 2 ≤ r} {hd : 1 ≤ d}
    {f : ArithWeight} {ε θ ε' A₀ α : ℝ} {hε : 0 < ε ∧ ε < 1 / 100}
    {hθ : 1 / 3 < θ ∧ θ < 1 / 2 - ε} {hε' : 0 < ε' ∧ ε' < (1 - 2 * θ) / 4} {hA₀ : 0 < A₀}
    {hα : ∀ n : ℤ, ((b : ℝ) - 1) * α ≠ n}
    (hB : Spec_cor_small_base_smooth_middle_b weightVal b r d hb hr hd f ε θ ε' A₀ hε hθ hε' hA₀)
    (hC : Spec_c_gf weightVal b hb f ε θ ε' α hε hθ hε' hα) :
    Spec_thm_smooth_moduli_level weightVal b r d hb hr hd f ε θ ε' A₀ α hε hθ hε' hA₀ hα :=
  ⟨hB, spec4_of_spec_c_gf hC⟩

/-- **(b7) faithful ⇒ (b7) frozen.** -/
theorem spec5_of_b7_faithful
    {weightVal : ArithWeight → ℕ → ℝ} {b r d : ℕ} {hb : 2 ≤ b} {hr : 2 ≤ r} {hd : 1 ≤ d}
    {f : ArithWeight} {ε θ ε' A₀ α : ℝ} {hε : 0 < ε ∧ ε < 1 / 100}
    {hθ : 1 / 3 < θ ∧ θ < 1 / 2 - ε} {hε' : 0 < ε' ∧ ε' < (1 - 2 * θ) / 4} {hA₀ : 0 < A₀}
    {hα : ∀ n : ℤ, ((b : ℝ) - 1) * α ≠ n}
    (h : Spec_b7_faithful weightVal b r d hb hr hd f ε θ ε' A₀ α hε hθ hε' hA₀ hα) :
    Spec_thm_smooth_moduli_level weightVal b r d hb hr hd f ε θ ε' A₀ α hε hθ hε' hA₀ hα :=
  spec5_of_b_c h.1 h.2

end D1220.SB

#print axioms D1220.SB.smooth_mem_gf
#print axioms D1220.SB.spec4_of_spec_c_gf
#print axioms D1220.SB.spec5_of_b_c
#print axioms D1220.SB.spec5_of_b7_faithful
