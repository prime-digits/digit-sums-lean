/-
  ReadB/Scale.lean — lem:scale (paper §6.2), in an exact discrete form.

  The paper hides each coordinate independently with probability θ and uses the identity
  θG'(θ) - G(θ) = T(θ).  Here the hidden set U is uniform among the m-subsets of [n], and the
  identity becomes its exact discrete analogue (Han's identity with remainder)
      (m-1) Φ(m) - m Φ(m-1) = T̄(m),
  where Φ(m) = E_{|V|=m} H(X_V | X_{V^c}, t(X)) and T̄(m) = E_{|V|=m} TC(X_V | X_{V^c}, t(X)).
  Hence Φ(m)/m - Φ(m-1)/(m-1) = T̄(m)/(m(m-1)), and averaging over m ∈ (a, b] with weight
  1/(m-1) gives a size m with Σ_J T̄_J(m)/m ≤ (#J) log 2 / log(b/a).  (Recorded as a deviation in
  STATUS.md; the statement of thm:rect is unaffected.)

  All laws are uniform on finite sets: for X uniform on E, given (X_{V^c}, t(X)) = (x_{V^c}, t(x)),
  X is uniform on the fiber `fib E t V x`.
-/
import Mathlib
import ReadB.Charge

open Finset Real

namespace ReadB

variable {n : ℕ} {τ : Type*} [DecidableEq τ]

/-- Key of `x` for the hidden set `V`: its bits off `V` and its terms. -/
def vkey (t : (Fin n → Bool) → τ) (V : Finset (Fin n)) (x : Fin n → Bool) :
    (Fin n → Bool) × τ :=
  (fun i => if i ∈ V then false else x i, t x)

/-- The fiber of `x`: words of `E` agreeing with `x` off `V` with the same terms. -/
def fib (E : Finset (Fin n → Bool)) (t : (Fin n → Bool) → τ) (V : Finset (Fin n))
    (x : Fin n → Bool) : Finset (Fin n → Bool) :=
  E.filter fun y => vkey t V y = vkey t V x

theorem mem_fib {E : Finset (Fin n → Bool)} {t : (Fin n → Bool) → τ} {V : Finset (Fin n)}
    {x y : Fin n → Bool} : y ∈ fib E t V x ↔ y ∈ E ∧ (∀ i ∉ V, y i = x i) ∧ t y = t x := by
  simp only [fib, vkey, mem_filter, Prod.mk.injEq, funext_iff]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, fun i hi => ?_, h2⟩
    have := h1 i; simpa [hi] using this
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, fun i => ?_, h2⟩
    by_cases hi : i ∈ V
    · simp [hi]
    · simp [hi, h1 i hi]

theorem self_mem_fib {E : Finset (Fin n → Bool)} {t : (Fin n → Bool) → τ} {V : Finset (Fin n)}
    {x : Fin n → Bool} (hx : x ∈ E) : x ∈ fib E t V x := mem_filter.2 ⟨hx, rfl⟩

theorem fib_nonempty {E : Finset (Fin n → Bool)} {t : (Fin n → Bool) → τ} {V : Finset (Fin n)}
    {x : Fin n → Bool} (hx : x ∈ E) : (fib E t V x).Nonempty := ⟨x, self_mem_fib hx⟩

theorem fib_eq_of_mem {E : Finset (Fin n → Bool)} {t : (Fin n → Bool) → τ} {V : Finset (Fin n)}
    {x y : Fin n → Bool} (hy : y ∈ fib E t V x) : fib E t V y = fib E t V x := by
  unfold fib; rw [(mem_filter.1 hy).2]

theorem fib_erase (E : Finset (Fin n → Bool)) (t : (Fin n → Bool) → τ) (V : Finset (Fin n))
    (i : Fin n) (x : Fin n → Bool) :
    fib E t (V.erase i) x = (fib E t V x).filter fun y => y i = x i := by
  ext y
  simp only [mem_filter, mem_fib, mem_erase]
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨⟨h0, fun j hj => h1 j (fun h => hj h.2), h2⟩, h1 i (fun h => h.1 rfl)⟩
  · rintro ⟨⟨h0, h1, h2⟩, h3⟩
    refine ⟨h0, fun j hj => ?_, h2⟩
    by_cases hji : j = i
    · rw [hji]; exact h3
    · exact h1 j (fun h => hj ⟨hji, h⟩)

/-- `H(X_V | X_{V^c}, t(X)) = E log |fiber|`. -/
noncomputable def phi (E : Finset (Fin n → Bool)) (t : (Fin n → Bool) → τ) (V : Finset (Fin n)) :
    ℝ :=
  (E.card : ℝ)⁻¹ * ∑ x ∈ E, Real.log (fib E t V x).card

/-- `TC(X_V | X_{V^c}, t(X)) = E TC(uniform law on the fiber)`. -/
noncomputable def Tv (E : Finset (Fin n → Bool)) (t : (Fin n → Bool) → τ) (V : Finset (Fin n)) :
    ℝ :=
  (E.card : ℝ)⁻¹ * ∑ x ∈ E, TC (fib E t V x)

theorem Tv_nonneg (E : Finset (Fin n → Bool)) (t : (Fin n → Bool) → τ) (V : Finset (Fin n)) :
    0 ≤ Tv E t V := by
  unfold Tv
  apply mul_nonneg (by positivity)
  apply sum_nonneg
  intro x hx
  exact TC_nonneg _ (fib_nonempty hx)

theorem phi_nonneg (E : Finset (Fin n → Bool)) (t : (Fin n → Bool) → τ) (V : Finset (Fin n)) :
    0 ≤ phi E t V := by
  unfold phi
  apply mul_nonneg (by positivity)
  apply sum_nonneg
  intro x hx
  apply Real.log_nonneg
  exact_mod_cast (fib_nonempty (t := t) (V := V) hx).card_pos

theorem card_fib_le (E : Finset (Fin n → Bool)) (t : (Fin n → Bool) → τ) (V : Finset (Fin n))
    (x : Fin n → Bool) : (fib E t V x).card ≤ 2 ^ V.card := by
  have h : Set.InjOn (fun y : Fin n → Bool => fun i : V => y i) (fib E t V x) := by
    intro y hy z hz hyz
    funext i
    by_cases hi : i ∈ V
    · exact congrFun hyz ⟨i, hi⟩
    · rw [(mem_fib.1 hy).2.1 i hi, (mem_fib.1 hz).2.1 i hi]
  calc (fib E t V x).card ≤ (univ : Finset (V → Bool)).card :=
        card_le_card_of_injOn _ (fun _ _ => mem_univ _) h
    _ = 2 ^ V.card := by simp [Fintype.card_fun]

theorem phi_le (E : Finset (Fin n → Bool)) (hE : E.Nonempty) (t : (Fin n → Bool) → τ)
    (V : Finset (Fin n)) : phi E t V ≤ V.card * Real.log 2 := by
  have hc : (0 : ℝ) < E.card := by exact_mod_cast hE.card_pos
  unfold phi
  rw [inv_mul_le_iff₀ hc]
  calc ∑ x ∈ E, Real.log (fib E t V x).card ≤ ∑ x ∈ E, (V.card * Real.log 2) := by
        apply sum_le_sum; intro x hx
        rw [← Real.log_pow]
        apply Real.log_le_log (by exact_mod_cast (fib_nonempty (t := t) (V := V) hx).card_pos)
        exact_mod_cast card_fib_le E t V x
    _ = E.card * (V.card * Real.log 2) := by rw [sum_const, nsmul_eq_mul]

/-- One-site step: `φ(V) - φ(V ∖ i) = H(X_i | X_{V^c}, t)` for `i ∈ V`. -/
theorem phi_sub_erase (E : Finset (Fin n → Bool)) (hE : E.Nonempty) (t : (Fin n → Bool) → τ)
    (V : Finset (Fin n)) (i : Fin n) :
    phi E t V - phi E t (V.erase i)
      = (E.card : ℝ)⁻¹ * ∑ x ∈ E, binEntropy (marg (fib E t V x) i) := by
  unfold phi
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  have h1 : ∀ x ∈ E, Real.log (fib E t V x).card - Real.log (fib E t (V.erase i) x).card
      = - Real.log (margAt (fib E t V x) i (x i)) := by
    intro x hx
    have hne := fib_nonempty (t := t) (V := V) hx
    have hpos : (0 : ℝ) < (fib E t V x).card := by exact_mod_cast hne.card_pos
    have hm : margAt (fib E t V x) i (x i)
        = ((fib E t (V.erase i) x).card : ℝ) / (fib E t V x).card := by
      rw [fib_erase, margAt_eq]
      cases hxi : x i
      · simp only [Bool.false_eq_true, if_false]; rw [one_sub_marg _ hne]
      · simp only [if_true]; rfl
    have hpos' : (0 : ℝ) < (fib E t (V.erase i) x).card := by
      exact_mod_cast (fib_nonempty (t := t) (V := V.erase i) hx).card_pos
    rw [hm, Real.log_div hpos'.ne' hpos.ne']; ring
  rw [sum_congr rfl h1]
  -- tower over fibers
  rw [sum_tower E (vkey t V)]
  apply sum_congr rfl
  intro x hx
  change (∑ y ∈ fib E t V x, -Real.log (margAt (fib E t V y) i (y i))) / ((fib E t V x).card : ℝ)
    = binEntropy (marg (fib E t V x) i)
  have hne := fib_nonempty (t := t) (V := V) hx
  have hpos : (0 : ℝ) < (fib E t V x).card := by exact_mod_cast hne.card_pos
  rw [sum_congr rfl fun y hy => by rw [fib_eq_of_mem hy], sum_neg_distrib,
    sum_log_margAt _ hne i]
  field_simp

/-- At a coordinate outside `V` the fiber is constant, so its binary entropy vanishes. -/
theorem binEntropy_marg_fib_out (E : Finset (Fin n → Bool)) (t : (Fin n → Bool) → τ)
    (V : Finset (Fin n)) {x : Fin n → Bool} (hx : x ∈ E) {i : Fin n} (hi : i ∉ V) :
    binEntropy (marg (fib E t V x) i) = 0 := by
  rw [binEntropy_eq_zero]
  unfold marg
  have hpos : (0 : ℝ) < (fib E t V x).card := by
    exact_mod_cast (fib_nonempty (t := t) (V := V) hx).card_pos
  cases hxi : x i
  · left
    have : (fib E t V x).filter (fun y => y i = true) = ∅ := by
      apply filter_false_of_mem; intro y hy; rw [(mem_fib.1 hy).2.1 i hi, hxi]; simp
    rw [this]; simp
  · right
    have : (fib E t V x).filter (fun y => y i = true) = fib E t V x := by
      apply filter_true_of_mem; intro y hy; rw [(mem_fib.1 hy).2.1 i hi, hxi]
    rw [this, div_self hpos.ne']

/-- **Han's identity with remainder:** `(|V| - 1) φ(V) - Σ_{i∈V} φ(V∖i) = T(V)`. -/
theorem han_identity (E : Finset (Fin n → Bool)) (hE : E.Nonempty) (t : (Fin n → Bool) → τ)
    (V : Finset (Fin n)) :
    ((V.card : ℝ) - 1) * phi E t V - ∑ i ∈ V, phi E t (V.erase i) = Tv E t V := by
  have h : ∑ i ∈ V, (phi E t V - phi E t (V.erase i)) = Tv E t V + phi E t V := by
    rw [sum_congr rfl fun i _ => phi_sub_erase E hE t V i, ← mul_sum, sum_comm]
    unfold Tv phi
    rw [← mul_add, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro x hx
    unfold TC
    have : ∑ i ∈ V, binEntropy (marg (fib E t V x) i) = ∑ i, binEntropy (marg (fib E t V x) i) := by
      rw [← sum_subset (subset_univ V)]
      intro i _ hi; exact binEntropy_marg_fib_out E t V hx hi
    rw [this]; ring
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at h
  linarith

/-! ## Averaging over the m-subsets -/

theorem sum_erase_powersetCard (f : Finset (Fin n) → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ V ∈ powersetCard m (univ : Finset (Fin n)), ∑ i ∈ V, f (V.erase i)
      = ((n : ℝ) - (m - 1 : ℕ)) * ∑ W ∈ powersetCard (m - 1) (univ : Finset (Fin n)), f W := by
  classical
  have h1 : ∀ V ∈ powersetCard m (univ : Finset (Fin n)), ∑ i ∈ V, f (V.erase i)
      = ∑ i, (if i ∈ V then f (V.erase i) else 0) := by
    intro V _; rw [sum_ite_mem, univ_inter]
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ i : Fin n, ∑ V ∈ powersetCard m (univ : Finset (Fin n)),
      (if i ∈ V then f (V.erase i) else 0)
      = ∑ W ∈ powersetCard (m - 1) (univ : Finset (Fin n)), (if i ∈ W then 0 else f W) := by
    intro i
    have e2 : ∑ W ∈ powersetCard (m - 1) (univ : Finset (Fin n)), (if i ∈ W then 0 else f W)
        = ∑ W ∈ (powersetCard (m - 1) (univ : Finset (Fin n))).filter (fun W => i ∉ W), f W := by
      rw [sum_filter]; exact sum_congr rfl fun W _ => by by_cases h : i ∈ W <;> simp [h]
    rw [← sum_filter, e2]
    apply sum_nbij' (fun V => V.erase i) (fun W => insert i W)
    · intro V hV
      obtain ⟨hV1, hV2⟩ := mem_filter.1 hV
      rw [mem_filter, mem_powersetCard] at *
      refine ⟨⟨subset_univ _, ?_⟩, fun h => (notMem_erase i V) h⟩
      rw [card_erase_of_mem hV2, hV1.2]
    · intro W hW
      obtain ⟨hW1, hW2⟩ := mem_filter.1 hW
      rw [mem_filter, mem_powersetCard]
      refine ⟨⟨subset_univ _, ?_⟩, mem_insert_self i W⟩
      rw [card_insert_of_notMem hW2, (mem_powersetCard.1 hW1).2]; omega
    · intro V hV; exact insert_erase (mem_filter.1 hV).2
    · intro W hW; exact erase_insert (mem_filter.1 hW).2
    · intro V hV; rfl
  rw [sum_congr rfl fun i _ => h2 i, sum_comm]
  rw [mul_sum]
  apply sum_congr rfl
  intro W hW
  have hc : (univ.filter fun i : Fin n => i ∉ W).card = n - (m - 1) := by
    rw [filter_not, filter_mem_eq_inter, univ_inter, ← compl_eq_univ_sdiff, card_compl,
      Fintype.card_fin, (mem_powersetCard.1 hW).2]
  have : ∑ i : Fin n, (if i ∈ W then 0 else f W) = ∑ i ∈ univ.filter (fun i : Fin n => i ∉ W), f W := by
    rw [sum_filter]; exact sum_congr rfl fun x _ => by by_cases h : x ∈ W <;> simp [h]
  rw [this, sum_const, nsmul_eq_mul, hc]
  have hle : m - 1 ≤ n := by
    have := card_le_univ W; rw [(mem_powersetCard.1 hW).2, Fintype.card_fin] at this; exact this
  rw [Nat.cast_sub hle]

/-- `Φ(m) = E_{|V|=m} H(X_V | X_{V^c}, t)`. -/
noncomputable def Phi (E : Finset (Fin n → Bool)) (t : (Fin n → Bool) → τ) (m : ℕ) : ℝ :=
  ((n.choose m : ℕ) : ℝ)⁻¹ * ∑ V ∈ powersetCard m (univ : Finset (Fin n)), phi E t V

/-- `T̄(m) = E_{|V|=m} TC(X_V | X_{V^c}, t)`. -/
noncomputable def Tbar (E : Finset (Fin n → Bool)) (t : (Fin n → Bool) → τ) (m : ℕ) : ℝ :=
  ((n.choose m : ℕ) : ℝ)⁻¹ * ∑ V ∈ powersetCard m (univ : Finset (Fin n)), Tv E t V

theorem Tbar_nonneg (E : Finset (Fin n → Bool)) (t : (Fin n → Bool) → τ) (m : ℕ) :
    0 ≤ Tbar E t m :=
  mul_nonneg (by positivity) (sum_nonneg fun V _ => Tv_nonneg E t V)

theorem Phi_nonneg (E : Finset (Fin n → Bool)) (t : (Fin n → Bool) → τ) (m : ℕ) :
    0 ≤ Phi E t m :=
  mul_nonneg (by positivity) (sum_nonneg fun V _ => phi_nonneg E t V)

theorem Phi_le (E : Finset (Fin n → Bool)) (hE : E.Nonempty) (t : (Fin n → Bool) → τ) {m : ℕ}
    (hm : m ≤ n) : Phi E t m ≤ m * Real.log 2 := by
  unfold Phi
  have hc : (0 : ℝ) < (n.choose m : ℕ) := by exact_mod_cast Nat.choose_pos hm
  rw [inv_mul_le_iff₀ hc]
  calc ∑ V ∈ powersetCard m (univ : Finset (Fin n)), phi E t V
      ≤ ∑ V ∈ powersetCard m (univ : Finset (Fin n)), (m * Real.log 2) := by
        apply sum_le_sum; intro V hV
        have := phi_le E hE t V; rwa [(mem_powersetCard.1 hV).2] at this
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]

/-- **Averaged Han identity:** `(m-1) Φ(m) - m Φ(m-1) = T̄(m)` for `1 ≤ m ≤ n`. -/
theorem han_avg (E : Finset (Fin n → Bool)) (hE : E.Nonempty) (t : (Fin n → Bool) → τ) {m : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    ((m : ℝ) - 1) * Phi E t m - m * Phi E t (m - 1) = Tbar E t m := by
  have hsum := sum_congr rfl fun V (hV : V ∈ powersetCard m (univ : Finset (Fin n))) =>
    han_identity E hE t V
  rw [sum_sub_distrib, sum_erase_powersetCard _ hm1] at hsum
  have hcard : ∀ V ∈ powersetCard m (univ : Finset (Fin n)),
      ((V.card : ℝ) - 1) * phi E t V = ((m : ℝ) - 1) * phi E t V := by
    intro V hV; rw [(mem_powersetCard.1 hV).2]
  rw [sum_congr rfl hcard, ← mul_sum] at hsum
  have hc : (0 : ℝ) < (n.choose m : ℕ) := by exact_mod_cast Nat.choose_pos hmn
  have hc' : (0 : ℝ) < (n.choose (m - 1) : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
  -- C(n,m) m = C(n,m-1) (n-m+1)
  have hch : ((n.choose m : ℕ) : ℝ) * m = ((n.choose (m - 1) : ℕ) : ℝ) * ((n : ℝ) - (m - 1 : ℕ)) := by
    have := Nat.choose_succ_right_eq n (m - 1)
    rw [Nat.sub_add_cancel hm1] at this
    have h2 : ((n - (m - 1) : ℕ) : ℝ) = (n : ℝ) - (m - 1 : ℕ) := Nat.cast_sub (by omega)
    rw [← h2]; exact_mod_cast this
  unfold Phi Tbar
  rw [← hsum]
  have hm' : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1]; simp
  set S := ∑ V ∈ powersetCard m (univ : Finset (Fin n)), phi E t V
  set S' := ∑ W ∈ powersetCard (m - 1) (univ : Finset (Fin n)), phi E t W
  set C := ((n.choose m : ℕ) : ℝ)
  set C' := ((n.choose (m - 1) : ℕ) : ℝ)
  have key : (m : ℝ) * (C'⁻¹ * S') = C⁻¹ * (((n : ℝ) - (m - 1 : ℕ)) * S') := by
    rw [← div_eq_inv_mul, ← div_eq_inv_mul, mul_div_assoc', div_eq_div_iff hc'.ne' hc.ne']
    linear_combination S' * hch
  rw [key]; ring

/-- Telescoping: `∑_{m ∈ (a,b]} T̄(m)/(m(m-1)) ≤ log 2`. -/
theorem sum_Tbar_le (E : Finset (Fin n → Bool)) (hE : E.Nonempty) (t : (Fin n → Bool) → τ)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ n) :
    ∑ m ∈ Ioc a b, Tbar E t m / ((m : ℝ) * (m - 1)) ≤ Real.log 2 := by
  have key : ∀ c, a ≤ c → c ≤ n →
      ∑ m ∈ Ioc a c, Tbar E t m / ((m : ℝ) * (m - 1)) = Phi E t c / c - Phi E t a / a := by
    intro c hac hcn
    induction c, hac using Nat.le_induction with
    | base => simp
    | succ c hac ih =>
      rw [sum_Ioc_succ_top hac, ih (by omega)]
      have h := han_avg E hE t (m := c + 1) (by omega) hcn
      simp only [Nat.add_sub_cancel] at h
      have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
      push_cast at h ⊢
      simp only [add_sub_cancel_right] at h ⊢
      rw [← h]
      field_simp
      ring
  rw [key b hab hb]
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have h1 : Phi E t b / b ≤ Real.log 2 := by
    rw [div_le_iff₀ hb0]; have := Phi_le E hE t hb; linarith
  have h2 : 0 ≤ Phi E t a / a := div_nonneg (Phi_nonneg E t a) ha0.le
  linarith

/-- `∑_{m ∈ (a,b]} 1/(m-1) ≥ log(b/a)`. -/
theorem log_le_sum_inv {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log ((b : ℝ) / a) ≤ ∑ m ∈ Ioc a b, 1 / ((m : ℝ) - 1) := by
  induction b, hab using Nat.le_induction with
  | base =>
    have : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    simp [div_self this.ne']
  | succ c hac ih =>
    rw [sum_Ioc_succ_top hac]
    have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
    have hstep : Real.log (((c + 1 : ℕ) : ℝ) / a) ≤ Real.log ((c : ℝ) / a) + 1 / c := by
      rw [Real.log_div (by positivity) ha0.ne', Real.log_div hc0.ne' ha0.ne']
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (c + 1) / c by positivity)
      rw [Real.log_div (by positivity) hc0.ne'] at this
      push_cast
      have e : ((c : ℝ) + 1) / c - 1 = 1 / c := by field_simp; ring
      linarith
    have : (1 : ℝ) / (((c + 1 : ℕ) : ℝ) - 1) = 1 / c := by push_cast; ring
    rw [this]; linarith

/-- **lem:scale (discrete form).** For any finite family of term maps `t_J` and any
`1 ≤ a < b ≤ n` there is a size `m ∈ (a, b]` with `∑_J T̄_J(m)/m ≤ #J · log 2 / log(b/a)`. -/
theorem scale {ι : Type*} [Fintype ι] (E : Finset (Fin n → Bool)) (hE : E.Nonempty)
    (tf : ι → (Fin n → Bool) → τ) {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ n) :
    ∃ m, a < m ∧ m ≤ b ∧
      ∑ J, Tbar E (tf J) m / m ≤ Fintype.card ι * Real.log 2 / Real.log ((b : ℝ) / a) := by
  have hne : (Ioc a b).Nonempty := ⟨b, mem_Ioc.2 ⟨hab, le_rfl⟩⟩
  obtain ⟨m, hm, hmin⟩ := exists_min_image (Ioc a b) (fun m => ∑ J, Tbar E (tf J) m / m) hne
  obtain ⟨hm1, hm2⟩ := mem_Ioc.1 hm
  refine ⟨m, hm1, hm2, ?_⟩
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hlog : 0 < Real.log ((b : ℝ) / a) := by
    apply Real.log_pos; rw [one_lt_div ha0]; exact_mod_cast hab
  rw [le_div_iff₀ hlog]
  have hH := log_le_sum_inv ha hab.le
  have hs0 : 0 ≤ ∑ J, Tbar E (tf J) m / m :=
    sum_nonneg fun J _ => div_nonneg (Tbar_nonneg _ _ _) (Nat.cast_nonneg _)
  calc (∑ J, Tbar E (tf J) m / m) * Real.log ((b : ℝ) / a)
      ≤ (∑ J, Tbar E (tf J) m / m) * ∑ m' ∈ Ioc a b, 1 / ((m' : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hH hs0
    _ = ∑ m' ∈ Ioc a b, (∑ J, Tbar E (tf J) m / m) * (1 / ((m' : ℝ) - 1)) := by rw [mul_sum]
    _ ≤ ∑ m' ∈ Ioc a b, (∑ J, Tbar E (tf J) m' / m') * (1 / ((m' : ℝ) - 1)) := by
        apply sum_le_sum; intro m' hm'
        have h1 : (1 : ℝ) < m' := by exact_mod_cast (show 1 < m' by have := (mem_Ioc.1 hm').1; omega)
        exact mul_le_mul_of_nonneg_right (hmin m' hm') (by have : (0:ℝ) < m' - 1 := by linarith
                                                           positivity)
    _ = ∑ J, ∑ m' ∈ Ioc a b, Tbar E (tf J) m' / ((m' : ℝ) * (m' - 1)) := by
        rw [sum_comm]; apply sum_congr rfl; intro m' _
        rw [sum_mul]; apply sum_congr rfl; intro J _
        rw [div_mul_div_comm, mul_one]
    _ ≤ ∑ _J : ι, Real.log 2 := sum_le_sum fun J _ => sum_Tbar_le E hE (tf J) ha hab.le hb
    _ = Fintype.card ι * Real.log 2 := by rw [sum_const, card_univ, nsmul_eq_mul]

/-! ## The fiber entropy with no term revealed -/

/-- `H(X_V | X_{V^c}) ≥ log |E| - (n - |V|) log 2`. -/
theorem phi_unit_ge (E : Finset (Fin n → Bool)) (hE : E.Nonempty) (V : Finset (Fin n)) :
    Real.log E.card - ((n : ℝ) - V.card) * Real.log 2 ≤ phi E (fun _ => ()) V := by
  classical
  set t : (Fin n → Bool) → Unit := fun _ => ()
  have hc : (0 : ℝ) < E.card := by exact_mod_cast hE.card_pos
  set img := E.image (vkey t V) with himg
  set K := (img.card : ℝ) with hK
  have hK0 : 0 < K := by
    rw [hK]; exact_mod_cast (hE.image _).card_pos
  have hfpos : ∀ x ∈ E, (0 : ℝ) < (fib E t V x).card := fun x hx => by
    exact_mod_cast (fib_nonempty (t := t) (V := V) hx).card_pos
  set Q : (Fin n → Bool) → ℝ := fun x => ((fib E t V x).card * K)⁻¹ with hQ
  have hQ1 : ∑ x ∈ E, Q x = 1 := by
    rw [← sum_fiberwise_of_maps_to (s := E) (t := img) (g := vkey t V)
      (fun x hx => mem_image_of_mem _ hx)]
    have : ∀ k ∈ img, ∑ x ∈ E.filter (fun x => vkey t V x = k), Q x = K⁻¹ := by
      intro k hk
      obtain ⟨x0, hx0, rfl⟩ := mem_image.1 hk
      have hfx : ∀ x ∈ E.filter (fun x => vkey t V x = vkey t V x0), Q x
          = ((fib E t V x0).card * K)⁻¹ := by
        intro x hx; simp only [hQ]; unfold fib; rw [(mem_filter.1 hx).2]
      rw [sum_congr rfl hfx, sum_const, nsmul_eq_mul]
      change ((fib E t V x0).card : ℝ) * ((fib E t V x0).card * K)⁻¹ = K⁻¹
      have := hfpos x0 hx0
      field_simp
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul, ← hK]
    field_simp
  have hG := gibbs E (fun _ => (E.card : ℝ)⁻¹) Q (fun _ _ => by positivity)
    (by rw [sum_const, nsmul_eq_mul]; field_simp) (fun x hx => by have := hfpos x hx; positivity)
    hQ1.le (fun x hx _ => by have := hfpos x hx; positivity)
  have hexp : ∀ x ∈ E, (E.card : ℝ)⁻¹ * Real.log ((E.card : ℝ)⁻¹ / Q x)
      = (E.card : ℝ)⁻¹ * (Real.log (fib E t V x).card + Real.log K - Real.log E.card) := by
    intro x hx
    have := hfpos x hx
    congr 1
    simp only [hQ]
    rw [div_inv_eq_mul, Real.log_mul (by positivity) (by positivity), Real.log_mul this.ne' hK0.ne',
      Real.log_inv]
    ring
  rw [sum_congr rfl hexp, ← mul_sum, sum_sub_distrib, sum_add_distrib, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at hG
  -- K ≤ 2^{n - |V|}
  have hKle : img.card ≤ 2 ^ (Vᶜ).card := by
    have hinj : Set.InjOn (fun k : (Fin n → Bool) × Unit => fun i : (Vᶜ : Finset (Fin n)) => k.1 i)
        img := by
      intro k hk k' hk' h
      obtain ⟨x, _, rfl⟩ := mem_image.1 hk
      obtain ⟨x', _, rfl⟩ := mem_image.1 hk'
      simp only [vkey, Prod.mk.injEq, and_true]
      funext i
      by_cases hi : i ∈ V
      · simp [hi]
      · have := congrFun h ⟨i, mem_compl.2 hi⟩; simpa [vkey, hi] using this
    calc img.card ≤ (univ : Finset ((Vᶜ : Finset (Fin n)) → Bool)).card :=
          card_le_card_of_injOn _ (fun _ _ => mem_univ _) hinj
      _ = 2 ^ (Vᶜ).card := by rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  have hlogK : Real.log K ≤ ((n : ℝ) - V.card) * Real.log 2 := by
    rw [hK]
    calc Real.log (img.card : ℝ) ≤ Real.log ((2 : ℝ) ^ (Vᶜ).card) := by
          apply Real.log_le_log (by exact_mod_cast (hE.image _).card_pos)
          exact_mod_cast hKle
      _ = ((n : ℝ) - V.card) * Real.log 2 := by
          have hV : V.card ≤ n := by simpa using card_le_univ V
          rw [Real.log_pow, card_compl, Fintype.card_fin, Nat.cast_sub hV]
  unfold phi
  have e : (E.card : ℝ)⁻¹ * (∑ x ∈ E, Real.log (fib E t V x).card + E.card * Real.log K
      - E.card * Real.log E.card)
      = (E.card : ℝ)⁻¹ * ∑ x ∈ E, Real.log (fib E t V x).card + Real.log K - Real.log E.card := by
    field_simp
  rw [e] at hG
  linarith

/-- `Φ_∅(m) ≥ log |E| - (n - m) log 2` (the first half of eq:scale). -/
theorem Phi_unit_ge (E : Finset (Fin n → Bool)) (hE : E.Nonempty) {m : ℕ} (hm : m ≤ n) :
    Real.log E.card - ((n : ℝ) - m) * Real.log 2 ≤ Phi E (fun _ => ()) m := by
  unfold Phi
  have hc : (0 : ℝ) < (n.choose m : ℕ) := by exact_mod_cast Nat.choose_pos hm
  rw [le_inv_mul_iff₀ hc]
  calc ((n.choose m : ℕ) : ℝ) * (Real.log E.card - ((n : ℝ) - m) * Real.log 2)
      = ∑ _V ∈ powersetCard m (univ : Finset (Fin n)),
          (Real.log E.card - ((n : ℝ) - m) * Real.log 2) := by
        rw [sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]
    _ ≤ _ := by
        apply sum_le_sum; intro V hV
        have := phi_unit_ge E hE V; rwa [(mem_powersetCard.1 hV).2] at this

end ReadB
