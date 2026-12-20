/-
  ReadB/Tail.lean — lem:tail (paper §6.4), finitary form at one length n.

  Setting: X uniform on E ⊆ {0,1}^n, k private term maps t_j with tested sets S(t_j x), the hidden
  set V uniform among the m-subsets of [n] (Scale.lean), and J uniform among the (k-l)-subsets of
  [k] (the revealed terms).  We prove, for every B, every β > 0 with d²(l/k)^d ≤ β² for all d > B,
  and all 0 < σ < η/2 < 1/4,
      l (Ḡ_l - Ḡ_{l-1}) ≤ 2B (Ḡ_l + T̃_l) + √8 β m + l (m h(η) + T̃_l/σ + 4mσ/η²),
  where Ḡ_l = E_J Φ_{t_J}(m) and T̃_l = E_J T̄_{t_J}(m).  Dividing by μ = m and letting n → ∞
  gives eq:tail of the paper.
-/
import Mathlib
import ReadB.Scale
import ReadB.Elementary

open Finset Real

namespace ReadB

/-! ## Uniform subsets of a finite set -/

section Subsets

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Double counting: adding one index to an `r`-set. -/
theorem sum_insert_powersetCard (f : Finset α → ℝ) (r : ℕ) :
    ∑ J ∈ powersetCard r (univ : Finset α), ∑ j ∈ univ.filter (fun j => j ∉ J), f (insert j J)
      = ((r : ℝ) + 1) * ∑ J ∈ powersetCard (r + 1) (univ : Finset α), f J := by
  have h1 : ∀ J ∈ powersetCard r (univ : Finset α),
      ∑ j ∈ univ.filter (fun j => j ∉ J), f (insert j J)
      = ∑ j, (if j ∈ J then 0 else f (insert j J)) := by
    intro J _; rw [sum_filter]; exact sum_congr rfl fun j _ => by by_cases h : j ∈ J <;> simp [h]
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ j : α, ∑ J ∈ powersetCard r (univ : Finset α), (if j ∈ J then 0 else f (insert j J))
      = ∑ J ∈ powersetCard (r + 1) (univ : Finset α), (if j ∈ J then f J else 0) := by
    intro j
    have e1 : ∑ J ∈ powersetCard r (univ : Finset α), (if j ∈ J then 0 else f (insert j J))
        = ∑ J ∈ (powersetCard r (univ : Finset α)).filter (fun J => j ∉ J), f (insert j J) := by
      rw [sum_filter]; exact sum_congr rfl fun J _ => by by_cases h : j ∈ J <;> simp [h]
    rw [e1, ← sum_filter]
    apply sum_nbij' (fun J => insert j J) (fun J' => J'.erase j)
    · intro J hJ
      obtain ⟨hJ1, hJ2⟩ := mem_filter.1 hJ
      rw [mem_filter, mem_powersetCard]
      refine ⟨⟨subset_univ _, ?_⟩, mem_insert_self j J⟩
      rw [card_insert_of_notMem hJ2, (mem_powersetCard.1 hJ1).2]
    · intro J' hJ'
      obtain ⟨hJ1, hJ2⟩ := mem_filter.1 hJ'
      rw [mem_filter, mem_powersetCard]
      refine ⟨⟨subset_univ _, ?_⟩, notMem_erase j J'⟩
      rw [card_erase_of_mem hJ2, (mem_powersetCard.1 hJ1).2]; rfl
    · intro J hJ; exact erase_insert (mem_filter.1 hJ).2
    · intro J' hJ'; exact insert_erase (mem_filter.1 hJ').2
    · intro J hJ; rfl
  rw [sum_congr rfl fun j _ => h2 j, sum_comm, mul_sum]
  apply sum_congr rfl
  intro J hJ
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, univ_inter,
    (mem_powersetCard.1 hJ).2]
  push_cast; ring

/-- Double counting: the indices outside an `r`-set. -/
theorem sum_notin_powersetCard (g : Finset α → ℝ) (r : ℕ) :
    ∑ J ∈ powersetCard r (univ : Finset α), ∑ _j ∈ univ.filter (fun j => j ∉ J), g J
      = ((Fintype.card α : ℝ) - r) * ∑ J ∈ powersetCard r (univ : Finset α), g J := by
  rw [mul_sum]
  apply sum_congr rfl
  intro J hJ
  rw [sum_const, nsmul_eq_mul, filter_not, filter_mem_eq_inter, univ_inter,
    card_univ_diff, (mem_powersetCard.1 hJ).2]
  have : r ≤ Fintype.card α := by
    rw [← (mem_powersetCard.1 hJ).2]; exact card_le_univ J
  push_cast [this]; ring

/-- A uniform `(k-l)`-subset of `[k]` misses a fixed `d`-set with probability at most `(l/k)^d`. -/
theorem card_avoid_le (D : Finset α) {l : ℕ} (hl : l ≤ Fintype.card α) :
    (((powersetCard (Fintype.card α - l) (univ : Finset α)).filter
        (fun J => Disjoint J D)).card : ℝ)
      ≤ ((Fintype.card α).choose (Fintype.card α - l) : ℝ)
          * ((l : ℝ) / Fintype.card α) ^ D.card := by
  set k := Fintype.card α with hk
  have hset : (powersetCard (k - l) (univ : Finset α)).filter (fun J => Disjoint J D)
      = powersetCard (k - l) (univ \ D) := by
    ext J
    simp only [mem_filter, mem_powersetCard, subset_sdiff, subset_univ, true_and]
    tauto
  rw [hset, card_powersetCard, card_univ_diff, ← hk]
  -- f(d) = C(k-d, k-l) ≤ C(k, k-l) (l/k)^d, by induction on d ≤ k
  have key : ∀ d : ℕ, d ≤ k → (((k - d).choose (k - l) : ℕ) : ℝ)
      ≤ ((k.choose (k - l) : ℕ) : ℝ) * ((l : ℝ) / k) ^ d := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have ih' := ih (by omega)
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      -- C(k-d-1, r) (k-d) = C(k-d, r) (k-d-r)
      have hrec := Nat.choose_mul_succ_eq (k - (d + 1)) (k - l)
      rw [show k - (d + 1) + 1 = k - d by omega] at hrec
      have hpos : (0 : ℝ) < ((k - d : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - d by omega)
      have hrec' : (((k - (d + 1)).choose (k - l) : ℕ) : ℝ)
          = (((k - d).choose (k - l) : ℕ) : ℝ) * ((k - d - (k - l) : ℕ) : ℝ) / ((k - d : ℕ) : ℝ) := by
        rw [eq_div_iff hpos.ne']; exact_mod_cast hrec
      rw [hrec']
      have hratio : ((k - d - (k - l) : ℕ) : ℝ) / ((k - d : ℕ) : ℝ) ≤ (l : ℝ) / k := by
        rw [div_le_div_iff₀ hpos hk0]
        rcases le_or_gt (k - l) (k - d) with h | h
        · have e1 : ((k - d - (k - l) : ℕ) : ℝ) = (l : ℝ) - d := by
            rw [Nat.cast_sub h, Nat.cast_sub (show d ≤ k by omega), Nat.cast_sub hl]; ring
          rw [e1, Nat.cast_sub (show d ≤ k by omega)]
          have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
          nlinarith [show (l : ℝ) ≤ k by exact_mod_cast hl]
        · rw [show k - d - (k - l) = 0 by omega]; simp; positivity
      have hnn : (0 : ℝ) ≤ (((k - d).choose (k - l) : ℕ) : ℝ) := Nat.cast_nonneg _
      calc (((k - d).choose (k - l) : ℕ) : ℝ) * ((k - d - (k - l) : ℕ) : ℝ) / ((k - d : ℕ) : ℝ)
          = (((k - d).choose (k - l) : ℕ) : ℝ) * (((k - d - (k - l) : ℕ) : ℝ) / ((k - d : ℕ) : ℝ)) := by
            ring
        _ ≤ (((k - d).choose (k - l) : ℕ) : ℝ) * ((l : ℝ) / k) :=
            mul_le_mul_of_nonneg_left hratio hnn
        _ ≤ ((k.choose (k - l) : ℕ) : ℝ) * ((l : ℝ) / k) ^ d * ((l : ℝ) / k) :=
            mul_le_mul_of_nonneg_right ih' (by positivity)
        _ = _ := by ring
  have hD : D.card ≤ k := by rw [hk]; exact card_le_univ D
  exact_mod_cast key D.card hD

end Subsets

/-! ## Fibers with revealed terms -/

section Fibers

variable {n k : ℕ} {τ : Type*} [DecidableEq τ]

/-- The revealed terms `t_J(x) = (t_j(x))_{j ∈ J}`. -/
def tJ (t : Fin k → (Fin n → Bool) → τ) (J : Finset (Fin k)) (x : Fin n → Bool) :
    Fin k → Option τ :=
  fun j => if j ∈ J then some (t j x) else none

theorem tJ_eq_iff (t : Fin k → (Fin n → Bool) → τ) (J : Finset (Fin k)) (x y : Fin n → Bool) :
    tJ t J y = tJ t J x ↔ ∀ j ∈ J, t j y = t j x := by
  simp only [tJ, funext_iff]
  constructor
  · intro h j hj; have := h j; simpa [hj] using this
  · intro h j; by_cases hj : j ∈ J
    · simp [hj, h j hj]
    · simp [hj]

theorem fib_insert (E : Finset (Fin n → Bool)) (t : Fin k → (Fin n → Bool) → τ)
    (J : Finset (Fin k)) (j : Fin k) (V : Finset (Fin n)) (x : Fin n → Bool) :
    fib E (tJ t (insert j J)) V x = (fib E (tJ t J) V x).filter fun y => t j y = t j x := by
  ext y
  simp only [mem_filter, mem_fib, tJ_eq_iff, mem_insert, forall_eq_or_imp]
  tauto

/-- The load `d_i(x)`: the number of terms of `x` testing `i`. -/
def load (t : Fin k → (Fin n → Bool) → τ) (S : τ → Finset (Fin n)) (i : Fin n)
    (x : Fin n → Bool) : ℕ :=
  (univ.filter fun j => i ∈ S (t j x)).card

theorem binEntropy_marg_const {F : Finset (Fin n → Bool)} {i : Fin n} {a : Bool}
    (h : ∀ z ∈ F, z i = a) : binEntropy (marg F i) = 0 := by
  rw [binEntropy_eq_zero]
  unfold marg
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp
  have hpos : (0 : ℝ) < F.card := by exact_mod_cast hne.card_pos
  cases a
  · left
    have : F.filter (fun y => y i = true) = ∅ := by
      apply filter_false_of_mem; intro y hy; rw [h y hy]; simp
    rw [this]; simp
  · right
    have : F.filter (fun y => y i = true) = F := by
      apply filter_true_of_mem; intro y hy; rw [h y hy]
    rw [this, div_self hpos.ne']

theorem wgt_eq_zero_of_const {F : Finset (Fin n → Bool)} {i : Fin n} {a : Bool}
    (h : ∀ z ∈ F, z i = a) (y : Fin n → Bool) : wgt F i y = 0 := by
  unfold wgt; rw [binEntropy_marg_const h, zero_div]

/-- Revealing one more term: `φ_J(V) - φ_{J+j}(V) = E H(t_j(X) | fiber)`. -/
theorem phi_sub_insert (E : Finset (Fin n → Bool)) (t : Fin k → (Fin n → Bool) → τ)
    (J : Finset (Fin k)) (j : Fin k) (V : Finset (Fin n)) :
    phi E (tJ t J) V - phi E (tJ t (insert j J)) V
      = (E.card : ℝ)⁻¹ * ∑ x ∈ E, Hterm (fib E (tJ t J) V x) (t j) := by
  unfold phi Hterm
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  simp only [fib_insert]
  rw [sum_sub_distrib, sum_sub_distrib]
  congr 1
  rw [sum_tower E (vkey (tJ t J) V) (fun x => Real.log
    ((fib E (tJ t J) V x).filter fun y => t j y = t j x).card)]
  apply sum_congr rfl
  intro x hx
  change (∑ y ∈ fib E (tJ t J) V x, Real.log ((fib E (tJ t J) V y).filter
      fun z => t j z = t j y).card) / ((fib E (tJ t J) V x).card : ℝ) = _
  rw [sum_congr rfl fun y hy => by rw [fib_eq_of_mem hy], div_eq_inv_mul]

/-- Per fiber, the unrevealed terms charge only hidden bits that no revealed term tests. -/
theorem sum_charge_terms_le (E : Finset (Fin n → Bool)) (t : Fin k → (Fin n → Bool) → τ)
    (S : τ → Finset (Fin n))
    (hdet : ∀ j, ∀ x ∈ E, ∀ y ∈ E, t j y = t j x → ∀ i ∈ S (t j x), y i = x i)
    (J : Finset (Fin k)) (V : Finset (Fin n)) {x : Fin n → Bool} (hx : x ∈ E)
    {y : Fin n → Bool} (hy : y ∈ fib E (tJ t J) V x) :
    ∑ j ∈ univ.filter (fun j => j ∉ J), ∑ i ∈ S (t j y), wgt (fib E (tJ t J) V x) i y
      ≤ ∑ i ∈ V, wgt (fib E (tJ t J) V x) i y * (load t S i y : ℝ)
          * (if ∀ j ∈ J, i ∉ S (t j y) then 1 else 0) := by
  classical
  set F := fib E (tJ t J) V x with hF
  have hyE := (mem_fib.1 hy).1
  have hw0 : ∀ i, 0 ≤ wgt F i y := fun i => wgt_nonneg F i y
  -- swap the sums
  have hswap : ∑ j ∈ univ.filter (fun j => j ∉ J), ∑ i ∈ S (t j y), wgt F i y
      = ∑ i, wgt F i y * ((univ.filter (fun j => j ∉ J)).filter fun j => i ∈ S (t j y)).card := by
    rw [sum_comm' (t' := univ) (s' := fun i => (univ.filter (fun j => j ∉ J)).filter
      fun j => i ∈ S (t j y))]
    · apply sum_congr rfl; intro i _; rw [sum_const, nsmul_eq_mul, mul_comm]
    · intro j i; simp
  rw [hswap, ← sum_subset (subset_univ V)]
  · apply sum_le_sum
    intro i hiV
    by_cases hw : wgt F i y = 0
    · rw [hw]; simp
    have hA : ∀ j ∈ J, i ∉ S (t j y) := by
      intro j hj hi
      apply hw
      apply wgt_eq_zero_of_const (a := y i)
      intro z hz
      have hzE := (mem_fib.1 hz).1
      have htz : t j z = t j y := by
        have h1 := (tJ_eq_iff t J x z).1 (mem_fib.1 hz).2.2 j hj
        have h2 := (tJ_eq_iff t J x y).1 (mem_fib.1 hy).2.2 j hj
        rw [h1, h2]
      exact hdet j y hyE z hzE htz i hi
    rw [if_pos hA, mul_one]
    apply mul_le_mul_of_nonneg_left _ (hw0 i)
    unfold load
    exact_mod_cast card_le_card (fun j hj => by
      simp only [mem_filter, mem_univ, true_and] at hj ⊢; exact hj.2)
  · intro i _ hiV
    rw [wgt_eq_zero_of_const (a := x i) (fun z hz => (mem_fib.1 hz).2.1 i hiV), zero_mul]

/-- Weight moments in a fiber (lem:weights, summed). -/
theorem sum_wgt (F : Finset (Fin n → Bool)) (hF : F.Nonempty) (i : Fin n) :
    ∑ y ∈ F, wgt F i y = 2 * F.card * binEntropy (marg F i) ∧
    ∑ y ∈ F, wgt F i y ^ 2 ≤ 8 * F.card := by
  have hc : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  set p := marg F i
  have hw : ∀ y, wgt F i y = wt (margAt F i (y i)) := by
    intro y; unfold wgt wt
    rw [margAt_eq]; split_ifs
    · rfl
    · rw [binEntropy_one_sub]
  have hsplit : ∀ φ : ℝ → ℝ, ∑ y ∈ F, φ (margAt F i (y i))
      = F.card * (p * φ p + (1 - p) * φ (1 - p)) := by
    intro φ
    rw [← sum_filter_add_sum_filter_not F (fun y => y i = true)]
    have e1 : ∑ y ∈ F.filter (fun y => y i = true), φ (margAt F i (y i))
        = (F.filter fun y => y i = true).card * φ p := by
      rw [sum_congr rfl (g := fun _ => φ p)]
      · simp
      · intro y hy; simp [margAt, (mem_filter.1 hy).2, p]
    have e0 : ∑ y ∈ F.filter (fun y => ¬ y i = true), φ (margAt F i (y i))
        = (F.filter fun y => y i = false).card * φ (1 - p) := by
      have e : (F.filter fun y => ¬ y i = true) = F.filter fun y => y i = false := by
        congr 1; ext y; simp
      rw [e, sum_congr rfl (g := fun _ => φ (1 - p))]
      · simp
      · intro y hy; simp [margAt, (mem_filter.1 hy).2, p]
    rw [e1, e0]
    have h1 : ((F.filter fun y => y i = true).card : ℝ) = F.card * p := by
      simp only [p, marg]; field_simp
    have h0 : ((F.filter fun y => y i = false).card : ℝ) = F.card * (1 - p) := by
      simp only [p]; rw [one_sub_marg F hF]; field_simp
    rw [h1, h0]; ring
  constructor
  · rw [sum_congr rfl fun y _ => hw y, hsplit wt, weight_mean]; ring
  · rw [sum_congr rfl fun y _ => by rw [hw y], hsplit (fun u => wt u ^ 2)]
    have := weight_sq_mean (marg_nonneg F i) (marg_le_one F i)
    nlinarith

end Fibers

/-! ## lem:tail -/

section TailLemma

variable {n k : ℕ} {τ : Type*} [DecidableEq τ]
variable (E : Finset (Fin n → Bool)) (t : Fin k → (Fin n → Bool) → τ) (S : τ → Finset (Fin n))

/-- Indicator of `𝒜_i`: no revealed term tests `i`. -/
noncomputable def Aind (J : Finset (Fin k)) (x : Fin n → Bool) (i : Fin n) : ℝ :=
  if ∀ j ∈ J, i ∉ S (t j x) then 1 else 0

/-- The main term of eq:tail-charge at `(J, V, x)`. -/
noncomputable def mainT (J : Finset (Fin k)) (V : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∑ i ∈ V, wgt (fib E (tJ t J) V x) i x * (load t S i x : ℝ) * Aind t S J x i

theorem Aind_nonneg (J : Finset (Fin k)) (x : Fin n → Bool) (i : Fin n) : 0 ≤ Aind t S J x i := by
  unfold Aind; split_ifs <;> norm_num

theorem Aind_le_one (J : Finset (Fin k)) (x : Fin n → Bool) (i : Fin n) : Aind t S J x i ≤ 1 := by
  unfold Aind; split_ifs <;> norm_num

/-- eq:tail-charge at fixed `(J, V)`: lem:charge in every fiber, summed over the unrevealed terms. -/
theorem tail_charge (hE : E.Nonempty)
    (hdet : ∀ j, ∀ x ∈ E, ∀ y ∈ E, t j y = t j x → ∀ i ∈ S (t j x), y i = x i)
    (hpriv : ∀ j, ∀ x ∈ E, ∀ y ∈ E, (∀ i ∈ S (t j x), y i = x i) → t j y = t j x)
    (J : Finset (Fin k)) (V : Finset (Fin n)) {σ η : ℝ} (hσ : 0 < σ) (hση : σ < η / 2)
    (hη : η / 2 < 1 / 4) :
    (E.card : ℝ)⁻¹ * ∑ x ∈ E, ∑ j ∈ univ.filter (fun j => j ∉ J), Hterm (fib E (tJ t J) V x) (t j)
      ≤ (E.card : ℝ)⁻¹ * ∑ x ∈ E, mainT E t S J V x
        + (univ.filter (fun j => j ∉ J)).card
          * (V.card * binEntropy η + Tv E (tJ t J) V / σ + 4 * V.card * σ / η ^ 2) := by
  classical
  have hc : (0 : ℝ) < E.card := by exact_mod_cast hE.card_pos
  set l := ((univ.filter (fun j : Fin k => j ∉ J)).card : ℝ) with hl
  set Fx := fun x => fib E (tJ t J) V x with hFx
  set Ψ : Finset (Fin n → Bool) → (Fin n → Bool) → ℝ := fun F y =>
    ∑ i ∈ V, wgt F i y * (load t S i y : ℝ) * Aind t S J y i with hΨ
  set c : Finset (Fin n → Bool) → ℝ := fun F =>
    V.card * binEntropy η + TC F / σ + 4 * V.card * σ / η ^ 2 with hcdef
  have hx1 : ∀ x ∈ E, ∑ j ∈ univ.filter (fun j => j ∉ J), Hterm (Fx x) (t j)
      ≤ ((Fx x).card : ℝ)⁻¹ * ∑ y ∈ Fx x, Ψ (Fx x) y + l * c (Fx x) := by
    intro x hx
    have hFne : (Fx x).Nonempty := fib_nonempty hx
    have hcharge : ∀ j, Hterm (Fx x) (t j) ≤ ((Fx x).card : ℝ)⁻¹ * ∑ y ∈ Fx x,
        ∑ i ∈ S (t j y), wgt (Fx x) i y + c (Fx x) := by
      intro j
      have := charge (Fx x) hFne (t j) S V
        (fun y hy z hz i hi => by rw [(mem_fib.1 hz).2.1 i hi, (mem_fib.1 hy).2.1 i hi])
        (fun y hy z hz h i hi => hdet j y (mem_fib.1 hy).1 z (mem_fib.1 hz).1 h i hi)
        (fun y hy z hz h => hpriv j y (mem_fib.1 hy).1 z (mem_fib.1 hz).1 h) hσ hση hη
      simp only [hcdef]; linarith
    calc ∑ j ∈ univ.filter (fun j => j ∉ J), Hterm (Fx x) (t j)
        ≤ ∑ j ∈ univ.filter (fun j => j ∉ J), (((Fx x).card : ℝ)⁻¹ * ∑ y ∈ Fx x,
            ∑ i ∈ S (t j y), wgt (Fx x) i y + c (Fx x)) := sum_le_sum fun j _ => hcharge j
      _ = ((Fx x).card : ℝ)⁻¹ * ∑ y ∈ Fx x, ∑ j ∈ univ.filter (fun j => j ∉ J),
            ∑ i ∈ S (t j y), wgt (Fx x) i y + l * c (Fx x) := by
          rw [sum_add_distrib, ← mul_sum, sum_comm, sum_const, nsmul_eq_mul]
      _ ≤ ((Fx x).card : ℝ)⁻¹ * ∑ y ∈ Fx x, Ψ (Fx x) y + l * c (Fx x) := by
          gcongr with y hy
          exact sum_charge_terms_le E t S hdet J V hx hy
  have htower : ∑ x ∈ E, ((Fx x).card : ℝ)⁻¹ * ∑ y ∈ Fx x, Ψ (Fx x) y
      = ∑ x ∈ E, mainT E t S J V x := by
    rw [sum_tower E (vkey (tJ t J) V) (fun x => mainT E t S J V x)]
    apply sum_congr rfl
    intro x hx
    change _ = (∑ y ∈ fib E (tJ t J) V x, mainT E t S J V y) / ((fib E (tJ t J) V x).card : ℝ)
    rw [div_eq_inv_mul]
    congr 1
    apply sum_congr rfl
    intro y hy
    simp only [hΨ, mainT, hFx, fib_eq_of_mem hy]
  have hsum := sum_le_sum hx1
  rw [sum_add_distrib, htower, ← mul_sum] at hsum
  have hcsum : ∑ x ∈ E, c (Fx x) = E.card * (V.card * binEntropy η + 4 * V.card * σ / η ^ 2)
      + (∑ x ∈ E, TC (Fx x)) / σ := by
    simp only [hcdef]
    rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
      ← sum_div]
    ring
  rw [hcsum] at hsum
  have := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hc.le)
  unfold Tv
  calc _ ≤ _ := this
    _ = _ := by simp only [hFx]; field_simp; ring

/-- The `d ≤ B` part: `E Σ_{i∈V} W_i = 2 (φ + T)` in every fiber (lem:weights). -/
theorem sum_weights_fiber (hE : E.Nonempty) (τ' : Type*) [DecidableEq τ']
    (u : (Fin n → Bool) → τ') (V : Finset (Fin n)) :
    ∑ x ∈ E, ∑ i ∈ V, wgt (fib E u V x) i x
      = 2 * E.card * (phi E u V + Tv E u V) ∧
    ∑ x ∈ E, ∑ i ∈ V, wgt (fib E u V x) i x ^ 2 ≤ 8 * V.card * E.card := by
  have hc : (0 : ℝ) < E.card := by exact_mod_cast hE.card_pos
  have htow : ∀ φ : Finset (Fin n → Bool) → (Fin n → Bool) → ℝ,
      ∑ x ∈ E, φ (fib E u V x) x
        = ∑ x ∈ E, ((fib E u V x).card : ℝ)⁻¹ * ∑ y ∈ fib E u V x, φ (fib E u V x) y := by
    intro φ
    rw [sum_tower E (vkey u V) (fun x => φ (fib E u V x) x)]
    apply sum_congr rfl
    intro x hx
    change (∑ y ∈ fib E u V x, φ (fib E u V y) y) / ((fib E u V x).card : ℝ) = _
    rw [div_eq_inv_mul, sum_congr rfl fun y hy => by rw [fib_eq_of_mem hy]]
  constructor
  · rw [htow (fun F y => ∑ i ∈ V, wgt F i y)]
    have : ∀ x ∈ E, ((fib E u V x).card : ℝ)⁻¹ * ∑ y ∈ fib E u V x, ∑ i ∈ V, wgt (fib E u V x) i y
        = 2 * (TC (fib E u V x) + Real.log (fib E u V x).card) := by
      intro x hx
      have hne := fib_nonempty (t := u) (V := V) hx
      have hpos : (0 : ℝ) < (fib E u V x).card := by exact_mod_cast hne.card_pos
      rw [sum_comm, sum_congr rfl fun i _ => (sum_wgt _ hne i).1, ← mul_sum]
      have hV : ∑ i ∈ V, binEntropy (marg (fib E u V x) i) = ∑ i, binEntropy (marg (fib E u V x) i) := by
        rw [← sum_subset (subset_univ V)]
        intro i _ hi; exact binEntropy_marg_fib_out E u V hx hi
      rw [hV]; unfold TC; field_simp; ring
    rw [sum_congr rfl this]
    unfold phi Tv
    rw [← mul_sum, sum_add_distrib]
    field_simp; ring
  · rw [htow (fun F y => ∑ i ∈ V, wgt F i y ^ 2)]
    calc _ ≤ ∑ x ∈ E, (8 * V.card : ℝ) := by
          apply sum_le_sum; intro x hx
          have hne := fib_nonempty (t := u) (V := V) hx
          have hpos : (0 : ℝ) < (fib E u V x).card := by exact_mod_cast hne.card_pos
          rw [sum_comm, inv_mul_le_iff₀ hpos]
          calc ∑ i ∈ V, ∑ y ∈ fib E u V x, wgt (fib E u V x) i y ^ 2
              ≤ ∑ _i ∈ V, 8 * ((fib E u V x).card : ℝ) := sum_le_sum fun i _ => (sum_wgt _ hne i).2
            _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- The `d > B` part (Cauchy–Schwarz in the form `wg ≤ (λw² + g²/λ)/2`). -/
theorem tail_large (hE : E.Nonempty) {m l : ℕ} (hlk : l ≤ k) (B : ℕ) {β : ℝ} (hβ0 : 0 < β)
    (hβ : ∀ d : ℕ, B < d → (d : ℝ) ^ 2 * ((l : ℝ) / k) ^ d ≤ β ^ 2) :
    ∑ J ∈ powersetCard (k - l) (univ : Finset (Fin k)), ∑ V ∈ powersetCard m (univ : Finset (Fin n)),
      ∑ x ∈ E, ∑ i ∈ V, wgt (fib E (tJ t J) V x) i x
        * ((load t S i x : ℝ) * Aind t S J x i * (if B < load t S i x then 1 else 0))
      ≤ Real.sqrt 8 * β * m * ((k.choose (k - l) : ℕ) * (n.choose m : ℕ) * E.card) := by
  classical
  have hs8 : 0 < Real.sqrt 8 := by positivity
  have hss : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  set lam := β / Real.sqrt 8 with hlam
  have hlam0 : 0 < lam := by positivity
  set w := fun (J : Finset (Fin k)) (V : Finset (Fin n)) (x : Fin n → Bool) (i : Fin n) =>
    wgt (fib E (tJ t J) V x) i x with hw
  set g := fun (J : Finset (Fin k)) (x : Fin n → Bool) (i : Fin n) =>
    (load t S i x : ℝ) * Aind t S J x i * (if B < load t S i x then 1 else 0) with hg
  have hpt : ∀ J V x i, w J V x i * g J x i ≤ (lam * w J V x i ^ 2 + g J x i ^ 2 / lam) / 2 := by
    intro J V x i
    have h := sq_nonneg (lam * w J V x i - g J x i)
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    have : (lam * w J V x i ^ 2 + g J x i ^ 2 / lam) * lam
        = (lam * w J V x i) ^ 2 + g J x i ^ 2 := by field_simp
    nlinarith
  -- the w² sum
  have hW2 : ∑ J ∈ powersetCard (k - l) (univ : Finset (Fin k)),
      ∑ V ∈ powersetCard m (univ : Finset (Fin n)), ∑ x ∈ E, ∑ i ∈ V, w J V x i ^ 2
      ≤ 8 * m * ((k.choose (k - l) : ℕ) * (n.choose m : ℕ) * E.card) := by
    calc _ ≤ ∑ J ∈ powersetCard (k - l) (univ : Finset (Fin k)),
          ∑ V ∈ powersetCard m (univ : Finset (Fin n)), (8 * m * E.card : ℝ) := by
          apply sum_le_sum; intro J _; apply sum_le_sum; intro V hV
          have := (sum_weights_fiber E hE _ (tJ t J) V).2
          rwa [(mem_powersetCard.1 hV).2] at this
      _ = _ := by
          rw [sum_const, sum_const, card_powersetCard, card_powersetCard, card_univ, card_univ,
            Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]; ring
  -- the g² sum
  have hG2 : ∑ J ∈ powersetCard (k - l) (univ : Finset (Fin k)),
      ∑ V ∈ powersetCard m (univ : Finset (Fin n)), ∑ x ∈ E, ∑ i ∈ V, g J x i ^ 2
      ≤ β ^ 2 * m * ((k.choose (k - l) : ℕ) * (n.choose m : ℕ) * E.card) := by
    have hJ : ∀ x i, ∑ J ∈ powersetCard (k - l) (univ : Finset (Fin k)), g J x i ^ 2
        ≤ β ^ 2 * (k.choose (k - l) : ℕ) := by
      intro x i
      set D := univ.filter fun j : Fin k => i ∈ S (t j x) with hD
      have hDc : D.card = load t S i x := rfl
      have hA : ∀ J, Aind t S J x i = if Disjoint J D then 1 else 0 := by
        intro J; unfold Aind
        congr 1
        apply propext
        rw [disjoint_left]; simp [hD]
      have hsq : ∀ J, g J x i ^ 2
          = (load t S i x : ℝ) ^ 2 * (if B < load t S i x then 1 else 0)
            * (if Disjoint J D then 1 else 0) := by
        intro J; simp only [hg, hA]; split_ifs <;> ring
      rw [sum_congr rfl fun J _ => hsq J, ← mul_sum, sum_boole]
      by_cases hB : B < load t S i x
      · rw [if_pos hB, mul_one]
        have hav := card_avoid_le D (α := Fin k) (l := l) (by simpa using hlk)
        simp only [Fintype.card_fin] at hav
        rw [hDc] at hav
        calc (load t S i x : ℝ) ^ 2 * (((powersetCard (k - l) univ).filter
              fun J => Disjoint J D).card : ℝ)
            ≤ (load t S i x : ℝ) ^ 2 * (((k.choose (k - l) : ℕ) : ℝ)
                * ((l : ℝ) / k) ^ load t S i x) := mul_le_mul_of_nonneg_left hav (by positivity)
          _ = (k.choose (k - l) : ℕ) * ((load t S i x : ℝ) ^ 2 * ((l : ℝ) / k) ^ load t S i x) := by
              ring
          _ ≤ (k.choose (k - l) : ℕ) * β ^ 2 :=
              mul_le_mul_of_nonneg_left (hβ _ hB) (by positivity)
          _ = _ := by ring
      · rw [if_neg hB]; simp; positivity
    calc _ = ∑ V ∈ powersetCard m (univ : Finset (Fin n)), ∑ x ∈ E, ∑ i ∈ V,
          ∑ J ∈ powersetCard (k - l) (univ : Finset (Fin k)), g J x i ^ 2 := by
          rw [sum_comm]; apply sum_congr rfl; intro V _
          rw [sum_comm]; apply sum_congr rfl; intro x _
          rw [sum_comm]
      _ ≤ ∑ V ∈ powersetCard m (univ : Finset (Fin n)), ∑ x ∈ E, ∑ i ∈ V,
          β ^ 2 * (k.choose (k - l) : ℕ) := by
          gcongr with V _ x _ i _; exact hJ x i
      _ = _ := by
          rw [sum_congr rfl fun V hV => by rw [sum_const, sum_const, (mem_powersetCard.1 hV).2]]
          rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin]
          simp only [nsmul_eq_mul]; ring
  calc _ ≤ ∑ J ∈ powersetCard (k - l) (univ : Finset (Fin k)),
        ∑ V ∈ powersetCard m (univ : Finset (Fin n)), ∑ x ∈ E, ∑ i ∈ V,
          (lam * w J V x i ^ 2 + g J x i ^ 2 / lam) / 2 := by
        gcongr with J _ V _ x _ i _; exact hpt J V x i
    _ = (lam * (∑ J ∈ powersetCard (k - l) (univ : Finset (Fin k)),
          ∑ V ∈ powersetCard m (univ : Finset (Fin n)), ∑ x ∈ E, ∑ i ∈ V, w J V x i ^ 2)
        + (∑ J ∈ powersetCard (k - l) (univ : Finset (Fin k)),
          ∑ V ∈ powersetCard m (univ : Finset (Fin n)), ∑ x ∈ E, ∑ i ∈ V, g J x i ^ 2) / lam)
          / 2 := by
        simp only [mul_sum, sum_div, ← sum_add_distrib]
    _ ≤ (lam * (8 * m * ((k.choose (k - l) : ℕ) * (n.choose m : ℕ) * E.card))
        + (β ^ 2 * m * ((k.choose (k - l) : ℕ) * (n.choose m : ℕ) * E.card)) / lam) / 2 := by
        gcongr
    _ = _ := by
        rw [hlam]; field_simp
        rw [hss]; ring

/-- `Ḡ_l = E_J Φ_{t_J}(m)` over uniform `(k-l)`-sets `J`. -/
noncomputable def Gbar (m l : ℕ) : ℝ :=
  ((k.choose (k - l) : ℕ) : ℝ)⁻¹ * ∑ J ∈ powersetCard (k - l) (univ : Finset (Fin k)),
    Phi E (tJ t J) m

/-- `T̃_l = E_J T̄_{t_J}(m)`. -/
noncomputable def Ttil (m l : ℕ) : ℝ :=
  ((k.choose (k - l) : ℕ) : ℝ)⁻¹ * ∑ J ∈ powersetCard (k - l) (univ : Finset (Fin k)),
    Tbar E (tJ t J) m

/-- **lem:tail (finitary form at one length).** -/
theorem tail_finitary (hE : E.Nonempty)
    (hdet : ∀ j, ∀ x ∈ E, ∀ y ∈ E, t j y = t j x → ∀ i ∈ S (t j x), y i = x i)
    (hpriv : ∀ j, ∀ x ∈ E, ∀ y ∈ E, (∀ i ∈ S (t j x), y i = x i) → t j y = t j x)
    {m : ℕ} (hm : m ≤ n) {l : ℕ} (hl1 : 1 ≤ l) (hlk : l ≤ k) (B : ℕ) {β : ℝ} (hβ0 : 0 < β)
    (hβ : ∀ d : ℕ, B < d → (d : ℝ) ^ 2 * ((l : ℝ) / k) ^ d ≤ β ^ 2)
    {σ η : ℝ} (hσ : 0 < σ) (hση : σ < η / 2) (hη : η / 2 < 1 / 4) :
    (l : ℝ) * (Gbar E t m l - Gbar E t m (l - 1))
      ≤ 2 * B * (Gbar E t m l + Ttil E t m l) + Real.sqrt 8 * β * m
        + l * (m * binEntropy η + Ttil E t m l / σ + 4 * m * σ / η ^ 2) := by
  classical
  have hc : (0 : ℝ) < E.card := by exact_mod_cast hE.card_pos
  set CJ := ((k.choose (k - l) : ℕ) : ℝ) with hCJ
  set CV := ((n.choose m : ℕ) : ℝ) with hCV
  have hCJ0 : 0 < CJ := by rw [hCJ]; exact_mod_cast Nat.choose_pos (Nat.sub_le k l)
  have hCV0 : 0 < CV := by rw [hCV]; exact_mod_cast Nat.choose_pos hm
  set PJ := powersetCard (k - l) (univ : Finset (Fin k)) with hPJ
  set PV := powersetCard m (univ : Finset (Fin n)) with hPV
  have hlJ : ∀ J ∈ PJ, ((univ.filter (fun j => j ∉ J)).card : ℝ) = l := by
    intro J hJ
    rw [filter_not, filter_mem_eq_inter, univ_inter, card_univ_diff, (mem_powersetCard.1 hJ).2,
      Fintype.card_fin, Nat.cast_sub (Nat.sub_le k l)]
    push_cast [hlk]; ring
  -- step 1: the recursion over J
  have h1 : (l : ℝ) * Gbar E t m l
      = CJ⁻¹ * ∑ J ∈ PJ, ∑ j ∈ univ.filter (fun j => j ∉ J), Phi E (tJ t J) m := by
    have := sum_notin_powersetCard (α := Fin k) (fun J => Phi E (tJ t J) m) (k - l)
    rw [Fintype.card_fin, Nat.cast_sub hlk, ← hPJ] at this
    unfold Gbar; rw [← hCJ, ← hPJ, this]; ring
  have h2 : (l : ℝ) * Gbar E t m (l - 1)
      = CJ⁻¹ * ∑ J ∈ PJ, ∑ j ∈ univ.filter (fun j => j ∉ J), Phi E (tJ t (insert j J)) m := by
    have := sum_insert_powersetCard (α := Fin k) (fun J => Phi E (tJ t J) m) (k - l)
    rw [← hPJ] at this
    rw [this]
    unfold Gbar
    rw [show k - (l - 1) = k - l + 1 by omega]
    have hch := Nat.choose_succ_right_eq k (k - l)
    rw [show k - (k - l) = l by omega] at hch
    have hch' : ((k.choose (k - l + 1) : ℕ) : ℝ) * ((k - l : ℕ) + 1 : ℝ) = CJ * l := by
      rw [hCJ]; exact_mod_cast hch
    have hC1 : (0 : ℝ) < (k.choose (k - l + 1) : ℕ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hsmall : (l : ℝ) * ((k.choose (k - l + 1) : ℕ) : ℝ)⁻¹ = CJ⁻¹ * (((k - l : ℕ) : ℝ) + 1) := by
      field_simp
      first | linear_combination hch' | linear_combination -hch' | linear_combination (-1 : ℝ) * hch'
    rw [← mul_assoc, hsmall]; ring
  -- step 2: unfold Φ and use phi_sub_insert
  have h3 : (l : ℝ) * (Gbar E t m l - Gbar E t m (l - 1))
      = CJ⁻¹ * CV⁻¹ * ∑ J ∈ PJ, ∑ V ∈ PV, (E.card : ℝ)⁻¹ * ∑ x ∈ E,
          ∑ j ∈ univ.filter (fun j => j ∉ J), Hterm (fib E (tJ t J) V x) (t j) := by
    rw [mul_sub, h1, h2, ← mul_sub, ← sum_sub_distrib]
    simp only [← sum_sub_distrib]
    have : ∀ J ∈ PJ, ∀ j ∈ univ.filter (fun j => j ∉ J),
        Phi E (tJ t J) m - Phi E (tJ t (insert j J)) m
          = CV⁻¹ * ∑ V ∈ PV, (E.card : ℝ)⁻¹ * ∑ x ∈ E, Hterm (fib E (tJ t J) V x) (t j) := by
      intro J _ j _
      unfold Phi
      rw [← hCV, ← hPV, ← mul_sub, ← sum_sub_distrib]
      congr 1
      exact sum_congr rfl fun V _ => phi_sub_insert E t J j V
    rw [sum_congr rfl fun J hJ => sum_congr rfl fun j hj => this J hJ j hj]
    have hJ : ∀ J ∈ PJ, ∑ j ∈ univ.filter (fun j => j ∉ J), CV⁻¹ * ∑ V ∈ PV, (E.card : ℝ)⁻¹ *
        ∑ x ∈ E, Hterm (fib E (tJ t J) V x) (t j)
        = CV⁻¹ * ∑ V ∈ PV, (E.card : ℝ)⁻¹ * ∑ x ∈ E, ∑ j ∈ univ.filter (fun j => j ∉ J),
            Hterm (fib E (tJ t J) V x) (t j) := by
      intro J _
      rw [← mul_sum, sum_comm]
      congr 1
      apply sum_congr rfl; intro V _
      rw [← mul_sum, sum_comm]
    rw [sum_congr rfl hJ, ← mul_sum]; ring
  -- step 3: charge in every fiber
  have h4 : ∀ J ∈ PJ, ∀ V ∈ PV, (E.card : ℝ)⁻¹ * ∑ x ∈ E,
      ∑ j ∈ univ.filter (fun j => j ∉ J), Hterm (fib E (tJ t J) V x) (t j)
      ≤ (E.card : ℝ)⁻¹ * ∑ x ∈ E, ∑ i ∈ V, ((B : ℝ) * wgt (fib E (tJ t J) V x) i x
          + wgt (fib E (tJ t J) V x) i x
            * ((load t S i x : ℝ) * Aind t S J x i * (if B < load t S i x then 1 else 0)))
        + l * (m * binEntropy η + Tv E (tJ t J) V / σ + 4 * m * σ / η ^ 2) := by
    intro J hJ V hV
    have h := tail_charge E t S hE hdet hpriv J V hσ hση hη
    rw [hlJ J hJ, (mem_powersetCard.1 hV).2] at h
    refine h.trans (add_le_add (mul_le_mul_of_nonneg_left ?_
      (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) E.card))) le_rfl)
    apply sum_le_sum; intro x _
    unfold mainT
    apply sum_le_sum; intro i _
    have hw := wgt_nonneg (fib E (tJ t J) V x) i x
    have hA0 := Aind_nonneg t S J x i
    have hA1 := Aind_le_one t S J x i
    by_cases hB : B < load t S i x
    · rw [if_pos hB]; nlinarith
    · rw [if_neg hB]
      have : (load t S i x : ℝ) ≤ B := by exact_mod_cast not_lt.1 hB
      have : (load t S i x : ℝ) * Aind t S J x i ≤ B := by
        nlinarith [show (0:ℝ) ≤ load t S i x from Nat.cast_nonneg _]
      nlinarith
  -- step 4: assemble
  rw [h3]
  have hsplit : ∀ J ∈ PJ, ∀ V ∈ PV, (E.card : ℝ)⁻¹ * ∑ x ∈ E, ∑ i ∈ V,
      ((B : ℝ) * wgt (fib E (tJ t J) V x) i x + wgt (fib E (tJ t J) V x) i x
        * ((load t S i x : ℝ) * Aind t S J x i * (if B < load t S i x then 1 else 0)))
      = 2 * B * (phi E (tJ t J) V + Tv E (tJ t J) V)
        + (E.card : ℝ)⁻¹ * ∑ x ∈ E, ∑ i ∈ V, wgt (fib E (tJ t J) V x) i x
          * ((load t S i x : ℝ) * Aind t S J x i * (if B < load t S i x then 1 else 0)) := by
    intro J _ V _
    simp only [sum_add_distrib, ← mul_sum]
    rw [(sum_weights_fiber E hE _ (tJ t J) V).1]
    field_simp
  have h4' : ∀ J ∈ PJ, ∀ V ∈ PV, (E.card : ℝ)⁻¹ * ∑ x ∈ E,
      ∑ j ∈ univ.filter (fun j => j ∉ J), Hterm (fib E (tJ t J) V x) (t j)
      ≤ 2 * B * (phi E (tJ t J) V + Tv E (tJ t J) V)
        + (E.card : ℝ)⁻¹ * ∑ x ∈ E, ∑ i ∈ V, wgt (fib E (tJ t J) V x) i x
          * ((load t S i x : ℝ) * Aind t S J x i * (if B < load t S i x then 1 else 0))
        + l * (m * binEntropy η + Tv E (tJ t J) V / σ + 4 * m * σ / η ^ 2) := by
    intro J hJ V hV
    have := h4 J hJ V hV
    rw [hsplit J hJ V hV] at this
    exact this
  have hsum := sum_le_sum fun J hJ => sum_le_sum fun V hV => h4' J hJ V hV
  simp only [sum_add_distrib] at hsum
  have hlarge := tail_large E t S hE (m := m) hlk B hβ0 hβ
  rw [← hPJ, ← hPV, ← hCJ, ← hCV] at hlarge
  have hlarge' : ∑ J ∈ PJ, ∑ V ∈ PV, (E.card : ℝ)⁻¹ * ∑ x ∈ E, ∑ i ∈ V,
      wgt (fib E (tJ t J) V x) i x
        * ((load t S i x : ℝ) * Aind t S J x i * (if B < load t S i x then 1 else 0))
      ≤ Real.sqrt 8 * β * m * (CJ * CV) := by
    simp only [← mul_sum]
    rw [inv_mul_le_iff₀ hc]
    calc _ ≤ _ := hlarge
      _ = _ := by ring
  have hG : CJ⁻¹ * CV⁻¹ * ∑ J ∈ PJ, ∑ V ∈ PV, 2 * B * (phi E (tJ t J) V + Tv E (tJ t J) V)
      = 2 * B * (Gbar E t m l + Ttil E t m l) := by
    unfold Gbar Ttil Phi Tbar
    rw [← hCJ, ← hCV, ← hPJ, ← hPV]
    simp only [← mul_sum, sum_add_distrib, mul_add]
    ring
  have hPJc : (PJ.card : ℝ) = CJ := by
    rw [hPJ, card_powersetCard, card_univ, Fintype.card_fin]
  have hPVc : (PV.card : ℝ) = CV := by
    rw [hPV, card_powersetCard, card_univ, Fintype.card_fin]
  have hT : CJ⁻¹ * CV⁻¹ * ∑ J ∈ PJ, ∑ V ∈ PV,
      (l : ℝ) * (m * binEntropy η + Tv E (tJ t J) V / σ + 4 * m * σ / η ^ 2)
      = l * (m * binEntropy η + Ttil E t m l / σ + 4 * m * σ / η ^ 2) := by
    have e1 : ∀ J ∈ PJ, ∑ V ∈ PV,
        (l : ℝ) * (m * binEntropy η + Tv E (tJ t J) V / σ + 4 * m * σ / η ^ 2)
        = PV.card * ((l : ℝ) * (m * binEntropy η + 4 * m * σ / η ^ 2))
          + (l : ℝ) / σ * ∑ V ∈ PV, Tv E (tJ t J) V := by
      intro J _
      have : ∀ V ∈ PV, (l : ℝ) * (m * binEntropy η + Tv E (tJ t J) V / σ + 4 * m * σ / η ^ 2)
          = (l : ℝ) * (m * binEntropy η + 4 * m * σ / η ^ 2) + (l : ℝ) / σ * Tv E (tJ t J) V :=
        fun V _ => by ring
      rw [sum_congr rfl this, sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
    rw [sum_congr rfl e1, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, hPJc, hPVc]
    unfold Ttil Tbar
    rw [← hCJ, ← hCV, ← hPJ, ← hPV]
    try simp only [← mul_sum]
    field_simp
    ring
  have hpos : 0 ≤ CJ⁻¹ * CV⁻¹ := by positivity
  have := mul_le_mul_of_nonneg_left hsum hpos
  rw [mul_add, mul_add] at this
  have hL := mul_le_mul_of_nonneg_left hlarge' hpos
  have e : CJ⁻¹ * CV⁻¹ * (Real.sqrt 8 * β * m * (CJ * CV)) = Real.sqrt 8 * β * m := by
    field_simp
  linarith

/-- `d e^{-a d} ≤ 1/(e a)` for `a > 0`, `d ≥ 0`. -/
theorem mul_exp_neg_le {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) :
    d * Real.exp (-(a * d)) ≤ 1 / (Real.exp 1 * a) := by
  have h := Real.add_one_le_exp (a * d - 1)
  rw [sub_add_cancel, Real.exp_sub] at h
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hed : 0 < Real.exp (a * d) := Real.exp_pos _
  rw [le_div_iff₀ (by positivity), Real.exp_neg]
  rw [le_div_iff₀ he] at h
  have : d * (Real.exp (a * d))⁻¹ * (Real.exp 1 * a) = (a * d * Real.exp 1) / Real.exp (a * d) := by
    field_simp
  rw [this, div_le_one hed]
  linarith

/-- The choice `β = K e^{-z_l B/4}/√8` in lem:tail: `d² (l/k)^d ≤ β²` for every `d > B`. -/
theorem tail_beta {k l : ℕ} (hl1 : 1 ≤ l) (hlk : l ≤ k) {zs : ℝ} (hzs : 0 < zs)
    (hz : zs ≤ Real.log k - Real.log l) {K : ℝ} (hK : 4 * Real.sqrt 8 / (Real.exp 1 * zs) ≤ K)
    (B : ℕ) (d : ℕ) (hd : B < d) :
    (d : ℝ) ^ 2 * ((l : ℝ) / k) ^ d
      ≤ (K * Real.exp (-((Real.log k - Real.log l) * B / 4)) / Real.sqrt 8) ^ 2 := by
  set z := Real.log k - Real.log l with hzdef
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hz0 : 0 < z := lt_of_lt_of_le hzs hz
  have hlk' : ((l : ℝ) / k) ^ d = Real.exp (-(z * d)) := by
    rw [← Real.exp_log (div_pos hl0 hk0), ← Real.exp_nat_mul, Real.log_div hl0.ne' hk0.ne']
    congr 1; rw [hzdef]; ring
  rw [hlk']
  have hs8 : 0 < Real.sqrt 8 := by positivity
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  -- d e^{-z d/4} ≤ d e^{-zs d/4} ≤ 4/(e zs) ≤ K/√8
  have h1 : (d : ℝ) * Real.exp (-(z * d / 4)) ≤ K / Real.sqrt 8 := by
    have ha := mul_exp_neg_le (a := zs / 4) (by positivity) hd0
    have hmono : Real.exp (-(z * d / 4)) ≤ Real.exp (-(zs / 4 * d)) := by
      apply Real.exp_le_exp.2; nlinarith
    have : 1 / (Real.exp 1 * (zs / 4)) = 4 / (Real.exp 1 * zs) := by field_simp
    rw [this] at ha
    have hK' : 4 / (Real.exp 1 * zs) ≤ K / Real.sqrt 8 := by
      rw [le_div_iff₀ hs8]
      calc 4 / (Real.exp 1 * zs) * Real.sqrt 8 = 4 * Real.sqrt 8 / (Real.exp 1 * zs) := by ring
        _ ≤ K := hK
    calc (d : ℝ) * Real.exp (-(z * d / 4)) ≤ d * Real.exp (-(zs / 4 * d)) :=
          mul_le_mul_of_nonneg_left hmono hd0
      _ ≤ _ := ha.trans hK'
  have h2 : Real.exp (-(z * d / 2)) ≤ Real.exp (-(z * B / 2)) := by
    apply Real.exp_le_exp.2
    have : (B : ℝ) < d := by exact_mod_cast hd
    nlinarith
  have hsplit : (d : ℝ) ^ 2 * Real.exp (-(z * d))
      = ((d : ℝ) * Real.exp (-(z * d / 4))) ^ 2 * Real.exp (-(z * d / 2)) := by
    rw [mul_pow, ← Real.exp_nat_mul]; push_cast
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hrhs : (K * Real.exp (-(z * B / 4)) / Real.sqrt 8) ^ 2
      = (K / Real.sqrt 8) ^ 2 * Real.exp (-(z * B / 2)) := by
    rw [div_pow, div_pow, mul_pow, ← Real.exp_nat_mul]; push_cast
    rw [show (2 : ℝ) * -(z * B / 4) = -(z * B / 2) by ring]; ring
  rw [hsplit, hrhs]
  have hA : 0 ≤ (d : ℝ) * Real.exp (-(z * d / 4)) := by positivity
  have hsq : ((d : ℝ) * Real.exp (-(z * d / 4))) ^ 2 ≤ (K / Real.sqrt 8) ^ 2 :=
    pow_le_pow_left₀ hA h1 2
  calc ((d : ℝ) * Real.exp (-(z * d / 4))) ^ 2 * Real.exp (-(z * d / 2))
      ≤ (K / Real.sqrt 8) ^ 2 * Real.exp (-(z * d / 2)) :=
        mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)

/-- **lem:tail at one length, in the paper's form:** with `z_l = log(k/l) ≥ z_* > 0` and
`K ≥ 4√8/(e z_*)`,
`l(Ḡ_l - Ḡ_{l-1}) ≤ 2B(Ḡ_l + T̃_l) + m K e^{-z_l B/4} + l(m h(η) + T̃_l/σ + 4mσ/η²)`. -/
theorem tail_K (hE : E.Nonempty)
    (hdet : ∀ j, ∀ x ∈ E, ∀ y ∈ E, t j y = t j x → ∀ i ∈ S (t j x), y i = x i)
    (hpriv : ∀ j, ∀ x ∈ E, ∀ y ∈ E, (∀ i ∈ S (t j x), y i = x i) → t j y = t j x)
    {m : ℕ} (hm : m ≤ n) {l : ℕ} (hl1 : 1 ≤ l) (hlk : l ≤ k) (B : ℕ) {zs : ℝ} (hzs : 0 < zs)
    (hz : zs ≤ Real.log k - Real.log l) {K : ℝ} (hK : 4 * Real.sqrt 8 / (Real.exp 1 * zs) ≤ K)
    {σ η : ℝ} (hσ : 0 < σ) (hση : σ < η / 2) (hη : η / 2 < 1 / 4) :
    (l : ℝ) * (Gbar E t m l - Gbar E t m (l - 1))
      ≤ 2 * B * (Gbar E t m l + Ttil E t m l)
        + m * (K * Real.exp (-((Real.log k - Real.log l) * B / 4)))
        + l * (m * binEntropy η + Ttil E t m l / σ + 4 * m * σ / η ^ 2) := by
  have hs8 : 0 < Real.sqrt 8 := by positivity
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  have h := tail_finitary E t S hE hdet hpriv hm hl1 hlk B
    (β := K * Real.exp (-((Real.log k - Real.log l) * B / 4)) / Real.sqrt 8) (by positivity)
    (fun d hd => tail_beta hl1 hlk hzs hz hK B d hd) hσ hση hη
  have e : Real.sqrt 8 * (K * Real.exp (-((Real.log k - Real.log l) * B / 4)) / Real.sqrt 8)
      * m = m * (K * Real.exp (-((Real.log k - Real.log l) * B / 4))) := by
    field_simp
  linarith

end TailLemma

end ReadB
