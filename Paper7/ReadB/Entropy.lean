/-
  ReadB/Entropy.lean — finite (discrete) entropy facts used in §2–§7, and lem:minority.
  Laws on finite sets are vectors of reals; entropies in nats.
-/
import Mathlib

open Finset Real

namespace ReadB

/-- **Gibbs' inequality** (finite form): `KL(P‖Q) ≥ 0` for a probability vector `P` and a
sub-probability vector `Q` with `Q > 0` wherever `P > 0`. -/
theorem gibbs {Ω : Type*} (s : Finset Ω) (P Q : Ω → ℝ) (hP : ∀ ω ∈ s, 0 ≤ P ω)
    (hP1 : ∑ ω ∈ s, P ω = 1) (hQ : ∀ ω ∈ s, 0 ≤ Q ω) (hQ1 : ∑ ω ∈ s, Q ω ≤ 1)
    (hPQ : ∀ ω ∈ s, 0 < P ω → 0 < Q ω) :
    0 ≤ ∑ ω ∈ s, P ω * Real.log (P ω / Q ω) := by
  have key : ∀ ω ∈ s, P ω - Q ω ≤ P ω * Real.log (P ω / Q ω) := by
    intro ω hω
    rcases (hP ω hω).eq_or_lt with h0 | hpos
    · rw [← h0]; simp [hQ ω hω]
    · have hq := hPQ ω hω hpos
      have := Real.one_sub_inv_le_log_of_pos (div_pos hpos hq)
      rw [inv_div] at this
      have h2 := mul_le_mul_of_nonneg_left this hpos.le
      have e : P ω * (1 - Q ω / P ω) = P ω - Q ω := by field_simp
      linarith
  calc (0 : ℝ) ≤ ∑ ω ∈ s, P ω - ∑ ω ∈ s, Q ω := by linarith
    _ = ∑ ω ∈ s, (P ω - Q ω) := by rw [sum_sub_distrib]
    _ ≤ _ := sum_le_sum key

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One-site marginal `P(X_i = 1)` of the uniform law on `F`. -/
noncomputable def marg (F : Finset (ι → Bool)) (i : ι) : ℝ :=
  ((F.filter fun x => x i = true).card : ℝ) / F.card

/-- Probability of symbol `a` at site `i` under the marginal. -/
noncomputable def margAt (F : Finset (ι → Bool)) (i : ι) (a : Bool) : ℝ :=
  if a then marg F i else 1 - marg F i

theorem marg_nonneg (F : Finset (ι → Bool)) (i : ι) : 0 ≤ marg F i := by
  unfold marg; positivity

theorem marg_le_one (F : Finset (ι → Bool)) (i : ι) : marg F i ≤ 1 := by
  unfold marg
  rcases (F.card).eq_zero_or_pos with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast card_filter_le _ _

theorem one_sub_marg (F : Finset (ι → Bool)) (hF : F.Nonempty) (i : ι) :
    1 - marg F i = ((F.filter fun x => x i = false).card : ℝ) / F.card := by
  unfold marg
  have hc : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  have := card_filter_add_card_filter_not (s := F) (fun x => x i = true)
  have e : (F.filter fun x => ¬ x i = true) = F.filter fun x => x i = false := by
    congr 1; ext x; simp
  rw [e] at this
  field_simp
  have : ((F.filter fun x => x i = true).card : ℝ) + (F.filter fun x => x i = false).card
      = F.card := by exact_mod_cast this
  linarith

theorem margAt_pos (F : Finset (ι → Bool)) (hF : F.Nonempty) {x : ι → Bool} (hx : x ∈ F)
    (i : ι) : 0 < margAt F i (x i) := by
  have hc : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  unfold margAt
  cases h : x i
  · simp only [Bool.false_eq_true, if_false]
    rw [one_sub_marg F hF]
    apply div_pos _ hc
    exact_mod_cast card_pos.2 ⟨x, mem_filter.2 ⟨hx, h⟩⟩
  · simp only [if_true]
    unfold marg
    apply div_pos _ hc
    exact_mod_cast card_pos.2 ⟨x, mem_filter.2 ⟨hx, h⟩⟩

/-- **Subadditivity** for the uniform law on `F`: `log |F| = H(X) ≤ ∑_i H(X_i)`. -/
theorem log_card_le_sum_binEntropy (F : Finset (ι → Bool)) (hF : F.Nonempty) :
    Real.log F.card ≤ ∑ i, binEntropy (marg F i) := by
  have hc : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  let Q : (ι → Bool) → ℝ := fun x => ∏ i, margAt F i (x i)
  have hQnn : ∀ x, 0 ≤ Q x := fun x => prod_nonneg fun i _ => by
    unfold margAt; split_ifs
    · exact marg_nonneg F i
    · linarith [marg_le_one F i]
  have hQsum : ∑ x, Q x = 1 := by
    simp only [Q]
    rw [← Fintype.prod_sum (fun i a => margAt F i a)]
    apply prod_eq_one
    intro i _
    simp [margAt]
  have hg := gibbs F (fun _ => (F.card : ℝ)⁻¹) Q (fun _ _ => by positivity)
    (by simp [sum_const, nsmul_eq_mul]; field_simp) (fun x _ => hQnn x)
    (by rw [← hQsum]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun x _ _ => hQnn x)
    (fun x hx _ => prod_pos fun i _ => margAt_pos F hF hx i)
  -- expand the Gibbs sum
  have hlogQ : ∀ x ∈ F, Real.log (Q x) = ∑ i, Real.log (margAt F i (x i)) := by
    intro x hx
    exact Real.log_prod (fun i _ => (margAt_pos F hF hx i).ne')
  have hsite : ∀ i, ∑ x ∈ F, Real.log (margAt F i (x i))
      = - (F.card : ℝ) * binEntropy (marg F i) := by
    intro i
    have hsplit : ∑ x ∈ F, Real.log (margAt F i (x i))
        = (F.filter fun x => x i = true).card * Real.log (marg F i)
          + (F.filter fun x => x i = false).card * Real.log (1 - marg F i) := by
      rw [← sum_filter_add_sum_filter_not F (fun x => x i = true)]
      congr 1
      · rw [sum_congr rfl (g := fun _ => Real.log (marg F i))]
        · simp
        · intro x hx; simp [margAt, (mem_filter.1 hx).2]
      · have e : (F.filter fun x => ¬ x i = true) = F.filter fun x => x i = false := by
          congr 1; ext x; simp
        rw [e, sum_congr rfl (g := fun _ => Real.log (1 - marg F i))]
        · simp
        · intro x hx; simp [margAt, (mem_filter.1 hx).2]
    rw [hsplit]
    have h1 : ((F.filter fun x => x i = true).card : ℝ) = F.card * marg F i := by
      unfold marg; field_simp
    have h0 : ((F.filter fun x => x i = false).card : ℝ) = F.card * (1 - marg F i) := by
      rw [one_sub_marg F hF]; field_simp
    rw [h1, h0, binEntropy, Real.log_inv, Real.log_inv]
    ring
  have expand : ∑ x ∈ F, (F.card : ℝ)⁻¹ * Real.log ((F.card : ℝ)⁻¹ / Q x)
      = - Real.log F.card + ∑ i, binEntropy (marg F i) := by
    have : ∀ x ∈ F, (F.card : ℝ)⁻¹ * Real.log ((F.card : ℝ)⁻¹ / Q x)
        = (F.card : ℝ)⁻¹ * (- Real.log F.card) - (F.card : ℝ)⁻¹ * Real.log (Q x) := by
      intro x hx
      rw [Real.log_div (by positivity) (prod_pos fun i _ => margAt_pos F hF hx i).ne',
        Real.log_inv]
      ring
    rw [sum_congr rfl this, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
      sum_congr rfl hlogQ, sum_comm, sum_congr rfl fun i _ => hsite i, mul_sum]
    field_simp
    simp [sum_neg_distrib]
  linarith [hg, expand]

/-- `h(p) ≤ 2 √p` for `0 ≤ p ≤ 1`. -/
theorem binEntropy_le_two_sqrt {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    binEntropy p ≤ 2 * Real.sqrt p := by
  rcases h0.eq_or_lt with rfl | hp
  · simp
  rcases h1.eq_or_lt with rfl | hp1
  · simp
  set L := Real.log p⁻¹ with hL
  have hh : binEntropy p ≤ p * (1 + L) := by
    have hlog := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - p by linarith)
    have : (1 - p) * Real.log (1 - p)⁻¹ ≤ p := by
      rw [Real.log_inv]
      have e : 1 - (1 - p)⁻¹ = -(p / (1 - p)) := by field_simp; ring
      rw [e] at hlog
      have := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 1 - p by linarith)
      have e2 : (1 - p) * -(p / (1 - p)) = -p := by field_simp
      linarith
    rw [binEntropy]; nlinarith
  -- 1 + L ≤ 2 e^{L/2} and p e^{L/2} = √p
  have hsq : 1 + L ≤ 2 * Real.exp (L / 2) := by
    have := Real.add_one_le_exp (L / 2); linarith [Real.log_nonneg (one_le_inv₀ hp |>.2 h1)]
  have he : Real.exp (L / 2) = (Real.sqrt p)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hp.le, Real.rpow_def_of_pos hp, hL, Real.log_inv]
    ring_nf
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.2 hp
  calc binEntropy p ≤ p * (1 + L) := hh
    _ ≤ p * (2 * Real.exp (L / 2)) := mul_le_mul_of_nonneg_left hsq hp.le
    _ = 2 * Real.sqrt p := by
        rw [he]; field_simp; rw [Real.sq_sqrt hp.le]

/-- **lem:minority.** `X` uniform on `F ⊆ {0,1}^I`, `|I| ≤ 2μ`, `log |F| ≥ κ μ`; then the
minority probabilities `p_i = min_a P(X_i = a)` satisfy `∑ p_i ≥ κ² μ / 8`. -/
theorem minority (F : Finset (ι → Bool)) (hF : F.Nonempty) {μ κ : ℝ} (hμ : 0 < μ)
    (hκ : 0 ≤ κ) (hI : (Fintype.card ι : ℝ) ≤ 2 * μ) (hlog : κ * μ ≤ Real.log F.card) :
    κ ^ 2 * μ / 8 ≤ ∑ i, min (marg F i) (1 - marg F i) := by
  set p : ι → ℝ := fun i => min (marg F i) (1 - marg F i) with hpdef
  have hp0 : ∀ i, 0 ≤ p i := fun i =>
    le_min (marg_nonneg F i) (by linarith [marg_le_one F i])
  have hhp : ∀ i, binEntropy (marg F i) = binEntropy (p i) := by
    intro i
    simp only [hpdef]
    rcases min_choice (marg F i) (1 - marg F i) with h | h <;> rw [h]
    rw [binEntropy_one_sub]
  have hp1 : ∀ i, p i ≤ 1 := fun i => (min_le_left _ _).trans (marg_le_one F i)
  set S := ∑ i, Real.sqrt (p i) with hS
  have h1 : κ * μ ≤ 2 * S := by
    calc κ * μ ≤ Real.log F.card := hlog
      _ ≤ ∑ i, binEntropy (marg F i) := log_card_le_sum_binEntropy F hF
      _ = ∑ i, binEntropy (p i) := sum_congr rfl fun i _ => hhp i
      _ ≤ ∑ i, 2 * Real.sqrt (p i) := sum_le_sum fun i _ => binEntropy_le_two_sqrt (hp0 i) (hp1 i)
      _ = 2 * S := by rw [hS, mul_sum]
  have h2 : S ^ 2 ≤ Fintype.card ι * ∑ i, p i := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι)) (f := fun i => Real.sqrt (p i))
    simpa [Real.sq_sqrt (hp0 _)] using this
  have hsum0 : 0 ≤ ∑ i, p i := sum_nonneg fun i _ => hp0 i
  have h3 : (κ * μ) ^ 2 ≤ 8 * μ * ∑ i, p i := by
    have hkm : 0 ≤ κ * μ := by positivity
    calc (κ * μ) ^ 2 ≤ (2 * S) ^ 2 := pow_le_pow_left₀ hkm h1 2
      _ = 4 * S ^ 2 := by ring
      _ ≤ 4 * (Fintype.card ι * ∑ i, p i) := by linarith
      _ ≤ 4 * (2 * μ * ∑ i, p i) := by nlinarith
      _ = 8 * μ * ∑ i, p i := by ring
  rw [div_le_iff₀ (by norm_num)]
  have : κ ^ 2 * μ * μ ≤ 8 * (∑ i, p i) * μ := by nlinarith
  nlinarith

end ReadB
