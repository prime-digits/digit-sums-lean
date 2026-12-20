import Mathlib
import DigitSums.H1.P1B1.TermFullTypeINum

/-!
# prop:term-full Step 2 (Type I) on the actual pieces `log(x/u) f(x) 1_{I_u}(x)` (Duet E, thread b1cyl)

Paper 1 v4.2, proof of prop:term-full, Step 2: "radix-decomposing `I_u` to depth `3κn` writes
`f 1_{I_u}` as disjoint twisted cylinders `f_j` (`∑ M_{f_j} ≤ M_f`) plus endpoint intervals",
and the `log v` of `Λ_I = μ_{≤U} * log` is removed by partial summation.

* `abel_bound`: partial summation, `‖∑_{[L,R)} w h‖ ≤ 2 W max_y ‖∑_{[L,y)} h‖` for `w` nondecreasing,
  `0 ≤ w ≤ W`.
* `card_le_of_modEq`: a set in an interval of length `L`, pairwise congruent mod `M`, has
  `≤ L/M + 2` elements.
* `topCyl`: the sub-cylinder `C ∩ {⌊x/b^{j0}⌋ = c}` (prescribe the top `m - j0` digits);
  `g_mul_top`: `g(x) 1[⌊x/b^{j0}⌋ = c] = [c consistent] g_c(x)`; `sum_cardZ_top_le`: `∑_c #Z_c ≤ #Z`.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace DigitSums.H1.P1B1.TermFullTypeICyl

open Finset
open scoped BigOperators
open DigitSums.H1.EndBlock

/-! ## Partial summation -/

/-- **Partial summation.** -/
theorem abel_bound (L R : ℕ) (w : ℕ → ℝ) (h : ℕ → ℂ) {M Wt : ℝ} (hM0 : 0 ≤ M) (hW0 : 0 ≤ Wt)
    (hM : ∀ y, L ≤ y → y ≤ R → ‖∑ x ∈ Ico L y, h x‖ ≤ M)
    (hmono : ∀ x y, L ≤ x → x ≤ y → y < R → w x ≤ w y)
    (h0 : L < R → 0 ≤ w L) (hW : ∀ x, L ≤ x → x < R → w x ≤ Wt) :
    ‖∑ x ∈ Ico L R, (w x : ℂ) * h x‖ ≤ 2 * Wt * M := by
  rcases Nat.lt_or_ge L R with hLR | hLR
  swap
  · rw [Ico_eq_empty_of_le hLR]; simp; positivity
  obtain ⟨n, rfl⟩ : ∃ n, R = L + (n + 1) := ⟨R - L - 1, by omega⟩
  rw [sum_Ico_eq_sum_range, show L + (n + 1) - L = n + 1 by omega]
  set f : ℕ → ℝ := fun i => w (L + i)
  set g : ℕ → ℂ := fun i => h (L + i)
  have hG : ∀ k, k ≤ n + 1 → ‖∑ i ∈ range k, g i‖ ≤ M := by
    intro k hk
    have := hM (L + k) (by omega) (by omega)
    rwa [sum_Ico_eq_sum_range, show L + k - L = k by omega] at this
  have hsm : ∀ i ∈ range (n + 1), ((w (L + i) : ℂ) * h (L + i)) = f i • g i := by
    intro i _; simp [f, g, Complex.real_smul]
  rw [sum_congr rfl hsm, sum_range_by_parts]
  simp only [show n + 1 - 1 = n by omega]
  have hfmono : ∀ i, i < n → f i ≤ f (i + 1) := fun i hi =>
    hmono _ _ (by omega) (by omega) (by omega)
  have hf0 : 0 ≤ f 0 := by simpa [f] using h0 hLR
  have hfn : f n ≤ Wt := hW _ (by omega) (by omega)
  have htel : ∑ i ∈ range n, (f (i + 1) - f i) = f n - f 0 := sum_range_sub f n
  have hfn0 : 0 ≤ f n := by
    have : ∀ k, k ≤ n → f 0 ≤ f k := by
      intro k hk
      induction k with
      | zero => exact le_refl _
      | succ k ih => exact (ih (by omega)).trans (hfmono k (by omega))
    exact hf0.trans (this n le_rfl)
  calc ‖f n • ∑ i ∈ range (n + 1), g i - ∑ i ∈ range n, (f (i + 1) - f i) • ∑ j ∈ range (i + 1), g j‖
      ≤ ‖f n • ∑ i ∈ range (n + 1), g i‖ +
          ‖∑ i ∈ range n, (f (i + 1) - f i) • ∑ j ∈ range (i + 1), g j‖ := norm_sub_le _ _
    _ ≤ f n * M + ∑ i ∈ range n, (f (i + 1) - f i) * M := by
        gcongr
        · rw [norm_smul, Real.norm_of_nonneg hfn0]
          exact mul_le_mul_of_nonneg_left (hG _ le_rfl) hfn0
        · refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
          have hd : 0 ≤ f (i + 1) - f i := sub_nonneg.2 (hfmono i (mem_range.1 hi))
          rw [norm_smul, Real.norm_of_nonneg hd]
          exact mul_le_mul_of_nonneg_left (hG _ (by have := mem_range.1 hi; omega)) hd
    _ = (2 * f n - f 0) * M := by rw [← sum_mul, htel]; ring
    _ ≤ 2 * Wt * M := by
        apply mul_le_mul_of_nonneg_right _ hM0; linarith

/-! ## Counting in short intervals -/

/-- A set inside `[s, s + L)` whose elements are pairwise congruent mod `M` has at most
`L/M + 2` elements. -/
theorem card_le_of_modEq {S : Finset ℕ} {s L M : ℕ} (hM : 1 ≤ M) (hS : S ⊆ Ico s (s + L))
    (hcong : ∀ x ∈ S, ∀ y ∈ S, x % M = y % M) :
    (S.card : ℝ) ≤ (L : ℝ) / M + 2 := by
  have hinj : Set.InjOn (fun x => x / M) S := by
    intro x hx y hy hxy
    have h1 := Nat.div_add_mod x M
    have h2 := Nat.div_add_mod y M
    simp only at hxy
    rw [hxy, hcong x hx y hy] at h1
    omega
  have himg : S.image (fun x => x / M) ⊆ Icc (s / M) ((s + L) / M) := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hc
    have := mem_Ico.1 (hS hx)
    exact mem_Icc.2 ⟨Nat.div_le_div_right this.1, Nat.div_le_div_right this.2.le⟩
  have hcard : S.card ≤ (s + L) / M + 1 - s / M := by
    rw [← card_image_of_injOn hinj]
    exact (card_le_card himg).trans (by simp)
  have hle : s / M ≤ (s + L) / M := Nat.div_le_div_right (by omega)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  -- `M ((s+L)/M) ≤ s + L` and `s < M (s/M) + M`
  have e1 : M * ((s + L) / M) ≤ s + L := Nat.mul_div_le _ _
  have e2 : s < M * (s / M) + M := by
    have := Nat.div_add_mod s M
    have := Nat.mod_lt s (show 0 < M by omega)
    omega
  have hdiff : ((((s + L) / M : ℕ) : ℝ) - ((s / M : ℕ) : ℝ)) ≤ L / M + 1 := by
    have e1' : (M : ℝ) * ((s + L) / M : ℕ) ≤ s + L := by exact_mod_cast e1
    have e2' : (s : ℝ) < M * (s / M : ℕ) + M := by exact_mod_cast e2
    have : (M : ℝ) * ((((s + L) / M : ℕ) : ℝ) - ((s / M : ℕ) : ℝ)) ≤ M * (L / M + 1) := by
      rw [mul_add, mul_div_cancel₀ _ hM'.ne']; nlinarith
    exact le_of_mul_le_mul_left this hM'
  have : (S.card : ℝ) ≤ (((s + L) / M : ℕ) : ℝ) + 1 - ((s / M : ℕ) : ℝ) := by
    have := hcard
    rw [show (s + L) / M + 1 - s / M = ((s + L) / M - s / M) + 1 by omega] at this
    have h' : ((((s + L) / M - s / M + 1 : ℕ)) : ℝ) = (((s + L) / M : ℕ) : ℝ) - ((s / M : ℕ) : ℝ) + 1 := by
      push_cast [Nat.cast_sub hle]; ring
    calc (S.card : ℝ) ≤ (((s + L) / M - s / M + 1 : ℕ) : ℝ) := by exact_mod_cast this
      _ = _ := by rw [h']; ring
  linarith

/-! ## Top-digit sub-cylinders -/

/-- `C ∩ {⌊x/b^{j0}⌋ = c}`: prescribe the positions `[j0, m)` to the digits of `c`. -/
def topCyl (C : TwCyl) (b m j0 c : ℕ) : TwCyl where
  Z := C.Z ∪ Ico j0 m
  dv := fun s => if s < j0 then C.dv s else dig b (s - j0) c
  T := C.T
  st := C.st
  len := C.len
  u := C.u
  r0 := C.r0

/-- `c` agrees with the prescriptions of `C` on `[j0, m)`. -/
def Cons (C : TwCyl) (b j0 c : ℕ) : Prop := ∀ s ∈ C.Z, j0 ≤ s → C.dv s = dig b (s - j0) c

instance (C : TwCyl) (b j0 : ℕ) : DecidablePred (Cons C b j0) := fun c => by
  unfold Cons; infer_instance

lemma dig_div_pow (b j s x : ℕ) : dig b s (x / b ^ j) = dig b (s + j) x := by
  unfold dig; rw [Nat.div_div_eq_div_mul, ← pow_add, add_comm j s]

lemma inZ_top_iff (C : TwCyl) {b m j0 c x : ℕ} (hb : 1 ≤ b) (hj : j0 ≤ m) (hx : x < b ^ m)
    (hc : c < b ^ (m - j0)) (hcons : Cons C b j0 c) :
    inZ b (topCyl C b m j0 c).Z (topCyl C b m j0 c).dv x ↔ inZ b C.Z C.dv x ∧ x / b ^ j0 = c := by
  have hbpos : 0 < b ^ j0 := pow_pos (by omega) _
  constructor
  · intro h
    have h' : ∀ s ∈ C.Z ∪ Ico j0 m, dig b s x = (if s < j0 then C.dv s else dig b (s - j0) c) := h
    refine ⟨fun s hs => ?_, ?_⟩
    · rw [h' s (mem_union_left _ hs)]
      split_ifs with hsj
      · rfl
      · exact (hcons s hs (by omega)).symm
    · have hxl : x / b ^ j0 < b ^ (m - j0) := by
        rw [Nat.div_lt_iff_lt_mul hbpos, ← pow_add, Nat.sub_add_cancel hj]; exact hx
      rw [eq_sum_dig (x := x / b ^ j0) hxl, eq_sum_dig (x := c) hc]
      refine sum_congr rfl fun s hs => ?_
      have hs' := mem_range.1 hs
      rw [dig_div_pow, h' (s + j0) (mem_union_right _ (mem_Ico.2 ⟨by omega, by omega⟩)),
        if_neg (by omega), Nat.add_sub_cancel]
  · rintro ⟨hin, hxc⟩ s hs
    show dig b s x = (if s < j0 then C.dv s else dig b (s - j0) c)
    split_ifs with hsj
    · rcases mem_union.1 hs with h | h
      · exact hin s h
      · exact absurd (mem_Ico.1 h).1 (by omega)
    · rw [← hxc, dig_div_pow, Nat.sub_add_cancel (by omega)]

lemma g_top_def (C : TwCyl) (b m j0 c x : ℕ) :
    (topCyl C b m j0 c).g b x =
      (if inZ b (topCyl C b m j0 c).Z (topCyl C b m j0 c).dv x then 1 else 0) *
        ∏ t : Fin C.T, ee ((C.u t : ℝ) * (C.xR b t x : ℝ) / (C.r0 : ℝ)) := rfl

/-- **The sub-cylinder identity** `g(x) 1[⌊x/b^{j0}⌋ = c] = [c consistent] g_c(x)`. -/
theorem g_mul_top (C : TwCyl) {b m j0 c x : ℕ} (hb : 1 ≤ b) (hj : j0 ≤ m) (hx : x < b ^ m)
    (hc : c < b ^ (m - j0)) :
    C.g b x * (if x / b ^ j0 = c then 1 else 0) =
      if Cons C b j0 c then (topCyl C b m j0 c).g b x else 0 := by
  rw [g_top_def]
  unfold TwCyl.g
  by_cases hcons : Cons C b j0 c
  · rw [if_pos hcons]
    have hiff := inZ_top_iff C hb hj hx hc hcons
    by_cases hxc : x / b ^ j0 = c
    · rw [if_pos hxc, mul_one]
      by_cases hin : inZ b C.Z C.dv x
      · rw [if_pos hin, if_pos (hiff.2 ⟨hin, hxc⟩)]
      · rw [if_neg hin, if_neg (fun h => hin (hiff.1 h).1)]
    · rw [if_neg hxc, mul_zero, if_neg (fun h => hxc (hiff.1 h).2), zero_mul]
  · rw [if_neg hcons]
    by_cases hxc : x / b ^ j0 = c
    · rw [if_pos hxc, mul_one]
      have hin : ¬ inZ b C.Z C.dv x := by
        intro hin; apply hcons
        intro s hs hsj
        rw [← hin s hs, ← hxc, dig_div_pow, Nat.sub_add_cancel hsj]
      rw [if_neg hin, zero_mul]
    · rw [if_neg hxc, mul_zero]

lemma norm_g_le (C : TwCyl) (b x : ℕ) : ‖C.g b x‖ ≤ 1 := by
  unfold TwCyl.g
  rw [norm_mul, norm_prod]
  simp only [norm_ee, prod_const_one, mul_one]
  split_ifs <;> simp

lemma g_eq_zero_of_cardZ (C : TwCyl) {b m : ℕ} (h : cardZ b m C.Z C.dv = 0) {x : ℕ}
    (hx : x < b ^ m) : C.g b x = 0 := by
  unfold cardZ at h
  rw [card_eq_zero, filter_eq_empty_iff] at h
  unfold TwCyl.g
  rw [if_neg (h (mem_range.2 hx)), zero_mul]

/-- **Masses add up**: `∑_{c consistent} #Z_c ≤ #Z`. -/
theorem sum_cardZ_top_le (C : TwCyl) {b m j0 : ℕ} (hb : 1 ≤ b) (hj : j0 ≤ m) :
    ∑ c ∈ (range (b ^ (m - j0))).filter (Cons C b j0),
        cardZ b m (topCyl C b m j0 c).Z (topCyl C b m j0 c).dv ≤ cardZ b m C.Z C.dv := by
  have hbpos : 0 < b ^ j0 := pow_pos (by omega) _
  have hmaps : ∀ x ∈ (range (b ^ m)).filter (inZ b C.Z C.dv), x / b ^ j0 ∈ range (b ^ (m - j0)) := by
    intro x hx
    have := mem_range.1 (mem_filter.1 hx).1
    rw [mem_range, Nat.div_lt_iff_lt_mul hbpos, ← pow_add, Nat.sub_add_cancel hj]; exact this
  unfold cardZ
  rw [card_eq_sum_card_fiberwise hmaps]
  refine (sum_le_sum fun c hc => le_of_eq ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _)
  have hc := mem_filter.1 hc
  rw [filter_filter]
  congr 1
  apply filter_congr
  intro x hx
  exact inZ_top_iff C hb hj (mem_range.1 hx) (mem_range.1 hc.1) hc.2

end DigitSums.H1.P1B1.TermFullTypeICyl

#print axioms DigitSums.H1.P1B1.TermFullTypeICyl.abel_bound
#print axioms DigitSums.H1.P1B1.TermFullTypeICyl.card_le_of_modEq
#print axioms DigitSums.H1.P1B1.TermFullTypeICyl.g_mul_top
#print axioms DigitSums.H1.P1B1.TermFullTypeICyl.sum_cardZ_top_le
