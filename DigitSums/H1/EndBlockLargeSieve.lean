import Mathlib
import DigitSums.H1.EndBlockDigits

/-!
# Paper 1 v4.3, Lemma `lem:base-digits` (ii)

The `L¹` large sieve over reduced fractions `a/u`, `U ≤ u < 2U`, `(u,b)=1`, for a twisted
cylinder restricted to a window of `m'` positions (`TwCyl.base_digits_ii`), via Gallagher's
`L¹`-Sobolev inequality and the `L¹` Bernstein inequality (`farey_L1`), the permutation
`a ↦ b^s a` of reduced residues (`sum_red_mul`) and part (i) on the window.

Unconditional; no `sorry`.
-/

namespace DigitSums.H1.EndBlock
open scoped BigOperators
open Complex Real Finset MeasureTheory

/-! ## Lemma `lem:base-digits`(ii): the `L¹` large sieve over reduced fractions -/

/-- Reduced residues `a mod u`, `0 ≤ a < u`, `(a,u)=1`. -/
def red (u : ℕ) : Finset ℕ := (range u).filter (fun a => Nat.Coprime a u)

/-- Multiplication by a unit `e` permutes reduced residues: for `1`-periodic `F`,
`∑*_a F(ea/u) = ∑*_a F(a/u)`. -/
lemma sum_red_mul (F : ℝ → ℝ) (hF : ∀ (w : ℝ) (k : ℤ), F (w + k) = F w) {u e : ℕ} (hu : 1 ≤ u)
    (he : Nat.Coprime e u) :
    ∑ a ∈ red u, F ((e : ℝ) * a / u) = ∑ a ∈ red u, F ((a : ℝ) / u) := by
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  set i : ℕ → ℕ := fun a => e * a % u
  have hmaps : ∀ a ∈ red u, i a ∈ red u := by
    intro a ha
    simp only [red, Finset.mem_filter, Finset.mem_range] at ha ⊢
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    have hc : Nat.Coprime (e * a) u := Nat.coprime_mul_iff_left.2 ⟨he, ha.2⟩
    show Nat.gcd (e * a % u) u = 1
    rw [← Nat.gcd_rec, Nat.gcd_comm]; exact hc
  have hinj : Set.InjOn i (red u) := by
    intro a ha a' ha' h
    simp only [red, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at ha ha'
    have hmod : e * a ≡ e * a' [MOD u] := h
    have := Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact he) hmod
    exact Nat.ModEq.eq_of_lt_of_lt this ha.1 ha'.1
  have himage : (red u).image i = red u := by
    apply Finset.eq_of_subset_of_card_le
    · intro c hc; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc; exact hmaps a ha
    · rw [Finset.card_image_of_injOn hinj]
  have hterm : ∀ a ∈ red u, F ((e : ℝ) * a / u) = F ((i a : ℝ) / u) := by
    intro a _
    have hdiv : (e * a : ℕ) = u * (e * a / u) + i a := (Nat.div_add_mod _ _).symm
    generalize e * a / u = q at hdiv
    have h2 : (e : ℝ) * a = (u : ℝ) * (q : ℝ) + (i a : ℝ) := by exact_mod_cast hdiv
    have : (e : ℝ) * a / u = (i a : ℝ) / u + ((q : ℤ) : ℝ) := by
      rw [Int.cast_natCast, h2]; field_simp; ring
    rw [this, hF]
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.sum_image (s := red u) (g := i) (f := fun c : ℕ => F ((c : ℝ) / u)) hinj, himage]

/-- A trigonometric polynomial with frequencies in `[0, N)`. -/
noncomputable def tp (N : ℕ) (c : ℕ → ℂ) (w : ℝ) : ℂ := ∑ x ∈ range N, c x * ee ((x : ℝ) * w)

lemma tp_add_int (N : ℕ) (c : ℕ → ℂ) (w : ℝ) (k : ℤ) : tp N c (w + k) = tp N c w := by
  unfold tp
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_add, show (x : ℝ) * (k : ℝ) = ((x * k : ℤ) : ℝ) by push_cast; ring, ee_add_int]

lemma continuous_tp (N : ℕ) (c : ℕ → ℂ) : Continuous (tp N c) := by
  unfold tp ee; fun_prop

/-- `tp` shifted by `-d` is a `trigPoly` on `[-N, N]`. -/
lemma tp_shift_eq_trigPoly (N : ℕ) (c : ℕ → ℂ) (d : ℝ) (w : ℝ) :
    tp N c (w - d) = trigPoly N
      (fun y : ℤ => if 0 ≤ y ∧ y < N then c y.toNat * ee (-(y : ℝ) * d) else 0) w := by
  unfold tp trigPoly
  symm
  rw [← Finset.sum_subset (s₁ := (range N).image (fun x : ℕ => (x : ℤ)))]
  · rw [Finset.sum_image (fun x _ y _ h => by exact_mod_cast h)]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := Finset.mem_range.1 hx
    dsimp only
    rw [if_pos ⟨by positivity, by exact_mod_cast hx'⟩, Int.toNat_natCast, mul_assoc, ← ee_add]
    congr 2; push_cast; ring
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    simp only [Finset.mem_Icc]; have := Finset.mem_range.1 hx; constructor <;> omega
  · intro y _ hy
    dsimp only
    rw [if_neg, zero_mul]
    rintro ⟨h0, h1⟩
    apply hy
    exact Finset.mem_image.2 ⟨y.toNat, Finset.mem_range.2 (by omega), by omega⟩

/-- **`L¹` large sieve at Farey points** (Gallagher's Sobolev inequality + `L¹` Bernstein):
for `U ≥ 1` and moduli `u ∈ [U, 2U)`,
`∑_u ∑*_a |P(a/u)| ≤ (4U² + 2πN) ∫_0^1 |P|`. -/
theorem farey_L1 {N : ℕ} (hN : 1 ≤ N) (c : ℕ → ℂ) {U : ℝ} (hU : 1 ≤ U) (Us : Finset ℕ)
    (hUs : ∀ u ∈ Us, U ≤ u ∧ (u : ℝ) < 2 * U) :
    ∑ u ∈ Us, ∑ a ∈ red u, ‖tp N c ((a : ℝ) / u)‖ ≤
      (4 * U ^ 2 + 2 * Real.pi * N) * ∫ w in (0 : ℝ)..1, ‖tp N c w‖ := by
  set δ : ℝ := 1 / (4 * U ^ 2) with hδ
  have hUpos : 0 < U := by linarith
  have hδpos : 0 < δ := by positivity
  set c' : ℤ → ℂ := fun y => if 0 ≤ y ∧ y < N then c y.toNat * ee (-(y : ℝ) * (δ / 2)) else 0
  set f : ℝ → ℂ := trigPoly N c'
  have hf : ∀ w, f w = tp N c (w - δ / 2) := fun w => (tp_shift_eq_trigPoly N c (δ / 2) w).symm
  -- points
  set P : Finset (Σ _ : ℕ, ℕ) := Us.sigma red
  set pt : (Σ _ : ℕ, ℕ) → ℝ := fun p => (p.2 : ℝ) / p.1 + δ / 2
  have hmemP : ∀ p ∈ P, p.2 < p.1 ∧ Nat.Coprime p.2 p.1 ∧ U ≤ p.1 ∧ (p.1 : ℝ) < 2 * U := by
    intro p hp
    simp only [P, Finset.mem_sigma, red, Finset.mem_filter, Finset.mem_range] at hp
    exact ⟨hp.2.1, hp.2.2, hUs _ hp.1⟩
  -- cross-multiplication
  have hcross : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p.2 * q.1 ≠ q.2 * p.1 := by
    intro p hp q hq hne heq
    obtain ⟨hp1, hp2, hp3, _⟩ := hmemP p hp
    obtain ⟨hq1, hq2, hq3, _⟩ := hmemP q hq
    have hu1 : p.1 ∣ q.1 := by
      have : p.1 ∣ p.2 * q.1 := ⟨q.2, by rw [heq]; ring⟩
      exact (Nat.Coprime.symm hp2).dvd_of_dvd_mul_left this
    have hu2 : q.1 ∣ p.1 := by
      have : q.1 ∣ q.2 * p.1 := ⟨p.2, by rw [← heq]; ring⟩
      exact (Nat.Coprime.symm hq2).dvd_of_dvd_mul_left this
    have hu : p.1 = q.1 := Nat.dvd_antisymm hu1 hu2
    have hp1pos : 0 < p.1 := by omega
    have ha : p.2 = q.2 := by
      rw [hu] at heq; exact Nat.eq_of_mul_eq_mul_right (by omega) heq
    apply hne
    obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q
    simp only at hu ha; subst hu; subst ha; rfl
  have hgap : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → δ ≤ |(p.2 : ℝ) / p.1 - (q.2 : ℝ) / q.1| := by
    intro p hp q hq hne
    obtain ⟨_, _, hp3, hp4⟩ := hmemP p hp
    obtain ⟨_, _, hq3, hq4⟩ := hmemP q hq
    have hp1 : (0 : ℝ) < p.1 := by linarith
    have hq1 : (0 : ℝ) < q.1 := by linarith
    have hne' := hcross p hp q hq hne
    have hint : (1 : ℝ) ≤ |(p.2 : ℝ) * q.1 - (q.2 : ℝ) * p.1| := by
      have : ((p.2 * q.1 : ℕ) : ℤ) - ((q.2 * p.1 : ℕ) : ℤ) ≠ 0 := by
        intro h; apply hne'; exact_mod_cast sub_eq_zero.1 h
      have h1 := Int.one_le_abs this
      have h2 : ((|((p.2 * q.1 : ℕ) : ℤ) - ((q.2 * p.1 : ℕ) : ℤ)| : ℤ) : ℝ) =
          |(p.2 : ℝ) * q.1 - (q.2 : ℝ) * p.1| := by push_cast; rfl
      rw [← h2]; exact_mod_cast h1
    have heq : (p.2 : ℝ) / p.1 - (q.2 : ℝ) / q.1 =
        ((p.2 : ℝ) * q.1 - (q.2 : ℝ) * p.1) / ((p.1 : ℝ) * q.1) := by field_simp
    rw [heq, abs_div, abs_of_pos (mul_pos hp1 hq1), le_div_iff₀ (mul_pos hp1 hq1)]
    have hprod : (p.1 : ℝ) * q.1 ≤ 4 * U ^ 2 := by nlinarith
    calc δ * ((p.1 : ℝ) * q.1) ≤ δ * (4 * U ^ 2) := by gcongr
      _ = 1 := by rw [hδ]; field_simp
      _ ≤ _ := hint
  have hinj : Set.InjOn pt P := by
    intro p hp q hq h
    by_contra hne
    have hg := hgap p hp q hq hne
    simp only [pt] at h
    have hz : (p.2 : ℝ) / p.1 - (q.2 : ℝ) / q.1 = 0 := by linarith
    rw [hz, abs_zero] at hg
    linarith
  -- rewrite the sum
  have hsum : ∑ u ∈ Us, ∑ a ∈ red u, ‖tp N c ((a : ℝ) / u)‖ = ∑ x ∈ P.image pt, ‖f x‖ := by
    rw [Finset.sum_image hinj, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ => ?_
    simp only [pt]; rw [hf]; congr 2; ring
  -- Gallagher
  have hfC : ContDiff ℝ 1 f := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun w => (hasDerivAt_trigPoly N c' w).differentiableAt, ?_⟩
    have : deriv f = trigPolyDeriv N c' := funext fun w => (hasDerivAt_trigPoly N c' w).deriv
    rw [this]; unfold trigPolyDeriv ee; fun_prop
  have hG := sobolev_gallagher_well_spaced hfC hδpos (P.image pt)
    (by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨h1, _, h3, h4⟩ := hmemP p hp
      have hp1 : (0 : ℝ) < p.1 := by linarith
      simp only [pt]
      have hnn : (0 : ℝ) ≤ (p.2 : ℝ) / p.1 := by positivity
      refine ⟨by linarith, ?_⟩
      have ha : (p.2 : ℝ) + 1 ≤ p.1 := by exact_mod_cast h1
      have hu4 : (p.1 : ℝ) ≤ 4 * U ^ 2 := by nlinarith
      have : (p.2 : ℝ) / p.1 ≤ 1 - δ := by
        rw [div_le_iff₀ hp1, hδ]
        have : (1 / (4 * U ^ 2)) * (p.1 : ℝ) ≤ 1 := by
          rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; exact hu4
        nlinarith
      linarith)
    (by
      intro x hx y hy hxy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
      have hne : p ≠ q := fun h => hxy (by rw [h])
      have := hgap p hp q hq hne
      simp only [pt]
      rwa [show (p.2 : ℝ) / p.1 + δ / 2 - ((q.2 : ℝ) / q.1 + δ / 2) =
        (p.2 : ℝ) / p.1 - (q.2 : ℝ) / q.1 by ring])
  -- Bernstein
  have hderiv : ∀ w, deriv f w = trigPolyDeriv N c' w := fun w => (hasDerivAt_trigPoly N c' w).deriv
  have hB := bernstein_L1 hN c'
  simp_rw [← hderiv] at hB
  -- periodic shift of the integral
  have hshift : ∫ w in (0 : ℝ)..1, ‖f w‖ = ∫ w in (0 : ℝ)..1, ‖tp N c w‖ := by
    simp_rw [hf]
    rw [intervalIntegral.integral_comp_sub_right (fun w => ‖tp N c w‖)]
    have hper : Function.Periodic (fun w => ‖tp N c w‖) 1 := by
      intro w; simp only; rw [show w + 1 = w + ((1 : ℤ) : ℝ) by simp, tp_add_int]
    have := hper.intervalIntegral_add_eq (0 - δ / 2) 0
    rw [show (0 : ℝ) - δ / 2 + 1 = 1 - δ / 2 by ring, zero_add] at this
    exact this
  change ∫ φ in (0 : ℝ)..1, ‖deriv f φ‖ ≤ 2 * Real.pi * N * ∫ φ in (0 : ℝ)..1, ‖f φ‖ at hB
  rw [hshift] at hB
  rw [hsum]
  have hδinv : 1 / δ = 4 * U ^ 2 := by rw [hδ]; field_simp
  rw [hδinv, hshift] at hG
  calc ∑ x ∈ P.image pt, ‖f x‖ ≤ 4 * U ^ 2 * (∫ w in (0 : ℝ)..1, ‖tp N c w‖) +
        ∫ w in (0 : ℝ)..1, ‖deriv f w‖ := hG
    _ ≤ 4 * U ^ 2 * (∫ w in (0 : ℝ)..1, ‖tp N c w‖) +
        2 * Real.pi * N * ∫ w in (0 : ℝ)..1, ‖tp N c w‖ := by linarith
    _ = _ := by ring


/-! ## Windows -/

/-- Prescribed positions of the window `[s0, s0+m')`, relabelled to `[0, m')`. -/
def winZ (Z : Finset ℕ) (s0 m' : ℕ) : Finset ℕ := (range m').filter (fun k => s0 + k ∈ Z)

lemma pcompat_shift {b : ℕ} {Z : Finset ℕ} {θ : ℕ → ℝ} {s0 m' : ℕ} :
    ∀ (bs : List Blk) (i : ℕ), PCompat b Z θ (s0 + i) bs → i + totLen bs ≤ m' →
      PCompat b (winZ Z s0 m') (fun k => θ (s0 + k)) i bs
  | [], _, _, _ => trivial
  | .pres :: bs, i, h, hl => by
      simp only [totLen, Blk.len] at hl
      refine ⟨?_, pcompat_shift bs (i + 1) (by rw [← add_assoc]; exact h.2) (by omega)⟩
      simp only [winZ, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, h.1⟩
  | .seg L φ :: bs, i, h, hl => by
      simp only [totLen, Blk.len] at hl
      obtain ⟨hL, hk, hrest⟩ := h
      refine ⟨hL, fun k hkL => ⟨?_, ?_⟩,
        pcompat_shift bs (i + L) (by rw [← add_assoc]; exact hrest) (by omega)⟩
      · simp only [winZ, Finset.mem_filter, not_and]
        intro _ hmem; exact (hk k hkL).1 (by rwa [← add_assoc] at hmem)
      · simp only; rw [← add_assoc]; exact (hk k hkL).2

lemma Pfree_window {b : ℕ} (Z : Finset ℕ) (θ : ℕ → ℝ) (ϑ : ℝ) (s0 m' : ℕ) :
    Pfree b Z θ ϑ s0 (s0 + m') =
      Pfree b (winZ Z s0 m') (fun k => θ (s0 + k)) ((b : ℝ) ^ s0 * ϑ) 0 m' := by
  unfold Pfree
  rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel_left, Nat.Ico_zero_eq_range]
  refine Finset.prod_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  have hiff : (k ∈ winZ Z s0 m') ↔ (s0 + k ∈ Z) := by
    simp [winZ, hk']
  by_cases h : s0 + k ∈ Z
  · rw [if_pos h, if_pos (hiff.2 h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.1 h')), pow_add]; ring_nf

lemma Pfree_le_window {b : ℕ} (hb : 1 ≤ b) (Z : Finset ℕ) (θ : ℕ → ℝ) (ϑ : ℝ) {s0 m' m : ℕ}
    (hw : s0 + m' ≤ m) : Pfree b Z θ ϑ 0 m ≤ Pfree b Z θ ϑ s0 (s0 + m') := by
  unfold Pfree
  apply prod_le_prod_subset
  · intro s hs; simp only [Finset.mem_Ico] at hs ⊢; omega
  · intro s _; split_ifs <;> positivity
  · intro s _; split_ifs
    · exact le_rfl
    · exact norm_DL_le_one hb 1 _

lemma Vp_eq_tp (b m : ℕ) (Z : Finset ℕ) (dv : ℕ → ℕ) (θ : ℕ → ℝ) (ϑ : ℝ) :
    Vp b m Z dv θ ϑ = tp (b ^ m) (fun x => ((cardZ b m Z dv : ℂ))⁻¹ *
      (if inZ b Z dv x then ee (∑ s ∈ range m, (dig b s x : ℝ) * θ s) else 0)) ϑ := by
  unfold Vp tp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

lemma segW_prod_nonneg {b : ℕ} (hb : 1 ≤ b) : ∀ bs : List Blk, 0 ≤ (bs.map (segW b)).prod
  | [] => by simp
  | B :: bs => by
      simp only [List.map_cons, List.prod_cons]
      refine mul_nonneg ?_ (segW_prod_nonneg hb bs)
      cases B with
      | pres => simp [segW]
      | seg L φ =>
          simp only [segW]
          have : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast hb)
          positivity

namespace TwCyl
variable (C : TwCyl)

/-- **Lemma `lem:base-digits`(ii).** Paper: "If `U ≥ 1` and a window of `m'` consecutive
positions has `4U² ≤ b^{m'}`, with `p'` prescribed positions and segments `J'` (cut at the window
ends), then `∑_{U≤u<2U, (u,b)=1} ∑*_{a mod u} |V_g(a/u)| ≤ 8 b^{p'} ∏_{J'}(3+|J'| log b)`."
The window is `[s0, s0+m') ⊆ [0,m)`; `p'` counts its prescribed positions; its segments are any
block list compatible with `g` covering exactly the window (`TCompat` from `s0`, total length
`m'`), the paper's cut maximal segments being one such list. -/
theorem base_digits_ii {b m : ℕ} (hb : 2 ≤ b) (hZ : C.Z ⊆ range m)
    (hdv : ∀ s ∈ C.Z, C.dv s < b) (hd : C.Disj) {U : ℝ} (hU : 1 ≤ U) {s0 m' : ℕ}
    (hwin : s0 + m' ≤ m) (hUm : 4 * U ^ 2 ≤ (b : ℝ) ^ m') (bs : List Blk)
    (hbs : C.TCompat b s0 bs) (hlen : totLen bs = m') :
    ∑ u ∈ (range ⌈2 * U⌉₊).filter (fun u : ℕ => U ≤ u ∧ (u : ℝ) < 2 * U ∧ Nat.Coprime u b),
      ∑ a ∈ (range u).filter (fun a => Nat.Coprime a u), ‖C.V b m ((a : ℝ) / u)‖ ≤
      8 * (b : ℝ) ^ (winZ C.Z s0 m').card * (bs.map (segW b)).prod := by
  have hb1 : 1 ≤ b := by omega
  set Us := (range ⌈2 * U⌉₊).filter (fun u : ℕ => U ≤ u ∧ (u : ℝ) < 2 * U ∧ Nat.Coprime u b)
  set Z' := winZ C.Z s0 m'
  set dv' : ℕ → ℕ := fun k => C.dv (s0 + k)
  set θ' : ℕ → ℝ := fun k => C.θ b (s0 + k)
  have hZ' : Z' ⊆ range m' := Finset.filter_subset _ _
  have hdv' : ∀ k ∈ Z', dv' k < b := by
    intro k hk; simp only [Z', winZ, Finset.mem_filter] at hk; exact hdv _ hk.2
  set W : ℝ → ℂ := Vp b m' Z' dv' θ'
  set cW : ℕ → ℂ := fun x => ((cardZ b m' Z' dv' : ℂ))⁻¹ *
      (if inZ b Z' dv' x then ee (∑ s ∈ range m', (dig b s x : ℝ) * θ' s) else 0)
  have hWtp : ∀ w, W w = tp (b ^ m') cW w := fun w => Vp_eq_tp b m' Z' dv' θ' w
  -- pointwise window bound
  have hpt : ∀ ϑ, ‖C.V b m ϑ‖ ≤ ‖W ((b : ℝ) ^ s0 * ϑ)‖ := by
    intro ϑ
    rw [C.V_eq_Vp hb1, norm_Vp_eq hb1 hZ hdv, norm_Vp_eq hb1 hZ' hdv']
    calc Pfree b C.Z (C.θ b) ϑ 0 m ≤ Pfree b C.Z (C.θ b) ϑ s0 (s0 + m') :=
          Pfree_le_window hb1 _ _ _ hwin
      _ = _ := Pfree_window _ _ _ _ _
  have hUs : ∀ u ∈ Us, U ≤ u ∧ (u : ℝ) < 2 * U := by
    intro u hu; simp only [Us, Finset.mem_filter] at hu; exact ⟨hu.2.1, hu.2.2.1⟩
  have hu1 : ∀ u ∈ Us, 1 ≤ u := by
    intro u hu; have := (hUs u hu).1; exact_mod_cast (by linarith : (1 : ℝ) ≤ u)
  have hstep1 : ∑ u ∈ Us, ∑ a ∈ red u, ‖C.V b m ((a : ℝ) / u)‖ ≤
      ∑ u ∈ Us, ∑ a ∈ red u, ‖W ((a : ℝ) / u)‖ := by
    refine Finset.sum_le_sum fun u hu => ?_
    have hcop : Nat.Coprime (b ^ s0) u := by
      have : Nat.Coprime u b := by simp only [Us, Finset.mem_filter] at hu; exact hu.2.2.2
      exact Nat.Coprime.pow_left s0 this.symm
    have hperm := sum_red_mul (fun w => ‖W w‖)
      (fun w k => by simp only [hWtp, tp_add_int]) (hu1 u hu) hcop
    calc ∑ a ∈ red u, ‖C.V b m ((a : ℝ) / u)‖
        ≤ ∑ a ∈ red u, ‖W ((b : ℝ) ^ s0 * ((a : ℝ) / u))‖ :=
          Finset.sum_le_sum fun a _ => hpt _
      _ = ∑ a ∈ red u, ‖W (((b ^ s0 : ℕ) : ℝ) * a / u)‖ := by
          refine Finset.sum_congr rfl fun a _ => ?_; push_cast; rw [mul_div_assoc]
      _ = _ := hperm
  have hN1 : 1 ≤ b ^ m' := Nat.one_le_pow _ _ (by omega)
  have hstep2 := farey_L1 hN1 cW hU Us hUs
  simp_rw [← hWtp] at hstep2
  have hcompat : PCompat b Z' θ' 0 bs :=
    pcompat_shift bs 0 (by simpa using C.pcompat_of_tcompat hd bs s0 hbs) (by omega)
  have hstep3 := integral_Vp_le hb hZ' hdv' θ' bs hcompat hlen
  have hNR : (0 : ℝ) < (b : ℝ) ^ m' := by positivity
  have hprod := segW_prod_nonneg hb1 bs
  have hint_nn : 0 ≤ ∫ w in (0 : ℝ)..1, ‖W w‖ :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hbp : 0 ≤ (b : ℝ) ^ Z'.card := by positivity
  calc ∑ u ∈ Us, ∑ a ∈ (range u).filter (fun a => Nat.Coprime a u), ‖C.V b m ((a : ℝ) / u)‖
      = ∑ u ∈ Us, ∑ a ∈ red u, ‖C.V b m ((a : ℝ) / u)‖ := rfl
    _ ≤ ∑ u ∈ Us, ∑ a ∈ red u, ‖W ((a : ℝ) / u)‖ := hstep1
    _ ≤ (4 * U ^ 2 + 2 * Real.pi * ((b ^ m' : ℕ) : ℝ)) * ∫ w in (0 : ℝ)..1, ‖W w‖ := hstep2
    _ ≤ (4 * U ^ 2 + 2 * Real.pi * ((b ^ m' : ℕ) : ℝ)) *
          ((b : ℝ) ^ Z'.card / (b : ℝ) ^ m' * (bs.map (segW b)).prod) := by
        apply mul_le_mul_of_nonneg_left hstep3; positivity
    _ ≤ (8 * (b : ℝ) ^ m') * ((b : ℝ) ^ Z'.card / (b : ℝ) ^ m' * (bs.map (segW b)).prod) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        push_cast; nlinarith
    _ = 8 * (b : ℝ) ^ Z'.card * (bs.map (segW b)).prod := by field_simp

end TwCyl

end DigitSums.H1.EndBlock

namespace DigitSums.H1.EndBlock
open scoped BigOperators
open Complex Real Finset MeasureTheory

namespace TwCyl
variable (C : TwCyl)

/-- If some prescribed digit is not a base-`b` digit, `#Z = 0` and `V_g ≡ 0`
(Lean's `0⁻¹ = 0`). This lets the three parts drop the validity hypothesis `dv s < b`. -/
lemma V_eq_zero_of_invalid {b m : ℕ} (hb : 1 ≤ b) (h : ∃ s ∈ C.Z, b ≤ C.dv s) (ϑ : ℝ) :
    C.V b m ϑ = 0 := by
  obtain ⟨s, hs, hbs⟩ := h
  have hcard : cardZ b m C.Z C.dv = 0 := by
    unfold cardZ
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    have h1 := hx s hs
    have h2 : dig b s x < b := Nat.mod_lt _ (by omega)
    omega
  unfold V; rw [hcard]; simp

/-- **Lemma `lem:base-digits`(i)** (main form, no digit-validity hypothesis).
Paper 1 v4.3: "`∫_0^1|V_g| ≤ b^{p-m} ∏_J(3+|J| log b)`." `p = #Z`, the segments `J` are the
`seg` blocks of any `TCompat` block list covering `[0,m)` (the maximal segments are one). -/
theorem base_digits_i' {b m : ℕ} (hb : 2 ≤ b) (hZ : C.Z ⊆ range m) (hd : C.Disj)
    (bs : List Blk) (hbs : C.TCompat b 0 bs) (hlen : totLen bs = m) :
    ∫ ϑ in (0 : ℝ)..1, ‖C.V b m ϑ‖ ≤
      (b : ℝ) ^ C.Z.card / (b : ℝ) ^ m * (bs.map (segW b)).prod := by
  by_cases h : ∃ s ∈ C.Z, b ≤ C.dv s
  · simp_rw [C.V_eq_zero_of_invalid (by omega) h, norm_zero, intervalIntegral.integral_zero]
    have := segW_prod_nonneg (b := b) (by omega) bs
    positivity
  · push Not at h
    exact C.base_digits_i hb hZ h hd bs hbs hlen

/-- **Lemma `lem:base-digits`(ii)** (main form, no digit-validity hypothesis).
Paper 1 v4.3: "If `U≥1` and a window of `m'` consecutive positions has `4U²≤b^{m'}`, with `p'`
prescribed positions and segments `J'` (cut at the window ends), then
`∑_{U≤u<2U,(u,b)=1} ∑*_{a mod u} |V_g(a/u)| ≤ 8 b^{p'} ∏_{J'}(3+|J'| log b)`."
Window `[s0, s0+m')`, `p' = #(winZ C.Z s0 m')`, segments = `seg` blocks of `bs`. -/
theorem base_digits_ii' {b m : ℕ} (hb : 2 ≤ b) (hZ : C.Z ⊆ range m) (hd : C.Disj)
    {U : ℝ} (hU : 1 ≤ U) {s0 m' : ℕ} (hwin : s0 + m' ≤ m) (hUm : 4 * U ^ 2 ≤ (b : ℝ) ^ m')
    (bs : List Blk) (hbs : C.TCompat b s0 bs) (hlen : totLen bs = m') :
    ∑ u ∈ (range ⌈2 * U⌉₊).filter (fun u : ℕ => U ≤ u ∧ (u : ℝ) < 2 * U ∧ Nat.Coprime u b),
      ∑ a ∈ (range u).filter (fun a => Nat.Coprime a u), ‖C.V b m ((a : ℝ) / u)‖ ≤
      8 * (b : ℝ) ^ (winZ C.Z s0 m').card * (bs.map (segW b)).prod := by
  by_cases h : ∃ s ∈ C.Z, b ≤ C.dv s
  · simp_rw [C.V_eq_zero_of_invalid (by omega) h, norm_zero, Finset.sum_const_zero]
    have := segW_prod_nonneg (b := b) (by omega) bs
    positivity
  · push Not at h
    exact C.base_digits_ii hb hZ h hd hU hwin hUm bs hbs hlen

/-- **Lemma `lem:base-digits`(iii)** (main form, no digit-validity hypothesis).
Paper 1 v4.3: "Let `u>1`, `(u,b)=1`, `u∤r_0`, `(a,u)=1` and `l ≥ log_b(ur_0)+2`. Then
`|V_g(a/u)| ≤ (1-c_b)^ν`, `c_b=2(b-1)/b^4`, where `ν` is the number of disjoint blocks of `l`
consecutive positions inside single segments." Here `ν = |S|` for any such family `S`. -/
theorem base_digits_iii' {b m : ℕ} (hb : 2 ≤ b) (hZ : C.Z ⊆ range m) (hd : C.Disj) {u : ℕ}
    (hu : 1 < u) (hub : Nat.Coprime u b) (hur : ¬ u ∣ C.r0) {a : ℤ} (ha : Int.gcd a u = 1)
    {l : ℕ} (hl : Real.logb b ((u : ℝ) * C.r0) + 2 ≤ l)
    (S : Finset ℕ) (hS : ∀ i ∈ S, C.InsideSeg m i l)
    (hSd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i + l ≤ j ∨ j + l ≤ i) :
    ‖C.V b m ((a : ℝ) / u)‖ ≤ (1 - cb b) ^ S.card := by
  by_cases h : ∃ s ∈ C.Z, b ≤ C.dv s
  · rw [C.V_eq_zero_of_invalid (by omega) h, norm_zero]
    have := cb_le_one hb
    exact pow_nonneg (by linarith) _
  · push Not at h
    exact C.base_digits_iii hb hZ h hd hu hub hur ha hl S hS hSd

end TwCyl
end DigitSums.H1.EndBlock
