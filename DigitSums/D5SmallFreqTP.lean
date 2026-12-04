import DigitSums.D5SmallFreqModel
import DigitSums.Vaaler
import DigitSums.FewRunsMoments

/-!
# D3 Definition `def:transfer` and Lemma `lem:products` (single index), with Vaaler's polynomials

Paper: `papers/D3-pascal/primes_in_pascals_triangle.tex`, Section 3.1 (Definition
`def:transfer`, Lemma `lem:products`), input P4 (Vaaler).

* `HasTP lam R F M`: `F(u₁, u₂) = Σ_{k ∈ S} c_k e((k₁u₁ + k₂u₂)/2^λ)` with `|k₁|, |k₂| ≤ R` and
  `Σ |c_k| ≤ M` — a finite sum with frequencies `ϑ_i = k_i/2^λ ∈ 2^{-λ}ℤ`, `|ϑ_i| ≤ R 2^{-λ}`.
* `Transfer lam R n ω B`: the transfer property of `def:transfer` for the weighted family with the
  single index `n`, weights `ω(u) ≥ 0` on `u + v = n`, `u, v ≥ 1`, and the seminorm `|F(n)|`:
  `|ω_n[Ψ] - Σ_n E_n Ψ(V, V')| ≤ B Σ |c|` for every such `Ψ` with `R = K H 2^{λ-μ}`.
* `lemma_products` (`lem:products`, single index): for a product `G` of `d ≥ 1` digit factors
  `g_j(u_i) = ε_j(u_i) - 1/2`, `μ ≤ j < λ`, and `a* ≥ 3/2`, `1 ≤ H ≤ 2^μ`,
  `|ω_n[G] - Σ_n E_n G| ≤ 2d (a*)^d Σ_n/(H+1) + 2d (a*)^d B` (for a single index the function
  `𝓡_G` of the paper is the number `2d (a*)^d B`). The approximants are Vaaler's polynomials
  (`DigitSums.Vaaler.vaalerStrong`, a theorem, with `α = 1/2`).
-/

namespace DigitSums.D5SmallFreq

open Finset Real DigitSums

/-! ## Finite trigonometric sums in two variables -/

/-- The phase `e((k₁ u + k₂ v)/2^λ)`. -/
noncomputable def ph (lam : ℕ) (k : ℤ × ℤ) (u v : ℕ) : ℂ :=
  ee (((k.1 : ℝ) * u + (k.2 : ℝ) * v) / 2 ^ lam)

theorem ph_mul (lam : ℕ) (k k' : ℤ × ℤ) (u v : ℕ) :
    ph lam k u v * ph lam k' u v = ph lam (k + k') u v := by
  unfold ph; rw [← ee_add]; congr 1; simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring

theorem norm_ph (lam : ℕ) (k : ℤ × ℤ) (u v : ℕ) : ‖ph lam k u v‖ = 1 := norm_ee _

/-- `F` is a finite sum `Σ c_k e((k₁u + k₂v)/2^λ)` with `|k_i| ≤ R` and `Σ |c_k| ≤ M`. -/
def HasTP (lam R : ℕ) (F : ℕ → ℕ → ℂ) (M : ℝ) : Prop :=
  ∃ (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ), (∀ k ∈ S, |k.1| ≤ R ∧ |k.2| ≤ R) ∧
    (∀ u v, F u v = ∑ k ∈ S, c k * ph lam k u v) ∧ ∑ k ∈ S, ‖c k‖ ≤ M

namespace HasTP

theorem mono {lam R R' : ℕ} {F : ℕ → ℕ → ℂ} {M M' : ℝ} (h : HasTP lam R F M) (hR : R ≤ R')
    (hM : M ≤ M') : HasTP lam R' F M' := by
  obtain ⟨S, c, hS, hF, hn⟩ := h
  refine ⟨S, c, fun k hk => ?_, hF, hn.trans hM⟩
  have := hS k hk
  have hR' : (R : ℤ) ≤ R' := by exact_mod_cast hR
  exact ⟨this.1.trans hR', this.2.trans hR'⟩

theorem nonneg {lam R : ℕ} {F : ℕ → ℕ → ℂ} {M : ℝ} (h : HasTP lam R F M) : 0 ≤ M := by
  obtain ⟨S, c, -, -, hn⟩ := h
  exact (sum_nonneg fun _ _ => norm_nonneg _).trans hn

theorem congr {lam R : ℕ} {F G : ℕ → ℕ → ℂ} {M : ℝ} (h : HasTP lam R F M)
    (hFG : ∀ u v, F u v = G u v) : HasTP lam R G M := by
  obtain ⟨S, c, hS, hF, hn⟩ := h
  exact ⟨S, c, hS, fun u v => (hFG u v) ▸ hF u v, hn⟩

theorem single (lam R : ℕ) (k : ℤ × ℤ) (hk : |k.1| ≤ R ∧ |k.2| ≤ R) (a : ℂ) :
    HasTP lam R (fun u v => a * ph lam k u v) ‖a‖ := by
  classical
  refine ⟨{k}, fun _ => a, fun k' hk' => ?_, fun u v => by simp, by simp⟩
  rw [mem_singleton] at hk'; subst hk'; exact hk

theorem zero (lam R : ℕ) : HasTP lam R (fun _ _ => 0) 0 :=
  ⟨∅, fun _ => 0, by simp, by simp, by simp⟩

theorem const (lam R : ℕ) (a : ℂ) : HasTP lam R (fun _ _ => a) ‖a‖ :=
  (single lam R (0, 0) (by simp) a).congr fun u v => by simp [ph]

theorem add {lam R : ℕ} {F G : ℕ → ℕ → ℂ} {M M' : ℝ} (h1 : HasTP lam R F M)
    (h2 : HasTP lam R G M') : HasTP lam R (fun u v => F u v + G u v) (M + M') := by
  classical
  obtain ⟨S, c, hS, hF, hn⟩ := h1
  obtain ⟨S', d, hS', hG, hm⟩ := h2
  refine ⟨S ∪ S', fun k => (if k ∈ S then c k else 0) + (if k ∈ S' then d k else 0),
    fun k hk => ?_, fun u v => ?_, ?_⟩
  · rcases mem_union.1 hk with h | h
    · exact hS k h
    · exact hS' k h
  · dsimp only
    rw [hF, hG]
    simp only [add_mul, sum_add_distrib, ite_mul, zero_mul]
    rw [sum_ite_mem, sum_ite_mem, union_inter_cancel_left, union_inter_cancel_right]
  · calc ∑ k ∈ S ∪ S', ‖(if k ∈ S then c k else 0) + (if k ∈ S' then d k else 0)‖
        ≤ ∑ k ∈ S ∪ S', (‖if k ∈ S then c k else 0‖ + ‖if k ∈ S' then d k else 0‖) :=
          sum_le_sum fun _ _ => norm_add_le _ _
      _ = ∑ k ∈ S, ‖c k‖ + ∑ k ∈ S', ‖d k‖ := by
          rw [sum_add_distrib]
          simp only [apply_ite norm, norm_zero]
          rw [sum_ite_mem, sum_ite_mem, union_inter_cancel_left, union_inter_cancel_right]
      _ ≤ M + M' := add_le_add hn hm

theorem smul {lam R : ℕ} {F : ℕ → ℕ → ℂ} {M : ℝ} (a : ℂ) (h : HasTP lam R F M) :
    HasTP lam R (fun u v => a * F u v) (‖a‖ * M) := by
  obtain ⟨S, c, hS, hF, hn⟩ := h
  refine ⟨S, fun k => a * c k, hS, fun u v => ?_, ?_⟩
  · dsimp only; rw [hF, mul_sum]; exact sum_congr rfl fun k _ => by ring
  · simp_rw [norm_mul]; rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hn (norm_nonneg _)

theorem sum {lam R : ℕ} {ι : Type*} (s : Finset ι) (F : ι → ℕ → ℕ → ℂ) (M : ι → ℝ)
    (h : ∀ i ∈ s, HasTP lam R (F i) (M i)) :
    HasTP lam R (fun u v => ∑ i ∈ s, F i u v) (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero lam R
  | insert a s ha ih =>
    simp_rw [sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem mul {lam R R' : ℕ} {F G : ℕ → ℕ → ℂ} {M M' : ℝ} (h1 : HasTP lam R F M)
    (h2 : HasTP lam R' G M') : HasTP lam (R + R') (fun u v => F u v * G u v) (M * M') := by
  classical
  obtain ⟨S, c, hS, hF, hn⟩ := h1
  obtain ⟨S', d, hS', hG, hm⟩ := h2
  set P := S ×ˢ S' with hP
  set f : (ℤ × ℤ) × (ℤ × ℤ) → ℤ × ℤ := fun p => p.1 + p.2 with hf
  have hfm : ∀ p ∈ P, f p ∈ P.image f := fun p hp => mem_image_of_mem f hp
  refine ⟨P.image f, fun k => ∑ p ∈ P.filter (fun p => f p = k), c p.1 * d p.2,
    fun k hk => ?_, fun u v => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hk
    obtain ⟨hp1, hp2⟩ := mem_product.1 hp
    have a1 := hS p.1 hp1
    have a2 := hS' p.2 hp2
    simp only [hf, Prod.fst_add, Prod.snd_add]
    push_cast
    constructor
    · exact (abs_add_le _ _).trans (add_le_add a1.1 a2.1)
    · exact (abs_add_le _ _).trans (add_le_add a1.2 a2.2)
  · dsimp only
    rw [hF, hG, sum_mul_sum, ← sum_product']
    rw [← sum_fiberwise_of_maps_to hfm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [mem_filter] at hp
    rw [← hp.2, hf]; dsimp only
    rw [← ph_mul]; ring
  · calc ∑ k ∈ P.image f, ‖∑ p ∈ P.filter (fun p => f p = k), c p.1 * d p.2‖
        ≤ ∑ k ∈ P.image f, ∑ p ∈ P.filter (fun p => f p = k), ‖c p.1‖ * ‖d p.2‖ :=
          sum_le_sum fun k _ => (norm_sum_le _ _).trans (by simp_rw [norm_mul]; rfl)
      _ = ∑ p ∈ P, ‖c p.1‖ * ‖d p.2‖ := sum_fiberwise_of_maps_to hfm _
      _ = (∑ k ∈ S, ‖c k‖) * ∑ k ∈ S', ‖d k‖ := by rw [hP, sum_product, sum_mul_sum]
      _ ≤ M * M' := mul_le_mul hn hm (sum_nonneg fun _ _ => norm_nonneg _)
          ((sum_nonneg fun _ _ => norm_nonneg _).trans hn)

/-- Products over a list. -/
theorem listProd {lam : ℕ} {α : Type*} (r : ℕ) (F : α → ℕ → ℕ → ℂ) (M : α → ℝ)
    (h : ∀ t, HasTP lam r (F t) (M t)) :
    ∀ xs : List α, HasTP lam (xs.length * r) (fun u v => (xs.map (fun t => F t u v)).prod)
      (xs.map M).prod
  | [] => by simpa using const lam 0 1
  | t :: xs => by
      have := (h t).mul (listProd r F M h xs)
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      exact this.mono (by ring_nf; omega) le_rfl

end HasTP

/-! ## The weighted family with one index, and the transfer property -/

/-- `ω_n[F] = Σ_{u + v = n, u, v ≥ 1} ω(u) F(u, v)`. -/
noncomputable def Om (ω : ℕ → ℝ) (n : ℕ) (F : ℕ → ℕ → ℂ) : ℂ :=
  ∑ u ∈ Icc 1 (n - 1), (ω u : ℂ) * F u (n - u)

/-- The total weight `Σ_n = ω_n[1]`. -/
noncomputable def Sig (ω : ℕ → ℝ) (n : ℕ) : ℝ := ∑ u ∈ Icc 1 (n - 1), ω u

/-- `Δ(F) = ω_n[F] - Σ_n E_n F(V, V')`. -/
noncomputable def Dl (lam : ℕ) (ω : ℕ → ℝ) (n : ℕ) (F : ℕ → ℕ → ℂ) : ℂ :=
  Om ω n F - (Sig ω n : ℂ) * En lam n F

/-- **Transfer property** (D3 `def:transfer`) for the family with the single index `n`, the
weights `ω` and the seminorm `|F(n)|`: for every finite sum `Ψ` with frequencies in `2^{-λ}ℤ`
of numerators at most `R` (`R = K H 2^{λ-μ}` in the paper), `|Δ(Ψ)| ≤ B Σ |c|`. -/
def Transfer (lam R n : ℕ) (ω : ℕ → ℝ) (B : ℝ) : Prop :=
  ∀ (F : ℕ → ℕ → ℂ) (M : ℝ), HasTP lam R F M → ‖Dl lam ω n F‖ ≤ B * M

theorem En_add (lam n : ℕ) (F G : ℕ → ℕ → ℂ) :
    En lam n (fun u v => F u v + G u v) = En lam n F + En lam n G := by
  unfold En; rw [sum_add_distrib]; ring

theorem En_smul (lam n : ℕ) (a : ℂ) (F : ℕ → ℕ → ℂ) :
    En lam n (fun u v => a * F u v) = a * En lam n F := by
  unfold En; rw [← mul_sum]; ring

theorem En_const (lam n : ℕ) (a : ℂ) : En lam n (fun _ _ => a) = a := by
  unfold En; rw [sum_const, card_range, nsmul_eq_mul]; push_cast; field_simp

theorem En_sum (lam n : ℕ) {ι : Type*} (s : Finset ι) (F : ι → ℕ → ℕ → ℂ) :
    En lam n (fun u v => ∑ i ∈ s, F i u v) = ∑ i ∈ s, En lam n (F i) := by
  unfold En; rw [sum_comm, mul_sum]

theorem Om_add (ω : ℕ → ℝ) (n : ℕ) (F G : ℕ → ℕ → ℂ) :
    Om ω n (fun u v => F u v + G u v) = Om ω n F + Om ω n G := by
  unfold Om; rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

theorem Om_smul (ω : ℕ → ℝ) (n : ℕ) (a : ℂ) (F : ℕ → ℕ → ℂ) :
    Om ω n (fun u v => a * F u v) = a * Om ω n F := by
  unfold Om; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring

theorem Om_sum (ω : ℕ → ℝ) (n : ℕ) {ι : Type*} (s : Finset ι) (F : ι → ℕ → ℕ → ℂ) :
    Om ω n (fun u v => ∑ i ∈ s, F i u v) = ∑ i ∈ s, Om ω n (F i) := by
  unfold Om; simp_rw [mul_sum]; rw [sum_comm]

theorem Dl_add (lam : ℕ) (ω : ℕ → ℝ) (n : ℕ) (F G : ℕ → ℕ → ℂ) :
    Dl lam ω n (fun u v => F u v + G u v) = Dl lam ω n F + Dl lam ω n G := by
  unfold Dl; rw [Om_add, En_add]; ring

theorem Dl_smul (lam : ℕ) (ω : ℕ → ℝ) (n : ℕ) (a : ℂ) (F : ℕ → ℕ → ℂ) :
    Dl lam ω n (fun u v => a * F u v) = a * Dl lam ω n F := by
  unfold Dl; rw [Om_smul, En_smul]; ring

theorem Dl_sum (lam : ℕ) (ω : ℕ → ℝ) (n : ℕ) {ι : Type*} (s : Finset ι)
    (F : ι → ℕ → ℕ → ℂ) :
    Dl lam ω n (fun u v => ∑ i ∈ s, F i u v) = ∑ i ∈ s, Dl lam ω n (F i) := by
  unfold Dl; rw [Om_sum, En_sum, mul_sum, ← sum_sub_distrib]

theorem Dl_const (lam : ℕ) (ω : ℕ → ℝ) (n : ℕ) (a : ℂ) : Dl lam ω n (fun _ _ => a) = 0 := by
  unfold Dl Om Sig; rw [En_const]; push_cast; rw [sum_mul]; simp_rw [mul_comm (ω _ : ℂ) a]
  rw [← mul_sum]; ring

theorem Transfer.B_nonneg {lam R n : ℕ} {ω : ℕ → ℝ} {B : ℝ} (h : Transfer lam R n ω B) :
    0 ≤ B := by
  have := h _ _ (HasTP.const lam R 1)
  rw [Dl_const] at this
  simpa using this

/-- Real-valued model expectation. -/
noncomputable def EnR (lam n : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  (1 / 2 ^ lam) * ∑ v ∈ range (2 ^ lam), f v (V' lam n v)

theorem En_ofReal (lam n : ℕ) (f : ℕ → ℕ → ℝ) :
    En lam n (fun u v => (f u v : ℂ)) = (EnR lam n f : ℂ) := by
  unfold En EnR; push_cast; rfl

theorem EnR_mono {lam n : ℕ} {f g : ℕ → ℕ → ℝ} (h : ∀ u v, f u v ≤ g u v) :
    EnR lam n f ≤ EnR lam n g := by
  unfold EnR
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => h _ _) (by positivity)

theorem EnR_add (lam n : ℕ) (f g : ℕ → ℕ → ℝ) :
    EnR lam n (fun u v => f u v + g u v) = EnR lam n f + EnR lam n g := by
  unfold EnR; rw [sum_add_distrib]; ring

theorem EnR_smul (lam n : ℕ) (a : ℝ) (f : ℕ → ℕ → ℝ) :
    EnR lam n (fun u v => a * f u v) = a * EnR lam n f := by
  unfold EnR; rw [← mul_sum]; ring

theorem norm_En_le (lam n : ℕ) (F : ℕ → ℕ → ℂ) :
    ‖En lam n F‖ ≤ EnR lam n (fun u v => ‖F u v‖) := by
  unfold En EnR
  rw [norm_mul]
  have : ‖(1 / 2 ^ lam : ℂ)‖ = 1 / 2 ^ lam := by simp
  rw [this]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

/-- The expectation of a function of `V'` alone is that of the same function of `V`. -/
theorem EnR_snd (lam n : ℕ) (f : ℕ → ℝ) :
    EnR lam n (fun _ w => f w) = EnR lam n (fun v _ => f v) := by
  unfold EnR; rw [sum_V' lam n f]

/-! ## Vaaler's polynomials and the digit factors -/

/-- The data of Vaaler's theorem for `χ = 1_{[0,1/2)}` mod 1 and the degree `H`. -/
structure VData (H : ℕ) (a b : ℤ → ℂ) : Prop where
  a0 : a 0 = 1 / 2
  b0 : b 0 = 1 / ((H : ℝ) + 1)
  ah : ∀ h : ℤ, h ≠ 0 → ‖a h‖ ≤ 1 / (π * |(h : ℝ)|)
  bh : ∀ h : ℤ, |h| ≤ H → ‖b h‖ ≤ 1 / ((H : ℝ) + 1) * (1 - |(h : ℝ)| / ((H : ℝ) + 1))
  im : ∀ x : ℝ, (∑ h ∈ Icc (-(H : ℤ)) H, b h * ee (h * x)).im = 0
  ineq : ∀ x : ℝ, ‖((if Int.fract x < 1 / 2 then 1 else 0 : ℝ) : ℂ) -
      ∑ h ∈ Icc (-(H : ℤ)) H, a h * ee (h * x)‖ ≤ (∑ h ∈ Icc (-(H : ℤ)) H, b h * ee (h * x)).re

theorem exists_VData {H : ℕ} (hH : 1 ≤ H) : ∃ a b : ℤ → ℂ, VData H a b := by
  obtain ⟨a, b, ha0, hb0, ha, -, hb, -, hx⟩ :=
    DigitSums.Vaaler.vaalerStrong (1 / 2) (by norm_num) (by norm_num) H hH
  refine ⟨a, b, ⟨by rw [ha0]; push_cast; ring, by rw [hb0],
    fun h hh => (ha h hh).trans (min_le_right _ _), hb, fun x => (hx x).2.1, fun x => (hx x).2.2⟩⟩

/-- Sums of even functions over `[-H, H]`. -/
theorem sum_Icc_even (f : ℤ → ℝ) (hf : ∀ h, f (-h) = f h) :
    ∀ H : ℕ, ∑ h ∈ Icc (-(H : ℤ)) H, f h = f 0 + 2 * ∑ i ∈ range H, f ((i : ℤ) + 1) := by
  intro H
  induction H with
  | zero => simp
  | succ H ih =>
    have hs : Icc (-((H + 1 : ℕ) : ℤ)) ((H + 1 : ℕ) : ℤ) =
        insert (-((H : ℤ) + 1)) (insert ((H : ℤ) + 1) (Icc (-(H : ℤ)) H)) := by
      ext h; simp only [mem_Icc, mem_insert]; push_cast; omega
    rw [hs, sum_insert (by simp; omega), sum_insert (by simp), ih, sum_range_succ, hf]
    push_cast; ring

theorem sum_norm_a_le {H : ℕ} (hH : 1 ≤ H) {a b : ℤ → ℂ} (hV : VData H a b) :
    ∑ h ∈ Icc (-(H : ℤ)) H, ‖if h = 0 then (0 : ℂ) else -a h‖ ≤ 2 / π * (1 + Real.log H) := by
  have hle : ∀ h ∈ Icc (-(H : ℤ)) H, ‖if h = 0 then (0 : ℂ) else -a h‖ ≤
      (if h = 0 then 0 else 1 / (π * |(h : ℝ)|)) := by
    intro h _
    split_ifs with h0
    · simp
    · rw [norm_neg]; exact hV.ah h h0
  refine (sum_le_sum hle).trans ?_
  rw [sum_Icc_even (fun h => if h = 0 then 0 else 1 / (π * |(h : ℝ)|))
    (fun h => by simp only [neg_eq_zero, Int.cast_neg, abs_neg])]
  rw [if_pos rfl, zero_add]
  have e : ∀ i ∈ range H, (if ((i : ℤ) + 1) = 0 then (0 : ℝ) else 1 / (π * |(((i : ℤ) + 1 : ℤ) : ℝ)|))
      = 1 / π * (((i + 1 : ℕ) : ℚ)⁻¹ : ℚ) := by
    intro i _
    rw [if_neg (by omega)]
    push_cast
    rw [abs_of_pos (by positivity)]
    field_simp
  rw [sum_congr rfl e, ← mul_sum]
  have hh := harmonic_le_one_add_log H
  unfold harmonic at hh
  push_cast at hh ⊢
  have : (0 : ℝ) < π := pi_pos
  calc 2 * (1 / π * ∑ i ∈ range H, ((i : ℝ) + 1)⁻¹) = 2 / π * ∑ i ∈ range H, ((i : ℝ) + 1)⁻¹ := by
        ring
    _ ≤ 2 / π * (1 + Real.log H) := by gcongr

theorem sum_norm_b_le {H : ℕ} {a b : ℤ → ℂ} (hV : VData H a b) :
    ∑ h ∈ Icc (-(H : ℤ)) H, ‖b h‖ ≤ 1 := by
  have hN : (0 : ℝ) < (H : ℝ) + 1 := by positivity
  have hle : ∀ h ∈ Icc (-(H : ℤ)) H, ‖b h‖ ≤
      1 / ((H : ℝ) + 1) * (1 - |(h : ℝ)| / ((H : ℝ) + 1)) := by
    intro h hh
    rw [mem_Icc] at hh
    exact hV.bh h (abs_le.2 hh)
  refine (sum_le_sum hle).trans ?_
  rw [sum_Icc_even _ (fun h => by simp only [Int.cast_neg, abs_neg])]
  have hgauss : ∀ N : ℕ, ∑ i ∈ range N, ((i : ℝ) + 1) = N * (N + 1) / 2 := by
    intro N; induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ, ih]; push_cast; ring
  have e : ∀ i ∈ range H, 1 / ((H : ℝ) + 1) * (1 - |((((i : ℤ) + 1 : ℤ)) : ℝ)| / ((H : ℝ) + 1)) =
      1 / ((H : ℝ) + 1) - 1 / ((H : ℝ) + 1) ^ 2 * ((i : ℝ) + 1) := by
    intro i _
    push_cast
    rw [abs_of_pos (by positivity)]
    field_simp
  rw [sum_congr rfl e, sum_sub_distrib, ← mul_sum, hgauss, sum_const, card_range, nsmul_eq_mul]
  simp only [Int.cast_zero, abs_zero, zero_div, sub_zero, mul_one]
  apply le_of_eq
  field_simp
  ring

/-- The digit `ε_j(u)` is `1 - χ(u/2^{j+1})`, `χ = 1_{[0, 1/2)}` mod 1. -/
theorem fract_lt_half_iff (u j : ℕ) :
    Int.fract ((u : ℝ) / 2 ^ (j + 1)) < 1 / 2 ↔ bit u j = 0 := by
  have hp : (0 : ℝ) < 2 ^ (j + 1) := by positivity
  have h2 : (u : ℝ) = 2 ^ (j + 1) * ((u / 2 ^ (j + 1) : ℕ) : ℝ) + ((u % 2 ^ (j + 1) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod u (2 ^ (j + 1))).symm
  have hdiv : (u : ℝ) / 2 ^ (j + 1) = ((u / 2 ^ (j + 1) : ℕ) : ℝ) +
      ((u % 2 ^ (j + 1) : ℕ) : ℝ) / 2 ^ (j + 1) := by
    set q : ℝ := ((u / 2 ^ (j + 1) : ℕ) : ℝ)
    set r : ℝ := ((u % 2 ^ (j + 1) : ℕ) : ℝ)
    rw [h2]; field_simp
  have hr : ((u % 2 ^ (j + 1) : ℕ) : ℝ) / 2 ^ (j + 1) < 1 := by
    rw [div_lt_one hp]
    exact_mod_cast Nat.mod_lt _ (by positivity)
  have hfr : Int.fract ((u : ℝ) / 2 ^ (j + 1)) = ((u % 2 ^ (j + 1) : ℕ) : ℝ) / 2 ^ (j + 1) := by
    rw [hdiv, Int.fract_eq_iff]
    refine ⟨by positivity, hr, (u / 2 ^ (j + 1) : ℕ), by rw [add_sub_cancel_right, Int.cast_natCast]⟩
  rw [hfr, div_lt_iff₀ hp]
  have hb : bit u j = u % 2 ^ (j + 1) / 2 ^ j := by
    unfold bit
    rw [pow_succ, Nat.mod_mul_right_div_self]
  rw [hb]
  have h2 : (2 : ℝ) ^ (j + 1) = 2 * 2 ^ j := by ring
  rw [h2, show (1 / 2 : ℝ) * (2 * 2 ^ j) = ((2 ^ j : ℕ) : ℝ) by push_cast; ring, Nat.cast_lt]
  have hlt : u % 2 ^ (j + 1) < 2 * 2 ^ j := by
    rw [← pow_succ']; exact Nat.mod_lt _ (by positivity)
  constructor
  · intro h; exact Nat.div_eq_of_lt h
  · intro h
    by_contra hc
    push_neg at hc
    have := Nat.div_pos hc (by positivity : 0 < 2 ^ j)
    omega

/-- The digit factor `g_j(u) = ε_j(u) - 1/2`. -/
noncomputable def gR (j u : ℕ) : ℝ := (bit u j : ℝ) - 1 / 2

theorem abs_gR (j u : ℕ) : |gR j u| = 1 / 2 := by
  unfold gR
  have := bit_le_one u j
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with h | h <;> rw [h] <;> norm_num [abs_of_pos]

/-- Vaaler's approximant `G_j(u) = 1/2 - A_H(u/2^{j+1}) = -Σ_{0 < |h| ≤ H} a_h e(hu/2^{j+1})`. -/
noncomputable def Gj (H : ℕ) (a : ℤ → ℂ) (j u : ℕ) : ℂ :=
  ∑ h ∈ Icc (-(H : ℤ)) H, (if h = 0 then 0 else -a h) * ee (h * ((u : ℝ) / 2 ^ (j + 1)))

/-- Vaaler's majorant `β_j(u) = B_H(u/2^{j+1})`. -/
noncomputable def βj (H : ℕ) (b : ℤ → ℂ) (j u : ℕ) : ℝ :=
  (∑ h ∈ Icc (-(H : ℤ)) H, b h * ee (h * ((u : ℝ) / 2 ^ (j + 1)))).re

theorem βj_cast {H : ℕ} {a b : ℤ → ℂ} (hV : VData H a b) (j u : ℕ) :
    (βj H b j u : ℂ) = ∑ h ∈ Icc (-(H : ℤ)) H, b h * ee (h * ((u : ℝ) / 2 ^ (j + 1))) := by
  apply Complex.ext
  · simp [βj]
  · rw [Complex.ofReal_im, hV.im]

theorem gR_sub_Gj {H : ℕ} {a b : ℤ → ℂ} (hV : VData H a b) (j u : ℕ) :
    ‖(gR j u : ℂ) - Gj H a j u‖ ≤ βj H b j u := by
  have hG : Gj H a j u = 1 / 2 - ∑ h ∈ Icc (-(H : ℤ)) H, a h * ee (h * ((u : ℝ) / 2 ^ (j + 1))) := by
    unfold Gj
    have hpt : ∀ h : ℤ, (if h = 0 then (0 : ℂ) else -a h) * ee (h * ((u : ℝ) / 2 ^ (j + 1))) =
        -(a h * ee (h * ((u : ℝ) / 2 ^ (j + 1)))) +
          (if h = 0 then a h * ee (h * ((u : ℝ) / 2 ^ (j + 1))) else 0) := by
      intro h; split_ifs <;> ring
    rw [sum_congr rfl (fun h _ => hpt h), sum_add_distrib, sum_ite_eq',
      if_pos (show (0 : ℤ) ∈ Icc (-(H : ℤ)) H by simp), sum_neg_distrib, hV.a0]
    simp only [Int.cast_zero, zero_mul, ee_zero, mul_one]
    ring
  have hg : (gR j u : ℂ) = 1 / 2 - ((if Int.fract ((u : ℝ) / 2 ^ (j + 1)) < 1 / 2 then 1 else 0 : ℝ) : ℂ) := by
    unfold gR
    by_cases hb : bit u j = 0
    · rw [if_pos ((fract_lt_half_iff u j).2 hb), hb]; push_cast; ring
    · rw [if_neg (fun h => hb ((fract_lt_half_iff u j).1 h))]
      have : bit u j = 1 := by have := bit_le_one u j; omega
      rw [this]; push_cast; ring
  rw [hg, hG]
  have := hV.ineq ((u : ℝ) / 2 ^ (j + 1))
  rw [show (1 / 2 : ℂ) - ((if Int.fract ((u : ℝ) / 2 ^ (j + 1)) < 1 / 2 then 1 else 0 : ℝ) : ℂ) -
      (1 / 2 - ∑ h ∈ Icc (-(H : ℤ)) H, a h * ee (h * ((u : ℝ) / 2 ^ (j + 1)))) =
      -(((if Int.fract ((u : ℝ) / 2 ^ (j + 1)) < 1 / 2 then 1 else 0 : ℝ) : ℂ) -
      ∑ h ∈ Icc (-(H : ℤ)) H, a h * ee (h * ((u : ℝ) / 2 ^ (j + 1)))) by ring, norm_neg]
  exact this

theorem βj_nonneg {H : ℕ} {a b : ℤ → ℂ} (hV : VData H a b) (j u : ℕ) : 0 ≤ βj H b j u :=
  (norm_nonneg _).trans (gR_sub_Gj hV j u)

theorem βj_le_one {H : ℕ} {a b : ℤ → ℂ} (hV : VData H a b) (j u : ℕ) : βj H b j u ≤ 1 := by
  have h := βj_cast hV j u
  have : ‖(βj H b j u : ℂ)‖ ≤ 1 := by
    rw [h]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun h _ => ?_).trans (sum_norm_b_le hV))
    rw [norm_mul, norm_ee, mul_one]
  rw [Complex.norm_real, Real.norm_eq_abs] at this
  exact (le_abs_self _).trans this

theorem norm_Gj_le {H : ℕ} {a b : ℤ → ℂ} (hV : VData H a b) (j u : ℕ) :
    ‖Gj H a j u‖ ≤ 1 / 2 + βj H b j u := by
  have h1 := gR_sub_Gj hV j u
  have h2 : ‖(gR j u : ℂ)‖ = 1 / 2 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_gR]
  calc ‖Gj H a j u‖ = ‖(gR j u : ℂ) - ((gR j u : ℂ) - Gj H a j u)‖ := by ring_nf
    _ ≤ ‖(gR j u : ℂ)‖ + ‖(gR j u : ℂ) - Gj H a j u‖ := norm_sub_le _ _
    _ ≤ 1 / 2 + βj H b j u := by rw [h2]; linarith

/-- The frequency `h/2^{j+1}` written over `2^λ`. -/
theorem ee_hj {lam j : ℕ} (hj : j + 1 ≤ lam) (h : ℤ) (u : ℕ) :
    ee (h * ((u : ℝ) / 2 ^ (j + 1))) = ee ((((h * 2 ^ (lam - (j + 1)) : ℤ) : ℝ) * u) / 2 ^ lam) := by
  congr 1
  have : (2 : ℝ) ^ lam = 2 ^ (lam - (j + 1)) * 2 ^ (j + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [this]; push_cast; field_simp

/-- A one-variable sum `Σ_{|h| ≤ H} c_h e(h u_i / 2^{j+1})` as a two-variable finite sum, with
numerators at most `H 2^{λ-j-1}`. -/
theorem hasTP_digit {lam j H : ℕ} (hj : j + 1 ≤ lam) (side : Bool) (c : ℤ → ℂ) :
    HasTP lam (H * 2 ^ (lam - (j + 1)))
      (fun u v => ∑ h ∈ Icc (-(H : ℤ)) H, c h * ee (h * (((if side then v else u : ℕ) : ℝ) / 2 ^ (j + 1))))
      (∑ h ∈ Icc (-(H : ℤ)) H, ‖c h‖) := by
  apply HasTP.sum
  intro h hh
  have hk : |h * 2 ^ (lam - (j + 1))| ≤ ((H * 2 ^ (lam - (j + 1)) : ℕ) : ℤ) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ (lam - (j + 1)))]
    push_cast
    have : |h| ≤ H := abs_le.2 (mem_Icc.1 hh)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  cases side
  · refine (HasTP.single lam _ (h * 2 ^ (lam - (j + 1)), 0) ⟨hk, by simp⟩ (c h)).congr ?_
    intro u v; simp only [ph, Bool.false_eq_true, if_false]; rw [ee_hj hj]; push_cast; ring_nf
  · refine (HasTP.single lam _ (0, h * 2 ^ (lam - (j + 1))) ⟨by simp, hk⟩ (c h)).congr ?_
    intro u v; simp only [ph, if_true]; rw [ee_hj hj]; push_cast; ring_nf

/-- `E β_j(V) = b_0 = 1/(H+1)` for `μ ≤ j < λ`, `H < 2^{j+1}`. -/
theorem EnR_βj {lam n j H : ℕ} {a b : ℤ → ℂ} (hV : VData H a b) (hj : j + 1 ≤ lam)
    (hH : H < 2 ^ (j + 1)) :
    EnR lam n (fun v _ => βj H b j v) = 1 / ((H : ℝ) + 1) := by
  have hc : ((EnR lam n (fun v _ => βj H b j v) : ℝ) : ℂ) = ((1 / ((H : ℝ) + 1) : ℝ) : ℂ) := by
    rw [← En_ofReal]
    simp only [βj_cast hV]
    unfold En
    rw [sum_comm, mul_sum]
    rw [sum_eq_single (0 : ℤ)]
    · simp only [Int.cast_zero, zero_mul, ee_zero, mul_one, sum_const, card_range, nsmul_eq_mul,
        hV.b0]
      push_cast; field_simp
    · intro h hh h0
      simp_rw [← mul_sum]
      rw [mul_eq_zero]; right; rw [mul_eq_zero]; right
      simp_rw [ee_hj hj]
      have hs := sum_ee_div (N := 2 ^ lam) (by positivity) (h * 2 ^ (lam - (j + 1)))
      simp only [Nat.cast_pow, Nat.cast_ofNat] at hs
      rw [show ∑ x ∈ range (2 ^ lam), ee ((((h * 2 ^ (lam - (j + 1)) : ℤ) : ℝ) * (x : ℕ)) / 2 ^ lam) =
        ∑ x ∈ range (2 ^ lam), ee ((x : ℝ) * ((h * 2 ^ (lam - (j + 1)) : ℤ) : ℝ) / 2 ^ lam) from
        sum_congr rfl fun x _ => by ring_nf, hs, if_neg]
      intro hd
      have hd' : (2 : ℤ) ^ lam ∣ h * 2 ^ (lam - (j + 1)) := hd
      have e : (2 : ℤ) ^ lam = 2 ^ (j + 1) * 2 ^ (lam - (j + 1)) := by
        rw [← pow_add]; congr 1; omega
      rw [e] at hd'
      have := Int.dvd_of_mul_dvd_mul_right (by positivity) hd'
      have hab := Int.le_of_dvd (abs_pos.2 h0) ((dvd_abs _ _).2 this)
      have : |h| ≤ H := abs_le.2 (mem_Icc.1 hh)
      have : (H : ℤ) < 2 ^ (j + 1) := by exact_mod_cast hH
      omega
    · intro h; exact absurd (show (0 : ℤ) ∈ Icc (-(H : ℤ)) H by simp) h
  exact_mod_cast hc

end DigitSums.D5SmallFreq
