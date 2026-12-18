import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs

open Finset

namespace H4

/-- cyclic Gowers cube average of order k on ZMod M. -/
noncomputable def cubeAvg (M k : ℕ) [NeZero M] (f : ZMod M → ℂ) : ℂ :=
  ((M : ℂ) ^ (k + 1))⁻¹ * ∑ x : ZMod M, ∑ h : Fin k → ZMod M,
    ∏ ω : Fin k → Bool,
      (if Even (Finset.univ.filter (fun i => ω i = true)).card
        then f (x + ∑ i, if ω i then h i else 0)
        else (starRingEnd ℂ) (f (x + ∑ i, if ω i then h i else 0)))

namespace CA

/-! ## Digit sums -/

/-- base-`b` digit sum. -/
def sd (b n : ℕ) : ℕ := (Nat.digits b n).sum

lemma sd_eq (b n : ℕ) (hb : 2 ≤ b) : sd b n = n % b + sd b (n / b) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sd]
  · unfold sd; rw [Nat.digits_def' (by omega) hn, List.sum_cons]

lemma sd_zero (b : ℕ) : sd b 0 = 0 := by simp [sd]

lemma sd_add_mul (b : ℕ) (hb : 2 ≤ b) :
    ∀ (v y z : ℕ), y < b ^ v → sd b (y + b ^ v * z) = sd b y + sd b z := by
  intro v
  induction v with
  | zero =>
    intro y z hy
    simp at hy; subst hy; simp [sd]
  | succ v ih =>
    intro y z hy
    have hb0 : 0 < b := by omega
    rw [sd_eq b _ hb, sd_eq b y hb]
    have h1 : (y + b ^ (v+1) * z) % b = y % b := by
      rw [pow_succ, mul_comm (b^v) b, mul_assoc, Nat.add_mul_mod_self_left]
    have h2 : (y + b ^ (v+1) * z) / b = y / b + b ^ v * z := by
      rw [pow_succ, mul_comm (b^v) b, mul_assoc, Nat.add_mul_div_left _ _ hb0]
    have h3 : y / b < b ^ v := by
      rw [Nat.div_lt_iff_lt_mul hb0]; rw [pow_succ] at hy; exact hy
    rw [h1, h2, ih _ _ h3]; ring

lemma sd_lt (b : ℕ) (hb : 2 ≤ b) (y : ℕ) (hy : y < b) : sd b y = y := by
  rw [sd_eq b y hb, Nat.mod_eq_of_lt hy, Nat.div_eq_of_lt hy, sd_zero]; rfl

lemma sd_pow (b : ℕ) (hb : 2 ≤ b) (v : ℕ) : sd b (b ^ v) = 1 := by
  have := sd_add_mul b hb v 0 1 (by positivity)
  simp only [zero_add, mul_one] at this
  rw [this, sd_zero, sd_lt b hb 1 (by omega)]

lemma sd_split (b : ℕ) (hb : 2 ≤ b) (n m L : ℕ) :
    sd b (n % b ^ (m + L)) = sd b (n % b ^ m) + sd b ((n / b ^ m) % b ^ L) := by
  rw [pow_add, Nat.mod_mul]
  exact sd_add_mul b hb m _ _ (Nat.mod_lt _ (by positivity))


/-! ## The carry automaton -/

variable (b k : ℕ)

/-- sign of a cube vertex. -/
noncomputable def sgn {k : ℕ} (ω : Fin k → Bool) : ℝ :=
  if Even (Finset.univ.filter (fun i => ω i = true)).card then 1 else -1

/-- `∑_i ω_i h_i`. -/
def lin {k : ℕ} (ω : Fin k → Bool) (h : Fin k → ℕ) : ℕ := ∑ i, if ω i then h i else 0

/-- base and directions of `n` digits. -/
def Box (n : ℕ) : Finset (ℕ × (Fin k → ℕ)) :=
  range (b ^ n) ×ˢ Fintype.piFinset (fun _ => range (b ^ n))

/-- total alternating digit-sum of the cube with carries `c`. -/
noncomputable def Dsum (n : ℕ) (c : (Fin k → Bool) → ℕ) (p : ℕ × (Fin k → ℕ)) : ℝ :=
  ∑ ω, sgn ω * (sd b ((p.1 + lin ω p.2 + c ω) % b ^ n) : ℝ)

/-- unnormalised cube sum with incoming carries `c`. -/
noncomputable def G (γ : ℝ) (n : ℕ) (c : (Fin k → Bool) → ℕ) : ℂ :=
  ∑ p ∈ Box b k n, Spec.e (γ * Dsum b k n c p)

/-- outgoing carries. -/
def nx (m : ℕ) (c : (Fin k → Bool) → ℕ) (p : ℕ × (Fin k → ℕ)) : (Fin k → Bool) → ℕ :=
  fun ω => (p.1 + lin ω p.2 + c ω) / b ^ m

/-- concatenation of a low block and a high block. -/
def comb (m : ℕ) (p q : ℕ × (Fin k → ℕ)) : ℕ × (Fin k → ℕ) :=
  (p.1 + b ^ m * q.1, fun i => p.2 i + b ^ m * q.2 i)

variable {b k}

lemma mem_Box {n : ℕ} {p : ℕ × (Fin k → ℕ)} :
    p ∈ Box b k n ↔ p.1 < b ^ n ∧ ∀ i, p.2 i < b ^ n := by
  simp [Box, Fintype.mem_piFinset]

lemma lin_comb (m : ℕ) (ω : Fin k → Bool) (h h' : Fin k → ℕ) :
    lin ω (fun i => h i + b ^ m * h' i) = lin ω h + b ^ m * lin ω h' := by
  unfold lin
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs <;> simp

lemma aux_lt {a B c C : ℕ} (ha : a < B) (hc : c < C) : a + B * c < B ^ 1 * C := by
  rw [pow_one]
  calc a + B * c < B + B * c := by omega
    _ = B * (c + 1) := by ring
    _ ≤ B * C := Nat.mul_le_mul_left _ hc

lemma sum_Box_split (hb : 2 ≤ b) (m L : ℕ) (F : ℕ × (Fin k → ℕ) → ℂ) :
    ∑ P ∈ Box b k (m + L), F P = ∑ p ∈ Box b k m, ∑ q ∈ Box b k L, F (comb b k m p q) := by
  have hB : 0 < b ^ m := by positivity
  rw [← Finset.sum_product']
  symm
  apply Finset.sum_nbij' (fun pq => comb b k m pq.1 pq.2)
    (fun P => ((P.1 % b ^ m, fun i => P.2 i % b ^ m), (P.1 / b ^ m, fun i => P.2 i / b ^ m)))
  · intro pq hpq
    simp only [Finset.mem_product, mem_Box] at hpq
    simp only [mem_Box, comb]
    refine ⟨?_, fun i => ?_⟩
    · have := aux_lt hpq.1.1 hpq.2.1; rwa [pow_one, ← pow_add] at this
    · have := aux_lt (hpq.1.2 i) (hpq.2.2 i); rwa [pow_one, ← pow_add] at this
  · intro P hP
    simp only [mem_Box] at hP
    simp only [Finset.mem_product, mem_Box]
    refine ⟨⟨Nat.mod_lt _ hB, fun i => Nat.mod_lt _ hB⟩,
      ⟨?_, fun i => ?_⟩⟩
    · rw [Nat.div_lt_iff_lt_mul hB, ← pow_add, add_comm]; exact hP.1
    · rw [Nat.div_lt_iff_lt_mul hB, ← pow_add, add_comm]; exact hP.2 i
  · intro pq hpq
    simp only [Finset.mem_product, mem_Box] at hpq
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hpq
    simp only [comb]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
    · funext i; simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h2 i)]
    · simp [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt h1]
    · funext i; simp [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (h2 i)]
  · intro P _
    simp only [comb]
    refine Prod.ext ?_ ?_
    · exact Nat.mod_add_div _ _
    · funext i; exact Nat.mod_add_div _ _
  · intro _ _; rfl

lemma Dsum_comb (hb : 2 ≤ b) (m L : ℕ) (c : (Fin k → Bool) → ℕ) (p q : ℕ × (Fin k → ℕ)) :
    Dsum b k (m + L) c (comb b k m p q) = Dsum b k m c p + Dsum b k L (nx b k m c p) q := by
  have hB : 0 < b ^ m := by positivity
  unfold Dsum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  rw [← mul_add]
  congr 1
  have key : (comb b k m p q).1 + lin ω (comb b k m p q).2 + c ω
      = (p.1 + lin ω p.2 + c ω) + b ^ m * (q.1 + lin ω q.2) := by
    simp only [comb]; rw [lin_comb]; ring
  rw [key, sd_split b hb, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hB]
  simp only [nx]
  push_cast
  congr 3
  ring

lemma e_add (x y : ℝ) : Spec.e (x + y) = Spec.e x * Spec.e y := by
  unfold Spec.e; push_cast; rw [← Complex.exp_add]; ring_nf

lemma norm_e (x : ℝ) : ‖Spec.e x‖ = 1 := by
  unfold Spec.e
  have : (2 * Real.pi * Complex.I * x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma G_split (hb : 2 ≤ b) (γ : ℝ) (m L : ℕ) (c : (Fin k → Bool) → ℕ) :
    G b k γ (m + L) c =
      ∑ p ∈ Box b k m, Spec.e (γ * Dsum b k m c p) * G b k γ L (nx b k m c p) := by
  unfold G
  rw [sum_Box_split hb m L]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [Dsum_comb hb, mul_add, e_add]

lemma G_le (γ : ℝ) (n : ℕ) (c : (Fin k → Bool) → ℕ) :
    ‖G b k γ n c‖ ≤ (Box b k n).card := by
  unfold G
  refine (norm_sum_le _ _).trans ?_
  simp [norm_e]

/-! ## Bounded carries -/

/-- states with all carries at most `k`. -/
def St (k : ℕ) (c : (Fin k → Bool) → ℕ) : Prop := ∀ ω, c ω ≤ k

lemma St_zero : St k (fun _ => 0) := fun _ => Nat.zero_le _

lemma lin_le_sum (ω : Fin k → Bool) (h : Fin k → ℕ) : lin ω h ≤ ∑ i, h i := by
  unfold lin; exact Finset.sum_le_sum (fun i _ => by split_ifs <;> simp)

lemma nx_St (m : ℕ) {c : (Fin k → Bool) → ℕ} (hc : St k c) {p : ℕ × (Fin k → ℕ)}
    (hp : p ∈ Box b k m) (hb : 2 ≤ b) : St k (nx b k m c p) := by
  intro ω
  rw [mem_Box] at hp
  have hB : 0 < b ^ m := by positivity
  have h1 : lin ω p.2 ≤ k * (b ^ m - 1) := by
    refine (lin_le_sum ω p.2).trans ?_
    calc ∑ i, p.2 i ≤ ∑ _i : Fin k, (b ^ m - 1) :=
          Finset.sum_le_sum (fun i _ => by have := hp.2 i; omega)
      _ = k * (b ^ m - 1) := by simp
  have h2 : p.1 + lin ω p.2 + c ω < (k + 1) * b ^ m := by
    obtain ⟨B, hB'⟩ : ∃ B, b ^ m = B + 1 := ⟨b ^ m - 1, by omega⟩
    have h3 := hp.1
    rw [hB'] at h1 h3 ⊢
    have hc' := hc ω
    simp only [Nat.add_sub_cancel] at h1
    nlinarith
  unfold nx
  have := (Nat.div_lt_iff_lt_mul hB).2 h2
  omega

lemma lin_const (ω : Fin k → Bool) (t : ℕ) :
    lin ω (fun _ => t) = (univ.filter (fun i => ω i = true)).card * t := by
  unfold lin; rw [Finset.sum_ite]; simp

lemma card_om_le (ω : Fin k → Bool) : (univ.filter (fun i => ω i = true)).card ≤ k := by
  calc (univ.filter (fun i => ω i = true)).card ≤ (univ : Finset (Fin k)).card :=
        Finset.card_filter_le _ _
    _ = k := by simp

/-! ## Two paths with different phase -/

variable (b k) in
/-- the path `x = b^r (b^v - 1)`, all directions `b^r`. -/
def pth (r v : ℕ) : ℕ × (Fin k → ℕ) := (b ^ r * (b ^ v - 1), fun _ => b ^ r)

lemma A_pth (r v : ℕ) (c : (Fin k → Bool) → ℕ) (ω : Fin k → Bool) :
    (pth b k r v).1 + lin ω (pth b k r v).2 + c ω
      = c ω + b ^ r * (b ^ v - 1 + (univ.filter (fun i => ω i = true)).card) := by
  simp only [pth, lin_const]; ring

lemma e_zero : Spec.e 0 = 1 := by simp [Spec.e]

lemma e_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    Spec.e (∑ i ∈ s, a i) = ∏ i ∈ s, Spec.e (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [e_zero]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, e_add, ih]

lemma e_conj (t : ℝ) : (starRingEnd ℂ) (Spec.e t) = Spec.e (-t) := by
  unfold Spec.e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

lemma norm_one_add_e_lt (θ : ℝ) (hθ : ∀ z : ℤ, θ ≠ z) : ‖1 + Spec.e θ‖ < 2 := by
  have hz : Spec.e θ = Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) := by
    unfold Spec.e; congr 1; push_cast; ring
  have hre : (Spec.e θ).re = Real.cos (2 * Real.pi * θ) := by
    rw [hz, Complex.exp_ofReal_mul_I_re]
  have him : (Spec.e θ).im = Real.sin (2 * Real.pi * θ) := by
    rw [hz, Complex.exp_ofReal_mul_I_im]
  have hsq : ‖1 + Spec.e θ‖ ^ 2 = 2 + 2 * Real.cos (2 * Real.pi * θ) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, hre, him]
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * θ)
    nlinarith
  by_contra hcon
  have hcon := not_lt.mp hcon
  have hcos1 : Real.cos (2 * Real.pi * θ) = 1 := by
    have h4 : 4 ≤ ‖1 + Spec.e θ‖ ^ 2 := by nlinarith
    have := Real.cos_le_one (2 * Real.pi * θ)
    linarith
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 hcos1
  apply hθ n
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have : (n : ℝ) * (2 * Real.pi) = θ * (2 * Real.pi) := by rw [hn]; ring
  exact (mul_right_cancel₀ hpi.ne' this).symm

lemma card_om_zero (ω : Fin k → Bool) :
    (univ.filter (fun i => ω i = true)).card = 0 ↔ ω = fun _ => false := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h; funext i; simpa using h (mem_univ i)
  · rintro rfl; simp

lemma sgn_false : sgn (fun _ : Fin k => false) = 1 := by simp [sgn]

lemma pth_lt (hb : 2 ≤ b) (v : ℕ) (hv : v ≤ k + 1) (c : (Fin k → Bool) → ℕ) (hc : St k c)
    (ω : Fin k → Bool) :
    (pth b k k v).1 + lin ω (pth b k k v).2 + c ω < b ^ (k + (k + 2)) := by
  rw [A_pth]
  have hck : c ω < b ^ k := lt_of_le_of_lt (hc ω) (Nat.lt_pow_self (show 1 < b by omega))
  have h1 : b ^ v ≤ b ^ (k + 1) := Nat.pow_le_pow_right (by omega) hv
  have h2 : k < b ^ (k + 1) := by
    have := Nat.lt_pow_self (n := k + 1) (show 1 < b by omega); omega
  have h3 : 2 * b ^ (k + 1) ≤ b ^ (k + 2) := by
    rw [pow_succ b (k + 1)]; rw [mul_comm]; exact Nat.mul_le_mul_left _ hb
  have h4 : 0 < b ^ v := by positivity
  have h5 := card_om_le ω
  have := aux_lt hck (show b ^ v - 1 + (univ.filter (fun i => ω i = true)).card < b ^ (k + 2) by
    omega)
  rwa [pow_one, ← pow_add] at this

lemma nx_pth (hb : 2 ≤ b) (v : ℕ) (hv : v ≤ k + 1) (c : (Fin k → Bool) → ℕ) (hc : St k c) :
    nx b k (k + (k + 2)) c (pth b k k v) = fun _ => 0 := by
  funext ω
  exact Nat.div_eq_of_lt (pth_lt hb v hv c hc ω)

lemma Dsum_pth (hb : 2 ≤ b) (v : ℕ) (hv : v ≤ k + 1) (c : (Fin k → Bool) → ℕ) (hc : St k c) :
    Dsum b k (k + (k + 2)) c (pth b k k v) = ∑ ω, sgn ω * ((sd b (c ω) : ℝ)
      + sd b (b ^ v - 1 + (univ.filter (fun i => ω i = true)).card)) := by
  unfold Dsum
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  have hck : c ω < b ^ k := lt_of_le_of_lt (hc ω) (Nat.lt_pow_self (show 1 < b by omega))
  rw [Nat.mod_eq_of_lt (pth_lt hb v hv c hc ω), A_pth, sd_add_mul b hb k _ _ hck, Nat.cast_add]

lemma sd_diff (hb : 2 ≤ b) (j : ℕ) (hj : j ≤ k) (a : ℕ) (ha : k < b ^ a) :
    (sd b (b ^ (a + 1) - 1 + j) : ℝ) - sd b (b ^ a - 1 + j) = if j = 0 then (b : ℝ) - 1 else 0 := by
  have hX : 0 < b ^ a := by positivity
  split_ifs with h0
  · subst h0
    simp only [add_zero]
    have e1 : b ^ (a + 1) - 1 = (b ^ a - 1) + b ^ a * (b - 1) := by
      rw [pow_succ]
      obtain ⟨X, hXe⟩ : ∃ X, b ^ a = X + 1 := ⟨b ^ a - 1, by omega⟩
      obtain ⟨c, hce⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
      rw [hXe, hce]; simp only [Nat.add_sub_cancel]; ring_nf; omega
    rw [e1, sd_add_mul b hb a _ _ (by omega), sd_lt b hb (b - 1) (by omega), Nat.cast_add,
      Nat.cast_sub (by omega : 1 ≤ b)]
    push_cast; ring
  · have hb1 : b ^ a ≤ b ^ (a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have e1 : b ^ (a + 1) - 1 + j = (j - 1) + b ^ (a + 1) * 1 := by omega
    have e2 : b ^ a - 1 + j = (j - 1) + b ^ a * 1 := by omega
    rw [e1, e2, sd_add_mul b hb (a + 1) _ _ (by omega), sd_add_mul b hb a _ _ (by omega)]
    ring

lemma Dsum_pth_diff (hb : 2 ≤ b) (c : (Fin k → Bool) → ℕ) (hc : St k c) :
    Dsum b k (k + (k + 2)) c (pth b k k (k + 1))
      = Dsum b k (k + (k + 2)) c (pth b k k k) + ((b : ℝ) - 1) := by
  rw [Dsum_pth hb (k + 1) le_rfl c hc, Dsum_pth hb k (by omega) c hc, ← sub_eq_iff_eq_add',
    ← Finset.sum_sub_distrib]
  have hk : k < b ^ k := Nat.lt_pow_self (show 1 < b by omega)
  calc ∑ ω, (sgn ω * ((sd b (c ω) : ℝ) + sd b (b ^ (k + 1) - 1 + (univ.filter (fun i => ω i = true)).card))
        - sgn ω * ((sd b (c ω) : ℝ) + sd b (b ^ k - 1 + (univ.filter (fun i => ω i = true)).card)))
      = ∑ ω : Fin k → Bool, (if ω = (fun _ => false) then ((b : ℝ) - 1) else 0) := by
        refine Finset.sum_congr rfl (fun ω _ => ?_)
        rw [← mul_sub, add_sub_add_left_eq_sub, sd_diff hb _ (card_om_le ω) k hk]
        by_cases hω : ω = fun _ => false
        · rw [if_pos ((card_om_zero ω).2 hω), if_pos hω, hω, sgn_false, one_mul]
        · rw [if_neg (fun h => hω ((card_om_zero ω).1 h)), if_neg hω, mul_zero]
    _ = (b : ℝ) - 1 := by simp

lemma pth_mem (hb : 2 ≤ b) (v : ℕ) (hv : v ≤ k + 1) : pth b k k v ∈ Box b k (k + (k + 2)) := by
  rw [mem_Box]
  have hpos : 0 < b ^ k := by positivity
  have h1 : b ^ v ≤ b ^ (k + 1) := Nat.pow_le_pow_right (by omega) hv
  have h3 : b ^ (k + 1) < b ^ (k + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
  have h4 : b ^ k < b ^ (k + (k + 2)) := Nat.pow_lt_pow_right (by omega) (by omega)
  refine ⟨?_, fun _ => h4⟩
  simp only [pth]
  rw [pow_add]
  exact Nat.mul_lt_mul_of_pos_left (by omega) hpos

lemma pth_ne (hb : 2 ≤ b) : pth b k k k ≠ pth b k k (k + 1) := by
  intro h
  have h1 := congrArg Prod.fst h
  simp only [pth] at h1
  have hpos : 0 < b ^ k := by positivity
  have h3 : b ^ k < b ^ (k + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  have := Nat.eq_of_mul_eq_mul_left hpos h1
  omega

/-! ## Contraction -/

lemma contract (hb : 2 ≤ b) (γ β : ℝ) (hβ : ‖1 + Spec.e (γ * ((b : ℝ) - 1))‖ ≤ β)
    (L : ℕ) (Bd : ℝ) (hBd : ∀ c, St k c → ‖G b k γ L c‖ ≤ Bd)
    (c : (Fin k → Bool) → ℕ) (hc : St k c) :
    ‖G b k γ (k + (k + 2) + L) c‖ ≤ (((Box b k (k + (k + 2))).card : ℝ) - 2 + β) * Bd := by
  set m := k + (k + 2) with hm
  set s := Box b k m with hs
  set p1 := pth b k k k
  set p2 := pth b k k (k + 1)
  have hp1 : p1 ∈ s := pth_mem hb k (by omega)
  have hp2 : p2 ∈ s := pth_mem hb (k + 1) le_rfl
  have hne : p1 ≠ p2 := pth_ne hb
  have hBd0 : 0 ≤ Bd := le_trans (norm_nonneg _) (hBd _ St_zero)
  have hβ0 : 0 ≤ β := le_trans (norm_nonneg _) hβ
  rw [G_split hb γ m L c]
  set f := fun p => Spec.e (γ * Dsum b k m c p) * G b k γ L (nx b k m c p) with hf
  have hp2' : p2 ∈ s.erase p1 := Finset.mem_erase.2 ⟨hne.symm, hp2⟩
  rw [← Finset.add_sum_erase _ _ hp1, ← Finset.add_sum_erase _ _ hp2']
  have hpair : f p1 + f p2 =
      Spec.e (γ * Dsum b k m c p1) * (1 + Spec.e (γ * ((b : ℝ) - 1))) * G b k γ L (fun _ => 0) := by
    simp only [hf, p1, p2, hm]
    rw [nx_pth hb k (by omega) c hc, nx_pth hb (k + 1) le_rfl c hc, Dsum_pth_diff hb c hc,
      mul_add, e_add]
    ring
  have hN : 2 ≤ s.card := by
    have : ({p1, p2} : Finset _) ⊆ s := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have := Finset.card_le_card this
    rwa [Finset.card_pair hne] at this
  have hrest : ‖∑ x ∈ (s.erase p1).erase p2, f x‖ ≤ ((s.card : ℝ) - 2) * Bd := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ x ∈ (s.erase p1).erase p2, ‖f x‖ ≤ ∑ x ∈ (s.erase p1).erase p2, Bd := by
          refine Finset.sum_le_sum (fun x hx => ?_)
          have hx' : x ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
          simp only [hf, norm_mul, norm_e, one_mul]
          exact hBd _ (nx_St m hc hx' hb)
      _ = ((s.card : ℝ) - 2) * Bd := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hp2', Finset.card_erase_of_mem hp1,
            nsmul_eq_mul, show s.card - 1 - 1 = s.card - 2 by omega, Nat.cast_sub hN]
          norm_num
  have hpn : ‖f p1 + f p2‖ ≤ β * Bd := by
    rw [hpair, norm_mul, norm_mul, norm_e, one_mul]
    exact mul_le_mul hβ (hBd _ St_zero) (norm_nonneg _) hβ0
  calc ‖f p1 + (f p2 + ∑ x ∈ (s.erase p1).erase p2, f x)‖
      = ‖(f p1 + f p2) + ∑ x ∈ (s.erase p1).erase p2, f x‖ := by rw [add_assoc]
    _ ≤ ‖f p1 + f p2‖ + ‖∑ x ∈ (s.erase p1).erase p2, f x‖ := norm_add_le _ _
    _ ≤ β * Bd + ((s.card : ℝ) - 2) * Bd := add_le_add hpn hrest
    _ = ((s.card : ℝ) - 2 + β) * Bd := by ring

/-! ## Iteration -/

lemma card_Box (n : ℕ) : ((Box b k n).card : ℝ) = ((b : ℝ) ^ (k + 1)) ^ n := by
  simp only [Box, Finset.card_product, Fintype.card_piFinset, Finset.card_range,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast; ring

lemma iter (hb : 2 ≤ b) (γ β : ℝ) (hβ : ‖1 + Spec.e (γ * ((b : ℝ) - 1))‖ ≤ β) (r0 : ℕ) :
    ∀ q : ℕ, ∀ c, St k c → ‖G b k γ ((k + (k + 2)) * q + r0) c‖
      ≤ (((Box b k (k + (k + 2))).card : ℝ) - 2 + β) ^ q * (Box b k r0).card := by
  intro q
  induction q with
  | zero =>
    intro c _
    simp only [mul_zero, zero_add, pow_zero, one_mul]
    exact G_le γ r0 c
  | succ q ih =>
    intro c hc
    rw [show (k + (k + 2)) * (q + 1) + r0 = (k + (k + 2)) + ((k + (k + 2)) * q + r0) by ring]
    refine (contract hb γ β hβ _ _ ih c hc).trans (le_of_eq ?_)
    ring

/-! ## From `ZMod` to digits -/

lemma val_vertex {M : ℕ} [NeZero M] (x : ZMod M) (h : Fin k → ZMod M) (ω : Fin k → Bool) :
    (x + ∑ i, if ω i then h i else 0).val = (x.val + lin ω (fun i => (h i).val)) % M := by
  have : x + ∑ i, (if ω i then h i else 0)
      = (((x.val + lin ω (fun i => (h i).val) : ℕ)) : ZMod M) := by
    simp [lin, Nat.cast_sum, Nat.cast_ite]
  rw [this, ZMod.val_natCast]

lemma sum_zmod {M : ℕ} [NeZero M] (F : ℕ → ℂ) :
    ∑ x : ZMod M, F x.val = ∑ n ∈ range M, F n := by
  apply Finset.sum_nbij' (fun x : ZMod M => x.val) (fun n : ℕ => (n : ZMod M))
  · intro x _; simpa using ZMod.val_lt x
  · intro n _; simp
  · intro x _; simp
  · intro n hn; simp only [Finset.mem_range] at hn; simp [ZMod.val_cast_of_lt hn]
  · intro _ _; rfl

lemma sum_zmod_pi {M : ℕ} [NeZero M] (F : (Fin k → ℕ) → ℂ) :
    ∑ h : Fin k → ZMod M, F (fun i => (h i).val)
      = ∑ g ∈ Fintype.piFinset (fun _ => range M), F g := by
  apply Finset.sum_nbij' (fun (h : Fin k → ZMod M) i => (h i).val)
    (fun (g : Fin k → ℕ) i => ((g i : ℕ) : ZMod M))
  · intro h _; simp [Fintype.mem_piFinset, ZMod.val_lt]
  · intro g _; simp
  · intro h _; funext i; simp
  · intro g hg
    simp only [Fintype.mem_piFinset, Finset.mem_range] at hg
    funext i; simp [ZMod.val_cast_of_lt (hg i)]
  · intro _ _; rfl

lemma cube_link (γ : ℝ) (L : ℕ) [NeZero (b ^ L)] :
    cubeAvg (b ^ L) k (fun v => Spec.e (γ * ((Nat.digits b v.val).sum : ℝ)))
      = (((b ^ L : ℕ) : ℂ) ^ (k + 1))⁻¹ * G b k γ L (fun _ => 0) := by
  unfold cubeAvg
  congr 1
  have hterm : ∀ (x : ZMod (b ^ L)) (h : Fin k → ZMod (b ^ L)),
      (∏ ω : Fin k → Bool,
        (if Even (Finset.univ.filter (fun i => ω i = true)).card
          then Spec.e (γ * ((Nat.digits b (x + ∑ i, if ω i then h i else 0).val).sum : ℝ))
          else (starRingEnd ℂ) (Spec.e (γ * ((Nat.digits b
            (x + ∑ i, if ω i then h i else 0).val).sum : ℝ)))))
        = Spec.e (γ * Dsum b k L (fun _ => 0) (x.val, fun i => (h i).val)) := by
    intro x h
    unfold Dsum
    rw [Finset.mul_sum, e_sum]
    refine Finset.prod_congr rfl (fun ω _ => ?_)
    rw [val_vertex]
    by_cases hE : Even (Finset.univ.filter (fun i => ω i = true)).card
    · rw [if_pos hE]
      simp only [sgn, if_pos hE, one_mul, sd, add_zero]
    · rw [if_neg hE, e_conj]
      simp only [sgn, if_neg hE, sd, add_zero]
      congr 1; ring
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun h _ => hterm x h))]
  unfold G Box
  rw [Finset.sum_product]
  calc ∑ x : ZMod (b ^ L), ∑ h : Fin k → ZMod (b ^ L),
        Spec.e (γ * Dsum b k L (fun _ => 0) (x.val, fun i => (h i).val))
      = ∑ x : ZMod (b ^ L), (fun n => ∑ g ∈ Fintype.piFinset (fun _ => range (b ^ L)),
          Spec.e (γ * Dsum b k L (fun _ => 0) (n, g))) x.val :=
        Finset.sum_congr rfl (fun x _ =>
          sum_zmod_pi (fun g => Spec.e (γ * Dsum b k L (fun _ => 0) (x.val, g))))
    _ = _ := sum_zmod (M := b ^ L) (fun n => ∑ g ∈ Fintype.piFinset (fun _ => range (b ^ L)),
          Spec.e (γ * Dsum b k L (fun _ => 0) (n, g)))

lemma two_le_card (hb : 2 ≤ b) : 2 ≤ (Box b k (k + (k + 2))).card := by
  have hne := pth_ne (k := k) hb
  have : ({pth b k k k, pth b k k (k + 1)} : Finset _) ⊆ Box b k (k + (k + 2)) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact pth_mem hb k (by omega)
    · exact pth_mem hb (k + 1) le_rfl
  have := Finset.card_le_card this
  rwa [Finset.card_pair hne] at this

end CA

open CA in
theorem carry_automaton (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ (L : ℕ) [NeZero (b ^ L)],
      ‖cubeAvg (b ^ L) k (fun v => Spec.e (γ * ((Nat.digits b v.val).sum : ℝ)))‖
        ≤ C * (b : ℝ) ^ (-(c * L)) := by
  set m := k + (k + 2) with hm_def
  set β := ‖1 + Spec.e (γ * ((b : ℝ) - 1))‖ with hβ_def
  have hβ2 : β < 2 := norm_one_add_e_lt _ (fun z hz => hγ z (by rw [← hz]; ring))
  have hβ0 : 0 ≤ β := norm_nonneg _
  set N : ℝ := ((Box b k m).card : ℝ) with hN_def
  have hN2 : (2 : ℝ) ≤ N := by
    rw [hN_def]; exact_mod_cast two_le_card (k := k) hb
  have hNpos : 0 < N := by linarith
  set ρ := (N - 2 + β) / N with hρ_def
  have hρ0 : 0 ≤ ρ := div_nonneg (by linarith) hNpos.le
  have hρ1 : ρ < 1 := (div_lt_one hNpos).2 (by linarith)
  set θ := (1 + ρ) / 2 with hθ_def
  have hθ0 : 0 < θ := by rw [hθ_def]; linarith
  have hθ1 : θ < 1 := by rw [hθ_def]; linarith
  have hρθ : ρ ≤ θ := by rw [hθ_def]; linarith
  have hlogθ : Real.log θ < 0 := Real.log_neg hθ0 hθ1
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hbpos : (0 : ℝ) < b := by linarith
  have hlogb : 0 < Real.log b := Real.log_pos hb1
  have hm : (0 : ℝ) < m := by rw [hm_def]; positivity
  have hmN : 0 < m := by omega
  refine ⟨-Real.log θ / (m * Real.log b), div_pos (neg_pos.2 hlogθ) (mul_pos hm hlogb),
    θ⁻¹, ?_⟩
  intro L _inst
  rw [cube_link γ L]
  set q := L / m with hq_def
  set r0 := L % m with hr0_def
  have hL : L = m * q + r0 := (Nat.div_add_mod L m).symm
  have hr0 : r0 < m := Nat.mod_lt _ hmN
  have hG := iter (k := k) hb γ β le_rfl r0 q (fun _ => 0) St_zero
  rw [← hm_def, ← hN_def, ← hL] at hG
  set Q : ℝ := (b : ℝ) ^ (k + 1) with hQ_def
  have hQpos : 0 < Q := by positivity
  have hNQ : N = Q ^ m := by rw [hN_def, card_Box]
  have hr0card : ((Box b k r0).card : ℝ) = Q ^ r0 := card_Box r0
  rw [hr0card] at hG
  have hnorm : ‖(((b ^ L : ℕ) : ℂ) ^ (k + 1))⁻¹ * G b k γ L (fun _ => 0)‖
      = ‖G b k γ L (fun _ => 0)‖ / (N ^ q * Q ^ r0) := by
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, hNQ, ← pow_mul, ← pow_add,
      ← hL, hQ_def, div_eq_inv_mul]
    push_cast
    ring
  rw [hnorm]
  have hstep1 : ‖G b k γ L (fun _ => 0)‖ / (N ^ q * Q ^ r0) ≤ ρ ^ q := by
    rw [div_le_iff₀ (mul_pos (pow_pos hNpos q) (pow_pos hQpos r0)), hρ_def, div_pow]
    calc ‖G b k γ L (fun _ => 0)‖ ≤ (N - 2 + β) ^ q * Q ^ r0 := hG
      _ = (N - 2 + β) ^ q / N ^ q * (N ^ q * Q ^ r0) := by
        have hNq : N ^ q ≠ 0 := (pow_pos hNpos q).ne'
        rw [div_mul_eq_mul_div, eq_div_iff hNq]; ring
  have hstep2 : ρ ^ q ≤ θ ^ q := pow_le_pow_left₀ hρ0 hρθ q
  have hstep3 : θ ^ q ≤ θ⁻¹ * (b : ℝ) ^ (-(-Real.log θ / (m * Real.log b) * L)) := by
    rw [Real.rpow_def_of_pos hbpos]
    have he : Real.log b * (-(-Real.log θ / (m * Real.log b) * L)) = L * Real.log θ / m := by
      field_simp
    rw [he]
    have hθq : θ ^ q = Real.exp (q * Real.log θ) := by
      rw [Real.exp_natCast_mul, Real.exp_log hθ0]
    have hθinv : θ⁻¹ = Real.exp (-Real.log θ) := by
      rw [Real.exp_neg, Real.exp_log hθ0]
    rw [hθq, hθinv, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have hLq : (L : ℝ) / m ≤ q + 1 := by
      rw [div_le_iff₀ hm]
      have : L ≤ m * (q + 1) := by rw [hL]; nlinarith
      have : (L : ℝ) ≤ (m : ℝ) * ((q : ℝ) + 1) := by exact_mod_cast this
      linarith
    have h1 := mul_nonneg_of_nonpos_of_nonpos (by linarith : (L : ℝ) / m - q - 1 ≤ 0) hlogθ.le
    have h2 : (L : ℝ) * Real.log θ / m = ((L : ℝ) / m) * Real.log θ := by ring
    rw [h2]
    nlinarith
  exact hstep1.trans (hstep2.trans hstep3)

end H4
