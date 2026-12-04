import Mathlib

/-!
# D9: the Balance Law and the Mirror Principle

Paper: `papers/D9-carries/carries_every_base.tex`, Section 3 ("Fair splits and the balance law")
and parts of Section 2.

* `lem:e26-peaked`: `peaked_sum`, `Peaked.betaConv`, `peaked_betaConv_list` (full).
* `thm:e26-balance` (Balance Law), class (C): `balance_law_mixed` (every mixed-radix system),
  `balance_law_base` (base `g ≥ 2`, stated with `Nat.digits`).  Class (R) is not covered.
  The proof is the paper's: a recursion on the lowest digit (`cnt_rec`) expresses the count as a
  sum of convolutions `f * β_w` of counts for `⌊n/b_0⌋`; it is refined by carry parity, which
  also gives
* `lem:interval`, last sentence, in interval form: `lem_interval_values` (partial: the endpoint is
  not identified with `ϖ_π(M)`).
* `cor:e26-mirror` (Mirror Principle): `mirror_mixed`, `mirror_max_mixed` (mixed radix),
  `mirror_base`, `mirror_max_base`, `mirror_a` (odd `g`), `mirror_b` (even `g`).
* `thm:closed`(a) (model `M_0`): `closed_a`.
* `thm:criterion`: `criterion`, with `ϖ_π(M)` read through `carryValues` (see its docstring).
* `cor:threeshapes`(i),(ii): `threeshapes_i_ii`.
-/

namespace DigitSums

namespace D9

/-! ## Peaked functions (Lemma `lem:e26-peaked`) -/

/-- A function `f : ℤ → ℕ` is *peaked* if `f (-D) = f D` for all `D` and `f (D+2) ≤ f D` for
`D ≥ 0`.  (The paper also asks for finite support; nothing below uses it.) -/
def Peaked (f : ℤ → ℕ) : Prop :=
  (∀ D, f (-D) = f D) ∧ ∀ D, 0 ≤ D → f (D + 2) ≤ f D

/-- The convolution `f * β_w`, where `β_w` is the indicator of `{-w, -w+2, …, w}`:
`(f * β_w)(D) = ∑_{a ∈ {-w,…,w}, a ≡ w (2)} f (D - a) = ∑_{j=0}^{w} f (D + w - 2j)`. -/
def betaConv (w : ℕ) (f : ℤ → ℕ) (D : ℤ) : ℕ :=
  ∑ j ∈ Finset.range (w + 1), f (D + w - 2 * j)

theorem Peaked.mono_two {f : ℤ → ℕ} (hf : Peaked f) {D : ℤ} (hD : 0 ≤ D) :
    ∀ k : ℕ, f (D + 2 * k) ≤ f D := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have := hf.2 (D + 2 * k) (by positivity)
    calc f (D + 2 * ((k + 1 : ℕ) : ℤ)) = f (D + 2 * k + 2) := by push_cast; ring_nf
      _ ≤ f (D + 2 * k) := this
      _ ≤ f D := ih

/-- A peaked function is non-increasing in `|D|` within a parity class. -/
theorem Peaked.le_of_abs {f : ℤ → ℕ} (hf : Peaked f) {A B : ℤ} (hAB : |A| ≤ |B|)
    (hpar : (B - A) % 2 = 0) : f B ≤ f A := by
  have habs : ∀ C, f |C| = f C := by
    intro C
    rcases abs_choice C with h | h <;> rw [h]
    exact hf.1 C
  rw [← habs A, ← habs B]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, |B| = |A| + 2 * k := by
    have h2 : (|B| - |A|) % 2 = 0 := by
      rcases abs_choice A with h | h <;> rcases abs_choice B with h' | h' <;> rw [h, h'] <;> omega
    refine ⟨((|B| - |A|) / 2).toNat, ?_⟩
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  rw [hk]
  exact hf.mono_two (abs_nonneg A) k

theorem peaked_zero : Peaked (fun _ => 0) := ⟨fun _ => rfl, fun _ _ => le_rfl⟩

theorem Peaked.add {f g : ℤ → ℕ} (hf : Peaked f) (hg : Peaked g) : Peaked (fun D => f D + g D) :=
  ⟨fun D => by simp [hf.1 D, hg.1 D], fun D hD => Nat.add_le_add (hf.2 D hD) (hg.2 D hD)⟩

/-- Lemma `lem:e26-peaked`, first statement: a (finite) sum of peaked functions is peaked. -/
theorem peaked_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ → ℕ) (hf : ∀ i ∈ s, Peaked (f i)) :
    Peaked (fun D => ∑ i ∈ s, f i D) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using peaked_zero
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using h1.add h2

theorem Peaked.ite {f : ℤ → ℕ} (hf : Peaked f) (p : Prop) [Decidable p] :
    Peaked (fun D => if p then f D else 0) := by
  by_cases hp : p
  · simpa [hp] using hf
  · simpa [hp] using peaked_zero

/-- Lemma `lem:e26-peaked`, second statement: if `f` is peaked, so is `f * β_w`. -/
theorem Peaked.betaConv {f : ℤ → ℕ} (hf : Peaked f) (w : ℕ) : Peaked (betaConv w f) := by
  constructor
  · intro D
    unfold DigitSums.D9.betaConv
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← hf.1]
    congr 1
    push_cast [hj']
    ring
  · intro D hD
    unfold DigitSums.D9.betaConv
    have hL : ∑ j ∈ Finset.range (w + 1), f (D + 2 + w - 2 * (j : ℤ))
        = ∑ j ∈ Finset.range w, f (D + w - 2 * (j : ℤ)) + f (D + 2 + w) := by
      rw [Finset.sum_range_succ']
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        congr 1; push_cast; ring
      · congr 1; push_cast; ring
    have hR : ∑ j ∈ Finset.range (w + 1), f (D + w - 2 * (j : ℤ))
        = ∑ j ∈ Finset.range w, f (D + w - 2 * (j : ℤ)) + f (D - w) := by
      rw [Finset.sum_range_succ]
      congr 2; ring
    have key : f (D + 2 + w) ≤ f (D - w) := by
      apply hf.le_of_abs
      · rw [abs_of_nonneg (show (0 : ℤ) ≤ D + 2 + w by omega)]
        exact abs_le.mpr ⟨by omega, by omega⟩
      · omega
    rw [hL, hR]
    omega

/-- Lemma `lem:e26-peaked`, third statement: `β_{w_1} * ⋯ * β_{w_r}` is peaked (here written as
iterated convolution of `β_0 = δ_0` with `β_{w_1}, …, β_{w_r}`). -/
theorem peaked_betaConv_list (ws : List ℕ) :
    Peaked (ws.foldr betaConv (fun D => if D = 0 then 1 else 0)) := by
  induction ws with
  | nil =>
    refine ⟨fun D => by simp, fun D hD => ?_⟩
    simp only [List.foldr_nil]
    simp only [show D + 2 ≠ 0 by omega, ite_false]
    exact Nat.zero_le _
  | cons w ws ih => exact ih.betaConv w

/-! ## Mixed radix: digit sums, carries, and the counting functions -/

/-- Shift of a radix sequence. -/
def shift (b : ℕ → ℕ) : ℕ → ℕ := fun i => b (i + 1)

/-- Digit sum `w(n)` in the mixed-radix system with radices `b_0 + 2, b_1 + 2, …` (so every radix
is `≥ 2`; the paper's radix `b_i ≥ 2` is our `b i + 2`).  Defined by `w(n) = n_0 + w'(⌊n/b_0⌋)`. -/
def mrSum (b : ℕ → ℕ) (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else n % (b 0 + 2) + mrSum (shift b) (n / (b 0 + 2))
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by omega)

/-- Number of carries in the mixed-radix addition `x + y + c` (incoming carry `c ∈ {0,1}` at
position `0`): the carry out of position `0` is `⌊(x_0 + y_0 + c)/b_0⌋`, and so on. -/
def carries (b : ℕ → ℕ) (x y c : ℕ) : ℕ :=
  if h : x + y = 0 then 0 else
    (x % (b 0 + 2) + y % (b 0 + 2) + c) / (b 0 + 2) +
      carries (shift b) (x / (b 0 + 2)) (y / (b 0 + 2))
        ((x % (b 0 + 2) + y % (b 0 + 2) + c) / (b 0 + 2))
termination_by x + y
decreasing_by
  have h1 := Nat.div_le_self x (b 0 + 2)
  have h2 := Nat.div_le_self y (b 0 + 2)
  rcases Nat.eq_zero_or_pos x with hx | hx
  · have := Nat.div_lt_self (show 0 < y by omega) (show 1 < b 0 + 2 by omega)
    omega
  · have := Nat.div_lt_self hx (show 1 < b 0 + 2 by omega)
    omega

theorem mrSum_zero (b : ℕ → ℕ) : mrSum b 0 = 0 := by
  rw [mrSum]; simp

theorem mrSum_step (b : ℕ → ℕ) {x0 : ℕ} (hx0 : x0 < b 0 + 2) (a : ℕ) :
    mrSum b (x0 + (b 0 + 2) * a) = x0 + mrSum (shift b) a := by
  rw [mrSum]
  split_ifs with h
  · have : x0 = 0 := by omega
    have ha : a = 0 := by
      rcases Nat.eq_zero_or_pos a with ha | ha
      · exact ha
      · have := Nat.mul_pos (show 0 < b 0 + 2 by omega) ha; omega
    subst this; subst ha; simp [mrSum_zero]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx0, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt hx0, zero_add]

theorem carries_step (b : ℕ → ℕ) {x0 y0 c : ℕ} (hx0 : x0 < b 0 + 2) (hy0 : y0 < b 0 + 2)
    (hc : c ≤ 1) (a a' : ℕ) :
    carries b (x0 + (b 0 + 2) * a) (y0 + (b 0 + 2) * a') c
      = (x0 + y0 + c) / (b 0 + 2) +
          carries (shift b) a a' ((x0 + y0 + c) / (b 0 + 2)) := by
  rw [carries]
  split_ifs with h
  · have hx : x0 = 0 := by omega
    have hy : y0 = 0 := by omega
    have ha : a = 0 := by
      rcases Nat.eq_zero_or_pos a with ha | ha
      · exact ha
      · have := Nat.mul_pos (show 0 < b 0 + 2 by omega) ha; omega
    have ha' : a' = 0 := by
      rcases Nat.eq_zero_or_pos a' with ha' | ha'
      · exact ha'
      · have := Nat.mul_pos (show 0 < b 0 + 2 by omega) ha'; omega
    subst hx hy ha ha'
    have : c / (b 0 + 2) = 0 := Nat.div_eq_of_lt (by omega)
    simp only [zero_add, this]
    rw [carries]; simp
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx0, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hy0, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hx0,
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hy0, zero_add, zero_add]

theorem carries_zero_left (b : ℕ → ℕ) (y : ℕ) : carries b 0 y 0 = 0 := by
  induction y using Nat.strong_induction_on generalizing b with
  | _ y ih =>
    rw [carries]
    split_ifs with h
    · rfl
    · have hy : 0 < y := by omega
      have h1 : (0 % (b 0 + 2) + y % (b 0 + 2) + 0) / (b 0 + 2) = 0 :=
        Nat.div_eq_of_lt (by simp; exact Nat.mod_lt _ (by omega))
      rw [h1, zero_add, Nat.zero_div]
      exact ih _ (Nat.div_lt_self hy (by omega)) _

/-- The refined count: the number of `x` with `x + y + c = n` (so `x ≤ n - c`), whose
mixed-radix addition `x + y + c` has a number of carries `≡ π (mod 2)`, and with
`w(x) - w(y) = D`. -/
def cnt (b : ℕ → ℕ) (n c π : ℕ) (D : ℤ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun x => x + c ≤ n ∧ carries b x (n - c - x) c % 2 = π % 2 ∧
    (mrSum b x : ℤ) - mrSum b (n - c - x) = D)).card

/-- `N(n;D) = #{0 ≤ a ≤ n : w(a) - w(n-a) = D}` in the mixed-radix system `b`. -/
def Ncount (b : ℕ → ℕ) (n : ℕ) (D : ℤ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun a => (mrSum b a : ℤ) - mrSum b (n - a) = D)).card

theorem sum_range_mul_split (B m : ℕ) (f : ℕ → ℕ) :
    ∑ x ∈ Finset.range (B * m), f x = ∑ a ∈ Finset.range m, ∑ x0 ∈ Finset.range B, f (x0 + B * a) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [add_comm]

/-- Digit-level description of the condition defining `cnt`. -/
theorem cnt_cond_step (b : ℕ → ℕ) (n c π : ℕ) (D : ℤ) {x0 y0 e : ℕ} (hc : c ≤ 1)
    (hx0 : x0 < b 0 + 2) (hy0 : y0 < b 0 + 2)
    (hsum : x0 + y0 + c = n % (b 0 + 2) + (b 0 + 2) * e) (a : ℕ) :
    (x0 + (b 0 + 2) * a + c ≤ n ∧
      carries b (x0 + (b 0 + 2) * a) (n - c - (x0 + (b 0 + 2) * a)) c % 2 = π % 2 ∧
      (mrSum b (x0 + (b 0 + 2) * a) : ℤ) - mrSum b (n - c - (x0 + (b 0 + 2) * a)) = D) ↔
    (a + e ≤ n / (b 0 + 2) ∧
      carries (shift b) a (n / (b 0 + 2) - e - a) e % 2 = (π + e) % 2 ∧
      (mrSum (shift b) a : ℤ) - mrSum (shift b) (n / (b 0 + 2) - e - a) = D - ((x0 : ℤ) - y0)) := by
  set B := b 0 + 2 with hB
  have hBpos : 0 < B := by omega
  have hn := Nat.mod_add_div n B
  have hn0 := Nat.mod_lt n hBpos
  set n0 := n % B
  set n' := n / B
  have hle : x0 + B * a + c ≤ n ↔ a + e ≤ n' := by
    constructor
    · intro h
      by_contra h'
      have : B * (n' + 1) ≤ B * (a + e) := Nat.mul_le_mul_left _ (by omega)
      rw [mul_add, mul_add] at this
      omega
    · intro h
      have : B * (a + e) ≤ B * n' := Nat.mul_le_mul_left _ h
      rw [mul_add] at this
      omega
  rw [hle]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, ?_⟩
    · have hy : n - c - (x0 + B * a) = y0 + B * (n' - e - a) := by
        have : B * n' = B * (n' - e - a) + B * e + B * a := by
          rw [← mul_add, ← mul_add]; congr 1; omega
        omega
      rw [hy, carries_step b hx0 hy0 hc] at h2
      have he' : (x0 + y0 + c) / B = e := by
        rw [hsum, Nat.add_mul_div_left _ _ hBpos, Nat.div_eq_of_lt hn0, zero_add]
      rw [he'] at h2
      omega
    · have hy : n - c - (x0 + B * a) = y0 + B * (n' - e - a) := by
        have : B * n' = B * (n' - e - a) + B * e + B * a := by
          rw [← mul_add, ← mul_add]; congr 1; omega
        omega
      rw [hy, mrSum_step b hx0, mrSum_step b hy0] at h3
      push_cast at h3
      linarith
  · rintro ⟨h1, h2, h3⟩
    have hy : n - c - (x0 + B * a) = y0 + B * (n' - e - a) := by
      have : B * n' = B * (n' - e - a) + B * e + B * a := by
        rw [← mul_add, ← mul_add]; congr 1; omega
      omega
    refine ⟨h1, ?_, ?_⟩
    · rw [hy, carries_step b hx0 hy0 hc]
      have he' : (x0 + y0 + c) / B = e := by
        rw [hsum, Nat.add_mul_div_left _ _ hBpos, Nat.div_eq_of_lt hn0, zero_add]
      rw [he']
      omega
    · rw [hy, mrSum_step b hx0, mrSum_step b hy0]
      push_cast
      linarith

theorem cnt_inner (b : ℕ → ℕ) (n c π : ℕ) (D : ℤ) {x0 y0 e : ℕ} (hc : c ≤ 1)
    (hx0 : x0 < b 0 + 2) (hy0 : y0 < b 0 + 2)
    (hsum : x0 + y0 + c = n % (b 0 + 2) + (b 0 + 2) * e) :
    (∑ a ∈ Finset.range (n / (b 0 + 2) + 1),
      if (x0 + (b 0 + 2) * a + c ≤ n ∧
        carries b (x0 + (b 0 + 2) * a) (n - c - (x0 + (b 0 + 2) * a)) c % 2 = π % 2 ∧
        (mrSum b (x0 + (b 0 + 2) * a) : ℤ) - mrSum b (n - c - (x0 + (b 0 + 2) * a)) = D)
      then 1 else 0)
      = cnt (shift b) (n / (b 0 + 2)) e (π + e) (D - ((x0 : ℤ) - y0)) := by
  unfold cnt
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun a _ =>
    if_congr (cnt_cond_step b n c π D hc hx0 hy0 hsum a) rfl rfl

/-- The recursion behind the Balance Law (proof of `thm:e26-balance`, class (C)): splitting off
the lowest digit, `x_0 + y_0 + c = n_0 + b_0 e`. -/
theorem cnt_rec (b : ℕ → ℕ) (n c π : ℕ) (hc : c ≤ 1) (D : ℤ) :
    cnt b n c π D =
      (if c ≤ n % (b 0 + 2) then
        betaConv (n % (b 0 + 2) - c) (cnt (shift b) (n / (b 0 + 2)) 0 π) D else 0) +
      (if n % (b 0 + 2) + 1 < b 0 + 2 + c then
        betaConv (b 0 + c - n % (b 0 + 2)) (cnt (shift b) (n / (b 0 + 2)) 1 (π + 1)) D
        else 0) := by
  set B := b 0 + 2 with hB
  have hBpos : 0 < B := by omega
  have hn := Nat.mod_add_div n B
  have hn0 := Nat.mod_lt n hBpos
  set n0 := n % B with hn0def
  set n' := n / B with hn'def
  unfold cnt
  rw [Finset.card_filter]
  have hsub : Finset.range (n + 1) ⊆ Finset.range (B * (n' + 1)) := by
    intro x hx
    simp only [Finset.mem_range] at hx ⊢
    rw [mul_add]; omega
  rw [Finset.sum_subset hsub (fun x _ hx => by
    simp only [Finset.mem_range, not_lt] at hx
    simp only [ite_eq_right_iff]; omega)]
  rw [sum_range_mul_split, Finset.sum_comm]
  have hL : B = (n0 + 1 - c) + (B - (n0 + 1 - c)) := by omega
  rw [hL, Finset.sum_range_add, ← hL]
  congr 1
  · split_ifs with h1
    · unfold betaConv
      rw [show n0 + 1 - c = n0 - c + 1 by omega]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [cnt_inner b n c π D (y0 := n0 - c - j) (e := 0) hc (by omega) (by omega)
        (by rw [← hn0def]; omega)]
      rw [show D - ((j : ℤ) - ((n0 - c - j : ℕ) : ℤ)) = D + ((n0 - c : ℕ) : ℤ) - 2 * j
        by omega]
      rfl
    · rw [show n0 + 1 - c = 0 by omega]; simp
  · split_ifs with h1
    · unfold betaConv
      rw [show B - (n0 + 1 - c) = b 0 + c - n0 + 1 by omega]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [cnt_inner b n c π D (y0 := n0 + B - c - (n0 + 1 - c + j)) (e := 1) hc (by omega)
        (by omega) (by rw [← hn0def]; omega)]
      rw [show D - (((n0 + 1 - c + j : ℕ) : ℤ) - ((n0 + B - c - (n0 + 1 - c + j) : ℕ) : ℤ))
        = D + ((b 0 + c - n0 : ℕ) : ℤ) - 2 * j by omega]
      rfl
    · rw [show B - (n0 + 1 - c) = 0 by omega]; simp

theorem cnt_zero_of_ne (b : ℕ → ℕ) (c π : ℕ) {D : ℤ} (hD : D ≠ 0) : cnt b 0 c π D = 0 := by
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx
  have : x = 0 := by simpa using hx
  subst this
  simp only [Nat.zero_sub, mrSum_zero, Nat.cast_zero, sub_zero, not_and]
  intro _ _ h; exact hD h.symm

/-- The refined count is peaked for every `n`, every incoming carry `c ≤ 1` and every parity
`π` of the number of carries. -/
theorem cnt_peaked (n : ℕ) : ∀ (b : ℕ → ℕ) (c π : ℕ), c ≤ 1 → Peaked (cnt b n c π) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro b c π hc
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      constructor
      · intro D
        by_cases hD : D = 0
        · subst hD; rfl
        · rw [cnt_zero_of_ne b c π hD, cnt_zero_of_ne b c π (by omega)]
      · intro D hD
        rw [cnt_zero_of_ne b c π (show D + 2 ≠ 0 by omega)]
        exact Nat.zero_le _
    · have hlt : n / (b 0 + 2) < n := Nat.div_lt_self hn (by omega)
      have hfun : cnt b n c π = fun D =>
          (if c ≤ n % (b 0 + 2) then
            betaConv (n % (b 0 + 2) - c) (cnt (shift b) (n / (b 0 + 2)) 0 π) D else 0) +
          (if n % (b 0 + 2) + 1 < b 0 + 2 + c then
            betaConv (b 0 + c - n % (b 0 + 2)) (cnt (shift b) (n / (b 0 + 2)) 1 (π + 1)) D
            else 0) := funext (cnt_rec b n c π hc)
      rw [hfun]
      exact (((ih _ hlt (shift b) 0 π (by omega)).betaConv _).ite _).add
        (((ih _ hlt (shift b) 1 (π + 1) le_rfl).betaConv _).ite _)

theorem Ncount_eq_cnt (b : ℕ → ℕ) (n : ℕ) (D : ℤ) :
    Ncount b n D = cnt b n 0 0 D + cnt b n 0 1 D := by
  unfold Ncount cnt
  rw [← Finset.card_filter_add_card_filter_not (fun x => carries b x (n - x) 0 % 2 = 0),
    Finset.filter_filter, Finset.filter_filter]
  congr 1
  · congr 1
    refine Finset.filter_congr fun x hx => ?_
    have := Finset.mem_range.mp hx
    simp only [Nat.sub_zero, Nat.add_zero, Nat.zero_mod]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2, h1⟩
    · rintro ⟨_, h2, h1⟩; exact ⟨h1, h2⟩
  · congr 1
    refine Finset.filter_congr fun x hx => ?_
    have := Finset.mem_range.mp hx
    simp only [Nat.sub_zero, Nat.add_zero, Nat.one_mod]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, by omega, h1⟩
    · rintro ⟨_, h2, h1⟩; exact ⟨h1, by omega⟩

/-- **Balance Law, mixed radix** (`thm:e26-balance`, class (C)).

Paper: D9 §3, Theorem \ref{thm:e26-balance} (label thm:e26-balance).  For every radix sequence
(radices `b i + 2 ≥ 2`) and every `n ≥ 0`, `D ↦ N(n;D) = #{0 ≤ a ≤ n : w(a) - w(n-a) = D}` is
peaked: `N(n;-D) = N(n;D)` and `N(n;D+2) ≤ N(n;D)` for `D ≥ 0`.
Covered: class (C) (mixed radix, hence every base `g ≥ 2`).  Not covered: class (R)
(forbidden stretches, `k`-step Fibonacci), which needs the Bead lemma `lem:e26-bead`. -/
theorem balance_law_mixed (b : ℕ → ℕ) (n : ℕ) : Peaked (Ncount b n) := by
  have h : Ncount b n = fun D => cnt b n 0 0 D + cnt b n 0 1 D := funext (Ncount_eq_cnt b n)
  rw [h]
  exact (cnt_peaked n b 0 0 (by omega)).add (cnt_peaked n b 0 1 (by omega))

/-! ## Base `g` -/

/-- Base `g` is the mixed-radix system with all radices `g`. -/
theorem mrSum_const (g : ℕ) (hg : 2 ≤ g) (n : ℕ) :
    mrSum (fun _ => g - 2) n = (Nat.digits g n).sum := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp [mrSum_zero]
    · rw [mrSum]
      simp only [show n ≠ 0 by omega, ↓reduceDIte]
      rw [Nat.digits_def' (by omega) hn, List.sum_cons]
      have hg' : g - 2 + 2 = g := by omega
      simp only [hg']
      congr 1
      exact ih _ (Nat.div_lt_self hn (by omega))

/-- `N(n;D) = #{0 ≤ a ≤ n : s_g(a) - s_g(n-a) = D}` in base `g`. -/
def NBase (g n : ℕ) (D : ℤ) : ℕ :=
  ((Finset.range (n + 1)).filter
    (fun a => ((Nat.digits g a).sum : ℤ) - (Nat.digits g (n - a)).sum = D)).card

theorem NBase_eq (g : ℕ) (hg : 2 ≤ g) (n : ℕ) : NBase g n = Ncount (fun _ => g - 2) n := by
  funext D
  unfold NBase Ncount
  simp only [mrSum_const g hg]

/-- **Balance Law, base `g`** (`thm:e26-balance`, the case `w = s_g`).

Paper: D9 §3, Theorem \ref{thm:e26-balance} (label thm:e26-balance), "in particular" clause for
the sum of digits in a base `g ≥ 2`.  For every `n`, `N(n;-D) = N(n;D)`,
`N(n;0) ≥ N(n;2) ≥ ⋯` and `N(n;1) ≥ N(n;3) ≥ ⋯`, where `N(n;D) = #{a ≤ n : s_g(a)-s_g(n-a)=D}`. -/
theorem balance_law_base (g : ℕ) (hg : 2 ≤ g) (n : ℕ) : Peaked (NBase g n) := by
  rw [NBase_eq g hg]; exact balance_law_mixed _ n

/-! ## Base `g`: carries and the digit-sum identity -/

/-- Digit sum in base `g`. -/
def sg (g n : ℕ) : ℕ := (Nat.digits g n).sum

/-- Number of carries of the base-`g` addition `x + y + c`. -/
abbrev cg (g x y c : ℕ) : ℕ := carries (fun _ => g - 2) x y c

theorem shift_const (k : ℕ) : shift (fun _ => k) = fun _ => k := rfl

theorem sg_step {g : ℕ} (hg : 2 ≤ g) {x0 : ℕ} (hx0 : x0 < g) (a : ℕ) :
    sg g (x0 + g * a) = x0 + sg g a := by
  have h := mrSum_step (fun _ => g - 2) (x0 := x0) (by omega) a
  rw [show g - 2 + 2 = g by omega, shift_const, mrSum_const g hg, mrSum_const g hg] at h
  exact h

theorem cg_step {g : ℕ} (hg : 2 ≤ g) {x0 y0 c : ℕ} (hx0 : x0 < g) (hy0 : y0 < g) (hc : c ≤ 1)
    (a a' : ℕ) :
    cg g (x0 + g * a) (y0 + g * a') c = (x0 + y0 + c) / g + cg g a a' ((x0 + y0 + c) / g) := by
  have h := carries_step (fun _ => g - 2) (x0 := x0) (y0 := y0) (by omega) (by omega) hc a a'
  rw [show g - 2 + 2 = g by omega, shift_const] at h
  exact h

theorem cg_zero_left (g y : ℕ) : cg g 0 y 0 = 0 := carries_zero_left _ y

theorem sg_zero (g : ℕ) : sg g 0 = 0 := by simp [sg]

theorem sg_lt {g : ℕ} (hg : 2 ≤ g) {d : ℕ} (hd : d < g) : sg g d = d := by
  have := sg_step hg hd 0
  simpa [sg_zero] using this

/-- The digit-sum identity: `s(x) + s(y) + c = s(x+y+c) + (g-1)·(number of carries)`. -/
theorem sg_add_carries {g : ℕ} (hg : 2 ≤ g) (m : ℕ) :
    ∀ x y c, x + y = m → c ≤ 1 → sg g x + sg g y + c = sg g (x + y + c) + (g - 1) * cg g x y c := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x y c hm hc
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · have hx : x = 0 := by omega
      have hy : y = 0 := by omega
      subst hx hy
      rw [show cg g 0 0 c = 0 by unfold cg; rw [carries]; simp]
      simp [sg_lt hg (show c < g by omega), sg_zero]
    · obtain ⟨x0, a, hx0, rfl⟩ : ∃ x0 a, x0 < g ∧ x = x0 + g * a :=
        ⟨x % g, x / g, Nat.mod_lt _ (by omega), (Nat.mod_add_div x g).symm⟩
      obtain ⟨y0, a', hy0, rfl⟩ : ∃ y0 a', y0 < g ∧ y = y0 + g * a' :=
        ⟨y % g, y / g, Nat.mod_lt _ (by omega), (Nat.mod_add_div y g).symm⟩
      have hlt : a + a' < m := by
        rcases Nat.eq_zero_or_pos (a + a') with h | h
        · omega
        · have : a + a' < g * (a + a') := by
            have := Nat.mul_lt_mul_of_pos_right (show 1 < g by omega) h; omega
          rw [mul_add] at this; omega
      set e := (x0 + y0 + c) / g with he
      set r := (x0 + y0 + c) % g with hr
      have hr' : r < g := Nat.mod_lt _ (by omega)
      have hdiv : r + g * e = x0 + y0 + c := Nat.mod_add_div _ _
      have he1 : e ≤ 1 := by
        rw [he]; apply Nat.le_of_lt_succ; rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
      have hsum : x0 + g * a + (y0 + g * a') + c = r + g * (a + a' + e) := by
        rw [mul_add, mul_add]; omega
      rw [sg_step hg hx0, sg_step hg hy0, cg_step hg hx0 hy0 hc, hsum, sg_step hg hr', ← he]
      have := ih (a + a') hlt a a' e rfl he1
      rw [mul_add]
      have hge : g * e = (g - 1) * e + e := by
        rcases Nat.lt_or_ge g 1 with h | h
        · omega
        · rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h]
      omega

/-! ## Lemma `lem:interval`: the parity-class interval statement -/

/-- The values of `s(x) - s(M-x)` over the `x ∈ [0, M]` for which the number of carries of
`x + (M - x)` is `≡ π (mod 2)`. -/
def carryValues (g M π : ℕ) : Set ℤ :=
  {D | ∃ x ≤ M, cg g x (M - x) 0 % 2 = π % 2 ∧ (sg g x : ℤ) - sg g (M - x) = D}

theorem mem_carryValues_iff (g : ℕ) (hg : 2 ≤ g) (M π : ℕ) (D : ℤ) :
    D ∈ carryValues g M π ↔ 0 < cnt (fun _ => g - 2) M 0 π D := by
  unfold carryValues cnt
  rw [Finset.card_pos, Finset.filter_nonempty_iff]
  simp only [Set.mem_ofPred_eq, Finset.mem_range, Nat.add_zero, Nat.sub_zero, mrSum_const g hg]
  constructor
  · rintro ⟨x, hx, h1, h2⟩; exact ⟨x, by omega, hx, h1, h2⟩
  · rintro ⟨x, _, hx, h1, h2⟩; exact ⟨x, hx, h1, h2⟩

/-- **Lemma `lem:interval`, last statement (interval form).**

Paper: D9 §2, Lemma \ref{lem:interval} (label lem:interval), the sentence beginning
"Consequently".  For `π ∈ {0,1}`, every value `D` of `s(x) - s(M-x)` over the `x ∈ [0,M]` whose
addition `x + (M-x)` has a number of carries `≡ π (mod 2)` satisfies
`D ≡ s(M) + (g-1)π (mod 2)`, and the set of these values is symmetric and closed under moving
towards `0` within the parity class: so it is `{D : |D| ≤ m, D ≡ s(M)+(g-1)π (2)}` for its
largest element `m` (or empty).
Not covered: the identification of `m` with `ϖ_π(M)` (the maximum of `ϖ(ε)` over valid carry
sequences `ε`), and the first statements of the lemma (validity of carry sequences, the
description of the pairs with a given carry sequence and their number `∏(w_i+1)`). -/
theorem lem_interval_values (g : ℕ) (hg : 2 ≤ g) (M π : ℕ) (hπ : π ≤ 1) :
    (∀ D ∈ carryValues g M π, (D - (sg g M + (g - 1) * π)) % 2 = 0) ∧
    (∀ D ∈ carryValues g M π, ∀ D' : ℤ, |D'| ≤ |D| → (D' - D) % 2 = 0 →
      D' ∈ carryValues g M π) := by
  constructor
  · rintro D ⟨x, hx, h1, rfl⟩
    have hid := sg_add_carries hg M x (M - x) 0 (by omega) (by omega)
    rw [show x + (M - x) + 0 = M by omega, Nat.add_zero] at hid
    obtain ⟨q, hq⟩ : ∃ q, cg g x (M - x) 0 = π + 2 * q :=
      ⟨cg g x (M - x) 0 / 2, by have := Nat.mod_add_div (cg g x (M - x) 0) 2; omega⟩
    have h2 : (g - 1) * cg g x (M - x) 0 = (g - 1) * π + 2 * ((g - 1) * q) := by rw [hq]; ring
    have h3 : ((g : ℤ) - 1) * π = (((g - 1) * π : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub (show 1 ≤ g by omega)]; ring
    rw [h3]
    omega
  · intro D hD D' hD' hpar
    rw [mem_carryValues_iff g hg] at hD ⊢
    have := (cnt_peaked M (fun _ => g - 2) 0 π (by omega)).le_of_abs hD'
      (by omega : (D - D') % 2 = 0)
    omega

/-! ## The Mirror Principle (`cor:e26-mirror`) -/

theorem Ncount_pos_iff (b : ℕ → ℕ) (n : ℕ) (D : ℤ) :
    0 < Ncount b n D ↔ ∃ a ≤ n, (mrSum b a : ℤ) - mrSum b (n - a) = D := by
  unfold Ncount
  rw [Finset.card_pos, Finset.filter_nonempty_iff]
  simp only [Finset.mem_range]
  constructor
  · rintro ⟨a, ha, h⟩; exact ⟨a, by omega, h⟩
  · rintro ⟨a, ha, h⟩; exact ⟨a, by omega, h⟩

/-- **Mirror Principle, first statement, mixed radix** (`cor:e26-mirror`).

Paper: D9 §3, Corollary \ref{cor:e26-mirror} (label cor:e26-mirror).  `n` has a fair split
(`w(a) = w(n-a)`) iff it has a split with `w(a) + w(n-a)` even.  Class (C) only. -/
theorem mirror_mixed (b : ℕ → ℕ) (n : ℕ) :
    (∃ a ≤ n, mrSum b a = mrSum b (n - a)) ↔ (∃ a ≤ n, Even (mrSum b a + mrSum b (n - a))) := by
  constructor
  · rintro ⟨a, ha, h⟩; exact ⟨a, ha, ⟨mrSum b a, by omega⟩⟩
  · rintro ⟨a, ha, ⟨k, hk⟩⟩
    have hpos : 0 < Ncount b n ((mrSum b a : ℤ) - mrSum b (n - a)) :=
      (Ncount_pos_iff b n _).2 ⟨a, ha, rfl⟩
    have hle := (balance_law_mixed b n).le_of_abs (A := 0)
      (B := (mrSum b a : ℤ) - mrSum b (n - a)) (by simp) (by omega)
    obtain ⟨a', ha', h'⟩ := (Ncount_pos_iff b n 0).1 (by omega)
    exact ⟨a', ha', by omega⟩

/-- **Mirror Principle, second statement, mixed radix**: the largest of the `N(n;D)` is
`N(n;0)` or `N(n;1)`. -/
theorem mirror_max_mixed (b : ℕ → ℕ) (n : ℕ) (D : ℤ) :
    Ncount b n D ≤ max (Ncount b n 0) (Ncount b n 1) := by
  have hP := balance_law_mixed b n
  rcases Int.emod_two_eq_zero_or_one D with h | h
  · exact le_max_of_le_left (hP.le_of_abs (by simp) (by omega))
  · refine le_max_of_le_right (hP.le_of_abs ?_ (by omega))
    rw [abs_one]
    have := abs_nonneg D
    rcases abs_choice D with h' | h' <;> omega

/-- Mirror Principle, first statement, base `g`. -/
theorem mirror_base (g : ℕ) (hg : 2 ≤ g) (n : ℕ) :
    (∃ a ≤ n, sg g a = sg g (n - a)) ↔ (∃ a ≤ n, Even (sg g a + sg g (n - a))) := by
  simp only [sg, ← mrSum_const g hg]
  exact mirror_mixed _ n

/-- Mirror Principle, second statement, base `g`. -/
theorem mirror_max_base (g : ℕ) (hg : 2 ≤ g) (n : ℕ) (D : ℤ) :
    NBase g n D ≤ max (NBase g n 0) (NBase g n 1) := by
  rw [NBase_eq g hg]; exact mirror_max_mixed _ n D

theorem sg_mod_two_of_odd {g : ℕ} (hg : 3 ≤ g) (hodd : g % 2 = 1) (a : ℕ) :
    sg g a % 2 = a % 2 := by
  have hm : g % (g - 1) = 1 := by
    rw [Nat.mod_eq_sub_mod (by omega), show g - (g - 1) = 1 by omega]
    exact Nat.mod_eq_of_lt (by omega)
  have h := Nat.modEq_digits_sum (g - 1) g hm a
  have h2 : a ≡ sg g a [MOD 2] := h.of_dvd ⟨(g - 1) / 2, by omega⟩
  exact h2.symm

/-- **Mirror Principle (a)**: for odd `g`, `s(a) - s(n-a) ≡ n (mod 2)` for all `a ≤ n`; so odd `n`
have no fair split, and for even `n` the fair splits are at least as numerous as the splits with
any other given difference.

Paper: D9 §3, Corollary \ref{cor:e26-mirror}(a) (label cor:e26-mirror). -/
theorem mirror_a (g : ℕ) (hg : 3 ≤ g) (hodd : g % 2 = 1) (n : ℕ) :
    (∀ a ≤ n, ((sg g a : ℤ) - sg g (n - a)) % 2 = n % 2) ∧
    (n % 2 = 1 → ¬ ∃ a ≤ n, sg g a = sg g (n - a)) ∧
    (n % 2 = 0 → ∀ D, NBase g n D ≤ NBase g n 0) := by
  have hpar : ∀ a ≤ n, ((sg g a : ℤ) - sg g (n - a)) % 2 = n % 2 := by
    intro a ha
    have h1 := sg_mod_two_of_odd hg hodd a
    have h2 := sg_mod_two_of_odd hg hodd (n - a)
    omega
  refine ⟨hpar, ?_, ?_⟩
  · rintro hn ⟨a, ha, h⟩
    have := hpar a ha
    rw [h] at this
    omega
  · intro hn D
    rcases Int.emod_two_eq_zero_or_one D with hD | hD
    · exact (balance_law_base g (by omega) n).le_of_abs (by simp) (by omega)
    · have : NBase g n D = 0 := by
        by_contra hne
        obtain ⟨a, ha, h⟩ := (Ncount_pos_iff (fun _ => g - 2) n D).1
          (by rw [← NBase_eq g (by omega)]; omega)
        simp only [mrSum_const g (by omega)] at h
        change ((sg g a : ℕ) : ℤ) - (sg g (n - a) : ℕ) = D at h
        have := hpar a ha
        omega
      omega

/-! ## Special numbers, and Mirror Principle (b) / Theorem `thm:closed`(a) -/

/-- `M` is special (`M ≥ 1` case of `def:carry`): `M = (d+1) g^k - 1 = [d (g-1)^k]` with
`1 ≤ d ≤ g-1`, `k ≥ 0`. -/
def IsSpecial (g M : ℕ) : Prop := ∃ d k, 1 ≤ d ∧ d ≤ g - 1 ∧ M = (d + 1) * g ^ k - 1

theorem special_decomp (g d k : ℕ) (hg : 2 ≤ g) :
    (d + 1) * g ^ (k + 1) - 1 = (g - 1) + g * ((d + 1) * g ^ k - 1) := by
  have hP : 1 ≤ (d + 1) * g ^ k := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega)))
  have h1 : (d + 1) * g ^ (k + 1) = g * ((d + 1) * g ^ k) := by ring
  have h2 : g * ((d + 1) * g ^ k - 1) = g * ((d + 1) * g ^ k) - g := Nat.mul_sub_one _ _
  have h3 : g ≤ g * ((d + 1) * g ^ k) := Nat.le_mul_of_pos_right _ hP
  omega

/-- A special `M` admits no carry: every addition `x + (M - x)`, `x ≤ M`, is carry-free
(Lemma `lem:flip`(a)). -/
theorem cg_special {g : ℕ} (hg : 2 ≤ g) {d : ℕ} (_hd1 : 1 ≤ d) (hd : d ≤ g - 1) (k : ℕ) :
    ∀ x ≤ (d + 1) * g ^ k - 1, cg g x ((d + 1) * g ^ k - 1 - x) 0 = 0 := by
  induction k with
  | zero =>
    intro x hx
    simp only [pow_zero, mul_one, Nat.add_sub_cancel] at hx ⊢
    have := cg_step hg (x0 := x) (y0 := d - x) (c := 0) (by omega) (by omega) (Nat.zero_le 1) 0 0
    simp only [mul_zero, add_zero] at this
    rw [this, Nat.div_eq_of_lt (by omega), zero_add]
    exact cg_zero_left g 0
  | succ k ih =>
    intro x hx
    rw [special_decomp g d k hg] at hx ⊢
    set M' := (d + 1) * g ^ k - 1
    obtain ⟨x0, a, hx0, rfl⟩ : ∃ x0 a, x0 < g ∧ x = x0 + g * a :=
      ⟨x % g, x / g, Nat.mod_lt _ (by omega), (Nat.mod_add_div x g).symm⟩
    have ha : a ≤ M' := by
      by_contra h
      have : g * (M' + 1) ≤ g * a := Nat.mul_le_mul_left _ (by omega)
      rw [mul_add] at this; omega
    have hy : g - 1 + g * M' - (x0 + g * a) = (g - 1 - x0) + g * (M' - a) := by
      have : g * M' = g * (M' - a) + g * a := by rw [← mul_add]; congr 1; omega
      omega
    rw [hy, cg_step hg hx0 (by omega) (Nat.zero_le 1), show x0 + (g - 1 - x0) + 0 = g - 1 by omega,
      Nat.div_eq_of_lt (by omega), zero_add]
    exact ih a ha

theorem sg_special {g : ℕ} (hg : 2 ≤ g) {d : ℕ} (_hd1 : 1 ≤ d) (hd : d ≤ g - 1) (k : ℕ) :
    sg g ((d + 1) * g ^ k - 1) = d + k * (g - 1) := by
  induction k with
  | zero => simpa using sg_lt hg (show d < g by omega)
  | succ k ih =>
    rw [special_decomp g d k hg, sg_step hg (by omega), ih]
    ring

/-- A non-special `M ≥ 1` has a split `x + (M - x)` with exactly one carry. -/
theorem exists_one_carry {g : ℕ} (hg : 2 ≤ g) (M : ℕ) :
    1 ≤ M → ¬ IsSpecial g M → ∃ x ≤ M, cg g x (M - x) 0 = 1 := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro hM hns
    have hdiv := Nat.mod_add_div M g
    have hm0 := Nat.mod_lt M (show 0 < g by omega)
    set m0 := M % g
    set M' := M / g
    rcases Nat.eq_zero_or_pos M' with hM' | hM'
    · have hMm : M = m0 := by rw [hM', mul_zero, add_zero] at hdiv; omega
      exact absurd ⟨m0, 0, by omega, by omega, by simp; omega⟩ hns
    by_cases hbase : m0 ≤ g - 2 ∧ 1 ≤ M' % g
    · have hgM : g ≤ g * M' := Nat.le_mul_of_pos_right _ hM'
      refine ⟨g - 1, by omega, ?_⟩
      have hd' := Nat.mod_add_div M' g
      have hm1 := Nat.mod_lt M' (show 0 < g by omega)
      have hy : M - (g - 1) = (m0 + 1) + g * (M' - 1) := by
        have : g * M' = g * (M' - 1) + g := by
          rw [← Nat.mul_succ]; congr 1; omega
        omega
      rw [hy, show g - 1 = (g - 1) + g * 0 by ring, cg_step hg (by omega) (by omega) (Nat.zero_le 1),
        show g - 1 + (m0 + 1) + 0 = (g + m0) by omega]
      rw [show (g + m0) / g = 1 by
        rw [show g + m0 = m0 + g * 1 by ring, Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt (by omega)]]
      have hy' : M' - 1 = (M' % g - 1) + g * (M' / g) := by omega
      have h1 := cg_step hg (x0 := 0) (y0 := M' % g - 1) (c := 1) (by omega) (by omega) le_rfl
        0 (M' / g)
      simp only [mul_zero, add_zero] at h1
      rw [hy', h1, show 0 + (M' % g - 1) + 1 = M' % g by omega, Nat.div_eq_of_lt hm1,
        cg_zero_left]
    · have hns' : ¬ IsSpecial g M' := by
        rintro ⟨d, k, hd1, hd, hk⟩
        by_cases hm0' : m0 = g - 1
        · apply hns
          refine ⟨d, k + 1, hd1, hd, ?_⟩
          rw [special_decomp g d k hg, ← hk]; omega
        · have hmod : M' % g = 0 := by omega
          rcases k with _ | k
          · simp at hk; rw [hk, Nat.mod_eq_of_lt (by omega)] at hmod; omega
          · rw [hk, special_decomp g d k hg, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt (by omega)] at hmod
            omega
      have hlt : M' < M := Nat.div_lt_self (by omega) (by omega)
      obtain ⟨x', hx', hc'⟩ := ih M' hlt hM' hns'
      refine ⟨g * x', ?_, ?_⟩
      · have := Nat.mul_le_mul_left g hx'; omega
      · have hy : M - g * x' = m0 + g * (M' - x') := by
          have : g * M' = g * (M' - x') + g * x' := by rw [← mul_add]; congr 1; omega
          omega
        rw [hy, show g * x' = 0 + g * x' by ring, cg_step hg (by omega) hm0 (Nat.zero_le 1),
          show 0 + m0 + 0 = m0 by ring, Nat.div_eq_of_lt hm0, zero_add, hc']

theorem fair_of_even (g : ℕ) (hg : 2 ≤ g) (n x : ℕ) (hx : x ≤ n)
    (he : (sg g x + sg g (n - x)) % 2 = 0) : ∃ a ≤ n, sg g a = sg g (n - a) :=
  (mirror_base g hg n).2 ⟨x, hx, Nat.even_iff.mpr he⟩

/-- **Mirror Principle (b)** (= Theorem `thm:closed`(a) for even `g`, `M ≥ 1`).

Paper: D9 §3, Corollary \ref{cor:e26-mirror}(b) (label cor:e26-mirror); §2, Theorem
\ref{thm:closed}(a) (label thm:closed).  If `g` is even, `M ≥ 1` has no fair split exactly when
`M = (d+1) g^k - 1` with `1 ≤ d ≤ g-1`, `k ≥ 0`, `d + k` odd.  Proved here directly (carries of
special numbers, a one-carry split for non-special numbers, and the Balance Law). -/
theorem mirror_b (g : ℕ) (hg : 2 ≤ g) (heven : g % 2 = 0) (M : ℕ) (hM : 1 ≤ M) :
    (¬ ∃ a ≤ M, sg g a = sg g (M - a)) ↔
      ∃ d k, 1 ≤ d ∧ d ≤ g - 1 ∧ M = (d + 1) * g ^ k - 1 ∧ (d + k) % 2 = 1 := by
  constructor
  · intro hno
    by_contra hform
    by_cases hsp : IsSpecial g M
    · obtain ⟨d, k, hd1, hd, hk⟩ := hsp
      have hpar : (d + k) % 2 = 0 := by
        by_contra h; exact hform ⟨d, k, hd1, hd, hk, by omega⟩
      apply hno
      apply fair_of_even g hg M 0 (by omega)
      rw [sg_zero, Nat.sub_zero, hk, sg_special hg hd1 hd k]
      have : k * (g - 1) % 2 = k % 2 := by
        rw [Nat.mul_mod, show (g - 1) % 2 = 1 by omega, mul_one, Nat.mod_mod]
      omega
    · obtain ⟨x, hx, h1⟩ := exists_one_carry hg M hM hsp
      have hid := sg_add_carries hg M x (M - x) 0 (by omega) (by omega)
      rw [show x + (M - x) + 0 = M by omega, Nat.add_zero, h1, mul_one] at hid
      rcases Nat.mod_two_eq_zero_or_one (sg g M) with h | h
      · apply hno
        apply fair_of_even g hg M 0 (by omega)
        rw [sg_zero, Nat.sub_zero]; omega
      · apply hno
        apply fair_of_even g hg M x hx
        omega
  · rintro ⟨d, k, hd1, hd, hk, hpar⟩ ⟨a, ha, h⟩
    have hid := sg_add_carries hg M a (M - a) 0 (by omega) (by omega)
    rw [show a + (M - a) + 0 = M by omega, Nat.add_zero] at hid
    rw [hk] at hid ha
    rw [cg_special hg hd1 hd k a ha, sg_special hg hd1 hd k, mul_zero, add_zero] at hid
    rw [← hk] at hid
    have : k * (g - 1) % 2 = k % 2 := by
      rw [Nat.mul_mod, show (g - 1) % 2 = 1 by omega, mul_one, Nat.mod_mod]
    omega

/-- The model `M_0` of `def:data`: `Sol(n) = {(x,y) : x + y = n, s_g(x) = s_g(y)}`. -/
def SolM0 (g n : ℕ) : Set (ℕ × ℕ) := {p | p.1 + p.2 = n ∧ sg g p.1 = sg g p.2}

/-- **Theorem `thm:closed`(a)** (model `M_0`).

Paper: D9 §2, Theorem \ref{thm:closed}(a) (label thm:closed).  If `g` is odd,
`Sol(n) = ∅` exactly for odd `n`.  If `g` is even, `Sol(n) = ∅` exactly for
`n = (d+1) g^k - 1` with `1 ≤ d ≤ g-1`, `k ≥ 0` and `d + k` odd. -/
theorem closed_a (g : ℕ) (hg : 2 ≤ g) (n : ℕ) :
    (g % 2 = 1 → (SolM0 g n = ∅ ↔ n % 2 = 1)) ∧
    (g % 2 = 0 → (SolM0 g n = ∅ ↔
      ∃ d k, 1 ≤ d ∧ d ≤ g - 1 ∧ n = (d + 1) * g ^ k - 1 ∧ (d + k) % 2 = 1)) := by
  have hsol : SolM0 g n = ∅ ↔ ¬ ∃ a ≤ n, sg g a = sg g (n - a) := by
    rw [Set.eq_empty_iff_forall_notMem]
    constructor
    · rintro h ⟨a, ha, he⟩
      exact h (a, n - a) ⟨by simp; omega, he⟩
    · rintro h ⟨x, y⟩ ⟨hxy, he⟩
      exact h ⟨x, by simp at hxy; omega, by simp at hxy he; rw [show n - x = y by omega]; exact he⟩
  rw [hsol]
  constructor
  · intro hodd
    have hg3 : 3 ≤ g := by omega
    constructor
    · intro hno
      by_contra hn
      apply hno
      apply fair_of_even g hg n 0 (by omega)
      rw [sg_zero, Nat.sub_zero, zero_add, sg_mod_two_of_odd hg3 hodd]; omega
    · intro hn
      exact (mirror_a g hg3 hodd n).2.1 hn
  · intro heven
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      constructor
      · intro hno; exact absurd ⟨0, le_refl _, rfl⟩ hno
      · rintro ⟨d, k, hd1, _, hk, _⟩
        have : 2 ≤ (d + 1) * g ^ k :=
          le_trans (by omega) (Nat.le_mul_of_pos_right _ (pow_pos (by omega) k))
        omega
    · exact mirror_b g hg heven n hpos

/-! ## Theorem `thm:criterion` -/

theorem sg_split {g : ℕ} (hg : 2 ≤ g) (r : ℕ) :
    ∀ u x, u < g ^ r → sg g (u + g ^ r * x) = sg g u + sg g x := by
  induction r with
  | zero => intro u x hu; simp at hu; subst hu; simp [sg_zero]
  | succ r ih =>
    intro u x hu
    obtain ⟨u0, u', hu0, rfl⟩ : ∃ u0 u', u0 < g ∧ u = u0 + g * u' :=
      ⟨u % g, u / g, Nat.mod_lt _ (by omega), (Nat.mod_add_div u g).symm⟩
    have hu' : u' < g ^ r := by
      by_contra h
      have : g * g ^ r ≤ g * u' := Nat.mul_le_mul_left _ (by omega)
      rw [pow_succ'] at hu; omega
    rw [show u0 + g * u' + g ^ (r + 1) * x = u0 + g * (u' + g ^ r * x) by ring,
      sg_step hg hu0, ih u' x hu', sg_step hg hu0]
    ring

/-- Admissibility data (`def:data`): `r`, sets `X, Y ⊆ [0, g^r)` (only membership of residues
matters) and a set `R` of residues modulo `g - 1` (taken as integers in `[0, g-1)`). -/
structure AdmData where
  r : ℕ
  X : Set ℕ
  Y : Set ℕ
  R : Set ℤ

/-- `Sol(n)` of `def:data`. -/
def Sol (g : ℕ) (A : AdmData) (n : ℕ) : Set (ℕ × ℕ) :=
  {p | p.1 + p.2 = n ∧ sg g p.1 = sg g p.2 ∧ p.1 % g ^ A.r ∈ A.X ∧ p.2 % g ^ A.r ∈ A.Y ∧
    (sg g p.1 : ℤ) % ((g : ℤ) - 1) ∈ A.R}

theorem T_eq (g : ℕ) (hg : 1 ≤ g) (sx sy sM su sv c π q : ℕ) (hid : sx + sy = sM + (g - 1) * c)
    (hc : c = π + 2 * q) (hs : su + sx = sv + sy) :
    (sM : ℤ) + ((g : ℤ) - 1) * π - ((su : ℤ) - sv) = 2 * ((sx : ℤ) - ((g : ℤ) - 1) * q) := by
  have h1 : (sx : ℤ) + sy = sM + ((g : ℤ) - 1) * c := by
    have := congrArg (fun t : ℕ => (t : ℤ)) hid
    push_cast [Nat.cast_sub hg] at this; exact this
  have h2 : (c : ℤ) = π + 2 * q := by exact_mod_cast hc
  have h3 : (su : ℤ) + sx = sv + sy := by exact_mod_cast hs
  linear_combination -h1 - h3 - ((g : ℤ) - 1) * h2

/-- **Theorem `thm:criterion`** (Criterion), with `ϖ_π(M)` read as the largest `|D|` over the
values `D` of `s(x') - s(M-x')` with carry parity `π` (`carryValues`), i.e. the condition
`|δ| ≤ ϖ_π(h-e)` is written `∃ D ∈ carryValues g (h-e) π, |δ| ≤ |D|`.

Paper: D9 §2, Theorem \ref{thm:criterion} (label thm:criterion).  Write `n = l + g^r h` with
`0 ≤ l < g^r`.  `Sol(n) ≠ ∅` iff there are a low pair `(u,v,e)` (`u ∈ X`, `v ∈ Y`, `u, v < g^r`,
`e ∈ {0,1}`, `e ≤ h`, `u + v = l + e g^r`) and `π ∈ Π(u,v,e)` (`T = s(h-e) + (g-1)π - δ` even and
`s(u) + T/2 mod (g-1) ∈ R`, `δ = s(u) - s(v)`) with `|δ| ≤ ϖ_π(h-e)`.
Fidelity note: the paper defines `ϖ_π(M)` as a maximum over valid carry sequences; that this
equals the largest `|D|` in `carryValues g M π` is the content of `lem:interval`, which is only
partly formalized here (`lem_interval_values` gives the interval shape but not the value of the
endpoint).  So this is the Criterion with `ϖ_π` replaced by its characterization from
`lem:interval`. -/
theorem criterion (g : ℕ) (hg : 2 ≤ g) (A : AdmData) (n : ℕ) :
    (Sol g A n).Nonempty ↔
      ∃ u v e π : ℕ, u ∈ A.X ∧ v ∈ A.Y ∧ u < g ^ A.r ∧ v < g ^ A.r ∧ e ≤ 1 ∧
        e ≤ n / g ^ A.r ∧ u + v = n % g ^ A.r + e * g ^ A.r ∧ π ≤ 1 ∧
        ((sg g (n / g ^ A.r - e) : ℤ) + ((g : ℤ) - 1) * π - ((sg g u : ℤ) - sg g v)) % 2 = 0 ∧
        ((sg g u : ℤ) + ((sg g (n / g ^ A.r - e) : ℤ) + ((g : ℤ) - 1) * π
            - ((sg g u : ℤ) - sg g v)) / 2) % ((g : ℤ) - 1) ∈ A.R ∧
        ∃ D ∈ carryValues g (n / g ^ A.r - e) π, |(sg g u : ℤ) - sg g v| ≤ |D| := by
  have hQpos : 0 < g ^ A.r := pow_pos (by omega) _
  constructor
  · rintro ⟨⟨x, y⟩, hxy, hs, hX, hY, hR⟩
    simp only at hxy hs hX hY hR
    obtain ⟨u, x', hu, rfl⟩ : ∃ u x', u < g ^ A.r ∧ x = u + g ^ A.r * x' :=
      ⟨x % g ^ A.r, x / g ^ A.r, Nat.mod_lt _ hQpos, (Nat.mod_add_div x _).symm⟩
    obtain ⟨v, y', hv, rfl⟩ : ∃ v y', v < g ^ A.r ∧ y = v + g ^ A.r * y' :=
      ⟨y % g ^ A.r, y / g ^ A.r, Nat.mod_lt _ hQpos, (Nat.mod_add_div y _).symm⟩
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu] at hX
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv] at hY
    rw [sg_split hg A.r u x' hu] at hs hR
    rw [sg_split hg A.r v y' hv] at hs
    obtain ⟨w, e, hw, he, hwe⟩ : ∃ w e, w < g ^ A.r ∧ e ≤ 1 ∧ u + v = w + g ^ A.r * e := by
      refine ⟨(u + v) % g ^ A.r, (u + v) / g ^ A.r, Nat.mod_lt _ hQpos, ?_,
        (Nat.mod_add_div _ _).symm⟩
      apply Nat.le_of_lt_succ; rw [Nat.div_lt_iff_lt_mul hQpos]; omega
    subst hxy
    have hnform : u + g ^ A.r * x' + (v + g ^ A.r * y') = w + g ^ A.r * (e + (x' + y')) := by
      rw [mul_add, mul_add]; omega
    rw [hnform, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw, Nat.add_mul_div_left _ _ hQpos,
      Nat.div_eq_of_lt hw, zero_add]
    set c' := cg g x' y' 0
    have hid := sg_add_carries hg (x' + y') x' y' 0 rfl (by omega)
    rw [Nat.add_zero, Nat.add_zero] at hid
    obtain ⟨q, hq⟩ : ∃ q, c' = c' % 2 + 2 * q :=
      ⟨c' / 2, by have := Nat.mod_add_div c' 2; omega⟩
    have hT := T_eq g (by omega) _ _ _ _ _ _ _ _ hid hq (show sg g u + sg g x' = sg g v + sg g y'
      by omega)
    refine ⟨u, v, e, c' % 2, hX, hY, hu, hv, he, by omega, by rw [hwe]; ring, by omega, ?_, ?_, ?_⟩
    all_goals rw [show e + (x' + y') - e = x' + y' by omega]
    · rw [hT]; simp
    · rw [hT, Int.mul_ediv_cancel_left _ (by norm_num)]
      have : (sg g u : ℤ) + ((sg g x' : ℤ) - ((g : ℤ) - 1) * q)
          = ((sg g u + sg g x' : ℕ) : ℤ) + ((g : ℤ) - 1) * (-(q : ℤ)) := by push_cast; ring
      rw [this, Int.add_mul_emod_self_left]
      exact hR
    · refine ⟨(sg g x' : ℤ) - sg g y', ⟨x', by omega, ?_, ?_⟩, ?_⟩
      · rw [show x' + y' - x' = y' by omega, Nat.mod_mod]
      · rw [show x' + y' - x' = y' by omega]
      · rw [show (sg g x' : ℤ) - sg g y' = -((sg g u : ℤ) - sg g v) by omega, abs_neg]
  · rintro ⟨u, v, e, π, hX, hY, hu, hv, he1, he2, huv, hπ, hT, hR, D, hD, habs⟩
    have hn := Nat.mod_add_div n (g ^ A.r)
    set M := n / g ^ A.r - e
    have hparD := (lem_interval_values g hg M π hπ).1 D hD
    have h3 : ((g : ℤ) - 1) * (π : ℤ) = (((g - 1) * π : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub (show 1 ≤ g by omega)]; ring
    have hmem := (lem_interval_values g hg M π hπ).2 D hD (-((sg g u : ℤ) - sg g v))
      (by rw [abs_neg]; exact habs) (by rw [h3] at hT hparD; omega)
    obtain ⟨x', hx', hc, hd⟩ := hmem
    refine ⟨(u + g ^ A.r * x', v + g ^ A.r * (M - x')), ?_, ?_, ?_, ?_, ?_⟩
    · show u + g ^ A.r * x' + (v + g ^ A.r * (M - x')) = n
      have h1 : g ^ A.r * x' + g ^ A.r * (M - x') = g ^ A.r * M := by
        rw [← mul_add]; congr 1; omega
      have h2 : g ^ A.r * M + e * g ^ A.r = g ^ A.r * (n / g ^ A.r) := by
        rw [mul_comm e, ← mul_add]; congr 1; omega
      omega
    · show sg g (u + g ^ A.r * x') = sg g (v + g ^ A.r * (M - x'))
      rw [sg_split hg A.r u x' hu, sg_split hg A.r v (M - x') hv]; omega
    · show (u + g ^ A.r * x') % g ^ A.r ∈ A.X
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]; exact hX
    · show (v + g ^ A.r * (M - x')) % g ^ A.r ∈ A.Y
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]; exact hY
    · show (sg g (u + g ^ A.r * x') : ℤ) % ((g : ℤ) - 1) ∈ A.R
      rw [sg_split hg A.r u x' hu]
      have hid := sg_add_carries hg M x' (M - x') 0 (by omega) (by omega)
      rw [Nat.add_zero, Nat.add_zero, show x' + (M - x') = M by omega] at hid
      set c' := cg g x' (M - x') 0
      obtain ⟨q, hq⟩ : ∃ q, c' = π + 2 * q :=
        ⟨c' / 2, by have := Nat.mod_add_div c' 2; omega⟩
      have hT' := T_eq g (by omega) _ _ _ _ _ _ _ _ hid hq
        (show sg g u + sg g x' = sg g v + sg g (M - x') by omega)
      rw [hT', Int.mul_ediv_cancel_left _ (by norm_num)] at hR
      have : (sg g u : ℤ) + ((sg g x' : ℤ) - ((g : ℤ) - 1) * q)
          = ((sg g u + sg g x' : ℕ) : ℤ) + ((g : ℤ) - 1) * (-(q : ℤ)) := by push_cast; ring
      rw [this, Int.add_mul_emod_self_left] at hR
      exact hR

/-! ## Corollary `cor:threeshapes` -/

/-- Local admissibility (`thm:structure`): residues `a, b` modulo `g^r (g-1)` with
`a + b ≡ n`, `a mod g^r ∈ X`, `b mod g^r ∈ Y`, `a ≡ b (mod g-1)`, `a mod (g-1) ∈ R`. -/
def LocAdm (g : ℕ) (A : AdmData) (n : ℕ) : Prop :=
  ∃ a b : ℕ, (a + b) % (g ^ A.r * (g - 1)) = n % (g ^ A.r * (g - 1)) ∧ a % g ^ A.r ∈ A.X ∧
    b % g ^ A.r ∈ A.Y ∧ a % (g - 1) = b % (g - 1) ∧ ((a : ℤ) % ((g : ℤ) - 1)) ∈ A.R

theorem sg_modEq (g : ℕ) (hg : 2 ≤ g) (x : ℕ) : x % (g - 1) = sg g x % (g - 1) := by
  rcases Nat.lt_or_ge g 3 with h | h
  · have : g - 1 = 1 := by omega
    rw [this, Nat.mod_one, Nat.mod_one]
  · have hm : g % (g - 1) = 1 := by
      rw [Nat.mod_eq_sub_mod (by omega), show g - (g - 1) = 1 by omega]
      exact Nat.mod_eq_of_lt (by omega)
    exact Nat.modEq_digits_sum (g - 1) g hm x

/-- **Corollary `cor:threeshapes`(i), (ii).**

Paper: D9 §2, Corollary \ref{cor:threeshapes} (label cor:threeshapes).  (i) If `n` is not
locally admissible then `Sol(n) = ∅`.  (ii) If `g` is odd, no odd `n` is locally admissible, so
`Sol(n) = ∅` for every odd `n`.  Part (iii) is not formalized. -/
theorem threeshapes_i_ii (g : ℕ) (hg : 2 ≤ g) (A : AdmData) (n : ℕ) :
    ((Sol g A n).Nonempty → LocAdm g A n) ∧
    (g % 2 = 1 → n % 2 = 1 → ¬ LocAdm g A n) ∧
    (g % 2 = 1 → n % 2 = 1 → Sol g A n = ∅) := by
  have hi : (Sol g A n).Nonempty → LocAdm g A n := by
    rintro ⟨⟨x, y⟩, hxy, hs, hX, hY, hR⟩
    simp only at hxy hs hX hY hR
    refine ⟨x, y, by rw [hxy], hX, hY, ?_, ?_⟩
    · rw [sg_modEq g hg x, sg_modEq g hg y, hs]
    · have h1 := sg_modEq g hg x
      have : ((x : ℤ) % ((g : ℤ) - 1)) = ((sg g x : ℤ) % ((g : ℤ) - 1)) := by
        have h2 : ((g : ℤ) - 1) = ((g - 1 : ℕ) : ℤ) := by
          push_cast [Nat.cast_sub (show 1 ≤ g by omega)]; ring
        rw [h2]; exact_mod_cast congrArg (fun t : ℕ => (t : ℤ)) h1
      rw [this]; exact hR
  have hii : g % 2 = 1 → n % 2 = 1 → ¬ LocAdm g A n := by
    rintro hg2 hn ⟨a, b, hab, -, -, hmod, -⟩
    have h2 : 2 ∣ g ^ A.r * (g - 1) := Dvd.dvd.mul_left ⟨(g - 1) / 2, by omega⟩ _
    have hab2 : (a + b) % 2 = n % 2 := by
      have := congrArg (· % 2) hab
      simp only [Nat.mod_mod_of_dvd _ h2] at this
      exact this
    have hgm : 2 ∣ g - 1 := ⟨(g - 1) / 2, by omega⟩
    have : a % 2 = b % 2 := by
      have := congrArg (· % 2) hmod
      simp only [Nat.mod_mod_of_dvd _ hgm] at this
      exact this
    omega
  refine ⟨hi, hii, fun hg2 hn => ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  intro p hp
  exact hii hg2 hn (hi ⟨p, hp⟩)

end D9

end DigitSums

#print axioms DigitSums.D9.peaked_sum
#print axioms DigitSums.D9.Peaked.betaConv
#print axioms DigitSums.D9.peaked_betaConv_list
#print axioms DigitSums.D9.balance_law_mixed
#print axioms DigitSums.D9.balance_law_base
#print axioms DigitSums.D9.lem_interval_values
#print axioms DigitSums.D9.mirror_mixed
#print axioms DigitSums.D9.mirror_max_mixed
#print axioms DigitSums.D9.mirror_base
#print axioms DigitSums.D9.mirror_max_base
#print axioms DigitSums.D9.mirror_a
#print axioms DigitSums.D9.mirror_b
#print axioms DigitSums.D9.closed_a
#print axioms DigitSums.D9.criterion
#print axioms DigitSums.D9.threeshapes_i_ii
