import DigitSums.H1.D1220.B3PCFStruct

/-!
# D1220 / (b3): PCF-1', run factors with bounded slope

`e(u x_R / r0) = e(u' m/(r0 b^i)) · e(-(u'/r0) fract(m/b^i)) · e(-(u b^(j-i)) s/r0)`,
`u' = u mod r0`, `s = ⌊m/b^j⌋ mod r0`.  Sawtooth slope `|u'/r0| < 1`, step factor with `r0` pieces.
-/

namespace D1220.B3

open SpecB1B5
open scoped BigOperators Classical
open Finset

inductive Prof2
  | digit (c : ℕ)
  | saw (w : ℝ)
  | stp (v : ℤ)

noncomputable def facFn2 (b r0 : ℕ) : Prof2 → ℝ → ℂ
  | .digit c, y => facFn b r0 (.digit c) y
  | .saw w, y => facFn b r0 (.saw w) y
  | .stp v, y => ep (-(v : ℝ) * ((⌊(r0 : ℝ) * Int.fract y⌋₊ : ℕ) : ℝ) / r0)

theorem facFn2_norm_le (b r0 : ℕ) (P : Prof2) (y : ℝ) : ‖facFn2 b r0 P y‖ ≤ 1 := by
  cases P with
  | digit c => exact facFn_norm_le b r0 (.digit c) y
  | saw w => exact facFn_norm_le b r0 (.saw w) y
  | stp v => simp only [facFn2]; rw [norm_ep]

theorem facFn2_periodic (b r0 : ℕ) (P : Prof2) (y : ℝ) : facFn2 b r0 P (y + 1) = facFn2 b r0 P y := by
  cases P with
  | digit c => exact facFn_periodic b r0 (.digit c) y
  | saw w => exact facFn_periodic b r0 (.saw w) y
  | stp v => simp only [facFn2, Int.fract_add_one]

theorem facFn2_stp (b r0 j m : ℕ) (v : ℤ) (hb : 0 < b) (hr : 1 ≤ r0) :
    facFn2 b r0 (.stp v) ((m : ℝ) / ((r0 : ℝ) * (b : ℝ) ^ j)) =
      ep (-(v : ℝ) * (((m / b ^ j) % r0 : ℕ) : ℝ) / r0) := by
  simp only [facFn2]
  congr 3
  have hf := Int.fract_div_natCast_eq_div_natCast_mod (k := ℝ) (m := m) (n := b ^ j * r0)
  have e1 : (r0 : ℝ) * Int.fract ((m : ℝ) / ((r0 : ℝ) * (b : ℝ) ^ j)) =
      (((m % (b ^ j * r0) : ℕ)) : ℝ) / ((b ^ j : ℕ) : ℝ) := by
    have : (m : ℝ) / ((r0 : ℝ) * (b : ℝ) ^ j) = (m : ℝ) / ((b ^ j * r0 : ℕ) : ℝ) := by
      push_cast; ring_nf
    rw [this, hf]
    have : (r0 : ℝ) ≠ 0 := by positivity
    have : (b : ℝ) ^ j ≠ 0 := by positivity
    push_cast; field_simp
  rw [e1, Nat.floor_div_eq_div, Nat.mod_mul_right_div_self]

/-- run factors with bounded slope -/
noncomputable def runFacs2 (b r0 : ℕ) (x : ℕ × ℕ × ℤ) : List (Prof2 × ℕ) :=
  [(.saw (-((x.2.2 % (r0 : ℤ) : ℤ) : ℝ) / r0), x.1), (.stp (x.2.2 * (b : ℤ) ^ (x.2.1 - x.1)), x.2.1)]

theorem run_prod2 (b r0 m : ℕ) (hb : 0 < b) (hr : 1 ≤ r0) (x : ℕ × ℕ × ℤ) (hx : x.1 ≤ x.2.1) :
    ep ((((x.2.2 % (r0 : ℤ) : ℤ) : ℝ) / ((r0 : ℝ) * (b : ℝ) ^ x.1)) * m) *
      ((runFacs2 b r0 x).map fun p => facFn2 b r0 p.1 ((m : ℝ) / ((r0 : ℝ) * (b : ℝ) ^ p.2))).prod =
      ePhase ((x.2.2 : ℝ) * (runVal b x.1 x.2.1 m : ℝ) / (r0 : ℝ)) := by
  obtain ⟨i, j, u⟩ := x
  simp only at hx ⊢
  simp only [runFacs2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have hr0 : (r0 : ℝ) ≠ 0 := by positivity
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  rw [facFn2_stp b r0 j m _ hb hr]
  show _ * (facFn b r0 (.saw _) _ * _) = ep _
  rw [facFn_saw b r0 i m _ hr]
  -- integer facts
  set u' : ℤ := u % (r0 : ℤ) with hu'
  set k : ℤ := u / (r0 : ℤ) with hk
  have hu : (u : ℝ) = (u' : ℝ) + r0 * k := by
    have := Int.mul_ediv_add_emod u (r0 : ℤ)
    have h2 : (((r0 : ℤ) * (u / (r0 : ℤ)) + u % (r0 : ℤ) : ℤ) : ℝ) = (u : ℝ) := by exact_mod_cast this
    push_cast at h2; linarith
  set A : ℕ := m / b ^ i with hA
  set Bj : ℕ := m / b ^ j with hBj
  set s : ℕ := Bj % r0 with hs
  set q : ℕ := Bj / r0 with hq
  have hBjq : (Bj : ℝ) = s + r0 * q := by exact_mod_cast (Nat.mod_add_div Bj r0).symm
  have hjd : j = i + (j - i) := by omega
  have hdiv : Bj = A / b ^ (j - i) := by
    rw [hBj, hA, Nat.div_div_eq_div_mul, ← pow_add]; congr 2
  have hRv : (runVal b i j m : ℝ) = (A : ℝ) - (b : ℝ) ^ (j - i) * (Bj : ℝ) := by
    have h1 : runVal b i j m + b ^ (j - i) * Bj = A := by
      unfold runVal; rw [hdiv]; exact Nat.mod_add_div A (b ^ (j - i))
    have h2 : ((runVal b i j m + b ^ (j - i) * Bj : ℕ) : ℝ) = (A : ℝ) := by exact_mod_cast h1
    push_cast at h2; linarith
  have hfr : Int.fract ((m : ℝ) / (b : ℝ) ^ i) = (m : ℝ) / (b : ℝ) ^ i - A := by
    have hf := Int.fract_div_natCast_eq_div_natCast_mod (k := ℝ) (m := m) (n := b ^ i)
    push_cast at hf
    rw [hf]
    have h3 : (m : ℝ) = (b : ℝ) ^ i * A + ((m % b ^ i : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod m (b ^ i)).symm
    have : (b : ℝ) ^ i ≠ 0 := by positivity
    field_simp; linarith
  have key : (u : ℝ) * (runVal b i j m : ℝ) / r0 =
      ((u' : ℝ) / ((r0 : ℝ) * (b : ℝ) ^ i) * m + -(u' : ℝ) / r0 * Int.fract ((m : ℝ) / (b : ℝ) ^ i)
        + (-((u * (b : ℤ) ^ (j - i) : ℤ) : ℝ) * (s : ℝ) / r0)) +
      ((k * A - u * (b : ℤ) ^ (j - i) * q : ℤ) : ℝ) := by
    rw [hRv, hfr, hBjq]
    have : (b : ℝ) ^ i ≠ 0 := by positivity
    push_cast
    rw [hu]
    field_simp
    ring
  show _ = ep ((u : ℝ) * (runVal b i j m : ℝ) / r0)
  rw [key, ep_add, ep_int, mul_one, ep_add, ep_add, mul_assoc]

/-- phase of the runs: `θ0 = Σ_t (u_t mod r0)/(r0 b^{i_t})`. -/
noncomputable def theta0 (b r0 : ℕ) (rs : List (ℕ × ℕ × ℤ)) : ℝ :=
  (rs.map fun x => ((x.2.2 % (r0 : ℤ) : ℤ) : ℝ) / ((r0 : ℝ) * (b : ℝ) ^ x.1)).sum

theorem runs_prod2 (b r0 m : ℕ) (hb : 0 < b) (hr : 1 ≤ r0) :
    ∀ rs : List (ℕ × ℕ × ℤ), (∀ x ∈ rs, x.1 ≤ x.2.1) →
    ep (theta0 b r0 rs * m) *
      ((rs.flatMap (runFacs2 b r0)).map fun p => facFn2 b r0 p.1 ((m : ℝ) / ((r0 : ℝ) * (b : ℝ) ^ p.2))).prod =
      (rs.map fun x => ePhase ((x.2.2 : ℝ) * (runVal b x.1 x.2.1 m : ℝ) / (r0 : ℝ))).prod := by
  intro rs
  induction rs with
  | nil => intro _; simp [theta0, ep]
  | cons x rs ih =>
    intro h
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := run_prod2 b r0 m hb hr x (h x List.mem_cons_self)
    rw [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons, List.prod_cons,
      ← hx, ← ih']
    unfold theta0
    rw [List.map_cons, List.sum_cons, add_mul, ep_add]
    unfold theta0 at *
    ring

/-- **PCF-1'.** On the cell, `f.eval = e(θ0 m) · ∏ g_ρ(m/(r0 b^{j_ρ}))`, `g_ρ` 1-periodic,
`|g_ρ| ≤ 1`, `l ≤ j_ρ ≤ n-l`, at most `#pres + 2 #runs` factors, sawtooth slopes `|w| ≤ 1`. -/
theorem eval_struct2 (b n l : ℕ) (hb : 0 < b) (f : TwCyl) (hr : 1 ≤ f.r0)
    (hpres : ∀ i ∈ f.pres, l ≤ i ∧ i < n - l)
    (hruns : ∀ x ∈ f.runs, l ≤ x.1 ∧ x.1 < x.2.1 ∧ x.2.1 ≤ n - l) :
    ∃ fs : List (Prof2 × ℕ), (∀ p ∈ fs, l ≤ p.2 ∧ p.2 ≤ n - l) ∧
      fs.length ≤ f.pres.card + 2 * f.runs.length ∧
      (∀ p ∈ fs, ∀ w, p.1 = .saw w → |w| ≤ 1) ∧
      (∀ p ∈ fs, ∀ c, p.1 = .digit c → l + 1 ≤ p.2) ∧
      ∀ m : ℕ, m / b ^ (n - l) = f.top → m % b ^ l = f.rz →
        f.eval b n l m = ep (theta0 b f.r0 f.runs * m) *
          (fs.map fun p => facFn2 b f.r0 p.1 ((m : ℝ) / ((f.r0 : ℝ) * (b : ℝ) ^ p.2))).prod := by
  have hr0 : (0 : ℝ) < f.r0 := by exact_mod_cast hr
  refine ⟨(f.pres.toList.map fun i => (Prof2.digit (f.pval i), i + 1)) ++
      f.runs.flatMap (runFacs2 b f.r0), ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      have := hpres i (Finset.mem_toList.mp hi)
      constructor <;> simp <;> omega
    · obtain ⟨x, hx, hpx⟩ := List.mem_flatMap.mp h
      have := hruns x hx
      simp only [runFacs2, List.mem_cons, List.not_mem_nil, or_false] at hpx
      rcases hpx with rfl | rfl
      · simp only; omega
      · simp only; omega
  · rw [List.length_append, List.length_map, Finset.length_toList]
    have : ∀ rs : List (ℕ × ℕ × ℤ), (rs.flatMap (runFacs2 b f.r0)).length = 2 * rs.length := by
      intro rs
      induction rs with
      | nil => simp
      | cons x xs ih => rw [List.flatMap_cons, List.length_append, ih]; simp [runFacs2]; omega
    rw [this]
  · intro p hp w hw
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      simp at hw
    · obtain ⟨x, hx, hpx⟩ := List.mem_flatMap.mp h
      simp only [runFacs2, List.mem_cons, List.not_mem_nil, or_false] at hpx
      rcases hpx with rfl | rfl
      · simp only [Prof2.saw.injEq] at hw
        subst hw
        have h0 : (0 : ℤ) ≤ x.2.2 % (f.r0 : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hr0.ne')
        have h1 : x.2.2 % (f.r0 : ℤ) < f.r0 := Int.emod_lt_of_pos _ (by exact_mod_cast hr)
        have h0' : (0 : ℝ) ≤ ((x.2.2 % (f.r0 : ℤ) : ℤ) : ℝ) := by exact_mod_cast h0
        have h1' : ((x.2.2 % (f.r0 : ℤ) : ℤ) : ℝ) < f.r0 := by exact_mod_cast h1
        rw [abs_div, abs_neg, abs_of_nonneg h0', abs_of_pos hr0, div_le_one hr0]
        exact h1'.le
      · simp at hw
  · intro p hp c hc
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      have := hpres i (Finset.mem_toList.mp hi)
      simp only
      omega
    · obtain ⟨x, hx, hpx⟩ := List.mem_flatMap.mp h
      simp only [runFacs2, List.mem_cons, List.not_mem_nil, or_false] at hpx
      rcases hpx with rfl | rfl <;> simp at hc
  · intro m h1 h2
    rw [List.map_append, List.prod_append, ← mul_assoc, mul_comm (ep _), mul_assoc,
      runs_prod2 b f.r0 m hb hr f.runs (fun x hx => (hruns x hx).2.1.le)]
    have hd : ((f.pres.toList.map fun i => (Prof2.digit (f.pval i), i + 1)).map
        fun p => facFn2 b f.r0 p.1 ((m : ℝ) / ((f.r0 : ℝ) * (b : ℝ) ^ p.2))).prod =
        if ∀ i ∈ f.pres, digitBase b i m = f.pval i then 1 else 0 := by
      rw [List.map_map]
      have : ((fun p : Prof2 × ℕ => facFn2 b f.r0 p.1 ((m : ℝ) / ((f.r0 : ℝ) * (b : ℝ) ^ p.2))) ∘
          fun i => (Prof2.digit (f.pval i), i + 1)) =
          fun i => if digitBase b i m = f.pval i then (1 : ℂ) else 0 := by
        funext i
        simp only [Function.comp, facFn2]
        rw [facFn_digit b f.r0 i m _ hr, digit_ind b i m _ hb]
      rw [this, Finset.prod_map_toList, Finset.prod_boole]
    rw [hd]
    unfold TwCyl.eval
    by_cases hc : ∀ i ∈ f.pres, digitBase b i m = f.pval i
    · rw [if_pos ⟨h1, h2, hc⟩, if_pos hc, one_mul]
    · rw [if_neg (fun h => hc h.2.2), if_neg hc, zero_mul]

end D1220.B3
