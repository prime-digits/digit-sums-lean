import DigitSums.H1.D1220.B3PerCyl
import DigitSums.H1.D1220.B3PCFProd

/-!
# D1220 / (b3): PCF-1, structure of `TwCyl.eval` as a product of 1-periodic factors

On the cell `z` (`m / b^(n-l) = top`, `m % b^l = rz`), `f.eval b n l m` is a product of
factors `g(m / (r0 b^j))`, `g` 1-periodic of the form `φ(fract(r0 y))`:
a digit indicator (`φ = 1_{[c/b,(c+1)/b)}`, `j = i+1`) or a sawtooth phase (`φ(t) = e(w t)`).
Each run `[i,j)` with twist `u` gives two sawtooth factors:
`e(u x_R / r0) = e(-(u/r0) fract(m/b^i)) · e((u b^(j-i)/r0) fract(m/b^j))`.
-/

namespace D1220.B3

open SpecB1B5
open scoped BigOperators Classical
open Finset

/-- profile of a periodic factor: function of `t = fract(r0 y) ∈ [0,1)`. -/
inductive Prof
  | digit (c : ℕ)
  | saw (w : ℝ)

/-- value of the profile at `t`. -/
noncomputable def Prof.val (b : ℕ) : Prof → ℝ → ℂ
  | .digit c, t => if (c : ℝ) / b ≤ t ∧ t < ((c : ℝ) + 1) / b then 1 else 0
  | .saw w, t => ep (w * t)

/-- the 1-periodic factor `y ↦ φ(fract(r0 y))`. -/
noncomputable def facFn (b r0 : ℕ) (P : Prof) (y : ℝ) : ℂ := P.val b (Int.fract ((r0 : ℝ) * y))

theorem Prof.val_norm_le (b : ℕ) (P : Prof) (t : ℝ) : ‖P.val b t‖ ≤ 1 := by
  cases P with
  | digit c => simp only [Prof.val]; split_ifs <;> simp
  | saw w => simp only [Prof.val]; rw [norm_ep]

theorem facFn_norm_le (b r0 : ℕ) (P : Prof) (y : ℝ) : ‖facFn b r0 P y‖ ≤ 1 :=
  Prof.val_norm_le b P _

/-- 1-periodicity of the factor. -/
theorem facFn_periodic (b r0 : ℕ) (P : Prof) (y : ℝ) : facFn b r0 P (y + 1) = facFn b r0 P y := by
  unfold facFn
  rw [mul_add, mul_one, show ((r0 : ℝ) * y + r0) = (r0 * y) + ((r0 : ℕ) : ℝ) by ring,
    Int.fract_add_natCast]

/-- digit indicator as a profile of `fract(m / b^(i+1))`. -/
theorem digit_ind (b i m c : ℕ) (hb : 0 < b) :
    (if digitBase b i m = c then (1 : ℂ) else 0) =
      Prof.val b (.digit c) (Int.fract ((m : ℝ) / (b : ℝ) ^ (i + 1))) := by
  have hf : Int.fract ((m : ℝ) / (b : ℝ) ^ (i + 1)) = ((m % b ^ (i + 1) : ℕ) : ℝ) / (b : ℝ) ^ (i + 1) := by
    have := Int.fract_div_natCast_eq_div_natCast_mod (k := ℝ) (m := m) (n := b ^ (i + 1))
    push_cast at this
    exact this
  rw [hf]
  set s := m % b ^ (i + 1) with hs
  have hB : 0 < b ^ i := pow_pos hb i
  have hd : digitBase b i m = s / b ^ i := by
    unfold digitBase
    rw [hs, pow_succ, Nat.mod_mul_right_div_self]
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hBR : (0 : ℝ) < (b : ℝ) ^ i := by positivity
  simp only [Prof.val]
  have key : digitBase b i m = c ↔
      ((c : ℝ) / b ≤ (s : ℝ) / (b : ℝ) ^ (i + 1) ∧ (s : ℝ) / (b : ℝ) ^ (i + 1) < ((c : ℝ) + 1) / b) := by
    rw [hd, pow_succ, div_le_div_iff₀ hbR (by positivity), div_lt_div_iff₀ (by positivity) hbR]
    have e1 : s / b ^ i = c ↔ c * b ^ i ≤ s ∧ s < (c + 1) * b ^ i := by
      rw [← Nat.le_div_iff_mul_le hB, ← Nat.div_lt_iff_lt_mul hB]; omega
    rw [e1]
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · have : ((c * b ^ i : ℕ) : ℝ) ≤ s := by exact_mod_cast h1
        push_cast at this; nlinarith
      · have : ((s : ℕ) : ℝ) < (((c + 1) * b ^ i : ℕ) : ℝ) := by exact_mod_cast h2
        push_cast at this; nlinarith
    · rintro ⟨h1, h2⟩
      constructor
      · have : (c : ℝ) * (b : ℝ) ^ i ≤ s := by nlinarith
        exact_mod_cast this
      · have : (s : ℝ) < ((c : ℝ) + 1) * (b : ℝ) ^ i := by nlinarith
        exact_mod_cast this
  by_cases h : digitBase b i m = c
  · rw [if_pos h, if_pos (key.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (key.mpr h'))]

/-- the digit-run identity: `x_R = b^(j-i) fract(m/b^j) - fract(m/b^i)`. -/
theorem runVal_eq (b i j m : ℕ) (hb : 0 < b) (hij : i ≤ j) :
    (runVal b i j m : ℝ) =
      (b : ℝ) ^ (j - i) * Int.fract ((m : ℝ) / (b : ℝ) ^ j) - Int.fract ((m : ℝ) / (b : ℝ) ^ i) := by
  have hf : ∀ k : ℕ, Int.fract ((m : ℝ) / (b : ℝ) ^ k) = ((m % b ^ k : ℕ) : ℝ) / (b : ℝ) ^ k := by
    intro k
    have := Int.fract_div_natCast_eq_div_natCast_mod (k := ℝ) (m := m) (n := b ^ k)
    push_cast at this
    exact this
  rw [hf, hf]
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hj : j = i + (j - i) := by omega
  have hmod : m % b ^ j = m % b ^ i + b ^ i * ((m / b ^ i) % b ^ (j - i)) := by
    conv_lhs => rw [hj, pow_add]
    exact Nat.mod_mul
  have hmodR : ((m % b ^ j : ℕ) : ℝ) = ((m % b ^ i : ℕ) : ℝ) + (b : ℝ) ^ i * (runVal b i j m : ℝ) := by
    unfold runVal
    exact_mod_cast hmod
  rw [hmodR]
  have hpj : (b : ℝ) ^ j = (b : ℝ) ^ i * (b : ℝ) ^ (j - i) := by rw [← pow_add]; congr 1
  rw [hpj]
  have : (0 : ℝ) < (b : ℝ) ^ i := by positivity
  have : (0 : ℝ) < (b : ℝ) ^ (j - i) := by positivity
  field_simp
  ring

theorem facFn_digit (b r0 i m c : ℕ) (hr : 1 ≤ r0) :
    facFn b r0 (.digit c) ((m : ℝ) / ((r0 : ℝ) * (b : ℝ) ^ (i + 1))) =
      Prof.val b (.digit c) (Int.fract ((m : ℝ) / (b : ℝ) ^ (i + 1))) := by
  have : (r0 : ℝ) ≠ 0 := by positivity
  unfold facFn
  congr 2
  field_simp

theorem facFn_saw (b r0 j m : ℕ) (w : ℝ) (hr : 1 ≤ r0) :
    facFn b r0 (.saw w) ((m : ℝ) / ((r0 : ℝ) * (b : ℝ) ^ j)) =
      ep (w * Int.fract ((m : ℝ) / (b : ℝ) ^ j)) := by
  have : (r0 : ℝ) ≠ 0 := by positivity
  unfold facFn
  simp only [Prof.val]
  congr 3
  field_simp

/-- the run factors of one run. -/
noncomputable def runFacs (b r0 : ℕ) (x : ℕ × ℕ × ℤ) : List (Prof × ℕ) :=
  [(.saw (-(x.2.2 : ℝ) / r0), x.1), (.saw ((x.2.2 : ℝ) * (b : ℝ) ^ (x.2.1 - x.1) / r0), x.2.1)]

theorem run_prod (b r0 m : ℕ) (hb : 0 < b) (hr : 1 ≤ r0) (x : ℕ × ℕ × ℤ) (hx : x.1 ≤ x.2.1) :
    ((runFacs b r0 x).map fun p => facFn b r0 p.1 ((m : ℝ) / ((r0 : ℝ) * (b : ℝ) ^ p.2))).prod =
      ePhase ((x.2.2 : ℝ) * (runVal b x.1 x.2.1 m : ℝ) / (r0 : ℝ)) := by
  have hr0 : (r0 : ℝ) ≠ 0 := by positivity
  simp only [runFacs, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [facFn_saw b r0 _ m _ hr, facFn_saw b r0 _ m _ hr, ← ep_add, runVal_eq b _ _ m hb hx]
  show ep _ = ep _
  congr 1
  field_simp
  ring

theorem runs_prod (b r0 m : ℕ) (hb : 0 < b) (hr : 1 ≤ r0) :
    ∀ rs : List (ℕ × ℕ × ℤ), (∀ x ∈ rs, x.1 ≤ x.2.1) →
    ((rs.flatMap (runFacs b r0)).map fun p => facFn b r0 p.1 ((m : ℝ) / ((r0 : ℝ) * (b : ℝ) ^ p.2))).prod =
      (rs.map fun x => ePhase ((x.2.2 : ℝ) * (runVal b x.1 x.2.1 m : ℝ) / (r0 : ℝ))).prod := by
  intro rs
  induction rs with
  | nil => intro _; simp
  | cons x rs ih =>
    intro h
    rw [List.flatMap_cons, List.map_append, List.prod_append, ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),
      run_prod b r0 m hb hr x (h x (List.mem_cons_self)), List.map_cons, List.prod_cons]

/-- **PCF-1.** On the cell `z`, `f.eval` is a product of `1`-periodic factors
`g(m/(r0 b^j))`, `l ≤ j ≤ n-l`, at most `#pres + 2 #runs` of them, `|g| ≤ 1`. -/
theorem eval_struct (b n l : ℕ) (hb : 0 < b) (f : TwCyl) (hr : 1 ≤ f.r0)
    (hpres : ∀ i ∈ f.pres, l ≤ i ∧ i < n - l)
    (hruns : ∀ x ∈ f.runs, l ≤ x.1 ∧ x.1 < x.2.1 ∧ x.2.1 ≤ n - l) :
    ∃ fs : List (Prof × ℕ), (∀ p ∈ fs, l ≤ p.2 ∧ p.2 ≤ n - l) ∧
      fs.length ≤ f.pres.card + 2 * f.runs.length ∧
      ∀ m : ℕ, m / b ^ (n - l) = f.top → m % b ^ l = f.rz →
        f.eval b n l m =
          (fs.map fun p => facFn b f.r0 p.1 ((m : ℝ) / ((f.r0 : ℝ) * (b : ℝ) ^ p.2))).prod := by
  refine ⟨(f.pres.toList.map fun i => (Prof.digit (f.pval i), i + 1)) ++
      f.runs.flatMap (runFacs b f.r0), ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      have := hpres i (Finset.mem_toList.mp hi)
      constructor <;> simp <;> omega
    · obtain ⟨x, hx, hpx⟩ := List.mem_flatMap.mp h
      have := hruns x hx
      simp only [runFacs, List.mem_cons, List.not_mem_nil, or_false] at hpx
      rcases hpx with rfl | rfl
      · simp only; omega
      · simp only; omega
  · rw [List.length_append, List.length_map, Finset.length_toList]
    have : (f.runs.flatMap (runFacs b f.r0)).length = 2 * f.runs.length := by
      rw [List.length_flatMap]
      simp [runFacs]
      induction f.runs with
      | nil => simp
      | cons x xs ih => simp [List.sum_cons]; omega
    omega
  · intro m h1 h2
    rw [List.map_append, List.prod_append, runs_prod b f.r0 m hb hr f.runs
      (fun x hx => (hruns x hx).2.1.le)]
    have hd : ((f.pres.toList.map fun i => (Prof.digit (f.pval i), i + 1)).map
        fun p => facFn b f.r0 p.1 ((m : ℝ) / ((f.r0 : ℝ) * (b : ℝ) ^ p.2))).prod =
        if ∀ i ∈ f.pres, digitBase b i m = f.pval i then 1 else 0 := by
      rw [List.map_map]
      have : ((fun p : Prof × ℕ => facFn b f.r0 p.1 ((m : ℝ) / ((f.r0 : ℝ) * (b : ℝ) ^ p.2))) ∘
          fun i => (Prof.digit (f.pval i), i + 1)) =
          fun i => if digitBase b i m = f.pval i then (1 : ℂ) else 0 := by
        funext i
        simp only [Function.comp]
        rw [facFn_digit b f.r0 i m _ hr, digit_ind b i m _ hb]
      rw [this, Finset.prod_map_toList, Finset.prod_boole]
    rw [hd]
    unfold TwCyl.eval
    by_cases hc : ∀ i ∈ f.pres, digitBase b i m = f.pval i
    · rw [if_pos ⟨h1, h2, hc⟩, if_pos hc, one_mul]
    · rw [if_neg (fun h => hc h.2.2), if_neg hc, zero_mul]

end D1220.B3

