import DigitSums.H1.D1220.B3PCFFejF
import DigitSums.H1.D1220.B3PCFGlue3

/-!
# D1220 / (b3): PCF-3, part G: `fej_factor`

For every factor of `eval_struct2` at scale `j` (`2N ≤ b^j`), the order-`N` Fejér mean `F` of its
`T`-periodic sequence satisfies: `|F| ≤ 1`, `ℓ¹` mass `≤ r0 (3 + 2 log N)`, frequencies `c/(r0 b^j)`
with `|c| ≤ r0 N`, and, whenever `m` is `δ`-far from the jumps (`FarJ`),
`|g(m/(r0 b^j)) - F(m)| ≤ 2π δ + 2/(N δ)`.
-/

namespace D1220.B3

open SpecB1B5
open scoped BigOperators Classical
open Finset

/-- `m` is `δ`-far from the jump lattice `(1/(r0 b)) ℤ` of the factors at scale `j`. -/
def FarJ (b r0 j : ℕ) (δ : ℝ) (m : ℕ) : Prop :=
  (r0 : ℝ) * b * δ ≤ d1 ((m : ℝ) * b / (b : ℝ) ^ j)

theorem fejList_freq (T N : ℕ) (a : ℕ → ℂ) :
    ∀ p ∈ fejList T N a, ∃ c : ℤ, |(c : ℝ)| ≤ N ∧ p.2 = (c : ℝ) / T := by
  intro p hp
  unfold fejList at hp
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
  have hc' := Finset.mem_Icc.mp (Finset.mem_toList.mp hc)
  refine ⟨c, ?_, rfl⟩
  have : |c| ≤ N := abs_le.2 hc'
  exact_mod_cast this

theorem d1_mul_le (b : ℕ) (x : ℝ) : d1 ((b : ℝ) * x) ≤ b * d1 x := by
  have h := d1_le_abs ((b : ℝ) * x) ((b : ℤ) * round x)
  refine h.trans (le_of_eq ?_)
  unfold d1
  rw [show (b : ℝ) * x - (((b : ℤ) * round x : ℤ) : ℝ) = (b : ℝ) * (x - round x) by push_cast; ring,
    abs_mul, abs_of_nonneg (Nat.cast_nonneg b)]

theorem farJ_scale (b r0 j : ℕ) (hb : 0 < b) (δ : ℝ) (m : ℕ) (h : FarJ b r0 j δ m) :
    (r0 : ℝ) * δ ≤ d1 ((m : ℝ) / (b : ℝ) ^ j) := by
  unfold FarJ at h
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have e : (m : ℝ) * b / (b : ℝ) ^ j = (b : ℝ) * ((m : ℝ) / (b : ℝ) ^ j) := by
    field_simp
  rw [e] at h
  have := h.trans (d1_mul_le b _)
  nlinarith

theorem fej_basic (T N : ℕ) (hT : 0 < T) (hN : 1 ≤ N) (h2N : 2 * N ≤ T) (a : ℕ → ℂ)
    (ha : ∀ t, a (t + T) = a t) (hab : ∀ t, ‖a t‖ ≤ 1) (A : ℝ)
    (hA : ∀ h < T, ‖dftCoef T a h‖ ≤ A / max 1 ((min h (T - h) : ℕ) : ℝ)) :
    (∀ m : ℕ, ‖evalT (fejList T N a) m‖ ≤ 1) ∧ massT (fejList T N a) ≤ A * (3 + 2 * Real.log N) ∧
      ∀ p ∈ fejList T N a, ∃ c : ℤ, |(c : ℝ)| ≤ N ∧ p.2 = (c : ℝ) / T :=
  ⟨fun m => fej_norm_le T N hT hN (by omega) a ha hab m, fej_mass_le T N hT hN h2N a A hA,
    fejList_freq T N a⟩

theorem fej_factor (b r0 j N : ℕ) (hb : 2 ≤ b) (hr : 1 ≤ r0) (hN : 1 ≤ N) (h2N : 2 * N ≤ b ^ j)
    (P : Prof2) (hsaw : ∀ w, P = .saw w → |w| ≤ 1) (hdig : ∀ c, P = .digit c → 1 ≤ j) :
    ∃ Θ : List (ℂ × ℝ),
      (∀ m : ℕ, ‖evalT Θ m‖ ≤ 1) ∧
      massT Θ ≤ r0 * (3 + 2 * Real.log N) ∧
      (∀ p ∈ Θ, ∃ c : ℤ, |(c : ℝ)| ≤ r0 * N ∧ p.2 = (c : ℝ) / ((r0 : ℝ) * (b : ℝ) ^ j)) ∧
      ∀ δ : ℝ, 0 < δ → ∀ m : ℕ, FarJ b r0 j δ m →
        ‖facFn2 b r0 P ((m : ℝ) / ((r0 : ℝ) * (b : ℝ) ^ j)) - evalT Θ m‖ ≤
          2 * Real.pi * δ + 2 / (N * δ) := by
  have hb0 : 0 < b := by omega
  have hE : 0 < b ^ j := pow_pos hb0 j
  have hr0 : (0 : ℝ) < r0 := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r0 := by exact_mod_cast hr
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hNR
  have hpi : 0 < Real.pi := Real.pi_pos
  cases P with
  | stp v =>
    set T := r0 * b ^ j with hTd
    have hT : 0 < T := Nat.mul_pos hr hE
    have hTE : b ^ j ≤ T := by rw [hTd]; exact Nat.le_mul_of_pos_left _ hr
    have hab : ∀ t, ‖stpSeq (b ^ j) r0 v t‖ ≤ 1 := by
      intro t; rw [stpSeq_eq _ _ _ hE hr, norm_ep]
    have hA : ∀ h < T, ‖dftCoef T (stpSeq (b ^ j) r0 v) h‖ ≤ (r0 : ℝ) / max 1 ((min h (T - h) : ℕ) : ℝ) := by
      intro h hh
      have hfun : stpSeq (b ^ j) r0 v = fun t => ∑ s ∈ range r0, ep (-(v : ℝ) * s / r0) *
          (if s * b ^ j ≤ t % (r0 * b ^ j) ∧ t % (r0 * b ^ j) < s * b ^ j + b ^ j then (1 : ℂ) else 0) := rfl
      have := step_coef_le (range r0) T hT (fun s => ep (-(v : ℝ) * s / r0)) (fun s => s * b ^ j)
        (fun _ => b ^ j) (by
          intro s hs
          have hs' := Finset.mem_range.mp hs
          have : (s + 1) * b ^ j ≤ r0 * b ^ j := Nat.mul_le_mul_right _ hs'
          rw [hTd]; nlinarith) h hh
      have e : ∑ s ∈ range r0, ‖ep (-(v : ℝ) * s / r0)‖ = r0 := by simp [norm_ep]
      rw [e] at this
      rw [hfun, div_eq_mul_one_div]
      rw [hTd] at this ⊢
      exact this
    obtain ⟨h1, h2, h3⟩ := fej_basic T N hT hN (by omega) (stpSeq (b ^ j) r0 v)
      (stpSeq_periodic _ r0 v) hab (r0 : ℝ) hA
    refine ⟨fejList T N (stpSeq (b ^ j) r0 v), h1, h2, ?_, ?_⟩
    · intro p hp
      obtain ⟨c, hc, hp2⟩ := h3 p hp
      refine ⟨c, hc.trans (by nlinarith), ?_⟩
      rw [hp2, hTd]; push_cast; rfl
    · intro δ hδ m hm
      have hfa := farJ_scale b r0 j hb0 δ m hm
      have hid : facFn2 b r0 (.stp v) ((m : ℝ) / ((r0 : ℝ) * (b : ℝ) ^ j)) = stpSeq (b ^ j) r0 v m := by
        rw [facFn2_stp b r0 j m v hb0 hr, stpSeq_eq _ _ _ hE hr]
      rw [hid, norm_sub_rev]
      have := fej_error T N hT hN (by omega) (stpSeq (b ^ j) r0 v) (stpSeq_periodic _ r0 v) hab m δ 0 hδ (by
        intro s hs hd
        have hG := block_const (b ^ j) r0 T hE hr (by rw [hTd]; ring)
          (fun q => ep (-(v : ℝ) * ((q % r0 : ℕ) : ℝ) / r0)) (by intro q; simp only [Nat.add_mod_right])
          m δ (by have : δ * r0 = r0 * δ := by ring
                  push_cast; linarith) s hs hd
        rw [stpSeq_eq _ _ _ hE hr, stpSeq_eq _ _ _ hE hr]
        have hG' : ep (-(v : ℝ) * ((((m + s) / b ^ j) % r0 : ℕ) : ℝ) / r0) =
            ep (-(v : ℝ) * (((m / b ^ j) % r0 : ℕ) : ℝ) / r0) := hG
        rw [hG']; simp)
      have : 0 ≤ 2 * Real.pi * δ := by positivity
      linarith
  | saw w =>
    have hw := hsaw w rfl
    set T := b ^ j with hTd
    have hT : 0 < T := hE
    have hab : ∀ t, ‖sawSeq T w t‖ ≤ 1 := by intro t; unfold sawSeq; rw [norm_ep]
    have hA : ∀ h < T, ‖dftCoef T (sawSeq T w) h‖ ≤ (1 : ℝ) / max 1 ((min h (T - h) : ℕ) : ℝ) := by
      intro h hh; exact saw_coef_le T hT w hw h hh
    obtain ⟨h1, h2, h3⟩ := fej_basic T N hT hN h2N (sawSeq T w) (sawSeq_periodic T w) hab 1 hA
    refine ⟨fejList T N (sawSeq T w), h1, ?_, ?_, ?_⟩
    · have : (1 : ℝ) * (3 + 2 * Real.log N) ≤ r0 * (3 + 2 * Real.log N) :=
        mul_le_mul_of_nonneg_right hr1 (by positivity)
      linarith
    · intro p hp
      obtain ⟨c, hc, hp2⟩ := h3 p hp
      refine ⟨c * r0, ?_, ?_⟩
      · push_cast; rw [abs_mul, abs_of_pos hr0]; nlinarith
      · rw [hp2, hTd]; push_cast; field_simp
    · intro δ hδ m hm
      have hfa := farJ_scale b r0 j hb0 δ m hm
      have hid : facFn2 b r0 (.saw w) ((m : ℝ) / ((r0 : ℝ) * (b : ℝ) ^ j)) = sawSeq T w m := by
        have e1 : facFn2 b r0 (.saw w) ((m : ℝ) / ((r0 : ℝ) * (b : ℝ) ^ j)) =
            ep (w * Int.fract ((m : ℝ) / (b : ℝ) ^ j)) := facFn_saw b r0 j m w hr
        rw [e1]
        have hf : Int.fract ((m : ℝ) / (b : ℝ) ^ j) = ((m % b ^ j : ℕ) : ℝ) / (b : ℝ) ^ j := by
          have := Int.fract_div_natCast_eq_div_natCast_mod (k := ℝ) (m := m) (n := b ^ j)
          push_cast at this
          exact this
        rw [hf]; unfold sawSeq; rw [hTd]; congr 1; push_cast; ring
      rw [hid, norm_sub_rev]
      have hfar' : δ ≤ d1 ((m : ℝ) / (T : ℝ)) := by
        have : (T : ℝ) = (b : ℝ) ^ j := by rw [hTd]; push_cast; ring
        rw [this]; nlinarith
      have := fej_error T N hT hN (by omega) (sawSeq T w) (sawSeq_periodic T w) hab m δ (2 * Real.pi * δ) hδ
        (saw_near T hT w hw m δ hfar')
      exact this
  | digit c =>
    have hj := hdig c rfl
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    set T := 1 * b ^ (i + 1) with hTd
    have hT : 0 < T := by rw [hTd]; omega
    have hTb : T = b ^ (i + 1) := by rw [hTd, one_mul]
    have hab : ∀ t, ‖digSeq b i c t‖ ≤ 1 := by
      intro t; unfold digSeq; split_ifs <;> simp
    have hper : ∀ t, digSeq b i c (t + T) = digSeq b i c t := by
      intro t; rw [hTb]; exact digSeq_periodic b i c hb0 t
    have hA : ∀ h < T, ‖dftCoef T (digSeq b i c) h‖ ≤ (1 : ℝ) / max 1 ((min h (T - h) : ℕ) : ℝ) := by
      intro h hh
      by_cases hc : c < b
      · have hfun : digSeq b i c = fun t => ∑ s ∈ range 1, (1 : ℂ) *
            (if (s * b ^ (i + 1) + c * b ^ i) ≤ t % T ∧ t % T < (s * b ^ (i + 1) + c * b ^ i) + b ^ i
              then (1 : ℂ) else 0) := funext fun k => digit_as_arcs b i 1 c k hb0 one_pos hc
        have := step_coef_le (range 1) T hT (fun _ => (1 : ℂ)) (fun s => s * b ^ (i + 1) + c * b ^ i)
          (fun _ => b ^ i) (by
            intro s hs
            have hs' := Finset.mem_range.mp hs
            have h1 : b ^ (i + 1) = b ^ i * b := pow_succ _ _
            have h2 : (c + 1) * b ^ i ≤ b * b ^ i := Nat.mul_le_mul_right _ hc
            have : s = 0 := by omega
            subst this
            rw [hTd]; nlinarith) h hh
        rw [hfun]
        simpa using this
      · have hz : digSeq b i c = fun _ => 0 := by
          funext k
          unfold digSeq
          rw [if_neg]
          have := Nat.mod_lt (k / b ^ i) hb0
          omega
        rw [hz, dftCoef_zero, norm_zero]; positivity
    have hTN : 2 * N ≤ T := by rw [hTb]; exact h2N
    obtain ⟨h1, h2, h3⟩ := fej_basic T N hT hN hTN (digSeq b i c) hper hab 1 hA
    refine ⟨fejList T N (digSeq b i c), h1, ?_, ?_, ?_⟩
    · have : (1 : ℝ) * (3 + 2 * Real.log N) ≤ r0 * (3 + 2 * Real.log N) :=
        mul_le_mul_of_nonneg_right hr1 (by positivity)
      linarith
    · intro p hp
      obtain ⟨c', hc', hp2⟩ := h3 p hp
      refine ⟨c' * r0, ?_, ?_⟩
      · push_cast; rw [abs_mul, abs_of_pos hr0]; nlinarith
      · rw [hp2, hTb]; push_cast; field_simp
    · intro δ hδ m hm
      have hfa := farJ_scale b r0 (i + 1) hb0 δ m hm
      have hid : facFn2 b r0 (.digit c) ((m : ℝ) / ((r0 : ℝ) * (b : ℝ) ^ (i + 1))) = digSeq b i c m := by
        have := dig_cell b r0 0 i c m hb0 hr
        simpa using this
      rw [hid, norm_sub_rev]
      have hfar'' : δ * b ≤ d1 ((m : ℝ) / (b ^ i : ℕ)) := by
        have e : (m : ℝ) / (b : ℝ) ^ (i + 1) * b = (m : ℝ) / (b : ℝ) ^ i := by
          rw [pow_succ]; field_simp
        have hh := farJ_scale b r0 (i + 1) hb0 δ m hm
        unfold FarJ at hm
        have e2 : (m : ℝ) * b / (b : ℝ) ^ (i + 1) = (m : ℝ) / (b : ℝ) ^ i := by
          rw [pow_succ]; field_simp
        rw [e2] at hm
        push_cast
        have : δ * b ≤ r0 * b * δ := by
          have : (1 : ℝ) ≤ r0 := hr1
          nlinarith [mul_pos hδ (by exact_mod_cast hb0 : (0 : ℝ) < b)]
        linarith
      have := fej_error T N hT hN (by omega) (digSeq b i c) hper hab m δ 0 hδ (by
        intro s hs hd
        have hG := block_const (b ^ i) b T (pow_pos hb0 i) hb0 (by rw [hTb, pow_succ]) 
          (fun q => if q % b = c then (1 : ℂ) else 0) (by intro q; simp only [Nat.add_mod_right])
          m δ hfar'' s hs hd
        unfold digSeq
        have hG' : (if (m + s) / b ^ i % b = c then (1 : ℂ) else 0) = (if m / b ^ i % b = c then 1 else 0) := hG
        rw [hG']; simp)
      have : 0 ≤ 2 * Real.pi * δ := by positivity
      linarith

end D1220.B3
