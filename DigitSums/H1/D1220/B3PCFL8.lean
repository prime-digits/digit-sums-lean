import DigitSums.H1.D1220.B3PCFL7

/-!
# D1220 / (b3): Q13198, per-triple bound in `m`-terms

For one `(u, q, a)`, the near-jump `m` of the cell `(top, rz)` with `u ∣ m`, `m ≡ a (q)` number at most
the `k`-class count of Stage D; in the small regime `2 J u' q ≤ D'` this is Stage E.
-/

namespace D1220.B3

open SpecB1B5
open scoped BigOperators Classical
open Finset

/-- Cell parametrisation: `m = b^l k + rz` with `k ∈ [top b^(n-2l), (top+1) b^(n-2l))`. -/
theorem cell_k_range (b n l top rz m : ℕ) (hb : 0 < b) (hl : 2 * l ≤ n)
    (h1 : m / b ^ (n - l) = top) (h2 : m % b ^ l = rz) :
    m = rz + b ^ l * (m / b ^ l) ∧
      top * b ^ (n - 2 * l) ≤ m / b ^ l ∧ m / b ^ l < top * b ^ (n - 2 * l) + b ^ (n - 2 * l) := by
  refine ⟨by rw [← h2]; have := Nat.mod_add_div m (b ^ l); omega, ?_⟩
  have e : m / b ^ (n - l) = (m / b ^ l) / b ^ (n - 2 * l) := by
    rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 2; omega
  have hpos : 0 < b ^ (n - 2 * l) := pow_pos hb _
  rw [e] at h1
  have h3 := Nat.div_add_mod (m / b ^ l) (b ^ (n - 2 * l))
  have h4 := Nat.mod_lt (m / b ^ l) hpos
  rw [h1] at h3
  have h5 := Nat.zero_le (m / b ^ l % b ^ (n - 2 * l))
  generalize m / b ^ l % b ^ (n - 2 * l) = r at h3 h4 h5
  generalize m / b ^ l = K at h3 ⊢
  generalize b ^ (n - 2 * l) = M at h3 h4 hpos ⊢
  constructor <;> nlinarith

/-- **Per-triple near count (m-level, Fejér form).** -/
theorem near_m_count (b n l top rz r0 j u q a g u' J : ℕ) (δ : ℝ) (hb : 0 < b) (hl : 2 * l ≤ n)
    (hj : l + 1 ≤ j) (hq : 0 < q) (hu0 : 0 < u) (hu : u = g * u') (hg : g ∣ b ^ l) (hg0 : 0 < g)
    (hu'b : Nat.Coprime u' b) (huq : Nat.Coprime u q) (hqb : Nat.Coprime q b)
    (hJ : 1 ≤ J) (hη : (r0 : ℝ) * b * δ ≤ 1 / (2 * (J : ℝ))) (L R : ℕ) :
    ((((Finset.Ico L R).filter (fun m : ℕ =>
        (m / b ^ (n - l) = top ∧ m % b ^ l = rz) ∧ ¬ FarJ b r0 j δ m ∧ u ∣ m ∧ m % q = a % q)).card : ℕ) : ℝ) ≤
      Real.pi ^ 2 / (4 * (J : ℝ) ^ 2) *
        ∑ x ∈ range J, ∑ y ∈ range J,
          ‖∑ t ∈ range (b ^ (n - 2 * l) / (u' * q) + 1),
            ep (((x : ℝ) - y) * ((u' * q : ℕ) : ℝ) / ((b : ℝ) ^ (j - 1 - l)) * t)‖ := by
  set S := (Finset.Ico L R).filter (fun m : ℕ =>
        (m / b ^ (n - l) = top ∧ m % b ^ l = rz) ∧ ¬ FarJ b r0 j δ m ∧ u ∣ m ∧ m % q = a % q) with hS
  have hhu'q : 0 < u' * q := by
    rcases Nat.eq_zero_or_pos u' with h | h
    · exfalso; rw [h] at hu; omega
    · exact Nat.mul_pos h hq
  have hP : 0 < u' * q := hhu'q
  rcases S.eq_empty_or_nonempty with hE | ⟨m0, hm0⟩
  · rw [hE]; simp only [card_empty, Nat.cast_zero]
    have : 0 ≤ ∑ x ∈ range J, ∑ y ∈ range J,
          ‖∑ t ∈ range (b ^ (n - 2 * l) / (u' * q) + 1),
            ep (((x : ℝ) - y) * ((u' * q : ℕ) : ℝ) / ((b : ℝ) ^ (j - 1 - l)) * t)‖ :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
    positivity
  · rw [hS, mem_filter] at hm0
    obtain ⟨_, ⟨hc1, hc2⟩, _, hdv, hmq⟩ := hm0
    obtain ⟨hm0e, -, -⟩ := cell_k_range b n l top rz m0 hb hl hc1 hc2
    set k1 := m0 / b ^ l with hk1
    have hsol : u ∣ rz + b ^ l * k1 ∧ (rz + b ^ l * k1) % q = a % q := by
      rw [← hm0e]; exact ⟨hdv, hmq⟩
    have hcls := prog_class b l rz u q a g u' k1 hu hg hg0 hu'b huq hqb hsol
    have hDpos : 0 < b ^ (j - 1 - l) := pow_pos hb _
    have hrz : rz < b ^ l := by rw [← hc2]; exact Nat.mod_lt _ (pow_pos hb _)
    set c : ℝ := (rz : ℝ) / (b : ℝ) ^ l with hc
    have hc0 : 0 ≤ c := by positivity
    have hc1' : c ≤ 1 := by
      rw [hc, div_le_one (by positivity)]
      exact_mod_cast hrz.le
    -- inject into the k-class count
    have hsub : S.image (fun m => m / b ^ l) ⊆ (Ico (top * b ^ (n - 2 * l)) (top * b ^ (n - 2 * l) + b ^ (n - 2 * l))).filter
        (fun k : ℕ => (k : ℤ) ≡ (k1 : ℤ) [ZMOD ((u' * q : ℕ) : ℤ)] ∧
          d1 (((k : ℝ) + c) / (b ^ (j - 1 - l) : ℕ)) < (r0 : ℝ) * b * δ) := by
      intro k hk
      rw [mem_image] at hk
      obtain ⟨m, hm, rfl⟩ := hk
      rw [hS, mem_filter] at hm
      obtain ⟨_, ⟨hmc1, hmc2⟩, hnf, hdv', hmq'⟩ := hm
      obtain ⟨hme, hlo, hhi⟩ := cell_k_range b n l top rz m hb hl hmc1 hmc2
      rw [mem_filter, mem_Ico]
      refine ⟨⟨hlo, by omega⟩, ?_, ?_⟩
      · rw [← hcls (m / b ^ l)]
        rw [← hme]; exact ⟨hdv', hmq'⟩
      · have := (not_farJ_iff_window b l j rz (m / b ^ l) r0 δ hb hj).1 (by rw [← hme]; exact hnf)
        push_cast
        exact this
    have hinj : Set.InjOn (fun m => m / b ^ l) (S : Set ℕ) := by
      intro x hx y hy hxy
      rw [hS, coe_filter] at hx hy
      have hx' := (cell_k_range b n l top rz x hb hl hx.2.1.1 hx.2.1.2).1
      have hy' := (cell_k_range b n l top rz y hb hl hy.2.1.1 hy.2.1.2).1
      simp only at hxy
      rw [hx', hy', hxy]
    have hcard : S.card ≤ ((Ico (top * b ^ (n - 2 * l)) (top * b ^ (n - 2 * l) + b ^ (n - 2 * l))).filter
        (fun k : ℕ => (k : ℤ) ≡ (k1 : ℤ) [ZMOD ((u' * q : ℕ) : ℤ)] ∧
          d1 (((k : ℝ) + c) / (b ^ (j - 1 - l) : ℕ)) < (r0 : ℝ) * b * δ)).card := by
      rw [← card_image_of_injOn hinj]; exact card_le_card hsub
    have h1 := (Nat.cast_le (α := ℝ)).2 hcard
    refine h1.trans ?_
    have := near_class_count (top * b ^ (n - 2 * l)) (b ^ (n - 2 * l)) (u' * q) (b ^ (j - 1 - l)) J hP
      hDpos hJ (k1 : ℤ) c ((r0 : ℝ) * b * δ) hη
    simpa using this

/-- **Per-triple near count, small-`P` regime, in `m`-terms.** If `2 J u' q ≤ b^(j-1-l)` then
`#near ≤ (π²/(4J)) ((b^(n-2l)/(u'q) + 1) + b^(j-1-l) (1 + log J)/(u' q))`. -/
theorem near_m_small (b n l top rz r0 j u q a g u' J : ℕ) (δ : ℝ) (hb : 0 < b) (hl : 2 * l ≤ n)
    (hj : l + 1 ≤ j) (hq : 0 < q) (hu0 : 0 < u) (hu : u = g * u') (hg : g ∣ b ^ l) (hg0 : 0 < g)
    (hu'b : Nat.Coprime u' b) (huq : Nat.Coprime u q) (hqb : Nat.Coprime q b)
    (hJ : 1 ≤ J) (hη : (r0 : ℝ) * b * δ ≤ 1 / (2 * (J : ℝ))) (L R : ℕ)
    (hsm : 2 * J * (u' * q) ≤ b ^ (j - 1 - l)) :
    ((((Finset.Ico L R).filter (fun m : ℕ =>
        (m / b ^ (n - l) = top ∧ m % b ^ l = rz) ∧ ¬ FarJ b r0 j δ m ∧ u ∣ m ∧ m % q = a % q)).card : ℕ) : ℝ) ≤
      Real.pi ^ 2 / (4 * (J : ℝ)) *
        (((b ^ (n - 2 * l) / (u' * q) + 1 : ℕ) : ℝ) +
          ((b ^ (j - 1 - l) : ℕ) : ℝ) * (1 + Real.log J) / ((u' * q : ℕ) : ℝ)) := by
  have hP : 0 < u' * q := by
    rcases Nat.eq_zero_or_pos u' with h | h
    · exfalso; rw [h] at hu; omega
    · exact Nat.mul_pos h hq
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  refine (near_m_count b n l top rz r0 j u q a g u' J δ hb hl hj hq hu0 hu hg hg0 hu'b huq hqb hJ hη L R).trans ?_
  have h := small_P_double_sum J (b ^ (n - 2 * l) / (u' * q) + 1) (u' * q) (b ^ (j - 1 - l)) hP
    (pow_pos hb _) hsm
  push_cast at h ⊢
  have hpi : 0 ≤ Real.pi ^ 2 / (4 * (J : ℝ) ^ 2) := by positivity
  refine (mul_le_mul_of_nonneg_left h hpi).trans (le_of_eq ?_)
  field_simp

end D1220.B3
