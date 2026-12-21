import DigitSums.H4.IntPQC_block_deletion

/-!
# Q13078 (Paper 4, BDE glue, continuation 2): `T9glue` and the glued restricted tests

* `claimPQ_block_deletion_T9glue`: the tests (9) with the resonance alternative of clause 3 at EVERY
  corner whose slope equals the zero corner's (`a ω = a 0`), not only at `ω = 0`.
* `T9_imp_T9glue`: `T9 → T9glue`.
* `T9glue_of_proj`: if the `(N+r)`-corner slopes factor through the projection to the first `N`
  coordinates (the `r` extra cube directions are y-translates: they change offsets, not slopes),
  then `T9 sp → T9glue sp'`.
* `T9_fails_glued`: the plain `T9` FAILS for such an extension as soon as one glued corner exists
  (the identity line `l = -n`, `v = B`): this is why per-σ block deletion cannot be run on `T9`.
* `restricted_tests_glue`: `restricted_tests_ct` with `p.1 = 0` replaced by `a p.1 = a 0` and `T9`
  by `T9glue`; the exceptional line `h₁ b^B + h₂ b^v = 0` is the same set, `≤ 7 L^ρ`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPQ

open H4.Int H4.IntP

noncomputable section

/-- the tests (9) with the resonance alternative at every corner glued to the zero corner. -/
def claimPQ_block_deletion_T9glue (ct : Ctx) (ℓ : ℝ) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) : Prop :=
  let a : (Fin N → Bool) → ℝ := fun ω => ((claimPQ_block_deletion_a ct sp ω : ℤ) : ℝ)
  let U : ℝ := (ct.b : ℝ) ^ (IntQ.C2.B ct)
  let V0 : ℝ := (ct.b : ℝ) ^ (IntQ.C2.v0 ct) ℓ
  let Lc : ℤ := (ct.L ℓ : ℤ) ^ 100
  let Yq : ℝ := (ct.Y : ℝ) ^ (-(1 / 4 : ℝ))
  ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ Lc → 1 ≤ |n| → |n| ≤ Lc →
    ∀ v ∈ (IntQ.C2.endpts ct) ℓ, ∀ ω : Fin N → Bool,
      Yq ≤ dist1 (n * a ω / (ct.b : ℝ) ^ v) ∧
      Yq ≤ dist1 (l * V0 * a (fun _ => false) / U) ∧
      ((claimPQ_block_deletion_a ct sp ω = claimPQ_block_deletion_a ct sp (fun _ => false)) ∧
          (l : ℝ) / U + n / (ct.b : ℝ) ^ v = 0 ∨
        Yq ≤ dist1 (l * a (fun _ => false) / U + n * a ω / (ct.b : ℝ) ^ v))

theorem claimPQ_block_deletion_T9_imp_T9glue (ct : Ctx) (ℓ : ℝ) {N : ℕ}
    (sp : claimPQ_block_deletion_Smp N) (hp : claimPQ_block_deletion_T9 ct ℓ sp) :
    claimPQ_block_deletion_T9glue ct ℓ sp := by
  intro l n hl1 hl2 hn1 hn2 v hv ω
  obtain ⟨h1, h2, h3⟩ := hp l n hl1 hl2 hn1 hn2 v hv ω
  refine ⟨h1, h2, ?_⟩
  rcases h3 with ⟨hω, hr⟩ | h3
  · exact Or.inl ⟨by rw [hω], hr⟩
  · exact Or.inr h3

/-- the slopes of an `(N+r)`-corner family factor through the projection to the first `N` corners. -/
theorem claimPQ_block_deletion_T9glue_of_proj (ct : Ctx) (ℓ : ℝ) {N r : ℕ}
    (sp : claimPQ_block_deletion_Smp N) (sp' : claimPQ_block_deletion_Smp (N + r))
    (hproj : ∀ ω' : Fin (N + r) → Bool,
      claimPQ_block_deletion_a ct sp' ω' =
        claimPQ_block_deletion_a ct sp (fun i => ω' (Fin.castAdd r i)))
    (hp : claimPQ_block_deletion_T9 ct ℓ sp) : claimPQ_block_deletion_T9glue ct ℓ sp' := by
  intro l n hl1 hl2 hn1 hn2 v hv ω'
  have hf : claimPQ_block_deletion_a ct sp' (fun _ => false)
      = claimPQ_block_deletion_a ct sp (fun _ => false) := hproj _
  obtain ⟨h1, h2, h3⟩ := hp l n hl1 hl2 hn1 hn2 v hv (fun i => ω' (Fin.castAdd r i))
  have e1 : ((claimPQ_block_deletion_a ct sp' ω' : ℤ) : ℝ)
      = ((claimPQ_block_deletion_a ct sp (fun i => ω' (Fin.castAdd r i)) : ℤ) : ℝ) := by
    rw [hproj]
  have e0 : ((claimPQ_block_deletion_a ct sp' (fun _ => false) : ℤ) : ℝ)
      = ((claimPQ_block_deletion_a ct sp (fun _ => false) : ℤ) : ℝ) := by rw [hf]
  simp only [e1, e0]
  refine ⟨h1, h2, ?_⟩
  rcases h3 with ⟨hω, hr⟩ | h3
  · refine Or.inl ⟨?_, hr⟩
    rw [hproj, hf, hω]
  · exact Or.inr h3

/-- the plain `T9` fails for a glued corner `ω' ≠ 0` (same slope as the zero corner): take
`v = B`, `l = 1`, `n = -1`. -/
theorem claimPQ_block_deletion_T9_fails_glued (ct : Ctx) (hb : 2 ≤ ct.b) (ℓ : ℝ) {N : ℕ}
    (sp : claimPQ_block_deletion_Smp N) (hBE : (IntQ.C2.B ct) ∈ (IntQ.C2.endpts ct) ℓ)
    (hLc : 1 ≤ ct.L ℓ) (hY : 0 < ((ct.Y : ℝ) ^ (-(1 / 4 : ℝ))))
    (ω : Fin N → Bool) (hω : ω ≠ fun _ => false)
    (hglue : claimPQ_block_deletion_a ct sp ω = claimPQ_block_deletion_a ct sp (fun _ => false)) :
    ¬ claimPQ_block_deletion_T9 ct ℓ sp := by
  intro hp
  have hLz : (1 : ℤ) ≤ (ct.L ℓ : ℤ) ^ 100 := one_le_pow₀ (by exact_mod_cast hLc)
  obtain ⟨_, _, h3⟩ := hp 1 (-1) (by norm_num) (by simpa using hLz) (by norm_num)
    (by simpa using hLz) (IntQ.C2.B ct) hBE ω
  rcases h3 with ⟨h, _⟩ | h
  · exact hω h
  · have hU : (0 : ℝ) < (ct.b : ℝ) ^ (IntQ.C2.B ct) := by
      have : (0 : ℝ) < ct.b := by exact_mod_cast (by omega : 0 < ct.b)
      positivity
    have e : ((1 : ℤ) : ℝ) * ((claimPQ_block_deletion_a ct sp (fun _ => false) : ℤ) : ℝ)
          / (ct.b : ℝ) ^ (IntQ.C2.B ct)
        + ((-1 : ℤ) : ℝ) * ((claimPQ_block_deletion_a ct sp ω : ℤ) : ℝ) / (ct.b : ℝ) ^ (IntQ.C2.B ct)
        = 0 := by
      rw [hglue]; push_cast; ring
    rw [e] at h
    have : dist1 (0 : ℝ) = 0 := by simp [dist1]
    rw [this] at h
    linarith

open scoped Classical in
theorem claimPQ_block_deletion_restricted_tests_glue (ct : Ctx) (hb : 2 ≤ ct.b) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) (ℓ ρ : ℝ) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1 / 10) (hl1 : 1 ≤ ct.lexp ℓ) (hv0B : (IntQ.C2.v0 ct) ℓ ≤ (IntQ.C2.B ct))
    (hdvdB : ct.lexp ℓ ∣ (IntQ.C2.B ct) - (IntQ.C2.v0 ct) ℓ) (hBA : (IntQ.C2.B ct) + ct.lexp ℓ ≤ ct.A)
    (hp : claimPQ_block_deletion_T9glue ct ℓ sp)
    (p : (Fin N → Bool) × ℕ) (hvE : p.2 ∈ (IntQ.C2.endpts ct) ℓ)
    (hnot : ¬ (claimPQ_block_deletion_a ct sp p.1 = claimPQ_block_deletion_a ct sp (fun _ => false) ∧ p.2 = (IntQ.C2.B ct)))
    (hv0 : p.2 ≠ (IntQ.C2.v0 ct) ℓ) :
    ∃ Ex : Finset (ℤ × ℤ), (1 + Ex.card : ℝ) ≤ 7 * (ct.L ℓ : ℝ) ^ ρ ∧
      ∀ h₁ h₂ : ℤ, |h₁| ≤ (⌊1 / (6 * ((ct.L ℓ : ℝ) ^ (-1 - ρ) / 10))⌋₊ : ℤ) →
        |h₂| ≤ (⌊1 / (3 * (1 / (ct.L ℓ : ℝ)))⌋₊ : ℤ) → (h₁, h₂) ≠ (0, 0) → (h₁, h₂) ∉ Ex →
        (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
          dist1 (h₁ * ((claimPQ_block_deletion_a ct sp p.1 : ℝ) / (ct.b : ℝ) ^ p.2)
            + h₂ * ((claimPQ_block_deletion_a ct sp (fun _ => false) : ℝ)
              / (ct.b : ℝ) ^ (IntQ.C2.B ct))) := by
  have hBE : (IntQ.C2.B ct) ∈ (IntQ.C2.endpts ct) ℓ :=
    Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hv0B, hdvdB⟩)
  -- sizes of the box
  have hL2 : 2 ≤ ct.L ℓ := by
    unfold Ctx.L; calc 2 ≤ ct.b := hb
      _ = ct.b ^ 1 := (pow_one _).symm
      _ ≤ ct.b ^ ct.lexp ℓ := Nat.pow_le_pow_right (by omega) hl1
  set Lr : ℝ := (ct.L ℓ : ℝ) with hLr
  have hL2r : (2 : ℝ) ≤ Lr := by rw [hLr]; exact_mod_cast hL2
  have hL0 : (0 : ℝ) < Lr := by linarith
  have hLρ : (1 : ℝ) ≤ Lr ^ ρ := Real.one_le_rpow (by linarith) hρ0.le
  set H₁ : ℕ := ⌊1 / (6 * (Lr ^ (-1 - ρ) / 10))⌋₊ with hH₁
  set H₂ : ℕ := ⌊1 / (3 * (1 / Lr))⌋₊ with hH₂
  have hH₁r : (H₁ : ℝ) ≤ 5 / 3 * Lr ^ (1 + ρ) := by
    refine (Nat.floor_le (by positivity)).trans (le_of_eq ?_)
    rw [show -1 - ρ = -(1 + ρ) by ring, Real.rpow_neg hL0.le]; field_simp; ring
  have hH₁L : (H₁ : ℝ) ≤ 5 / 3 * Lr ^ ρ * Lr := by
    rw [show Lr ^ (1 + ρ) = Lr ^ ρ * Lr by rw [Real.rpow_add hL0, Real.rpow_one, mul_comm]] at hH₁r
    linarith
  have hH₂r : (H₂ : ℝ) ≤ Lr / 3 := by
    refine (Nat.floor_le (by positivity)).trans (le_of_eq ?_); field_simp
  have hpow100 : ∀ z : ℝ, z ≤ 2 * Lr ^ 2 → z ≤ Lr ^ 100 := by
    intro z hz
    have h1 : 2 * Lr ^ 2 ≤ Lr ^ 100 := by
      have : (2 : ℝ) ≤ Lr ^ 98 := le_trans hL2r (le_self_pow₀ (by linarith) (by norm_num))
      calc 2 * Lr ^ 2 ≤ Lr ^ 98 * Lr ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = Lr ^ 100 := by ring
    linarith
  have hρL : Lr ^ ρ ≤ Lr := by
    calc Lr ^ ρ ≤ Lr ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = Lr := Real.rpow_one Lr
  have hH₁100 : (H₁ : ℤ) ≤ (ct.L ℓ : ℤ) ^ 100 := by
    have : (H₁ : ℝ) ≤ Lr ^ 100 := hpow100 _ (by nlinarith)
    rw [hLr] at this; exact_mod_cast this
  have hH₂100 : (H₂ : ℤ) ≤ (ct.L ℓ : ℤ) ^ 100 := by
    have : (H₂ : ℝ) ≤ Lr ^ 100 := hpow100 _ (by nlinarith)
    rw [hLr] at this; exact_mod_cast this
  have hLc1 : (1 : ℤ) ≤ (ct.L ℓ : ℤ) ^ 100 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ ct.L ℓ))
  -- the three kinds of tests
  have tsingle1 : ∀ h₁ : ℤ, h₁ ≠ 0 → |h₁| ≤ (H₁ : ℤ) → (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
      dist1 (h₁ * ((claimPQ_block_deletion_a ct sp p.1 : ℝ) / (ct.b : ℝ) ^ p.2)) := by
    intro h₁ h0 hh
    have h9 := (hp 1 h₁ (by norm_num) (by simpa using hLc1) (Int.one_le_abs h0) (hh.trans hH₁100)
      p.2 hvE p.1).1
    rw [← mul_div_assoc]; exact h9
  have tsingle2 : ∀ h₂ : ℤ, h₂ ≠ 0 → |h₂| ≤ (H₂ : ℤ) → (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
      dist1 (h₂ * ((claimPQ_block_deletion_a ct sp (fun _ => false) : ℝ) / (ct.b : ℝ) ^ (IntQ.C2.B ct))) := by
    intro h₂ h0 hh
    have h9 := (hp 1 h₂ (by norm_num) (by simpa using hLc1) (Int.one_le_abs h0) (hh.trans hH₂100)
      (IntQ.C2.B ct) hBE (fun _ => false)).1
    rw [← mul_div_assoc]; exact h9
  have tmixed : ∀ h₁ h₂ : ℤ, h₁ ≠ 0 → h₂ ≠ 0 → |h₁| ≤ (H₁ : ℤ) → |h₂| ≤ (H₂ : ℤ) →
      ¬ (claimPQ_block_deletion_a ct sp p.1 = claimPQ_block_deletion_a ct sp (fun _ => false) ∧ (h₂ : ℝ) / (ct.b : ℝ) ^ (IntQ.C2.B ct) + (h₁ : ℝ) / (ct.b : ℝ) ^ p.2 = 0) →
      (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        dist1 (h₁ * ((claimPQ_block_deletion_a ct sp p.1 : ℝ) / (ct.b : ℝ) ^ p.2)
          + h₂ * ((claimPQ_block_deletion_a ct sp (fun _ => false) : ℝ) / (ct.b : ℝ) ^ (IntQ.C2.B ct))) := by
    intro h₁ h₂ h01 h02 hh1 hh2 hex
    have h9 := (hp h₂ h₁ (Int.one_le_abs h02) (hh2.trans hH₂100) (Int.one_le_abs h01) (hh1.trans hH₁100)
      p.2 hvE p.1).2.2
    rcases h9 with h | h
    · exact absurd h hex
    · have e : (h₁ : ℝ) * ((claimPQ_block_deletion_a ct sp p.1 : ℝ) / (ct.b : ℝ) ^ p.2)
          + h₂ * ((claimPQ_block_deletion_a ct sp (fun _ => false) : ℝ) / (ct.b : ℝ) ^ (IntQ.C2.B ct))
          = h₂ * ((claimPQ_block_deletion_a ct sp (fun _ => false) : ℤ) : ℝ) / (ct.b : ℝ) ^ (IntQ.C2.B ct)
            + h₁ * ((claimPQ_block_deletion_a ct sp p.1 : ℤ) : ℝ) / (ct.b : ℝ) ^ p.2 := by ring
      rw [e]; exact h
  have hbB : (0 : ℝ) < (ct.b : ℝ) ^ (IntQ.C2.B ct) := by positivity
  have hbv : (0 : ℝ) < (ct.b : ℝ) ^ p.2 := by positivity
  by_cases hω : claimPQ_block_deletion_a ct sp p.1 = claimPQ_block_deletion_a ct sp (fun _ => false)
  · -- same corner: the exceptional line
    have hvB : p.2 ≠ (IntQ.C2.B ct) := fun h => hnot ⟨hω, h⟩
    refine ⟨((Finset.Icc (-(H₁ : ℤ)) H₁ ×ˢ Finset.Icc (-(H₂ : ℤ)) H₂).filter
      (fun h => h.1 * (ct.b : ℤ) ^ (IntQ.C2.B ct) + h.2 * (ct.b : ℤ) ^ p.2 = 0)), ?_, ?_⟩
    · -- spacing `|v - B| ≥ ℓ''`
      have hsp : (IntQ.C2.B ct) + ct.lexp ℓ ≤ p.2 ∨ p.2 + ct.lexp ℓ ≤ (IntQ.C2.B ct) := by
        unfold IntQ.C2.endpts at hvE
        rcases Finset.mem_insert.1 hvE with h | h
        · left; omega
        · obtain ⟨_, hvv, hdv⟩ := Finset.mem_filter.1 h
          rcases lt_or_gt_of_ne hvB with hlt | hgt
          · right
            have : ct.lexp ℓ ∣ ((IntQ.C2.B ct) - (IntQ.C2.v0 ct) ℓ) - (p.2 - (IntQ.C2.v0 ct) ℓ) := Nat.dvd_sub hdvdB hdv
            rw [show ((IntQ.C2.B ct) - (IntQ.C2.v0 ct) ℓ) - (p.2 - (IntQ.C2.v0 ct) ℓ) = (IntQ.C2.B ct) - p.2 by omega] at this
            have := Nat.le_of_dvd (by omega) this; omega
          · left
            have : ct.lexp ℓ ∣ (p.2 - (IntQ.C2.v0 ct) ℓ) - ((IntQ.C2.B ct) - (IntQ.C2.v0 ct) ℓ) := Nat.dvd_sub hdv hdvdB
            rw [show (p.2 - (IntQ.C2.v0 ct) ℓ) - ((IntQ.C2.B ct) - (IntQ.C2.v0 ct) ℓ) = p.2 - (IntQ.C2.B ct) by omega] at this
            have := Nat.le_of_dvd (by omega) this; omega
      have hbz : (2 : ℤ) ≤ (ct.b : ℤ) := by exact_mod_cast hb
      have hLz : ((ct.L ℓ : ℕ) : ℤ) = (ct.b : ℤ) ^ ct.lexp ℓ := by unfold Ctx.L; push_cast; ring
      rcases hsp with hgt | hlt
      · -- `v > B`: the line is parametrized by `h₂`
        set m := p.2 - (IntQ.C2.B ct) with hm
        have hpm : (ct.b : ℤ) ^ p.2 = (ct.b : ℤ) ^ (IntQ.C2.B ct) * (ct.b : ℤ) ^ m := by
          rw [← pow_add]; congr 1; omega
        have hbm : ((ct.L ℓ : ℕ) : ℤ) ≤ (ct.b : ℤ) ^ m := by
          rw [hLz]; exact pow_le_pow_right₀ (by omega) (by omega)
        set Kq : ℤ := (H₁ : ℤ) / (ct.L ℓ : ℤ) with hKq
        have hcard : ((Finset.Icc (-(H₁ : ℤ)) H₁ ×ˢ Finset.Icc (-(H₂ : ℤ)) H₂).filter
            (fun h => h.1 * (ct.b : ℤ) ^ (IntQ.C2.B ct) + h.2 * (ct.b : ℤ) ^ p.2 = 0)).card ≤
            (Finset.Icc (-Kq) Kq).card := by
          refine Finset.card_le_card_of_injOn (fun h => h.2) ?_ ?_
          · intro h hh
            obtain ⟨hbox, heq⟩ := Finset.mem_filter.1 hh
            obtain ⟨hb1, _⟩ := Finset.mem_product.1 hbox
            rw [Finset.mem_Icc] at hb1
            rw [hpm] at heq
            have hB0 : (ct.b : ℤ) ^ (IntQ.C2.B ct) ≠ 0 := by positivity
            have h1eq : h.1 = -(h.2 * (ct.b : ℤ) ^ m) := by
              have : (ct.b : ℤ) ^ (IntQ.C2.B ct) * (h.1 + h.2 * (ct.b : ℤ) ^ m) = 0 := by linarith
              rcases mul_eq_zero.1 this with h0 | h0
              · exact absurd h0 hB0
              · linarith
            have habs : |h.2| * (ct.L ℓ : ℤ) ≤ H₁ := by
              have : |h.1| ≤ H₁ := abs_le.2 ⟨hb1.1, hb1.2⟩
              rw [h1eq, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (ct.b : ℤ) ^ m)] at this
              exact le_trans (mul_le_mul_of_nonneg_left hbm (abs_nonneg _)) this
            have hLpos : (0 : ℤ) < (ct.L ℓ : ℤ) := by exact_mod_cast (by omega : 0 < ct.L ℓ)
            have : |h.2| ≤ Kq := (Int.le_ediv_iff_mul_le hLpos).2 habs
            show h.2 ∈ (Finset.Icc (-Kq) Kq : Set ℤ)
            rw [Finset.coe_Icc, Set.mem_Icc]; exact abs_le.1 this
          · intro h hh h' hh' heq2
            simp only at heq2
            obtain ⟨_, he⟩ := Finset.mem_filter.1 hh
            obtain ⟨_, he'⟩ := Finset.mem_filter.1 hh'
            rw [heq2] at he
            have hB0 : (ct.b : ℤ) ^ (IntQ.C2.B ct) ≠ 0 := by positivity
            have : h.1 = h'.1 := by
              have := he.trans he'.symm
              have h2 : (h.1 - h'.1) * (ct.b : ℤ) ^ (IntQ.C2.B ct) = 0 := by linarith
              rcases mul_eq_zero.1 h2 with h0 | h0
              · linarith
              · exact absurd h0 hB0
            exact Prod.ext this heq2
        have hKqr : (Kq : ℝ) ≤ 5 / 3 * Lr ^ ρ := by
          have hLpos : (0 : ℤ) < (ct.L ℓ : ℤ) := by exact_mod_cast (by omega : 0 < ct.L ℓ)
          have h1 : Kq * (ct.L ℓ : ℤ) ≤ H₁ := Int.ediv_mul_le _ hLpos.ne'
          have h2 : (Kq : ℝ) * Lr ≤ H₁ := by rw [hLr]; exact_mod_cast h1
          have h3 : (Kq : ℝ) * Lr ≤ 5 / 3 * Lr ^ ρ * Lr := h2.trans hH₁L
          exact le_of_mul_le_mul_right h3 hL0
        have hKq0 : 0 ≤ Kq := Int.ediv_nonneg (by positivity) (by positivity)
        have hIcc : ((Finset.Icc (-Kq) Kq).card : ℝ) = 2 * Kq + 1 := by
          rw [Int.card_Icc]
          have e : ((Kq + 1 - -Kq).toNat : ℤ) = 2 * Kq + 1 := by
            rw [Int.toNat_of_nonneg (by omega)]; ring
          have e' : (((Kq + 1 - -Kq).toNat : ℕ) : ℝ) = (((2 * Kq + 1 : ℤ)) : ℝ) := by
            exact_mod_cast e
          rw [e']; push_cast; ring
        have : ((((Finset.Icc (-(H₁ : ℤ)) H₁ ×ˢ Finset.Icc (-(H₂ : ℤ)) H₂).filter
            (fun h => h.1 * (ct.b : ℤ) ^ (IntQ.C2.B ct) + h.2 * (ct.b : ℤ) ^ p.2 = 0)).card : ℕ) : ℝ)
            ≤ 2 * Kq + 1 := by rw [← hIcc]; exact_mod_cast hcard
        linarith
      · -- `v < B`: only the origin
        set m := (IntQ.C2.B ct) - p.2 with hm
        have hpm : (ct.b : ℤ) ^ (IntQ.C2.B ct) = (ct.b : ℤ) ^ p.2 * (ct.b : ℤ) ^ m := by
          rw [← pow_add]; congr 1; omega
        have hbm : ((ct.L ℓ : ℕ) : ℤ) ≤ (ct.b : ℤ) ^ m := by
          rw [hLz]; exact pow_le_pow_right₀ (by omega) (by omega)
        have hsub : (Finset.Icc (-(H₁ : ℤ)) H₁ ×ˢ Finset.Icc (-(H₂ : ℤ)) H₂).filter
            (fun h => h.1 * (ct.b : ℤ) ^ (IntQ.C2.B ct) + h.2 * (ct.b : ℤ) ^ p.2 = 0) ⊆ {((0 : ℤ), (0 : ℤ))} := by
          intro h hh
          obtain ⟨hbox, heq⟩ := Finset.mem_filter.1 hh
          obtain ⟨_, hb2⟩ := Finset.mem_product.1 hbox
          rw [Finset.mem_Icc] at hb2
          rw [hpm] at heq
          have hv0' : (ct.b : ℤ) ^ p.2 ≠ 0 := by positivity
          have h2eq : h.2 = -(h.1 * (ct.b : ℤ) ^ m) := by
            have : (ct.b : ℤ) ^ p.2 * (h.2 + h.1 * (ct.b : ℤ) ^ m) = 0 := by linarith
            rcases mul_eq_zero.1 this with h0 | h0
            · exact absurd h0 hv0'
            · linarith
          have hH₂L : (H₂ : ℤ) < (ct.L ℓ : ℤ) := by
            have : (H₂ : ℝ) < Lr := by linarith
            rw [hLr] at this; exact_mod_cast this
          have h10 : h.1 = 0 := by
            by_contra h1ne
            have : |h.2| ≤ H₂ := abs_le.2 ⟨hb2.1, hb2.2⟩
            rw [h2eq, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (ct.b : ℤ) ^ m)] at this
            have h1 : 1 ≤ |h.1| := Int.one_le_abs h1ne
            have : (ct.b : ℤ) ^ m ≤ |h.1| * (ct.b : ℤ) ^ m :=
              le_mul_of_one_le_left (by positivity) h1
            omega
          rw [h10, zero_mul, neg_zero] at h2eq
          rw [Finset.mem_singleton]; exact Prod.ext h10 h2eq
        have := Finset.card_le_card hsub
        rw [Finset.card_singleton] at this
        have : ((((Finset.Icc (-(H₁ : ℤ)) H₁ ×ˢ Finset.Icc (-(H₂ : ℤ)) H₂).filter
            (fun h => h.1 * (ct.b : ℤ) ^ (IntQ.C2.B ct) + h.2 * (ct.b : ℤ) ^ p.2 = 0)).card : ℕ) : ℝ) ≤ 1 := by
          exact_mod_cast this
        linarith
    · intro h₁ h₂ hh1 hh2 hne hnot'
      by_cases h01 : h₁ = 0
      · have h02 : h₂ ≠ 0 := fun h => hne (by rw [h01, h])
        rw [h01]; simpa using tsingle2 h₂ h02 hh2
      by_cases h02 : h₂ = 0
      · rw [h02]; simpa using tsingle1 h₁ h01 hh1
      refine tmixed h₁ h₂ h01 h02 hh1 hh2 ?_
      rintro ⟨_, hz⟩
      apply hnot'
      refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_Icc.2 (abs_le.1 hh1),
        Finset.mem_Icc.2 (abs_le.1 hh2)⟩, ?_⟩
      have : ((h₁ * (ct.b : ℤ) ^ (IntQ.C2.B ct) + h₂ * (ct.b : ℤ) ^ p.2 : ℤ) : ℝ) = 0 := by
        push_cast
        have := congrArg (fun z => z * ((ct.b : ℝ) ^ (IntQ.C2.B ct) * (ct.b : ℝ) ^ p.2)) hz
        simp only [zero_mul] at this
        rw [← this]; field_simp; ring
      exact_mod_cast this
  · -- different corner: no exceptional frequencies
    refine ⟨∅, by simp; linarith, ?_⟩
    intro h₁ h₂ hh1 hh2 hne _
    by_cases h01 : h₁ = 0
    · have h02 : h₂ ≠ 0 := fun h => hne (by rw [h01, h])
      rw [h01]; simpa using tsingle2 h₂ h02 hh2
    by_cases h02 : h₂ = 0
    · rw [h02]; simpa using tsingle1 h₁ h01 hh1
    exact tmixed h₁ h₂ h01 h02 hh1 hh2 (fun h => hω h.1)
/-- the uniform draw law on the draw set of a step (step-list independent form of `π`). -/
def claimPQ_block_deletion_πs (ct : Ctx) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) (ℓ ρ : ℝ)
    (st : Option ((Fin N → Bool) × ℕ)) : ℤ → ℝ :=
  fun τ => if τ ∈ claimPQ_block_deletion_Tstep ct sp ℓ ρ st then
    ((claimPQ_block_deletion_Tstep ct sp ℓ ρ st).card : ℝ)⁻¹ else 0

set_option maxHeartbeats 1000000 in
/-- (c) at one scale, PROVED from `claim_block_deletion_ap_grid`, `claimPQ_block_deletion_g_eq` and the
first test of (9) at `v = B`, corner zero. -/
theorem claimPQ_block_deletion_uniform_glue (ct : Ctx) (hb : 2 ≤ ct.b) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) (γ ℓ θ : ℝ) (hθ : 0 < θ) (hℓ0 : 0 < ℓ)
    (hℓ : ℓ ≤ 1 / 100)
    (hLX : ((ct.b : ℝ) ^ ct.ν) ^ θ ≤ (ct.L ℓ : ℝ)) (hYX : ((ct.b : ℝ) ^ ct.ν) ^ θ ≤ (ct.Y : ℝ))
    (hlB : ct.lexp ℓ ≤ (IntQ.C2.B ct)) (hBA : (IntQ.C2.B ct) ≤ ct.A)
    (hprevB : IntQ.block_deletion_prev ct ℓ (IntQ.C2.B ct) = (IntQ.C2.B ct) - ct.lexp ℓ) (hBE : (IntQ.C2.B ct) ∈ (IntQ.C2.endpts ct) ℓ)
    (hp : claimPQ_block_deletion_T9glue ct ℓ sp) (K : ℕ) (h : Fin K → ℤ) :
    ‖avg ct.Y (claim_block_deletion_cube K h (claimPQ_block_deletion_g ct sp γ ℓ))‖
      ≤ ‖claim_block_deletion_Phi ct.b γ (ct.lexp ℓ) K (claimPQ_block_deletion_alpha ct sp h)‖
        + 2 ^ (K + 1) * 14 * ((ct.b : ℝ) ^ ct.ν) ^ (-(θ / 4)) := by
  have hb1 : (1 : ℝ) ≤ ct.b := by exact_mod_cast (by omega : 1 ≤ ct.b)
  have hb1' : (1 : ℝ) < ct.b := by exact_mod_cast (by omega : 1 < ct.b)
  set X : ℝ := (ct.b : ℝ) ^ ct.ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1
  have hX0 : 0 < X := by linarith
  have hXθ0 : 0 < X ^ θ := by positivity
  set Lr : ℝ := (ct.L ℓ : ℝ) with hLr
  have hLrb : Lr = ((ct.b ^ ct.lexp ℓ : ℕ) : ℝ) := rfl
  have hL1 : 1 ≤ Lr := le_trans (Real.one_le_rpow hX1 hθ.le) hLX
  have hL0 : 0 < Lr := by linarith
  set Yr : ℝ := (ct.Y : ℝ) with hYr
  have hY1 : 1 ≤ Yr := le_trans (Real.one_le_rpow hX1 hθ.le) hYX
  have hY0 : 0 < Yr := by linarith
  have hYn : 1 ≤ ct.Y := by
    have : (1 : ℝ) ≤ (ct.Y : ℝ) := hY1
    exact_mod_cast this
  set a0 : ℤ := claimPQ_block_deletion_a ct sp (fun _ => false) with ha0
  set m0 : ℤ := claimPQ_block_deletion_m ct sp (fun _ => false) with hm0
  set U : ℝ := (ct.b : ℝ) ^ (IntQ.C2.B ct) with hU
  have hU0 : 0 < U := by positivity
  set β : ℝ := (a0 : ℝ) / U with hβ
  set θ0 : ℝ := (m0 : ℝ) / U with hθ0
  -- the cube of `g` is the cube of `gU` along the progression
  have hcube : ∀ y : ℤ, claim_block_deletion_cube K h (claimPQ_block_deletion_g ct sp γ ℓ) y =
      claim_block_deletion_cube K (claimPQ_block_deletion_alpha ct sp h)
        (claim_block_deletion_gU ct.b γ (ct.lexp ℓ)) (θ0 + (y : ℝ) * β) := by
    intro y
    rw [claim_block_deletion_cube_closed, claim_block_deletion_cube_closed]
    refine Finset.prod_congr rfl fun S _ => ?_
    congr 1
    rw [claimPQ_block_deletion_g_eq ct hb sp γ ℓ hlB hBA hprevB, ← ha0, ← hm0]
    congr 1
    have hs1 : (((y + ∑ i, if S i then h i else 0 : ℤ)) : ℝ)
        = (y : ℝ) + ∑ i, if S i then (h i : ℝ) else 0 := by
      push_cast; congr 1
    have hs2 : (∑ i, if S i then claimPQ_block_deletion_alpha ct sp h i else 0)
        = (a0 : ℝ) * (∑ i, if S i then (h i : ℝ) else 0) / U := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · simp [claimPQ_block_deletion_alpha, ha0, hU]
      · simp
    rw [hs1, hs2, hθ0, hβ]
    field_simp
    ring
  have havg : avg ct.Y (claim_block_deletion_cube K h (claimPQ_block_deletion_g ct sp γ ℓ)) =
      ((ct.Y : ℂ))⁻¹ * ∑ y ∈ Finset.range ct.Y,
        claim_block_deletion_cube K (claimPQ_block_deletion_alpha ct sp h)
          (claim_block_deletion_gU ct.b γ (ct.lexp ℓ)) (θ0 + (y : ℝ) * β) := by
    unfold avg
    rw [Ico_sum_eq_range]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hcube]; push_cast; rfl
  -- tests (9) at `v = B`, corner zero
  set H : ℕ := ct.L ℓ ^ 100 with hH
  set δ : ℝ := Yr ^ (-(1 / 4 : ℝ)) with hδ
  have hδ0 : 0 < δ := by positivity
  have htest : ∀ k : ℕ, 1 ≤ k → k ≤ H → δ ≤ dist1 ((k : ℝ) * β) := by
    intro k h1 h2
    have hLc : (1 : ℤ) ≤ (ct.L ℓ : ℤ) ^ 100 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ ct.L ℓ from
      Nat.one_le_pow _ _ (by omega)))
    have h9 := hp 1 (k : ℤ) (by norm_num) (by simpa using hLc) (by simp; omega)
      (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h2) (IntQ.C2.B ct) hBE (fun _ => false)
    have := h9.1
    rw [Int.cast_natCast] at this
    rw [hβ, ← mul_div_assoc]
    exact this
  have hgrid := claim_block_deletion_ap_grid ct.b hb γ (ct.lexp ℓ) K
    (claimPQ_block_deletion_alpha ct sp h) ct.Y hYn θ0 β H δ hδ0 htest
  rw [havg]
  refine (norm_le_norm_add_norm_sub' _ _).trans (add_le_add le_rfl (hgrid.trans ?_))
  rw [← hLrb]
  -- `L ≤ Y^ℓ`
  have hLYl : Lr ≤ Yr ^ ℓ := by
    have hlog : 0 ≤ Real.logb ct.b Yr := Real.logb_nonneg hb1' hY1
    rw [hLr]; unfold Ctx.L Ctx.lexp; push_cast
    rw [← Real.rpow_natCast]
    calc (ct.b : ℝ) ^ ((⌊ℓ * Real.logb (ct.b : ℝ) ct.Y⌋₊ : ℕ) : ℝ)
        ≤ (ct.b : ℝ) ^ (ℓ * Real.logb ct.b Yr) :=
          Real.rpow_le_rpow_of_exponent_le hb1 (Nat.floor_le (by positivity))
      _ = Yr ^ ℓ := by
          rw [mul_comm, Real.rpow_mul (by linarith), Real.rpow_logb (by linarith) hb1'.ne' hY0]
  set q : ℝ := Yr ^ (1 / 4 : ℝ) with hq
  have hq1 : 1 ≤ q := Real.one_le_rpow hY1 (by norm_num)
  have hq0 : 0 < q := by linarith
  have hYq : Yr = q ^ 4 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  have hδq : δ = q⁻¹ := by rw [hδ, Real.rpow_neg hY0.le]
  have hL2 : Lr ^ 2 ≤ q := by
    calc Lr ^ 2 ≤ (Yr ^ ℓ) ^ 2 := pow_le_pow_left₀ hL0.le hLYl 2
      _ = Yr ^ (2 * ℓ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; ring_nf
      _ ≤ q := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
  have hlogH : 1 + Real.log H ≤ 5 * q := by
    have hHr : (H : ℝ) = Lr ^ 100 := by rw [hH, hLr]; push_cast; ring
    rw [hHr, Real.log_pow]
    have h1 : Real.log Lr ≤ ℓ * Real.log Yr := by
      have := Real.log_le_log hL0 hLYl
      rwa [Real.log_rpow hY0] at this
    have h2 : Real.log Yr ≤ 4 * q := by
      have := Real.log_le_rpow_div hY0.le (show (0 : ℝ) < 1 / 4 by norm_num)
      rw [hq]; linarith [show Yr ^ (1 / 4 : ℝ) / (1 / 4) = 4 * Yr ^ (1 / 4 : ℝ) by ring]
    have h3 : 0 ≤ Real.log Yr := Real.log_nonneg hY1
    have h4 : ℓ * Real.log Yr ≤ (1 / 100) * Real.log Yr := mul_le_mul_of_nonneg_right hℓ h3
    push_cast
    linarith
  have hD2 : (1 + Real.log H) / (Yr * δ) ≤ 5 / q ^ 2 := by
    rw [hYq, hδq, div_le_div_iff₀ (by positivity) (by positivity)]
    have : q ^ 4 * q⁻¹ = q ^ 3 := by field_simp
    rw [this]
    have := mul_le_mul_of_nonneg_right hlogH (sq_nonneg q)
    nlinarith
  have hD1 : 8 / ((H : ℝ) + 1) ≤ 8 / Lr ^ 3 := by
    have hHr : (H : ℝ) = Lr ^ 100 := by rw [hH, hLr]; push_cast; ring
    rw [hHr]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have : Lr ^ 3 ≤ Lr ^ 100 := pow_le_pow_right₀ hL1 (by norm_num)
    linarith
  have hKpos : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
  have hfac : Lr ^ 2 + 2 ^ K * Lr ≤ 2 ^ (K + 1) * Lr ^ 2 := by
    have e : (2 : ℝ) ^ (K + 1) * Lr ^ 2 = 2 ^ K * Lr ^ 2 + 2 ^ K * Lr ^ 2 := by ring
    have h1 : Lr ^ 2 ≤ 2 ^ K * Lr ^ 2 := le_mul_of_one_le_left (by positivity) hKpos
    have h2 : 2 ^ K * Lr ≤ 2 ^ K * Lr ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    linarith
  have hinvL : 1 / Lr ≤ X ^ (-(θ / 4)) := by
    calc 1 / Lr ≤ 1 / X ^ θ := one_div_le_one_div_of_le hXθ0 hLX
      _ = X ^ (-θ) := by rw [Real.rpow_neg hX0.le, one_div]
      _ ≤ X ^ (-(θ / 4)) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hinvq : 1 / q ≤ X ^ (-(θ / 4)) := by
    have : (X ^ θ) ^ (1 / 4 : ℝ) ≤ q := Real.rpow_le_rpow hXθ0.le hYX (by norm_num)
    rw [← Real.rpow_mul hX0.le] at this
    calc 1 / q ≤ 1 / X ^ (θ * (1 / 4)) := one_div_le_one_div_of_le (by positivity) this
      _ = X ^ (-(θ / 4)) := by rw [Real.rpow_neg hX0.le, one_div]; ring_nf
  set Dsc := 8 / ((H : ℝ) + 1) + (1 + Real.log H) / (Yr * δ) with hDsc
  have hDsc0 : 0 ≤ Dsc := by
    have : 0 ≤ Real.log H := Real.log_natCast_nonneg H
    positivity
  have hDle : Dsc ≤ 8 / Lr ^ 3 + 5 / q ^ 2 := by rw [hDsc]; linarith
  have hLq : Lr ^ 2 / q ^ 2 ≤ 1 / q := by
    rw [div_le_div_iff₀ (by positivity) hq0]; nlinarith
  calc (Lr ^ 2 + 2 ^ K * Lr) * Dsc + 2 ^ (K + 1) / Lr
      ≤ 2 ^ (K + 1) * Lr ^ 2 * (8 / Lr ^ 3 + 5 / q ^ 2) + 2 ^ (K + 1) / Lr :=
        add_le_add (mul_le_mul hfac hDle hDsc0 (by positivity)) le_rfl
    _ = 2 ^ (K + 1) * (8 * (1 / Lr) + 5 * (Lr ^ 2 / q ^ 2) + 1 / Lr) := by
        field_simp
        try ring
    _ ≤ 2 ^ (K + 1) * (8 * X ^ (-(θ / 4)) + 5 * (1 / q) + X ^ (-(θ / 4))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ 2 ^ (K + 1) * (8 * X ^ (-(θ / 4)) + 5 * X ^ (-(θ / 4)) + X ^ (-(θ / 4))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 ^ (K + 1) * 14 * X ^ (-(θ / 4)) := by ring

open scoped Classical in
/-- (PROVED) the guard arc count at one scale, from `erdos_turan_AP` (via
`claim_block_deletion_arc_count`) and the first test of (9) at the preceding endpoint. -/
theorem claimPQ_block_deletion_guard_arc_glue (ct : Ctx) (hb : 2 ≤ ct.b) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) (ℓ ρ θ : ℝ) (hρ : 0 < ρ) (hθ : 0 < θ)
    (hLX : ((ct.b : ℝ) ^ ct.ν) ^ θ ≤ (ct.L ℓ : ℝ)) (hYX : ((ct.b : ℝ) ^ ct.ν) ^ θ ≤ (ct.Y : ℝ))
    (hLY : (ct.L ℓ : ℝ) ≤ ct.Y) (hl1 : 1 ≤ ct.lexp ℓ) (hv0A : (IntQ.C2.v0 ct) ℓ ≤ ct.A)
    (hp : claimPQ_block_deletion_T9glue ct ℓ sp) (p : (Fin N → Bool) × ℕ)
    (hpE : p.2 ∈ (IntQ.C2.endpts ct) ℓ) (hpv0 : p.2 ≠ (IntQ.C2.v0 ct) ℓ) (σ : ℤ) :
    ((((Finset.range ct.Y).filter (fun y : ℕ =>
        dist1 (((claimPQ_block_deletion_m ct sp p.1
            + claimPQ_block_deletion_a ct sp p.1 * ((y : ℤ) + σ) : ℤ) : ℝ)
          / (ct.b : ℝ) ^ IntQ.block_deletion_prev ct ℓ p.2)
        ≤ (ct.L ℓ : ℝ) ^ (-1 - ρ) / 5 * (ct.b : ℝ) ^ p.2
          / (ct.b : ℝ) ^ IntQ.block_deletion_prev ct ℓ p.2)).card : ℕ) : ℝ)
      ≤ 410 * ((ct.b : ℝ) ^ ct.ν) ^ (-(min (θ * ρ) (θ / 2))) * ct.Y := by
  have hb1 : (1 : ℝ) ≤ ct.b := by exact_mod_cast (by omega : 1 ≤ ct.b)
  have hb0 : (0 : ℝ) < ct.b := by linarith
  set X : ℝ := (ct.b : ℝ) ^ ct.ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1
  have hX0 : 0 < X := by linarith
  set c := min (θ * ρ) (θ / 2) with hc
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  set v := p.2 with hv
  set pv := IntQ.block_deletion_prev ct ℓ v with hpv
  obtain ⟨hpvE, hvpv⟩ := IntQ.block_deletion_prev_struct ct ℓ hl1 hv0A v hpE hpv0
  have hpvv : pv ≤ v := IntQ.block_deletion_prev_le ct ℓ v
  set Lr : ℝ := (ct.L ℓ : ℝ) with hLr
  have hLrb : Lr = (ct.b : ℝ) ^ ct.lexp ℓ := by rw [hLr]; unfold Ctx.L; push_cast; ring
  have hL1 : 1 ≤ Lr := by rw [hLrb]; exact one_le_pow₀ hb1
  have hL0 : 0 < Lr := by linarith
  set Yr : ℝ := (ct.Y : ℝ) with hYr
  have hXθ0 : 0 < X ^ θ := by positivity
  have hY1 : 1 ≤ Yr := le_trans (Real.one_le_rpow hX1 hθ.le) hYX
  have hY0 : 0 < Yr := by linarith
  -- the threshold
  set thr : ℝ := Lr ^ (-1 - ρ) / 5 * (ct.b : ℝ) ^ v / (ct.b : ℝ) ^ pv with hthr
  have hratio : (ct.b : ℝ) ^ v / (ct.b : ℝ) ^ pv ≤ Lr := by
    rw [div_le_iff₀ (by positivity), hLrb, ← pow_add]
    exact pow_le_pow_right₀ hb1 (by omega)
  have hthr_le : thr ≤ Lr ^ (-ρ) / 5 := by
    have e : Lr ^ (-ρ) = Lr ^ (-1 - ρ) * Lr := by
      rw [show -ρ = (-1 - ρ) + 1 by ring, Real.rpow_add hL0, Real.rpow_one]
    have ht : thr = Lr ^ (-1 - ρ) / 5 * ((ct.b : ℝ) ^ v / (ct.b : ℝ) ^ pv) := by rw [hthr]; ring
    rw [ht, e]
    calc Lr ^ (-1 - ρ) / 5 * ((ct.b : ℝ) ^ v / (ct.b : ℝ) ^ pv) ≤ Lr ^ (-1 - ρ) / 5 * Lr :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = Lr ^ (-1 - ρ) * Lr / 5 := by ring
  have hthr0 : 0 < thr := by positivity
  have hLρ : Lr ^ (-ρ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hthr14 : thr ≤ 1 / 4 := by linarith
  -- the progression
  set a : ℤ := claimPQ_block_deletion_a ct sp p.1 with ha
  set m : ℤ := claimPQ_block_deletion_m ct sp p.1 with hm
  set ξ : ℝ := (a : ℝ) / (ct.b : ℝ) ^ pv with hξ
  set β : ℝ := ((m + a * σ : ℤ) : ℝ) / (ct.b : ℝ) ^ pv with hβ
  have hcongr : (Finset.range ct.Y).filter (fun y : ℕ =>
      dist1 (((m + a * ((y : ℤ) + σ) : ℤ) : ℝ) / (ct.b : ℝ) ^ pv) ≤ thr) =
      (Finset.range ct.Y).filter (fun y : ℕ => dist1 ((y : ℝ) * ξ + β) ≤ thr) := by
    refine Finset.filter_congr fun y _ => ?_
    rw [show (((m + a * ((y : ℤ) + σ) : ℤ) : ℝ) / (ct.b : ℝ) ^ pv) = (y : ℝ) * ξ + β by
      rw [hξ, hβ]; push_cast; field_simp; ring]
  -- the tests (9) at the endpoint `pv`
  set H : ℕ := ct.L ℓ ^ 100 with hH
  set δ : ℝ := Yr ^ (-(1 / 4 : ℝ)) with hδ
  have hδ0 : 0 < δ := by positivity
  have htest : ∀ h : ℕ, 1 ≤ h → h ≤ H → δ ≤ dist1 ((h : ℝ) * ξ) := by
    intro h h1 h2
    have hLc : (1 : ℤ) ≤ (ct.L ℓ : ℤ) ^ 100 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ ct.L ℓ from
      Nat.one_le_pow _ _ (by omega)))
    have h9 := hp 1 (h : ℤ) (by norm_num) (by simpa using hLc) (by simp; omega)
      (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h2) pv hpvE p.1
    have := h9.1
    rw [Int.cast_natCast] at this
    rw [hξ, ← mul_div_assoc]
    exact this
  have hcount := claim_block_deletion_arc_count ct.Y ξ β thr hthr0 hthr14 H δ hδ0 htest
  rw [hcongr]
  refine hcount.trans ?_
  -- the three error terms
  have hXc : ∀ c' : ℝ, c ≤ c' → X ^ (-c') ≤ X ^ (-c) := fun c' h =>
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  -- (i) `3 thr Y ≤ X^{-c} Y`
  have hLρX : Lr ^ (-ρ) ≤ X ^ (-c) := by
    calc Lr ^ (-ρ) ≤ (X ^ θ) ^ (-ρ) := Real.rpow_le_rpow_of_nonpos hXθ0 hLX (by linarith)
      _ = X ^ (-(θ * ρ)) := by rw [← Real.rpow_mul hX0.le]; ring_nf
      _ ≤ X ^ (-c) := hXc _ (min_le_left _ _)
  have t1 : 3 * thr * Yr ≤ X ^ (-c) * Yr := by
    have : 3 * thr ≤ X ^ (-c) := by linarith
    exact mul_le_mul_of_nonneg_right this hY0.le
  -- (ii) `8Y/(H+1) ≤ 8 X^{-c} Y`
  have hHr : (H : ℝ) = Lr ^ 100 := by rw [hH, hLr]; push_cast; ring
  have t2 : 8 * Yr / ((H : ℝ) + 1) ≤ 8 * X ^ (-c) * Yr := by
    have hLp : (X ^ θ) ^ (100 : ℕ) ≤ Lr ^ 100 := pow_le_pow_left₀ hXθ0.le hLX 100
    have hX100 : (X ^ θ) ^ (100 : ℕ) = X ^ (100 * θ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; ring_nf
    have hpos : 0 < X ^ (100 * θ) := by positivity
    have h1 : 8 * Yr / ((H : ℝ) + 1) ≤ 8 * Yr / X ^ (100 * θ) := by
      apply div_le_div_of_nonneg_left (by positivity) hpos
      rw [hHr, ← hX100]; linarith
    have h2 : 8 * Yr / X ^ (100 * θ) = 8 * X ^ (-(100 * θ)) * Yr := by
      rw [Real.rpow_neg hX0.le]; field_simp
    have h3 : X ^ (-(100 * θ)) ≤ X ^ (-c) := hXc _ (by
      have := min_le_right (θ * ρ) (θ / 2); linarith)
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by norm_num)) hY0.le)
  -- (iii) `(1 + log H)/δ ≤ 401 X^{-c} Y`
  have hY4 : 1 ≤ Yr ^ (1 / 4 : ℝ) := Real.one_le_rpow hY1 (by norm_num)
  have hlogY : Real.log Yr ≤ 4 * Yr ^ (1 / 4 : ℝ) := by
    have := Real.log_le_rpow_div hY0.le (show (0 : ℝ) < 1 / 4 by norm_num)
    linarith [show Yr ^ (1 / 4 : ℝ) / (1 / 4) = 4 * Yr ^ (1 / 4 : ℝ) by ring]
  have hlogH : Real.log H ≤ 400 * Yr ^ (1 / 4 : ℝ) := by
    rw [hHr, Real.log_pow]
    have h1 := Real.log_le_log hL0 hLY
    push_cast; linarith
  have hinvδ : 1 / δ = Yr ^ (1 / 4 : ℝ) := by
    rw [hδ, Real.rpow_neg hY0.le]; field_simp
  have hhalf : Yr ^ (1 / 4 : ℝ) * Yr ^ (1 / 4 : ℝ) = Yr * Yr ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hY0, show Yr * Yr ^ (-(1 / 2 : ℝ)) = Yr ^ (1 : ℝ) * Yr ^ (-(1 / 2 : ℝ)) by
      rw [Real.rpow_one], ← Real.rpow_add hY0]; norm_num
  have hYhalf : Yr ^ (-(1 / 2 : ℝ)) ≤ X ^ (-c) := by
    calc Yr ^ (-(1 / 2 : ℝ)) ≤ (X ^ θ) ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_nonpos hXθ0 hYX (by norm_num)
      _ = X ^ (-(θ / 2)) := by rw [← Real.rpow_mul hX0.le]; ring_nf
      _ ≤ X ^ (-c) := hXc _ (min_le_right _ _)
  have t3 : (1 + Real.log H) / δ ≤ 401 * X ^ (-c) * Yr := by
    rw [div_eq_mul_one_div, hinvδ]
    have hlH0 : 0 ≤ Real.log H := Real.log_natCast_nonneg H
    calc (1 + Real.log H) * Yr ^ (1 / 4 : ℝ) ≤ (401 * Yr ^ (1 / 4 : ℝ)) * Yr ^ (1 / 4 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
      _ = 401 * (Yr * Yr ^ (-(1 / 2 : ℝ))) := by rw [mul_assoc, hhalf]
      _ ≤ 401 * (Yr * X ^ (-c)) := by gcongr
      _ = 401 * X ^ (-c) * Yr := by ring
  have hXc0 : 0 ≤ X ^ (-c) * Yr := by positivity
  linarith


/-- (PROVED) the bottom step: draws are the multiples of `V0 = b^{v0}` below `J`; their differences put
mass `≤ (9 + 34b) L^ρ / L` on each residue of `⌊L a_0 (t - t')/U⌋ mod L` (Erdős–Turán with the second
test of (9), `J/V0 ≫ Y^{7/16}`). -/
theorem claimPQ_block_deletion_step_bottom_glue (ct : Ctx) (hb : 2 ≤ ct.b) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) (ℓ ρ : ℝ) (hℓ0 : 0 < ℓ)
    (hℓ : ℓ ≤ 1 / 100) (hρ : 0 < ρ) (hY16 : (2 : ℝ) ^ 16 ≤ (ct.Y : ℝ)) (hl1 : 1 ≤ ct.lexp ℓ)
    (hBE : (IntQ.C2.B ct) ∈ (IntQ.C2.endpts ct) ℓ) (hp : claimPQ_block_deletion_T9glue ct ℓ sp)
    (p : (Fin N → Bool) × ℕ)
    (h0 : p.2 = (IntQ.C2.v0 ct) ℓ)
    (k : ZMod (ct.b ^ ct.lexp ℓ)) :
    ∑ a ∈ claimPQ_block_deletion_Tstep ct sp ℓ ρ (some p),
      ∑ a' ∈ claimPQ_block_deletion_Tstep ct sp ℓ ρ (some p),
        claimPQ_block_deletion_πs ct sp ℓ ρ (some p) a *
          claimPQ_block_deletion_πs ct sp ℓ ρ (some p) a' *
          (if (((⌊(ct.b : ℝ) ^ ct.lexp ℓ * ((claimPQ_block_deletion_a ct sp
              (fun _ => false) : ℝ) * ((a - a' : ℤ) : ℝ) / (ct.b : ℝ) ^ (IntQ.C2.B ct))⌋ : ℤ) :
                ZMod (ct.b ^ ct.lexp ℓ)) = k) then 1 else 0)
      ≤ (9 + 34 * ct.b) * (ct.L ℓ : ℝ) ^ ρ / (ct.L ℓ : ℝ) := by
  have hb1 : (1 : ℝ) < ct.b := by exact_mod_cast (by omega : 1 < ct.b)
  have hY0 : (0 : ℝ) < ct.Y := lt_of_lt_of_le (by positivity) hY16
  have hY1 : (1 : ℝ) ≤ ct.Y := le_trans (by norm_num) hY16
  have hJ1 : 1 ≤ ct.J := by
    have : 1 ≤ ct.Y := by exact_mod_cast hY1
    exact Nat.sqrt_pos.2 (by omega)
  obtain ⟨V0, hV0⟩ : ∃ V0 : ℕ, V0 = ct.b ^ (IntQ.C2.v0 ct) ℓ := ⟨_, rfl⟩
  have hV01 : 1 ≤ V0 := by rw [hV0]; exact Nat.one_le_pow _ _ (by omega)
  obtain ⟨S, hS⟩ : ∃ S : ℕ, S = (ct.J - 1) / V0 + 1 := ⟨_, rfl⟩
  have hS1 : 1 ≤ S := by rw [hS]; exact Nat.le_add_left 1 _
  -- the draw set
  have hfilt : (Finset.range ct.J).filter (fun τ => ct.b ^ (IntQ.C2.v0 ct) ℓ ∣ τ) =
      (Finset.range S).image (fun q => V0 * q) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hτ, q, rfl⟩
      refine ⟨q, ?_, by rw [hV0]⟩
      have : q ≤ (ct.J - 1) / V0 :=
        (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm, hV0]; omega)
      omega
    · rintro ⟨q, hq, rfl⟩
      refine ⟨?_, by rw [hV0]; exact dvd_mul_right _ _⟩
      have : q ≤ (ct.J - 1) / V0 := by omega
      have h2 := (Nat.le_div_iff_mul_le (by omega)).1 this
      rw [mul_comm] at h2
      show V0 * q < ct.J
      omega
  have hTi : claimPQ_block_deletion_Tstep ct sp ℓ ρ (some p) =
      (Finset.range S).image (fun q : ℕ => ((V0 * q : ℕ) : ℤ)) := by
    simp only [claimPQ_block_deletion_Tstep, if_pos h0]
    rw [hfilt, Finset.image_image]; rfl
  have hinjV : Function.Injective (fun q : ℕ => ((V0 * q : ℕ) : ℤ)) := by
    intro q q' h; simp only [Nat.cast_mul] at h
    have := mul_left_cancel₀ (show ((V0 : ℕ) : ℤ) ≠ 0 by exact_mod_cast (show V0 ≠ 0 by omega)) h
    exact_mod_cast this
  have hcardT : (claimPQ_block_deletion_Tstep ct sp ℓ ρ (some p)).card = S := by
    rw [hTi, Finset.card_image_of_injective _ hinjV, Finset.card_range]
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (claimPQ_block_deletion_a ct sp (fun _ => false) : ℝ) /
      (ct.b : ℝ) ^ (IntQ.C2.B ct) := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hL1 : 1 ≤ ct.L ℓ := Nat.one_le_pow _ _ (by omega)
  -- tests: the second test of (9)
  have htest : ∀ h : ℕ, 1 ≤ h → h ≤ ct.L ℓ ^ 100 → δ ≤ dist1 ((h : ℝ) * (β * V0)) := by
    intro h h1 h2
    have hLc : (1 : ℤ) ≤ (ct.L ℓ : ℤ) ^ 100 := one_le_pow₀ (by exact_mod_cast hL1)
    have h9 := hp (h : ℤ) 1 (by simp; omega) (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h2)
      (by norm_num) (by simpa using hLc) (IntQ.C2.B ct) hBE (fun _ => false)
    have := h9.2.1
    rw [Int.cast_natCast] at this
    have e : (h : ℝ) * (β * V0) = (h : ℝ) * (ct.b : ℝ) ^ (IntQ.C2.v0 ct) ℓ *
        ((claimPQ_block_deletion_a ct sp (fun _ => false) : ℤ) : ℝ) / (ct.b : ℝ) ^ (IntQ.C2.B ct) := by
      rw [hβ, hV0]; push_cast; ring
    rw [e, hδ]; exact this
  have hfree := claim_block_deletion_step_free (ct.b ^ ct.lexp ℓ) S (ct.L ℓ ^ 100) hL1 hS1 (β * V0) δ hδ0 htest k
  have hinj : Function.Injective (fun τ : ℕ => (τ : ℤ)) := Nat.cast_injective
  have hπ : ∀ q'' ∈ Finset.range S, claimPQ_block_deletion_πs ct sp ℓ ρ (some p) ((V0 * q'' : ℕ) : ℤ)
      = (S : ℝ)⁻¹ := by
    intro q'' hq''
    unfold claimPQ_block_deletion_πs
    rw [if_pos (by rw [hTi]; exact Finset.mem_image_of_mem _ hq''), hcardT]
  have hlhs : ∑ a ∈ claimPQ_block_deletion_Tstep ct sp ℓ ρ (some p),
      ∑ a' ∈ claimPQ_block_deletion_Tstep ct sp ℓ ρ (some p),
        claimPQ_block_deletion_πs ct sp ℓ ρ (some p) a *
          claimPQ_block_deletion_πs ct sp ℓ ρ (some p) a' *
          (if (((⌊(ct.b : ℝ) ^ ct.lexp ℓ * ((claimPQ_block_deletion_a ct sp
              (fun _ => false) : ℝ) * ((a - a' : ℤ) : ℝ) / (ct.b : ℝ) ^ (IntQ.C2.B ct))⌋ : ℤ) :
                ZMod (ct.b ^ ct.lexp ℓ)) = k) then 1 else 0)
      = ∑ q ∈ Finset.range S, ∑ q' ∈ Finset.range S, (S : ℝ)⁻¹ * (S : ℝ)⁻¹ *
          (if (((⌊((ct.b ^ ct.lexp ℓ : ℕ) : ℝ) * ((β * V0) * ((((q : ℕ) : ℤ) - ((q' : ℕ) : ℤ) : ℤ) : ℝ))⌋ : ℤ) :
            ZMod (ct.b ^ ct.lexp ℓ)) = k) then 1 else 0) := by
    rw [hTi]
    simp only [Finset.sum_image (fun a _ b _ h => hinjV h)]
    refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun q' hq' => ?_
    rw [hπ q hq, hπ q' hq']
    congr 4
    rw [hβ]; push_cast; ring
  have hrhs : ∑ a ∈ (Finset.range S).image (fun τ : ℕ => (τ : ℤ)), ∑ a' ∈ (Finset.range S).image (fun τ : ℕ => (τ : ℤ)),
          (((Finset.range S).image (fun τ : ℕ => (τ : ℤ))).card : ℝ)⁻¹ *
            (((Finset.range S).image (fun τ : ℕ => (τ : ℤ))).card : ℝ)⁻¹ *
            (if (((⌊((ct.b ^ ct.lexp ℓ : ℕ) : ℝ) * ((β * V0) * ((a - a' : ℤ) : ℝ))⌋ : ℤ) : ZMod (ct.b ^ ct.lexp ℓ)) = k)
              then 1 else 0)
      = ∑ q ∈ Finset.range S, ∑ q' ∈ Finset.range S, (S : ℝ)⁻¹ * (S : ℝ)⁻¹ *
          (if (((⌊((ct.b ^ ct.lexp ℓ : ℕ) : ℝ) * ((β * V0) * ((((q : ℕ) : ℤ) - ((q' : ℕ) : ℤ) : ℤ) : ℝ))⌋ : ℤ) :
            ZMod (ct.b ^ ct.lexp ℓ)) = k) then 1 else 0) := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    simp only [Finset.sum_image (fun a _ b _ h => hinj h)]
  rw [hlhs, ← hrhs]
  refine hfree.trans ?_
  -- asymptotics
  obtain ⟨Lr, hLrdef⟩ : ∃ Lr : ℝ, Lr = ((ct.b ^ ct.lexp ℓ : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [show ((ct.L ℓ : ℕ) : ℝ) = ((ct.b ^ ct.lexp ℓ : ℕ) : ℝ) from rfl, ← hLrdef]
  have hLr1 : (1 : ℝ) ≤ Lr := by rw [hLrdef]; exact_mod_cast hL1
  have hLr0 : (0 : ℝ) < Lr := by linarith
  have hlog : 0 ≤ Real.logb ct.b ct.Y := Real.logb_nonneg hb1 hY1
  have hLYl : Lr ≤ (ct.Y : ℝ) ^ ℓ := by
    rw [hLrdef]; unfold Ctx.lexp; push_cast
    rw [← Real.rpow_natCast]
    calc (ct.b : ℝ) ^ ((⌊ℓ * Real.logb (ct.b : ℝ) ct.Y⌋₊ : ℕ) : ℝ)
        ≤ (ct.b : ℝ) ^ (ℓ * Real.logb ct.b ct.Y) :=
          Real.rpow_le_rpow_of_exponent_le hb1.le (Nat.floor_le (by positivity))
      _ = (ct.Y : ℝ) ^ ℓ := by
          rw [mul_comm, Real.rpow_mul (by linarith), Real.rpow_logb (by linarith) hb1.ne' hY0]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (ct.Y : ℝ) ^ (1 / 16 : ℝ) := ⟨_, rfl⟩
  have hr2 : 2 ≤ r := by
    have : (2 : ℝ) = ((2 : ℝ) ^ (16 : ℝ)) ^ (1 / 16 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    rw [this, hr]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hY16) (by norm_num)
  have hr0 : 0 < r := by linarith
  have hYr : (ct.Y : ℝ) = r ^ 16 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  have hδr : δ = (r ^ 4)⁻¹ := by
    rw [hδ, hYr, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    have e : ((16 : ℕ) : ℝ) * -(1 / 4 : ℝ) = -((4 : ℕ) : ℝ) := by norm_num
    rw [e, Real.rpow_neg hr0.le, Real.rpow_natCast]
  have hJr : r ^ 8 / 2 ≤ (ct.J : ℝ) := by
    have hs : Real.sqrt (ct.Y : ℝ) = r ^ 8 := by
      rw [hYr, show r ^ 16 = (r ^ 8) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have h1 : r ^ 8 < (ct.J : ℝ) + 1 := by
      have := Real.real_sqrt_lt_nat_sqrt_succ (a := ct.Y)
      rw [hs] at this
      exact_mod_cast this
    have : (2 : ℝ) ≤ r ^ 8 := le_trans hr2 (le_self_pow₀ (by linarith) (by norm_num))
    linarith
  -- `V0 ≤ b r`
  have hV0r : (V0 : ℝ) ≤ ct.b * r := by
    obtain ⟨c, hc⟩ : ∃ c : ℕ, c = ⌈(0.01 : ℝ) * Real.logb ct.b ct.Y⌉₊ := ⟨_, rfl⟩
    have hcr : (c : ℝ) < 0.01 * Real.logb ct.b ct.Y + 1 := by rw [hc]; exact Nat.ceil_lt_add_one (by positivity)
    have hlr : (ct.lexp ℓ : ℝ) ≤ 0.01 * Real.logb ct.b ct.Y := by
      show ((⌊ℓ * Real.logb ct.b ct.Y⌋₊ : ℕ) : ℝ) ≤ 0.01 * Real.logb ct.b ct.Y
      exact (Nat.floor_le (by positivity)).trans (by nlinarith)
    have hres : ((((IntQ.C2.B ct) : ℤ) - c) % (ct.lexp ℓ : ℤ)).toNat < ct.lexp ℓ := by
      have h1 := Int.emod_lt_of_pos (((IntQ.C2.B ct) : ℤ) - c) (show (0 : ℤ) < ct.lexp ℓ by exact_mod_cast hl1)
      have h2 := Int.emod_nonneg (((IntQ.C2.B ct) : ℤ) - c) (show (ct.lexp ℓ : ℤ) ≠ 0 by exact_mod_cast (by omega))
      omega
    have hv0 : ((IntQ.C2.v0 ct) ℓ : ℝ) ≤ 0.02 * Real.logb ct.b ct.Y + 1 := by
      have : (IntQ.C2.v0 ct) ℓ = c + ((((IntQ.C2.B ct) : ℤ) - c) % (ct.lexp ℓ : ℤ)).toNat := by rw [hc]; rfl
      rw [this]; push_cast
      have : (((((IntQ.C2.B ct) : ℤ) - c) % (ct.lexp ℓ : ℤ)).toNat : ℝ) ≤ ct.lexp ℓ := by exact_mod_cast hres.le
      linarith
    have hY02 : (ct.Y : ℝ) ^ (0.02 : ℝ) ≤ r := by
      rw [hr]; exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    have hpow : (ct.b : ℝ) ^ (0.02 * Real.logb ct.b ct.Y + 1) = ct.b * (ct.Y : ℝ) ^ (0.02 : ℝ) := by
      rw [Real.rpow_add (by linarith), Real.rpow_one,
        show (0.02 : ℝ) * Real.logb ct.b ct.Y = Real.logb ct.b ct.Y * 0.02 by ring,
        Real.rpow_mul (by linarith), Real.rpow_logb (by linarith) hb1.ne' hY0, mul_comm]
    calc (V0 : ℝ) = (ct.b : ℝ) ^ (((IntQ.C2.v0 ct) ℓ : ℕ) : ℝ) := by rw [hV0, Real.rpow_natCast]; push_cast; ring
      _ ≤ (ct.b : ℝ) ^ (0.02 * Real.logb ct.b ct.Y + 1) := Real.rpow_le_rpow_of_exponent_le hb1.le hv0
      _ = ct.b * (ct.Y : ℝ) ^ (0.02 : ℝ) := hpow
      _ ≤ ct.b * r := mul_le_mul_of_nonneg_left hY02 (by positivity)
  have hb0 : (0 : ℝ) < ct.b := by linarith
  have hS0 : (0 : ℝ) < S := by exact_mod_cast hS1
  have hSr : r ^ 7 / (2 * ct.b) ≤ (S : ℝ) := by
    have hSV : ct.J ≤ S * V0 := by
      have h1 := Nat.lt_div_mul_add (a := ct.J - 1) (show 0 < V0 by omega)
      rw [hS, Nat.add_mul, one_mul]; omega
    have hSVr : (ct.J : ℝ) ≤ S * V0 := by exact_mod_cast hSV
    have h2 : (S : ℝ) * V0 ≤ S * (ct.b * r) := mul_le_mul_of_nonneg_left hV0r hS0.le
    rw [div_le_iff₀ (by positivity)]
    have h3 : r ^ 7 * (2 * ct.b) / (2 * ct.b) = r ^ 7 := by field_simp
    have h4 : r ^ 8 / 2 ≤ S * (ct.b * r) := by linarith
    nlinarith
  have hlogH : 1 + Real.log ((ct.L ℓ ^ 100 : ℕ) : ℝ) ≤ 17 * r := by
    rw [show ((ct.L ℓ ^ 100 : ℕ) : ℝ) = Lr ^ 100 by rw [hLrdef]; unfold Ctx.L; push_cast; ring,
      Real.log_pow]
    have h1 : Real.log Lr ≤ ℓ * Real.log ct.Y := by
      have := Real.log_le_log hLr0 hLYl
      rwa [Real.log_rpow hY0] at this
    have h2 : Real.log ct.Y ≤ 16 * r := by
      have := Real.log_le_rpow_div hY0.le (show (0 : ℝ) < 1 / 16 by norm_num)
      rw [hr]; linarith [show (ct.Y : ℝ) ^ (1 / 16 : ℝ) / (1 / 16) = 16 * (ct.Y : ℝ) ^ (1 / 16 : ℝ) by ring]
    have h3 : 0 ≤ Real.log ct.Y := Real.log_nonneg hY1
    have h4 : ℓ * Real.log ct.Y ≤ (1 / 100) * Real.log ct.Y := mul_le_mul_of_nonneg_right hℓ h3
    push_cast
    linarith
  have hLr2 : Lr ≤ r ^ 2 := by
    calc Lr ≤ (ct.Y : ℝ) ^ ℓ := hLYl
      _ ≤ (ct.Y : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
      _ = r ^ 2 := by rw [hYr, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; norm_num
  have hlogpos : 0 ≤ Real.log ((ct.L ℓ ^ 100 : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have t2 : 8 / (((ct.L ℓ ^ 100 : ℕ) : ℝ) + 1) ≤ 8 / Lr := by
    apply div_le_div_of_nonneg_left (by norm_num) hLr0
    have : Lr ≤ Lr ^ 100 := le_self_pow₀ hLr1 (by norm_num)
    have e : (((ct.L ℓ ^ 100 : ℕ) : ℝ)) = Lr ^ 100 := by rw [hLrdef]; unfold Ctx.L; push_cast; ring
    rw [e]; linarith
  have t3 : (1 + Real.log ((ct.L ℓ ^ 100 : ℕ) : ℝ)) / (S * δ) ≤ 34 * ct.b / Lr := by
    rw [hδr, div_le_div_iff₀ (by positivity) hLr0]
    have e : r ^ 3 / (2 * ct.b) ≤ (S : ℝ) * (r ^ 4)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have : r ^ 3 / (2 * ct.b) * r ^ 4 = r ^ 7 / (2 * ct.b) := by ring
      rw [this]; exact hSr
    have h1 : (1 + Real.log ((ct.L ℓ ^ 100 : ℕ) : ℝ)) * Lr ≤ 17 * r * r ^ 2 :=
      mul_le_mul hlogH hLr2 hLr0.le (by positivity)
    have h2 : 34 * (ct.b : ℝ) * (r ^ 3 / (2 * ct.b)) = 17 * r * r ^ 2 := by field_simp; ring
    have h3 : 34 * (ct.b : ℝ) * (r ^ 3 / (2 * ct.b)) ≤ 34 * ct.b * ((S : ℝ) * (r ^ 4)⁻¹) :=
      mul_le_mul_of_nonneg_left e (by positivity)
    linarith
  have hρL : (1 : ℝ) ≤ Lr ^ ρ := Real.one_le_rpow hLr1 hρ.le
  calc 1 / Lr + 8 / (((ct.L ℓ ^ 100 : ℕ) : ℝ) + 1) + (1 + Real.log ((ct.L ℓ ^ 100 : ℕ) : ℝ)) / (S * δ)
      ≤ 1 / Lr + 8 / Lr + 34 * ct.b / Lr := by linarith
    _ = (9 + 34 * ct.b) / Lr := by ring
    _ ≤ (9 + 34 * ct.b) * Lr ^ ρ / Lr := by
        apply div_le_div_of_nonneg_right _ hLr0.le
        exact le_mul_of_one_le_right (by positivity) hρL

end

end H4.IntPQ

#print axioms H4.IntPQ.claimPQ_block_deletion_T9_imp_T9glue
#print axioms H4.IntPQ.claimPQ_block_deletion_T9glue_of_proj
#print axioms H4.IntPQ.claimPQ_block_deletion_T9_fails_glued
#print axioms H4.IntPQ.claimPQ_block_deletion_restricted_tests_glue
#print axioms H4.IntPQ.claimPQ_block_deletion_uniform_glue
#print axioms H4.IntPQ.claimPQ_block_deletion_guard_arc_glue
#print axioms H4.IntPQ.claimPQ_block_deletion_step_bottom_glue
