import DigitSums.H4P.HL.E.TZPrintedRep
import DigitSums.H4P.HL.E.R9f_CFZBox

/-!
# Energy increment for the tuple form of [TZ18, Thm 2.6]

* `csg_avg`: for `1`-bounded `f_ω` and any `u`,
  `|E_x u(x) E_h 𝒟_h((f_ω))(x)|^{2^D} ≤ E_x u(x) E_h 𝒟_h(u)(x)` (Cauchy–Schwarz–Gowers
  `CFZBox.boxInner_gcs` for each `h`, then Jensen in `h`).
* `energy_iter`: the energy-increment iteration of the proof of [TZ18, Thm 2.6] (tex l.562–626),
  with the dictionary of single products of `≤ K₁` duals `𝒟^{D_*}_{q[L]}` in place of the
  `U^{D_*}` test of [TZ18, (2.8)], and polynomial truncation (Weierstrass) of the iterates.
-/

open Finset

namespace H4P.HL.E.TZPrinted

open H4P.HL.E.R9f.CFZBox (avg avg_add avg_sub avg_const_mul avg_comm avg_nonneg avg_le_avg
  abs_avg_le avg_sq_ge_sq_avg boxDualGen boxInner boxPow avg_mul_boxDualGen_eq_boxInner
  boxInner_gcs abs_boxPow_le_one boxPow_nonneg avg_cauchy_schwarz avg_const_le_one diffAvg)

variable {N : ℕ}

/-! ### Averages -/

theorem avg_sum {α ι : Type*} (S : Finset α) (T : Finset ι) (f : ι → α → ℝ) :
    avg S (fun x => ∑ i ∈ T, f i x) = ∑ i ∈ T, avg S (f i) := by
  unfold avg; rw [sum_comm, mul_sum]

theorem avg_pow_two_pow_le {α : Type*} (S : Finset α) (g : α → ℝ) (hg : ∀ x, 0 ≤ g x) (k : ℕ) :
    avg S g ^ (2 ^ k) ≤ avg S (fun x => g x ^ (2 ^ k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h0 : 0 ≤ avg S g ^ (2 ^ k) := pow_nonneg (avg_nonneg fun x _ => hg x) _
    calc avg S g ^ (2 ^ (k + 1)) = (avg S g ^ (2 ^ k)) ^ 2 := by rw [← pow_mul, pow_succ]
      _ ≤ (avg S (fun x => g x ^ (2 ^ k))) ^ 2 := pow_le_pow_left₀ h0 ih 2
      _ ≤ avg S (fun x => (g x ^ (2 ^ k)) ^ 2) := avg_sq_ge_sq_avg _ _
      _ = avg S (fun x => g x ^ (2 ^ (k + 1))) := by
          congr 1; ext x; rw [← pow_mul, pow_succ]

theorem energy_sub [NeZero N] (u w : ZMod N → ℝ) (t : ℝ) :
    avg univ (fun x => (u x - t * w x) ^ 2) =
      avg univ (fun x => u x ^ 2) - 2 * t * avg univ (fun x => u x * w x) +
        t ^ 2 * avg univ (fun x => w x ^ 2) := by
  have e : (fun x => (u x - t * w x) ^ 2) =
      fun x => (u x ^ 2 - (2 * t) * (u x * w x)) + t ^ 2 * w x ^ 2 := by ext x; ring
  rw [e, avg_add, avg_sub, avg_const_mul, avg_const_mul]

/-! ### Cauchy–Schwarz–Gowers for averaged tuple duals -/

theorem boxDualGen_smul_const {m : ℕ} (a : Fin m → ℤ) (S : Fin m → Finset ℤ) (c : ℝ)
    (v : ZMod N → ℝ) (x : ZMod N) :
    boxDualGen a S (fun _ y => c * v y) x = c ^ (2 ^ m - 1) * boxDualGen a S (fun _ => v) x := by
  unfold boxDualGen diffAvg
  rw [← avg_const_mul]
  congr 1; ext p
  dsimp only
  rw [prod_mul_distrib, prod_const, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

theorem csg_avg [NeZero N] {D : ℕ} (hD : 1 ≤ D) {ι : Type*} (Hs : Finset ι)
    (a : ι → Fin D → ℤ) (S : Fin D → Finset ℤ) (f : (Fin D → Bool) → ZMod N → ℝ)
    (hf : ∀ ω y, |f ω y| ≤ 1) (u : ZMod N → ℝ) :
    |avg univ (fun x => u x * avg Hs (fun h => boxDualGen (a h) S f x))| ^ (2 ^ D) ≤
      avg univ (fun x => u x * avg Hs (fun h => boxDualGen (a h) S (fun _ => u) x)) := by
  have hswap : ∀ G : (Fin D → Bool) → ZMod N → ℝ,
      avg univ (fun x => u x * avg Hs (fun h => boxDualGen (a h) S G x)) =
        avg Hs (fun h => boxInner (a h) S (Function.update G (fun _ => false) u)) := by
    intro G
    have : (fun x => u x * avg Hs (fun h => boxDualGen (a h) S G x)) =
        fun x => avg Hs (fun h => u x * boxDualGen (a h) S G x) := by
      ext x; rw [avg_const_mul]
    rw [this, avg_comm]
    congr 1; ext h
    exact avg_mul_boxDualGen_eq_boxInner (a h) S u G
  rw [hswap, hswap]
  have hupd : Function.update (fun _ : Fin D → Bool => u) (fun _ => false) u = fun _ => u :=
    Function.update_eq_self _ _
  rw [hupd]
  have hpt : ∀ h, |boxInner (a h) S (Function.update f (fun _ => false) u)| ^ (2 ^ D) ≤
      boxPow (a h) S u := by
    intro h
    refine (boxInner_gcs (a h) S _).trans ?_
    rw [← mul_prod_erase univ (fun ω => |boxPow (a h) S (Function.update f (fun _ => false) u ω)|)
      (mem_univ (fun _ : Fin D => false))]
    rw [Function.update_self]
    have h1 : ∏ ω ∈ univ.erase (fun _ : Fin D => false),
        |boxPow (a h) S (Function.update f (fun _ => false) u ω)| ≤ 1 := by
      refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun ω hω => ?_
      rw [Function.update_of_ne (mem_erase.1 hω).1]
      exact abs_boxPow_le_one _ _ _ (hf ω)
    calc |boxPow (a h) S u| * _ ≤ |boxPow (a h) S u| * 1 :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = boxPow (a h) S u := by rw [mul_one, abs_of_nonneg (boxPow_nonneg hD _ _ _)]
  calc |avg Hs (fun h => boxInner (a h) S (Function.update f (fun _ => false) u))| ^ (2 ^ D)
      ≤ avg Hs (fun h => |boxInner (a h) S (Function.update f (fun _ => false) u)|) ^ (2 ^ D) :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_avg_le _ _) _
    _ ≤ avg Hs (fun h => |boxInner (a h) S (Function.update f (fun _ => false) u)| ^ (2 ^ D)) :=
        avg_pow_two_pow_le _ _ (fun _ => abs_nonneg _) _
    _ ≤ avg Hs (fun h => boxInner (a h) S (fun _ => u)) := avg_le_avg fun h _ => hpt h

/-! ### Truncation -/

/-- `t ↦ max(-1, min(t, 1))`. -/
noncomputable def clamp1 (t : ℝ) : ℝ := max (-1) (min t 1)

theorem continuous_clamp1 : Continuous clamp1 :=
  continuous_const.max (continuous_id.min continuous_const)

theorem trunc_pt {F y σ₀ : ℝ} {p : Polynomial ℝ} (hF : |F| ≤ 1) (hy : |y| ≤ 3) (hσ0 : 0 ≤ σ₀)
    (hσ1 : σ₀ ≤ 1) (hp : ∀ t ∈ Set.Icc (-3 : ℝ) 3, |p.eval t - clamp1 t| < σ₀) :
    (F - p.eval y) ^ 2 ≤ (F - y) ^ 2 + 9 * σ₀ ∧ |p.eval y| ≤ 2 := by
  have hyI : y ∈ Set.Icc (-3 : ℝ) 3 := ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
  have hpy := (hp y hyI).le
  have hF' := abs_le.1 hF
  have hc : (F - clamp1 y) ^ 2 ≤ (F - y) ^ 2 ∧ |clamp1 y| ≤ 1 := by
    unfold clamp1
    rcases le_total y 1 with h1 | h1
    · rw [min_eq_left h1]
      rcases le_total (-1) y with h2 | h2
      · rw [max_eq_right h2]; exact ⟨le_rfl, abs_le.2 ⟨h2, h1⟩⟩
      · rw [max_eq_left h2]; exact ⟨by nlinarith, by norm_num⟩
    · rw [min_eq_right h1, max_eq_right (by norm_num)]; exact ⟨by nlinarith, by norm_num⟩
  have hcabs := abs_le.1 hc.2
  have hd := abs_le.1 hpy
  refine ⟨?_, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have e1 : |F - clamp1 y| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have e2 : |F - p.eval y| ≤ |F - clamp1 y| + σ₀ := by
    calc |F - p.eval y| = |(F - clamp1 y) - (p.eval y - clamp1 y)| := by ring_nf
      _ ≤ |F - clamp1 y| + |p.eval y - clamp1 y| := abs_sub _ _
      _ ≤ |F - clamp1 y| + σ₀ := by linarith
  calc (F - p.eval y) ^ 2 = |F - p.eval y| ^ 2 := (sq_abs _).symm
    _ ≤ (|F - clamp1 y| + σ₀) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) e2 2
    _ = |F - clamp1 y| ^ 2 + 2 * σ₀ * |F - clamp1 y| + σ₀ ^ 2 := by ring
    _ ≤ (F - y) ^ 2 + 2 * σ₀ * 2 + σ₀ := by
        rw [sq_abs]
        have : σ₀ ^ 2 ≤ σ₀ := by nlinarith
        nlinarith [hc.1]
    _ ≤ (F - y) ^ 2 + 9 * σ₀ := by linarith

/-! ### The iteration -/

theorem repEv_one_term {Dstar : ℕ} {L : ℝ} (t : ℝ) (fl : List (ℕ × (ZMod N → ℝ))) (x : ZMod N) :
    repEv Dstar L [(t, fl)] x = t * prodEv Dstar L fl x := by
  simp [repEv]

/-- Size recursion of the iterates. -/
noncomputable def szStep (p : Polynomial ℝ) (K₁ : ℕ) (ab : ℕ × ℕ) : ℕ × ℕ :=
  (ab.1 + polyC (fun m => p.coeff m) (2 * ab.1 + 1) (p.natDegree + 1),
    ab.2 + (p.natDegree + 1) * (ab.2 + K₁))

noncomputable def sz (p : Polynomial ℝ) (K₁ : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 => szStep p K₁ (sz p K₁ n)

/-- The stopping condition: `u = F - F̃` is `δ₂`-orthogonal to `F̃` and `δ'`-orthogonal to every
product of at most `K₁` duals `𝒟^{D_*}_{q[L]}(g)`. -/
def Term [NeZero N] (Dstar : ℕ) (L qmax : ℝ) (K₁ : ℕ) (δ' δ₂ : ℝ) (F Ft : ZMod N → ℝ) : Prop :=
  |avg univ (fun x => (F x - Ft x) * Ft x)| ≤ δ₂ ∧
    ∀ fl : List (ℕ × (ZMod N → ℝ)), fl.length ≤ K₁ → (∀ qg ∈ fl, FacOK qmax qg) →
      |avg univ (fun x => (F x - Ft x) * prodEv Dstar L fl x)| ≤ δ'

set_option maxHeartbeats 800000 in
theorem energy_iter [NeZero N] (Dstar : ℕ) (L qmax : ℝ) (F : ZMod N → ℝ) (hF : ∀ x, |F x| ≤ 1)
    (K₁ : ℕ) {δ' δ₂ δ₃ σ₀ : ℝ} (hδ₃ : 0 < δ₃) (hδ₃' : δ₃ ≤ δ') (hδ₃₂ : 4 * δ₃ ≤ δ₂)
    (hδ₃1 : δ₃ ≤ 1 / 2) (hσ0 : 0 ≤ σ₀) (hσ1 : σ₀ ≤ 1) (hσδ : 18 * σ₀ ≤ δ₃ ^ 2)
    (p : Polynomial ℝ) (hp : ∀ t ∈ Set.Icc (-3 : ℝ) 3, |p.eval t - clamp1 t| < σ₀) (n : ℕ) :
    ∃ l : List (ℝ × List (ℕ × (ZMod N → ℝ))), RepOK qmax (sz p K₁ n).1 (sz p K₁ n).2 l ∧
      (∀ x, |repEv Dstar L l x| ≤ 2) ∧
      (avg univ (fun x => (F x - repEv Dstar L l x) ^ 2) ≤ 1 - n * (δ₃ ^ 2 / 2) ∨
        Term Dstar L qmax K₁ δ' δ₂ F (repEv Dstar L l)) := by
  induction n with
  | zero =>
    refine ⟨[], repOK_nil _ _, fun x => by simp [repEv_nil], Or.inl ?_⟩
    simp only [repEv_nil, sub_zero, CharP.cast_eq_zero, zero_mul, sub_zero]
    refine (avg_le_avg fun x _ => ?_).trans (avg_const_le_one _)
    have := abs_le.1 (hF x); nlinarith
  | succ n ih =>
    obtain ⟨l, hl, hl2, hE | hT⟩ := ih
    swap
    · refine ⟨l, hl.mono ?_ ?_, hl2, Or.inr hT⟩
      · simp only [sz, szStep]; exact Nat.le_add_right _ _
      · simp only [sz, szStep]; exact Nat.le_add_right _ _
    by_cases hT : Term Dstar L qmax K₁ δ' δ₂ F (repEv Dstar L l)
    · refine ⟨l, hl.mono ?_ ?_, hl2, Or.inr hT⟩
      · simp only [sz, szStep]; exact Nat.le_add_right _ _
      · simp only [sz, szStep]; exact Nat.le_add_right _ _
    set a := (sz p K₁ n).1
    set b := (sz p K₁ n).2
    set Ft := repEv Dstar L l
    set u : ZMod N → ℝ := fun x => F x - Ft x
    -- a step `y` with smaller energy, `|y| ≤ 3`, represented in size `(2a+1, b+K₁)`
    obtain ⟨ly, hly, hy3, hyE⟩ : ∃ ly : List (ℝ × List (ℕ × (ZMod N → ℝ))),
        RepOK qmax (2 * a + 1) (b + K₁) ly ∧ (∀ x, |repEv Dstar L ly x| ≤ 3) ∧
        avg univ (fun x => (F x - repEv Dstar L ly x) ^ 2) ≤
          avg univ (fun x => (F x - Ft x) ^ 2) - δ₃ ^ 2 := by
      unfold Term at hT
      rw [not_and_or] at hT
      rcases hT with h1 | h2
      · -- case 1: `|⟨u, F̃⟩| > δ₂`
        push Not at h1
        set s : ℝ := if 0 ≤ avg univ (fun x => u x * Ft x) then δ₃ else -δ₃
        have hs : |s| = δ₃ := by simp only [s]; split_ifs <;> simp [abs_of_pos hδ₃]
        have hsu : s * avg univ (fun x => u x * Ft x) = δ₃ * |avg univ (fun x => u x * Ft x)| := by
          simp only [s]; split_ifs with h
          · rw [abs_of_nonneg h]
          · rw [abs_of_neg (lt_of_not_ge h)]; ring
        refine ⟨l ++ smulL s l, ((repOK_append hl (repOK_smulL (by rw [hs]; linarith) hl)).mono
          (by omega) (by rw [max_self]; omega)), fun x => ?_, ?_⟩
        · rw [repEv_append, repEv_smulL]
          have := hl2 x
          calc |Ft x + s * Ft x| ≤ |Ft x| + |s| * |Ft x| := by
                rw [← abs_mul]; exact abs_add_le _ _
            _ ≤ 2 + (1 / 2) * 2 := by
                rw [hs]; nlinarith [abs_nonneg (Ft x)]
            _ ≤ 3 := by norm_num
        · have e : (fun x => (F x - repEv Dstar L (l ++ smulL s l) x) ^ 2) =
              fun x => (u x - s * Ft x) ^ 2 := by
            ext x; rw [repEv_append, repEv_smulL]; simp only [u]; ring
          rw [e, energy_sub]
          have hFt2 : avg univ (fun x => Ft x ^ 2) ≤ 4 := by
            have : avg univ (fun x => Ft x ^ 2) ≤ avg univ (fun _ => (4 : ℝ)) :=
              avg_le_avg fun x _ => by have := abs_le.1 (hl2 x); nlinarith
            refine this.trans ?_
            have h4 : avg univ (fun _ : ZMod N => (4 : ℝ)) = 4 * avg univ (fun _ : ZMod N => (1 : ℝ)) := by
              rw [← avg_const_mul]; simp
            rw [h4]; nlinarith [avg_const_le_one (univ : Finset (ZMod N))]
          have hs2 : s ^ 2 = δ₃ ^ 2 := by rw [← sq_abs, hs]
          have hgt : δ₂ < |avg univ (fun x => u x * Ft x)| := h1
          rw [mul_assoc, hsu, hs2]
          nlinarith
      · -- case 2: some product `G` with `|⟨u, G⟩| > δ'`
        push Not at h2
        obtain ⟨fl, hfl, hflOK, hgt⟩ := h2
        set G := prodEv Dstar L fl
        set t : ℝ := if 0 ≤ avg univ (fun x => u x * G x) then δ₃ else -δ₃
        have ht : |t| = δ₃ := by simp only [t]; split_ifs <;> simp [abs_of_pos hδ₃]
        have htu : t * avg univ (fun x => u x * G x) = δ₃ * |avg univ (fun x => u x * G x)| := by
          simp only [t]; split_ifs with h
          · rw [abs_of_nonneg h]
          · rw [abs_of_neg (lt_of_not_ge h)]; ring
        have hG1 : ∀ x, |G x| ≤ 1 := abs_prodEv_le hflOK
        refine ⟨l ++ [(t, fl)], (repOK_append hl
          (⟨by simp, fun t' ht' => by
            simp at ht'; subst ht'; exact ⟨by rw [ht]; linarith, hfl, hflOK⟩⟩ :
            RepOK qmax 1 K₁ [(t, fl)])).mono (by omega) (max_le (by omega) (by omega)),
          fun x => ?_, ?_⟩
        · have e : repEv Dstar L (l ++ [(t, fl)]) x = Ft x + t * G x := by
            rw [repEv_append, repEv_one_term]
          rw [e]
          calc |Ft x + t * G x| ≤ |Ft x| + |t| * |G x| := by
                rw [← abs_mul]; exact abs_add_le _ _
            _ ≤ 2 + (1 / 2) * 1 := by
                rw [ht]; nlinarith [hl2 x, hG1 x, abs_nonneg (G x)]
            _ ≤ 3 := by norm_num
        · have e : (fun x => (F x - repEv Dstar L (l ++ [(t, fl)]) x) ^ 2) =
              fun x => (u x - t * G x) ^ 2 := by
            ext x; rw [repEv_append, repEv_one_term]; simp only [u]; ring
          rw [e, energy_sub]
          have hG2 : avg univ (fun x => G x ^ 2) ≤ 1 := by
            refine (avg_le_avg fun x _ => ?_).trans (avg_const_le_one _)
            have := abs_le.1 (hG1 x); nlinarith
          have ht2 : t ^ 2 = δ₃ ^ 2 := by rw [← sq_abs, ht]
          have hgt' : δ' < |avg univ (fun x => u x * G x)| := hgt
          rw [mul_assoc, htu, ht2]
          nlinarith
    -- truncate
    refine ⟨evalL p ly, (repOK_evalL p hly).mono ?_ ?_, fun x => ?_, Or.inl ?_⟩
    · show polyC _ (2 * a + 1) _ ≤ a + polyC _ (2 * a + 1) _
      exact Nat.le_add_left _ _
    · show (p.natDegree + 1) * (b + K₁) ≤ b + (p.natDegree + 1) * (b + K₁)
      exact Nat.le_add_left _ _
    · rw [repEv_evalL]; exact (trunc_pt (hF x) (hy3 x) hσ0 hσ1 hp).2
    · have hpt : ∀ x, (F x - repEv Dstar L (evalL p ly) x) ^ 2 ≤
          (F x - repEv Dstar L ly x) ^ 2 + 9 * σ₀ := fun x => by
        rw [repEv_evalL]; exact (trunc_pt (hF x) (hy3 x) hσ0 hσ1 hp).1
      have h1 := avg_le_avg (S := (univ : Finset (ZMod N))) fun x _ => hpt x
      rw [avg_add] at h1
      have h9 : avg univ (fun _ : ZMod N => 9 * σ₀) = 9 * σ₀ :=
        H4P.HL.E.R9f.CFZBox.avg_const univ_nonempty _
      push_cast
      nlinarith

/-- After `n` steps with `1 < n δ₃²/2` the stopping condition holds. -/
theorem energy_final [NeZero N] (Dstar : ℕ) (L qmax : ℝ) (F : ZMod N → ℝ)
    (hF : ∀ x, |F x| ≤ 1) (K₁ : ℕ) {δ' δ₂ δ₃ σ₀ : ℝ} (hδ₃ : 0 < δ₃) (hδ₃' : δ₃ ≤ δ')
    (hδ₃₂ : 4 * δ₃ ≤ δ₂) (hδ₃1 : δ₃ ≤ 1 / 2) (hσ0 : 0 ≤ σ₀) (hσ1 : σ₀ ≤ 1)
    (hσδ : 18 * σ₀ ≤ δ₃ ^ 2) (p : Polynomial ℝ)
    (hp : ∀ t ∈ Set.Icc (-3 : ℝ) 3, |p.eval t - clamp1 t| < σ₀) (n : ℕ)
    (hn : 1 < n * (δ₃ ^ 2 / 2)) :
    ∃ l : List (ℝ × List (ℕ × (ZMod N → ℝ))), RepOK qmax (sz p K₁ n).1 (sz p K₁ n).2 l ∧
      (∀ x, |repEv Dstar L l x| ≤ 2) ∧ Term Dstar L qmax K₁ δ' δ₂ F (repEv Dstar L l) := by
  obtain ⟨l, hl, hl2, hE | hT⟩ :=
    energy_iter Dstar L qmax F hF K₁ hδ₃ hδ₃' hδ₃₂ hδ₃1 hσ0 hσ1 hσδ p hp n
  · have : 0 ≤ avg univ (fun x => (F x - repEv Dstar L l x) ^ 2) :=
      avg_nonneg fun _ _ => sq_nonneg _
    linarith
  · exact ⟨l, hl, hl2, hT⟩

end H4P.HL.E.TZPrinted
