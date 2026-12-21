import DigitSums.H4P.SpecD5.S3_RestStmt
import DigitSums.H4P.SpecD5.S3_Phi
import DigitSums.H4P.SpecD5.S3_SamplingBridge

/-!
# Q13168 (fork): infrastructure for eq:arc-iii (`Step3RestIII`)

Proved here: `chat_poly` (`ĉ_k` is a trigonometric polynomial with frequencies in `[-(b^k-1), 0]`),
`chat_split` (`ĉ_L = ĉ_{L₁} · P₂`).
-/

open Finset
open H4P.SpecHL H4P.SpecD5 H4P.SpecD5.LMS

namespace H4P.SpecD5.LMS.S3

lemma sum_range_mul_split (b m : ℕ) (f : ℕ → ℂ) :
    ∑ n ∈ range (b * m), f n = ∑ a ∈ range b, ∑ r ∈ range m, f (a + b * r) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p : ℕ × ℕ => p.1 + b * p.2) (fun n => (n % b, n / b)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
    obtain ⟨h1, h2⟩ := hp
    calc p.1 + b * p.2 < b + b * p.2 := by omega
      _ = b * (p.2 + 1) := by ring
      _ ≤ b * m := Nat.mul_le_mul_left _ h2
  · intro n hn
    simp only [Finset.mem_product, Finset.mem_range] at hn ⊢
    have hb : 0 < b := by
      rcases Nat.eq_zero_or_pos b with h | h
      · subst h; simp at hn
      · exact h
    refine ⟨Nat.mod_lt _ hb, ?_⟩
    exact (Nat.div_lt_iff_lt_mul hb).2 (by rwa [mul_comm] at hn)
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    have hb : 0 < b := by omega
    ext
    · simp only
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1]
    · simp only
      rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hp.1]; simp
  · intro n _
    simp only
    exact Nat.mod_add_div n b
  · intro p _
    rfl

lemma chat_poly (b : ℕ) (hb : 1 ≤ b) (γ : ℝ) (k : ℕ) :
    ∃ c : ℕ → ℂ, ∀ x : ℝ, chat b γ k x = ∑ r ∈ range (b ^ k), c r * e (-(r : ℝ) * x) := by
  induction k with
  | zero => exact ⟨fun _ => 1, fun x => by
      have h0 : e 0 = 1 := by simpa using e_intCast 0
      simp [chat, h0]⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨fun n => (1 / (b : ℂ)) * e ((n % b : ℕ) * γ) * c (n / b), fun x => ?_⟩
    rw [chat_succ, hc, pow_succ, mul_comm (b ^ k) b, sum_range_mul_split]
    unfold phiB
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine sum_congr rfl (fun a ha => ?_)
    rw [Finset.mul_sum]
    refine sum_congr rfl (fun r hr => ?_)
    have ha' : a < b := Finset.mem_range.1 ha
    have h1 : (a + b * r) % b = a := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha']
    have h2 : (a + b * r) / b = r := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha']; simp
    simp only [h1, h2]
    have h3 : e (-((a + b * r : ℕ) : ℝ) * x) = e (-(a : ℝ) * x) * e (-(r : ℝ) * ((b : ℝ) * x)) := by
      rw [← e_add']; congr 1; push_cast; ring
    have h4 : e ((a : ℝ) * (γ - x)) = e ((a : ℝ) * γ) * e (-(a : ℝ) * x) := by
      rw [← e_add']; congr 1; ring
    rw [h3, h4]; ring

/-- `SamplingNode` for a finset-indexed family. -/
lemma sampling_finset {ι : Type*} (T : Finset ι) (n : ℕ) (c : ℕ → ℂ) (p δ : ℝ) (y x : ι → ℝ)
    (hp : 1 ≤ p) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hsep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → δ ≤ nd (y i - y j)) (hx : ∀ i ∈ T, nd (x i - y i) ≤ δ / 2) :
    ∑ i ∈ T, ‖∑ r ∈ range (n + 1), c r * e (-(r : ℝ) * x i)‖ ^ p ≤
      (δ⁻¹ + 2 * Real.pi * p * n) *
        ∫ t in (0 : ℝ)..1, ‖∑ r ∈ range (n + 1), c r * e (-(r : ℝ) * t)‖ ^ p := by
  classical
  have hS := samplingNode_proved n c p δ T.card (fun i => y ((T.equivFin.symm i).1))
    (fun i => x ((T.equivFin.symm i).1)) hp hδ hδ1 (fun i j hij => by
      refine hsep _ (T.equivFin.symm i).2 _ (T.equivFin.symm j).2 ?_
      intro h
      exact hij (T.equivFin.symm.injective (Subtype.ext h)))
    (fun i => hx _ (T.equivFin.symm i).2)
  have e1 : ∑ i : Fin T.card, ‖∑ r ∈ range (n + 1), c r * e (-(r : ℝ) * x ((T.equivFin.symm i).1))‖ ^ p
      = ∑ i ∈ T, ‖∑ r ∈ range (n + 1), c r * e (-(r : ℝ) * x i)‖ ^ p := by
    rw [Equiv.sum_comp T.equivFin.symm
      (fun j : T => ‖∑ r ∈ range (n + 1), c r * e (-(r : ℝ) * x j.1)‖ ^ p)]
    exact Finset.sum_coe_sort T (fun i => ‖∑ r ∈ range (n + 1), c r * e (-(r : ℝ) * x i)‖ ^ p)
  rw [← e1]
  exact hS


/-- Sampled `p`-th power sum of `ĉ_{L₁}` over `1/N`-separated points. -/
lemma sampling_chat {ι : Type*} (b : ℕ) (hb : 2 ≤ b) (γ p ω CH : ℝ) (hp : 1 ≤ p) (hω : ω ≤ 1)
    (hF : ∀ k : ℕ, 1 ≤ k → ∀ y : ℝ, Fk b γ p k y ≤ CH * (b : ℝ) ^ (ω * k)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (T : Finset ι) (y x : ι → ℝ) (N : ℝ), 1 ≤ N → ∀ L1 : ℕ, 1 ≤ L1 →
    N ≤ (b : ℝ) ^ L1 → (b : ℝ) ^ L1 ≤ b * N →
    (∀ i ∈ T, ∀ j ∈ T, i ≠ j → 1 / N ≤ nd (y i - y j)) →
    (∀ i ∈ T, nd (x i - y i) ≤ 1 / (2 * N)) →
    ∑ i ∈ T, ‖chat b γ L1 (x i)‖ ^ p ≤ A * N ^ ω := by
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  obtain ⟨CH', hCH'⟩ := onestep_integral b γ p ω hb hp ⟨CH, hF⟩
  refine ⟨(1 + 2 * Real.pi * p * b) * |CH'|, by positivity, ?_⟩
  intro T y x N hN L1 hL1 hbN hbN2 hsep hx
  have hN0 : 0 < N := by linarith
  have hI := hCH' L1 hL1
  obtain ⟨c, hc⟩ := chat_poly b (by omega) γ L1
  have hpos : 0 < b ^ L1 := Nat.pow_pos (by omega)
  have hn : b ^ L1 - 1 + 1 = b ^ L1 := Nat.sub_add_cancel hpos
  have hcx : ∀ x : ℝ, chat b γ L1 x = ∑ r ∈ range (b ^ L1 - 1 + 1), c r * e (-(r : ℝ) * x) := by
    intro x; rw [hn]; exact hc x
  have hS := sampling_finset T (b ^ L1 - 1) c p (1 / N) y x hp (by positivity)
    (by rw [div_le_one hN0]; exact hN) hsep (fun i hi => by
      have := hx i hi; rw [show 1 / N / 2 = 1 / (2 * N) by field_simp]; exact this)
  simp_rw [← hcx] at hS
  have hint : ∫ t in (0 : ℝ)..1, ‖chat b γ L1 t‖ ^ p ≤ |CH'| * N ^ (ω - 1) := by
    refine hI.trans ?_
    have h1 : (b : ℝ) ^ ((ω - 1) * (L1 : ℝ)) = ((b : ℝ) ^ L1) ^ (ω - 1) := by
      rw [mul_comm, Real.rpow_mul hbpos.le, Real.rpow_natCast]
    rw [h1]
    have h2 : ((b : ℝ) ^ L1) ^ (ω - 1) ≤ N ^ (ω - 1) :=
      Real.rpow_le_rpow_of_nonpos hN0 hbN (by linarith)
    calc CH' * ((b : ℝ) ^ L1) ^ (ω - 1) ≤ |CH'| * ((b : ℝ) ^ L1) ^ (ω - 1) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |CH'| * N ^ (ω - 1) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have hn' : ((b ^ L1 - 1 : ℕ) : ℝ) ≤ b * N := by
    have : ((b ^ L1 - 1 : ℕ) : ℝ) ≤ ((b ^ L1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
    push_cast at this ⊢; linarith
  have hfac : ((1 / N)⁻¹ + 2 * Real.pi * p * ((b ^ L1 - 1 : ℕ) : ℝ)) ≤ (1 + 2 * Real.pi * p * b) * N := by
    rw [one_div, inv_inv]
    have : 2 * Real.pi * p * ((b ^ L1 - 1 : ℕ) : ℝ) ≤ 2 * Real.pi * p * (b * N) :=
      mul_le_mul_of_nonneg_left hn' (by positivity)
    nlinarith
  refine hS.trans ?_
  have hint0 : 0 ≤ ∫ t in (0 : ℝ)..1, ‖chat b γ L1 t‖ ^ p :=
    intervalIntegral.integral_nonneg (by norm_num) (fun t _ => by positivity)
  calc _ ≤ ((1 + 2 * Real.pi * p * b) * N) * (|CH'| * N ^ (ω - 1)) :=
        mul_le_mul hfac hint hint0 (by positivity)
    _ = (1 + 2 * Real.pi * p * b) * |CH'| * N ^ ω := by
        have : N ^ ω = N * N ^ (ω - 1) := by
          have := Real.rpow_add hN0 1 (ω - 1)
          rw [show (1 : ℝ) + (ω - 1) = ω by ring, Real.rpow_one] at this
          exact this
        rw [this]; ring


/-- Hölder on top of sampling: `∑ ‖ĉ_{L₁}(x_i)‖ ≤ (A · N^{p-1+ω})^{1/p}` when `#T ≤ N`. -/
lemma sum_chat_le {ι : Type*} (b : ℕ) (hb : 2 ≤ b) (γ p ω CH : ℝ) (hp : 1 ≤ p) (hω : ω ≤ 1)
    (hF : ∀ k : ℕ, 1 ≤ k → ∀ y : ℝ, Fk b γ p k y ≤ CH * (b : ℝ) ^ (ω * k)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (T : Finset ι) (y x : ι → ℝ) (N : ℝ), 1 ≤ N → ∀ L1 : ℕ, 1 ≤ L1 →
    N ≤ (b : ℝ) ^ L1 → (b : ℝ) ^ L1 ≤ b * N → (T.card : ℝ) ≤ N →
    (∀ i ∈ T, ∀ j ∈ T, i ≠ j → 1 / N ≤ nd (y i - y j)) →
    (∀ i ∈ T, nd (x i - y i) ≤ 1 / (2 * N)) →
    ∑ i ∈ T, ‖chat b γ L1 (x i)‖ ≤ (A * N ^ (p - 1 + ω)) ^ (1 / p) := by
  obtain ⟨A, hA0, hA⟩ := sampling_chat (ι := ι) b hb γ p ω CH hp hω hF
  refine ⟨A, hA0, ?_⟩
  intro T y x N hN L1 hL1 hbN hbN2 hcard hsep hx
  have hN0 : 0 < N := by linarith
  have h1 := hA T y x N hN L1 hL1 hbN hbN2 hsep hx
  have h2 := Real.rpow_sum_le_const_mul_sum_rpow T (fun i => ‖chat b γ L1 (x i)‖) hp
  simp only [abs_norm] at h2
  have h3 : (T.card : ℝ) ^ (p - 1) ≤ N ^ (p - 1) :=
    Real.rpow_le_rpow (by positivity) hcard (by linarith)
  have hsum0 : 0 ≤ ∑ i ∈ T, ‖chat b γ L1 (x i)‖ := sum_nonneg (fun i _ => norm_nonneg _)
  have h4 : (∑ i ∈ T, ‖chat b γ L1 (x i)‖) ^ p ≤ A * N ^ (p - 1 + ω) := by
    refine h2.trans ?_
    have hS0 : 0 ≤ ∑ i ∈ T, ‖chat b γ L1 (x i)‖ ^ p := sum_nonneg (fun i _ => by positivity)
    calc (T.card : ℝ) ^ (p - 1) * ∑ i ∈ T, ‖chat b γ L1 (x i)‖ ^ p
        ≤ N ^ (p - 1) * (A * N ^ ω) :=
          mul_le_mul h3 h1 hS0 (by positivity)
      _ = A * N ^ (p - 1 + ω) := by rw [Real.rpow_add hN0]; ring
  have hp0 : 0 < p := by linarith
  calc ∑ i ∈ T, ‖chat b γ L1 (x i)‖
      = ((∑ i ∈ T, ‖chat b γ L1 (x i)‖) ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul hsum0, mul_one_div_cancel hp0.ne', Real.rpow_one]
    _ ≤ (A * N ^ (p - 1 + ω)) ^ (1 / p) :=
        Real.rpow_le_rpow (by positivity) h4 (by positivity)


lemma chat_split_le (b : ℕ) (γ κ Cκ : ℝ)
    (hsup : ∀ (i₀ k : ℕ) (x : ℝ), ‖∏ i ∈ Finset.Ico i₀ (i₀ + k), phiB b (γ - (b : ℝ) ^ i * x)‖ ≤
        Cκ * (b : ℝ) ^ (-(κ * k)))
    (L1 L : ℕ) (hL : L1 ≤ L) (x : ℝ) :
    ‖chat b γ L x‖ ≤ ‖chat b γ L1 x‖ * (Cκ * (b : ℝ) ^ (-(κ * ((L - L1 : ℕ) : ℝ)))) := by
  have h1 : chat b γ L x = chat b γ L1 x * ∏ i ∈ Finset.Ico L1 L, phiB b (γ - (b : ℝ) ^ i * x) := by
    unfold chat
    rw [Finset.prod_range_mul_prod_Ico _ hL]
  rw [h1, norm_mul]
  have := hsup L1 (L - L1) x
  rw [show L1 + (L - L1) = L by omega] at this
  exact mul_le_mul_of_nonneg_left this (norm_nonneg _)


/-- Fibre decomposition: `∑_h f g ≤ ∑_{keys k} M_k ∑_{h in fibre k} g` when `f ≤ M ∘ key`. -/
lemma sum_fiber_le {ι κ : Type*} [DecidableEq κ] (H : Finset ι) (key : ι → κ) (f g : ι → ℝ)
    (M : κ → ℝ) (hg : ∀ h ∈ H, 0 ≤ g h) (hf : ∀ h ∈ H, f h ≤ M (key h)) :
    ∑ h ∈ H, f h * g h ≤ ∑ k ∈ H.image key, M k * ∑ h ∈ H.filter (fun h => key h = k), g h := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := H) (t := H.image key) (g := key)
    (fun h hh => Finset.mem_image_of_mem _ hh)]
  refine sum_le_sum (fun k _ => ?_)
  rw [Finset.mul_sum]
  refine sum_le_sum (fun h hh => ?_)
  have hh' := Finset.mem_filter.1 hh
  have := hf h hh'.1
  rw [hh'.2] at this
  exact mul_le_mul_of_nonneg_right this (hg h hh'.1)


/-- `nd (m / n) ≥ 1/n` when `n ∤ m`. -/
lemma nd_int_div_ge (m : ℤ) (n : ℕ) (hn : 1 ≤ n) (hm : ¬ (n : ℤ) ∣ m) :
    1 / (n : ℝ) ≤ nd ((m : ℝ) / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold nd
  set r := round ((m : ℝ) / n) with hr
  have hne : m - (n : ℤ) * r ≠ 0 := by
    intro h; apply hm; exact ⟨r, by linarith⟩
  have h1 : (1 : ℝ) ≤ |((m - (n : ℤ) * r : ℤ) : ℝ)| := by
    have := Int.one_le_abs hne
    exact_mod_cast this
  have h2 : (m : ℝ) / n - r = ((m - (n : ℤ) * r : ℤ) : ℝ) / n := by
    push_cast; field_simp
  rw [h2, abs_div, abs_of_pos hn0, div_le_div_iff_of_pos_right hn0]
  exact h1

/-- Farey separation: distinct points `a/q ≠ a'/q'` (mod 1) with coprime numerators are
`1/(q q')`-separated in `nd`. -/
lemma farey_nd (q q' : ℕ) (a a' : ℤ) (hq : 1 ≤ q) (hq' : 1 ≤ q') (hc : IsCoprime a (q : ℤ))
    (hc' : IsCoprime a' (q' : ℤ)) (hne : ¬ (q = q' ∧ (q : ℤ) ∣ a - a')) :
    1 / ((q : ℝ) * q') ≤ nd ((a : ℝ) / q - (a' : ℝ) / q') := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hq0' : (q' : ℝ) ≠ 0 := by positivity
  have hrw : (a : ℝ) / q - (a' : ℝ) / q' = ((a * q' - a' * q : ℤ) : ℝ) / ((q * q' : ℕ) : ℝ) := by
    push_cast; field_simp
  rw [hrw, show ((q : ℝ) * q') = ((q * q' : ℕ) : ℝ) by push_cast; rfl]
  refine nd_int_div_ge _ _ (Nat.mul_pos hq hq') ?_
  intro hdvd
  apply hne
  push_cast at hdvd
  obtain ⟨t, ht⟩ := hdvd
  have h1 : (q : ℤ) ∣ (q' : ℤ) * a := ⟨(q' : ℤ) * t + a', by linarith⟩
  have h2 : (q' : ℤ) ∣ (q : ℤ) * a' := ⟨a - (q : ℤ) * t, by linarith⟩
  have h3 : (q : ℤ) ∣ q' := hc.symm.dvd_of_dvd_mul_right h1
  have h4 : (q' : ℤ) ∣ q := hc'.symm.dvd_of_dvd_mul_right h2
  have h5 : q = q' := Nat.dvd_antisymm (Int.natCast_dvd_natCast.1 h3) (Int.natCast_dvd_natCast.1 h4)
  subst h5
  refine ⟨rfl, ⟨t, ?_⟩⟩
  have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have : (q : ℤ) * (a - a') = (q : ℤ) * ((q : ℤ) * t) := by linarith
  exact mul_left_cancel₀ hqz this


open H4P.HL.D.G10 (Gw) in
/-- Structure of `Mvec`: zero, or `c_q • W[t^{(η)}]` for a major-arc pair, with norm bound
`‖M‖ ≤ φ(q)⁻¹ √(6X) B` for any uniform window bound `B` of `t^{(η)}`. -/
lemma Mvec_cases (X : ℝ) (U : ℕ) (ϑ : ℝ) (hUX : (U : ℝ) ≤ X) (hX : 1 ≤ X) :
    Mvec X U ϑ = 0 ∨ ∃ q : ℕ, ∃ a : ℤ, MajP U ϑ (q, a) ∧
      ∀ B : ℝ, 0 ≤ B → (∀ m, ‖Gw (lmsSet X) (tseq (ϑ - (a : ℝ) / q)) U m‖ ≤ B) →
        ‖Mvec X U ϑ‖ ≤ (1 / (Nat.totient q : ℝ)) * Real.sqrt (6 * X) * B := by
  classical
  by_cases hex : ∃ p : ℕ × ℤ, MajP U ϑ p
  · right
    refine ⟨(Classical.choose hex).1, (Classical.choose hex).2, Classical.choose_spec hex, ?_⟩
    intro B hB hw
    have hq1 : 1 ≤ (Classical.choose hex).1 := (Classical.choose_spec hex).1
    have h1 := wt_sq_le X U _ B hB hUX hX hw
    have h2 : ‖wv (lmsSet X) (tseq (ϑ - ((Classical.choose hex).2 : ℝ) / (Classical.choose hex).1)) U
        (⌊4 * X⌋₊ + 1 + U)‖ ≤ Real.sqrt (6 * X) * B := by
      have : ‖wv (lmsSet X) (tseq (ϑ - ((Classical.choose hex).2 : ℝ) / (Classical.choose hex).1)) U
          (⌊4 * X⌋₊ + 1 + U)‖ ≤ Real.sqrt (6 * X * B ^ 2) := Real.le_sqrt_of_sq_le h1
      rwa [Real.sqrt_mul (by linarith), Real.sqrt_sq hB] at this
    unfold Mvec
    rw [dif_pos hex, norm_smul]
    calc _ ≤ (1 / (Nat.totient (Classical.choose hex).1 : ℝ)) *
          ‖wv (lmsSet X) (tseq (ϑ - ((Classical.choose hex).2 : ℝ) / (Classical.choose hex).1)) U
            (⌊4 * X⌋₊ + 1 + U)‖ :=
          mul_le_mul_of_nonneg_right (norm_c_le_inv _ hq1) (norm_nonneg _)
      _ ≤ (1 / (Nat.totient (Classical.choose hex).1 : ℝ)) * (Real.sqrt (6 * X) * B) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  · left
    unfold Mvec
    rw [dif_neg hex]


lemma nd_eq_abs_le (η : ℝ) (h : |η| ≤ 1 / 2) : nd η = |η| := by
  unfold nd
  have hle : |η - round η| ≤ |η - 0| := by
    have := round_le η 0
    simpa using this
  have hge : |η| ≤ |η - round η| := by
    by_cases hk : round η = 0
    · rw [hk]; simp
    · have hk1 : (1 : ℝ) ≤ |(round η : ℝ)| := by
        have := Int.one_le_abs hk
        exact_mod_cast this
      have := abs_sub_abs_le_abs_sub (round η : ℝ) η
      rw [abs_sub_comm] at this
      linarith
  simp at hle
  linarith


open H4P.HL.D.G10 (Gw) in
/-- window bound of `t^{(η)}` on `|η| ≤ 1/2`, `η ≠ 0`: `min(U, 1/(2|η|))`. -/
lemma Gw_t_le_min (X η : ℝ) (U m : ℕ) (h : |η| ≤ 1 / 2) (hη : η ≠ 0) :
    ‖Gw (lmsSet X) (tseq η) U m‖ ≤ min (U : ℝ) (1 / (2 * |η|)) := by
  have hnd : nd η = |η| := nd_eq_abs_le η h
  have hpos : 0 < nd η := by rw [hnd]; exact abs_pos.2 hη
  refine le_min (Gw_t_le_U X η U m) ?_
  have := Gw_t_le_inv X η U m hpos
  rwa [hnd] at this

#print axioms chat_poly
#print axioms sampling_chat
#print axioms sum_chat_le
#print axioms chat_split_le
#print axioms sum_fiber_le
#print axioms farey_nd
#print axioms Mvec_cases
#print axioms Gw_t_le_min

end H4P.SpecD5.LMS.S3
