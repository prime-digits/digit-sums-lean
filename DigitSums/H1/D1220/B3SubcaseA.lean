import DigitSums.H1.D1220.B3PerCyl

/-!
# D1220 / (b3): `Node_PCSubcaseA` (Paper 1 v4.3, l.1949-1966) -- PROVED

For a frequency `θ = Σ_{j∈S} c_j/(r_0 b^j)` of the shape left by Step 2 and a Dirichlet
approximation `a_1/v_1` of `α = b^l θ` with `v_1 ≤ V_0 = e^{√n}`:
* `gap_dvd`, `gap_eventually` (l.1952-1957): an `S`-free block of length `G = ⌈2√n⌉` gives
  `v_1 ∣ r_0 b^k`, hence `(q, v_1) = 1` for `(q, W) = 1` (`rad(r_0) ∣ W`);
* `shift_diff_le` (l.1958-1966): the CRT/Abel step, done by shifting `m ↦ m + δ` with
  `δ ≡ 0 mod lcm(u, b^l) v_1`, `δ ≡ a' - a mod q`: the class sums for `a` and `a'` differ by
  `≤ 4 + 2 v_1 + 4π v_1 |β| b^{n-l} ≪ V_0^2` (the main terms cancel exactly);
* `unit_avg_le`, `typeISum_le_of_diff`: the `φ(q)^{-1}`-average and the sum over `u, q`;
* `massF_Lg_le`: `𝓜_F (1 + log N)^{C_0} ≪ e^{√n}`.
Hence `𝓜_F |𝒯(θ)| ≪ U_0 Q_0 e^{3√n}` (`node_pcSubcaseA`).  Small `n` (below the threshold
of `gap_eventually`) are covered by the trivial bound.  No literature input.

Note (paper, l.1962-1964): the number of classes `ϱ mod v_1 b^l` is in fact `≤ v_1` (not
`s' v_1`) once one counts classes of `m = uv` modulo `lcm(u, b^l) v_1`; the `S_0` factor in
`|𝒯(θ)| ≪ S_0 V_0^2 U Q n^{C_0}` is therefore not needed.
-/

namespace D1220.B3

open SpecB1B5 D1220.B3Div
open scoped BigOperators Classical
open Finset

theorem sa_ePhase_add (x y : ℝ) : ePhase (x + y) = ePhase x * ePhase y := by
  unfold ePhase; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem sa_ePhase_int (k : ℤ) : ePhase (k : ℝ) = 1 := by
  unfold ePhase
  have : ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

theorem sa_norm_ePhase_sub_one (t : ℝ) : ‖ePhase t - 1‖ ≤ 2 * Real.pi * |t| := by
  unfold ePhase
  rw [mul_comm]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]

theorem sa_norm_one_sub_ePhase_le_two (t : ℝ) : ‖1 - ePhase t‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_ePhase]; norm_num

/-- The set `A(a) = {m ∈ [s, s+X) : u ∣ m, m ≡ a (q), m ≡ r_z (B)}` (Subcase A, l.1958-1961). -/
def shiftSet (s X B u q rz a : ℕ) : Finset ℕ :=
  (Finset.Ico s (s + X)).filter (fun m => u ∣ m ∧ m % q = a % q ∧ m % B = rz)

theorem shiftSet_modEq {s X B u q rz a m m' : ℕ} (hm : m ∈ shiftSet s X B u q rz a)
    (hm' : m' ∈ shiftSet s X B u q rz a) (hcop : Nat.Coprime (Nat.lcm u B) q) :
    m ≡ m' [MOD Nat.lcm u B * q] := by
  simp only [shiftSet, Finset.mem_filter] at hm hm'
  have h1 : m ≡ m' [MOD u] :=
    (Nat.modEq_zero_iff_dvd.2 hm.2.1).trans (Nat.modEq_zero_iff_dvd.2 hm'.2.1).symm
  have h2 : m ≡ m' [MOD B] := by unfold Nat.ModEq; rw [hm.2.2.2, hm'.2.2.2]
  have h3 : m ≡ m' [MOD q] := by unfold Nat.ModEq; rw [hm.2.2.1, hm'.2.2.1]
  have h12 : m ≡ m' [MOD Nat.lcm u B] := (Nat.modEq_and_modEq_iff_modEq_lcm).1 ⟨h1, h2⟩
  exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨h12, h3⟩


/-- Counting: the elements of `A(a)` in an interval of length `Y`. -/
theorem shiftSet_card_le {s X B u q rz a A0 Y : ℕ} (T : Finset ℕ) (hT : T ⊆ shiftSet s X B u q rz a)
    (hTi : ∀ m ∈ T, A0 ≤ m ∧ m < A0 + Y) (hcop : Nat.Coprime (Nat.lcm u B) q)
    (hD : 0 < Nat.lcm u B * q) :
    (T.card : ℝ) ≤ (Y : ℝ) / (Nat.lcm u B * q : ℕ) + 1 :=
  card_interval_modEq_le hD T hTi fun m hm m' hm' => shiftSet_modEq (hT hm) (hT hm') hcop

/-- **Shift lemma** (Subcase A, l.1958-1966, with the CRT/Abel step done by a shift):
if `(u,q) = (q,B) = (q,v_1) = 1` and `θ = a_1/(v_1 B) + β`, then the sums of `e(θ m)` over
`A(a)` and `A(a')` differ by at most `4 + 2 v_1 + 4π v_1 |β| X`. -/
theorem shift_diff_le {s X B u q v1 rz : ℕ} (a1 : ℤ) (β : ℝ) (hu : 0 < u) (hq : 0 < q)
    (hB : 0 < B) (hv : 0 < v1) (huq : Nat.Coprime u q) (hqB : Nat.Coprime q B)
    (hqv : Nat.Coprime q v1) (a a' : ℕ) :
    ‖(∑ m ∈ shiftSet s X B u q rz a, ePhase (((a1 : ℝ) / ((v1 : ℝ) * B) + β) * m)) -
      ∑ m ∈ shiftSet s X B u q rz a', ePhase (((a1 : ℝ) / ((v1 : ℝ) * B) + β) * m)‖ ≤
      4 + 2 * v1 + 4 * Real.pi * v1 * |β| * X := by
  set θ := (a1 : ℝ) / ((v1 : ℝ) * B) + β with hθ
  set Lc := Nat.lcm u B with hLc
  have hL0 : 0 < Lc := Nat.lcm_pos hu hB
  have hcopL : Nat.Coprime Lc q := by
    have : Nat.Coprime (u * B) q := Nat.coprime_mul_iff_left.2 ⟨huq, hqB.symm⟩
    exact Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd_mul u B) this
  have hPq : Nat.Coprime (Lc * v1) q := Nat.coprime_mul_iff_left.2 ⟨hcopL, hqv.symm⟩
  set t := a' % q + q - a % q with ht
  set δ : ℕ := (Nat.chineseRemainder hPq 0 t).1 with hδdef
  have hδP : δ ≡ 0 [MOD Lc * v1] := (Nat.chineseRemainder hPq 0 t).2.1
  have hδq : δ ≡ t [MOD q] := (Nat.chineseRemainder hPq 0 t).2.2
  have hδlt : δ < Lc * v1 * q :=
    Nat.chineseRemainder_lt_mul hPq 0 t (by positivity) (by omega)
  have hPδ : Lc * v1 ∣ δ := Nat.modEq_zero_iff_dvd.1 hδP
  have huδ : u ∣ δ := (Nat.dvd_lcm_left u B).trans ((Dvd.intro v1 rfl).trans hPδ)
  have hBδ : B ∣ δ := (Nat.dvd_lcm_right u B).trans ((Dvd.intro v1 rfl).trans hPδ)
  have hvBδ : v1 * B ∣ δ := by
    have : B * v1 ∣ Lc * v1 := Nat.mul_dvd_mul_right (Nat.dvd_lcm_right u B) v1
    rw [mul_comm]; exact this.trans hPδ
  -- residues
  have hat : (a + t) % q = a' % q := by
    have h1 := Nat.mod_add_div a q
    have h2 := Nat.mod_lt a hq
    have : a + t = a' % q + q * (a / q + 1) := by
      rw [ht, Nat.mul_add, Nat.mul_one]; generalize q * (a / q) = w at h1 ⊢; omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_mod]
  have hfwd : ∀ m, m % q = a % q → (m + δ) % q = a' % q := by
    intro m hm
    have h : m + δ ≡ a + t [MOD q] := Nat.ModEq.add hm hδq
    exact h.trans hat
  have hbwd : ∀ m, δ ≤ m → m % q = a' % q → (m - δ) % q = a % q := by
    intro m hδm hm
    have h1 : (m - δ) + δ ≡ a + δ [MOD q] := by
      rw [Nat.sub_add_cancel hδm]
      exact hm.trans ((Nat.ModEq.add_left a hδq).trans hat).symm
    exact Nat.ModEq.add_right_cancel' δ h1
  have hBmod : ∀ m, (m + δ) % B = m % B := by
    intro m; obtain ⟨c, hc⟩ := hBδ; rw [hc, Nat.add_mul_mod_self_left]
  -- the phase of a shift
  have hphase : ∀ m : ℕ, ePhase (θ * ((m + δ : ℕ) : ℝ)) = ePhase (θ * m) * ePhase (β * δ) := by
    intro m
    obtain ⟨k, hk⟩ := hvBδ
    have hvB : (v1 : ℝ) * B ≠ 0 := by positivity
    have e : θ * ((m + δ : ℕ) : ℝ) = (θ * m + β * δ) + ((a1 * k : ℤ) : ℝ) := by
      rw [hθ]; push_cast; rw [hk]; push_cast; field_simp; ring
    rw [e, sa_ePhase_add, sa_ePhase_int, mul_one, sa_ePhase_add]
  set A := shiftSet s X B u q rz a with hA
  set A' := shiftSet s X B u q rz a' with hA'
  set F1 := A.filter (fun m => m + δ < s + X) with hF1
  set F2 := A.filter (fun m => ¬ (m + δ < s + X)) with hF2
  set F3 := A'.filter (fun m => s + δ ≤ m) with hF3
  set F4 := A'.filter (fun m => ¬ (s + δ ≤ m)) with hF4
  have hbij : ∑ m ∈ F3, ePhase (θ * m) = ∑ m ∈ F1, ePhase (θ * ((m + δ : ℕ) : ℝ)) := by
    symm
    refine Finset.sum_nbij' (fun m => m + δ) (fun m => m - δ) ?_ ?_ ?_ ?_ ?_
    · intro m hm
      simp only [hF1, hF3, hA, hA', shiftSet, Finset.mem_filter, Finset.mem_Ico] at hm ⊢
      refine ⟨⟨⟨by omega, hm.2⟩, dvd_add hm.1.2.1 huδ, hfwd m hm.1.2.2.1, ?_⟩, by omega⟩
      rw [hBmod]; exact hm.1.2.2.2
    · intro m hm
      simp only [hF1, hF3, hA, hA', shiftSet, Finset.mem_filter, Finset.mem_Ico] at hm ⊢
      have hδm : δ ≤ m := by omega
      refine ⟨⟨⟨by omega, by omega⟩, Nat.dvd_sub hm.1.2.1 huδ, hbwd m hδm hm.1.2.2.1, ?_⟩, by omega⟩
      have := hBmod (m - δ); rw [Nat.sub_add_cancel hδm] at this; rw [← this]; exact hm.1.2.2.2
    · intro m _; simp
    · intro m hm
      simp only [hF3, hA', shiftSet, Finset.mem_filter, Finset.mem_Ico] at hm
      omega
    · intro m _; rfl
  have hsplitA : ∑ m ∈ A, ePhase (θ * m) = ∑ m ∈ F1, ePhase (θ * m) + ∑ m ∈ F2, ePhase (θ * m) :=
    (Finset.sum_filter_add_sum_filter_not A _ _).symm
  have hsplitA' : ∑ m ∈ A', ePhase (θ * m) = ∑ m ∈ F3, ePhase (θ * m) + ∑ m ∈ F4, ePhase (θ * m) :=
    (Finset.sum_filter_add_sum_filter_not A' _ _).symm
  have hdiff : (∑ m ∈ A, ePhase (θ * m)) - ∑ m ∈ A', ePhase (θ * m) =
      (∑ m ∈ F1, ePhase (θ * m)) * (1 - ePhase (β * δ)) + ∑ m ∈ F2, ePhase (θ * m) -
        ∑ m ∈ F4, ePhase (θ * m) := by
    rw [hsplitA, hsplitA', hbij, Finset.sum_congr rfl (fun m _ => hphase m), ← Finset.sum_mul]
    ring
  have hnorm : ∀ T : Finset ℕ, ‖∑ m ∈ T, ePhase (θ * m)‖ ≤ T.card := by
    intro T
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp [norm_ePhase]
  -- counting
  have hD0 : 0 < Lc * q := by positivity
  have hDR : (0 : ℝ) < ((Lc * q : ℕ) : ℝ) := by exact_mod_cast hD0
  have hδD : (δ : ℝ) ≤ v1 * ((Lc * q : ℕ) : ℝ) := by
    have : δ ≤ v1 * (Lc * q) := by nlinarith
    exact_mod_cast this
  have hcF1 : (F1.card : ℝ) ≤ (X : ℝ) / ((Lc * q : ℕ) : ℝ) + 1 :=
    shiftSet_card_le (A0 := s) (Y := X) F1 (Finset.filter_subset _ _) (fun m hm => by
      simp only [hF1, hA, shiftSet, Finset.mem_filter, Finset.mem_Ico] at hm; omega) hcopL hD0
  have hcF2 : (F2.card : ℝ) ≤ (δ : ℝ) / ((Lc * q : ℕ) : ℝ) + 1 :=
    shiftSet_card_le (A0 := s + X - δ) (Y := δ) F2 (Finset.filter_subset _ _) (fun m hm => by
      simp only [hF2, hA, shiftSet, Finset.mem_filter, Finset.mem_Ico] at hm; omega) hcopL hD0
  have hcF4 : (F4.card : ℝ) ≤ (δ : ℝ) / ((Lc * q : ℕ) : ℝ) + 1 :=
    shiftSet_card_le (A0 := s) (Y := δ) F4 (Finset.filter_subset _ _) (fun m hm => by
      simp only [hF4, hA', shiftSet, Finset.mem_filter, Finset.mem_Ico] at hm; omega) hcopL hD0
  have hδD' : (δ : ℝ) / ((Lc * q : ℕ) : ℝ) ≤ v1 := by
    rw [div_le_iff₀ hDR]; exact hδD
  -- the first term
  have hterm1 : (F1.card : ℝ) * ‖1 - ePhase (β * δ)‖ ≤ 2 + 4 * Real.pi * v1 * |β| * X := by
    have hn0 : 0 ≤ ‖1 - ePhase (β * δ)‖ := norm_nonneg _
    have hpi : 0 ≤ 4 * Real.pi * v1 * |β| * X := by positivity
    by_cases hXD : (X : ℝ) < ((Lc * q : ℕ) : ℝ)
    · have hc1 : F1.card ≤ 1 := by
        have : (F1.card : ℝ) < 2 := by
          have : (X : ℝ) / ((Lc * q : ℕ) : ℝ) < 1 := by rw [div_lt_one hDR]; exact hXD
          linarith
        have : F1.card < 2 := by exact_mod_cast this
        omega
      have : (F1.card : ℝ) ≤ 1 := by exact_mod_cast hc1
      have h2 := sa_norm_one_sub_ePhase_le_two (β * δ)
      nlinarith
    · push Not at hXD
      have hc : (F1.card : ℝ) ≤ 2 * (X : ℝ) / ((Lc * q : ℕ) : ℝ) := by
        have : 1 ≤ (X : ℝ) / ((Lc * q : ℕ) : ℝ) := by rw [le_div_iff₀ hDR]; linarith
        have e : 2 * (X : ℝ) / ((Lc * q : ℕ) : ℝ) = (X : ℝ) / ((Lc * q : ℕ) : ℝ) +
          (X : ℝ) / ((Lc * q : ℕ) : ℝ) := by ring
        linarith
      have hph : ‖1 - ePhase (β * δ)‖ ≤ 2 * Real.pi * |β| * (v1 * ((Lc * q : ℕ) : ℝ)) := by
        rw [norm_sub_rev]
        refine (sa_norm_ePhase_sub_one _).trans ?_
        rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ δ from Nat.cast_nonneg δ)]
        have h := mul_le_mul_of_nonneg_left hδD (show (0:ℝ) ≤ 2 * Real.pi * |β| by positivity)
        linarith [h]
      calc (F1.card : ℝ) * ‖1 - ePhase (β * δ)‖
          ≤ (2 * (X : ℝ) / ((Lc * q : ℕ) : ℝ)) * (2 * Real.pi * |β| * (v1 * ((Lc * q : ℕ) : ℝ))) :=
            mul_le_mul hc hph hn0 (by positivity)
        _ = 4 * Real.pi * v1 * |β| * X := by field_simp; ring
        _ ≤ _ := by linarith
  rw [hdiff]
  calc ‖(∑ m ∈ F1, ePhase (θ * m)) * (1 - ePhase (β * δ)) + ∑ m ∈ F2, ePhase (θ * m) -
        ∑ m ∈ F4, ePhase (θ * m)‖
      ≤ ‖(∑ m ∈ F1, ePhase (θ * m)) * (1 - ePhase (β * δ))‖ + ‖∑ m ∈ F2, ePhase (θ * m)‖ +
          ‖∑ m ∈ F4, ePhase (θ * m)‖ := by
        refine (norm_sub_le _ _).trans ?_
        exact add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (F1.card : ℝ) * ‖1 - ePhase (β * δ)‖ + F2.card + F4.card := by
        rw [norm_mul]
        gcongr
        · exact hnorm F1
        · exact hnorm F2
        · exact hnorm F4
    _ ≤ (2 + 4 * Real.pi * v1 * |β| * X) + (v1 + 1) + (v1 + 1) := by
        gcongr
        · linarith
        · linarith
    _ = _ := by ring


/-! ## From the shift lemma to the Type I sum -/

/-- The unit average: the `φ(q)^{-1}`-term is the average of the class sums over units. -/
theorem unit_avg_le (G : ℕ → ℂ) (I : Finset ℕ) (u q a : ℕ) (hq : 0 < q) {K : ℝ}
    (hK : ∀ a', ‖(∑ m ∈ I.filter (fun m => u ∣ m ∧ m % q = a % q), G m) -
      ∑ m ∈ I.filter (fun m => u ∣ m ∧ m % q = a' % q), G m‖ ≤ K) :
    ‖(∑ m ∈ I.filter (fun m => u ∣ m ∧ m % q = a % q), G m) -
      (Nat.totient q : ℂ)⁻¹ * ∑ m ∈ I.filter (fun m => u ∣ m ∧ Nat.Coprime m q), G m‖ ≤ K := by
  set Ucl := (Finset.range q).filter (fun a => Nat.Coprime a q) with hUcl
  set S : ℕ → ℂ := fun a' => ∑ m ∈ I.filter (fun m => u ∣ m ∧ m % q = a' % q), G m with hS
  have hcardU : Ucl.card = Nat.totient q := by
    rw [Nat.totient_eq_card_coprime, hUcl]
    congr 1; ext x; simp [Nat.coprime_comm]
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 hq
  have hdec : ∑ m ∈ I.filter (fun m => u ∣ m ∧ Nat.Coprime m q), G m = ∑ a' ∈ Ucl, S a' := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun m => m % q) (t := Ucl)]
    · refine Finset.sum_congr rfl fun a' ha' => ?_
      simp only [hUcl, Finset.mem_filter, Finset.mem_range] at ha'
      simp only [hS]
      congr 1; ext m
      simp only [Finset.mem_filter, Nat.mod_eq_of_lt ha'.1]
      constructor
      · rintro ⟨⟨h1, h2, _⟩, h4⟩; exact ⟨h1, h2, h4⟩
      · rintro ⟨h1, h2, h4⟩
        refine ⟨⟨h1, h2, ?_⟩, h4⟩
        have : Nat.Coprime (m % q) q := by rw [h4]; exact ha'.2
        exact (coprime_mod_iff.1 this.symm)
    · intro m hm
      simp only [Finset.mem_filter] at hm
      simp only [hUcl, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.mod_lt m hq, (coprime_mod_iff.2 hm.2.2).symm⟩
  rw [hdec]
  have hφC : (Nat.totient q : ℂ) ≠ 0 := by exact_mod_cast hφ.ne'
  have e : S a - (Nat.totient q : ℂ)⁻¹ * ∑ a' ∈ Ucl, S a' =
      (Nat.totient q : ℂ)⁻¹ * ∑ a' ∈ Ucl, (S a - S a') := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcardU, nsmul_eq_mul]
    field_simp
  rw [e, norm_mul, norm_inv, Complex.norm_natCast]
  have h2 : ‖∑ a' ∈ Ucl, (S a - S a')‖ ≤ Ucl.card * K := by
    refine (norm_sum_le _ _).trans ?_
    have := Finset.sum_le_sum (s := Ucl) (fun a' _ => hK a')
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  rw [hcardU] at h2
  rw [inv_mul_le_iff₀ hφ]; exact h2

/-- `‖typeIDisc‖ ≤ (Σ_u ‖α_u‖) K` once every class sum difference is `≤ K`. -/
theorem norm_typeIDisc_le_of_diff (G : ℕ → ℂ) (I : Finset ℕ) (U0 : ℕ) (α : ℕ → ℂ) (q a : ℕ)
    (hq : 0 < q) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ u, 1 ≤ u → u ≤ U0 → Nat.Coprime u q → ∀ a',
      ‖(∑ m ∈ I.filter (fun m => u ∣ m ∧ m % q = a % q), G m) -
        ∑ m ∈ I.filter (fun m => u ∣ m ∧ m % q = a' % q), G m‖ ≤ K) :
    ‖typeIDisc G I U0 α q a‖ ≤ (∑ u ∈ Finset.Icc 1 U0, ‖α u‖) * K := by
  unfold typeIDisc
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun u hu => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun u _ _ => mul_nonneg (norm_nonneg _) hK0))
  simp only [Finset.mem_filter, Finset.mem_Icc] at hu
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (unit_avg_le G I u q a hq (hK u hu.1.1 hu.1.2 hu.2))
    (norm_nonneg _)

/-- The Type I sum is `≤ Q_0 (Σ_u ‖α_u‖) K`. -/
theorem typeISum_le_of_diff (W : ℕ) (G : ℕ → ℂ) (I : Finset ℕ) (U0 Q0 : ℕ) (α : ℕ → ℂ)
    {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ q, 1 ≤ q → q ≤ Q0 → Nat.Coprime q W → ∀ u, 1 ≤ u → u ≤ U0 → Nat.Coprime u q →
      ∀ a a', ‖(∑ m ∈ I.filter (fun m => u ∣ m ∧ m % q = a % q), G m) -
        ∑ m ∈ I.filter (fun m => u ∣ m ∧ m % q = a' % q), G m‖ ≤ K) :
    typeISum W G I U0 Q0 α ≤ Q0 * ((∑ u ∈ Finset.Icc 1 U0, ‖α u‖) * K) := by
  unfold typeISum
  have hX0 : 0 ≤ (∑ u ∈ Finset.Icc 1 U0, ‖α u‖) * K :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) hK0
  calc ∑ q ∈ (Finset.Icc 1 Q0).filter (fun q => Nat.Coprime q W),
        maxUnitNorm q (fun a => typeIDisc G I U0 α q a)
      ≤ ∑ q ∈ (Finset.Icc 1 Q0).filter (fun q => Nat.Coprime q W),
          (∑ u ∈ Finset.Icc 1 U0, ‖α u‖) * K := by
        refine Finset.sum_le_sum fun q hq => ?_
        simp only [Finset.mem_filter, Finset.mem_Icc] at hq
        refine maxUnitNorm_le hX0 fun a _ => ?_
        exact norm_typeIDisc_le_of_diff G I U0 α q a (by omega) hK0
          (fun u hu1 hu2 hu3 a' => hK q hq.1.1 hq.1.2 hq.2 u hu1 hu2 hu3 a a')
    _ ≤ ∑ q ∈ Finset.Icc 1 Q0, (∑ u ∈ Finset.Icc 1 U0, ‖α u‖) * K :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => hX0)
    _ = _ := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp


/-- On an interior cell, the class sums of `expCell` are the sums of `e(θ m)` over `A(a)`. -/
theorem sum_expCell_eq_shift {b n l : ℕ} (hb : 1 ≤ b) (f : TwCyl) (θ : ℝ) (I : Finset ℕ)
    (hJ : Finset.Ico (f.top * b ^ (n - l)) (f.top * b ^ (n - l) + b ^ (n - l)) ⊆ I)
    (u q a : ℕ) :
    ∑ m ∈ I.filter (fun m => u ∣ m ∧ m % q = a % q), expCell b n l f θ m =
      ∑ m ∈ shiftSet (f.top * b ^ (n - l)) (b ^ (n - l)) (b ^ l) u q f.rz a, ePhase (θ * m) := by
  have hX : 0 < b ^ (n - l) := by positivity
  unfold shiftSet
  rw [Finset.sum_filter, Finset.sum_filter]
  symm
  rw [← Finset.sum_subset hJ]
  · refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Ico] at hm
    have hdiv : m / b ^ (n - l) = f.top := by
      apply Nat.div_eq_of_lt_le
      · exact hm.1
      · rw [Nat.succ_mul]; exact hm.2
    unfold expCell
    simp only [hdiv, true_and]
    split_ifs <;> simp_all
  · intro m _ hm
    rw [Finset.mem_Ico] at hm
    have hne : m / b ^ (n - l) ≠ f.top := by
      intro h
      have h1 : m / b ^ (n - l) * b ^ (n - l) ≤ m := Nat.div_mul_le_self m _
      have h2 : m < m / b ^ (n - l) * b ^ (n - l) + b ^ (n - l) := Nat.lt_div_mul_add hX
      rw [h] at h1 h2
      omega
    simp [expCell, hne]

/-! ## The gap argument of Subcase A (l.1952-1957) -/

/-- **Gap step**: if `θ = Σ_{j ∈ S} c_j/(r_0 b^j)` (`S ⊂ [l, ∞)`, `|c_j| ≤ M_c`), `a_1/v_1`
approximates `b^l θ` to within `1/(v_1 X_0)`, `2 v_1 r_0 |S| M_c < b^G` and
`2 r_0 b^{|S| G} ≤ X_0`, then `v_1 ∣ r_0 b^k` for some `k`. -/
theorem gap_dvd {b l r0 v1 G X0 : ℕ} (S : Finset ℕ) (c : ℕ → ℤ) (Mc : ℝ) (a1 : ℤ) (θ : ℝ)
    (hb : 2 ≤ b) (hr0 : 1 ≤ r0) (hv1 : 1 ≤ v1) (hG : 1 ≤ G) (hcop : Nat.Coprime a1.natAbs v1)
    (hS : ∀ j ∈ S, l ≤ j) (hc : ∀ j ∈ S, |(c j : ℝ)| ≤ Mc)
    (hθ : θ = ∑ j ∈ S, (c j : ℝ) / ((r0 : ℝ) * (b : ℝ) ^ j))
    (happ : |(b : ℝ) ^ l * θ - (a1 : ℝ) / v1| ≤ 1 / ((v1 : ℝ) * X0))
    (hG1 : 2 * (v1 : ℝ) * r0 * S.card * Mc < (b : ℝ) ^ G)
    (hG2 : 2 * r0 * b ^ (S.card * G) ≤ X0) :
    ∃ k, v1 ∣ r0 * b ^ k := by
  obtain ⟨k, hk, hkS⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := S.image (fun j => (j - l) / G)) (t := Finset.range (S.card + 1))
    (by rw [Finset.card_range]; exact Nat.lt_succ_of_le Finset.card_image_le)
  rw [Finset.mem_range] at hk
  have hsplit : ∀ j ∈ S, j < l + k * G ∨ l + (k + 1) * G ≤ j := by
    intro j hj
    have hne : (j - l) / G ≠ k := fun h => hkS (Finset.mem_image.2 ⟨j, hj, h⟩)
    have hl := hS j hj
    rcases lt_or_gt_of_ne hne with h | h
    · left
      have : j - l < k * G := (Nat.div_lt_iff_lt_mul hG).1 h
      omega
    · right
      have : (k + 1) * G ≤ j - l := (Nat.le_div_iff_mul_le hG).1 h
      omega
  set S1 := S.filter (fun j => j < l + k * G) with hS1
  set S2 := S.filter (fun j => ¬ j < l + k * G) with hS2
  set Q' : ℕ := r0 * b ^ (k * G) with hQ'
  set A' : ℤ := ∑ j ∈ S1, c j * (b : ℤ) ^ (l + k * G - j) with hA'
  have hbR : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hb1R : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hr0R : (0 : ℝ) < r0 := by exact_mod_cast hr0
  have hv1R : (0 : ℝ) < v1 := by exact_mod_cast hv1
  have hQ'R : (0 : ℝ) < Q' := by simp only [hQ']; push_cast; positivity
  -- the low part is `A'/Q'`
  have hlow : (b : ℝ) ^ l * ∑ j ∈ S1, (c j : ℝ) / ((r0 : ℝ) * (b : ℝ) ^ j) = (A' : ℝ) / Q' := by
    rw [Finset.mul_sum, hA', hQ']
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < l + k * G := (Finset.mem_filter.1 hj).2
    have e : (b : ℝ) ^ (l + k * G - j) * (b : ℝ) ^ j = (b : ℝ) ^ l * (b : ℝ) ^ (k * G) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-(c j : ℝ) * r0) * e
  -- the high part is small
  have hhigh : |(b : ℝ) ^ l * ∑ j ∈ S2, (c j : ℝ) / ((r0 : ℝ) * (b : ℝ) ^ j)| ≤
      S.card * Mc / (b : ℝ) ^ ((k + 1) * G) := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ j ∈ S2, |(b : ℝ) ^ l * ((c j : ℝ) / ((r0 : ℝ) * (b : ℝ) ^ j))| ≤
        Mc / (b : ℝ) ^ ((k + 1) * G) := by
      intro j hj
      have hjS := (Finset.mem_filter.1 hj).1
      have hjge : l + (k + 1) * G ≤ j := by
        rcases hsplit j hjS with h | h
        · exact absurd h (Finset.mem_filter.1 hj).2
        · exact h
      have hcj := hc j hjS
      have hMc : 0 ≤ Mc := (abs_nonneg _).trans hcj
      have hbj : (b : ℝ) ^ l * (b : ℝ) ^ ((k + 1) * G) ≤ (b : ℝ) ^ j := by
        rw [← pow_add]; exact pow_le_pow_right₀ hb1R hjge
      have hbj' : (b : ℝ) ^ j ≤ (r0 : ℝ) * (b : ℝ) ^ j := by
        have : (1 : ℝ) ≤ r0 := by exact_mod_cast hr0
        nlinarith [pow_pos hbR j]
      rw [abs_mul, abs_div, abs_of_pos (pow_pos hbR l), abs_of_pos (by positivity : (0:ℝ) < r0 * b ^ j),
        mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (b : ℝ) ^ l * |(c j : ℝ)| * (b : ℝ) ^ ((k + 1) * G) ≤
          Mc * ((b : ℝ) ^ l * (b : ℝ) ^ ((k + 1) * G)) := by
        have := mul_le_mul_of_nonneg_left hcj (by positivity : (0:ℝ) ≤ (b : ℝ) ^ l * (b : ℝ) ^ ((k + 1) * G))
        linarith
      have h2 : Mc * ((b : ℝ) ^ l * (b : ℝ) ^ ((k + 1) * G)) ≤ Mc * ((r0 : ℝ) * (b : ℝ) ^ j) :=
        mul_le_mul_of_nonneg_left (hbj.trans hbj') hMc
      linarith
    calc ∑ j ∈ S2, |(b : ℝ) ^ l * ((c j : ℝ) / ((r0 : ℝ) * (b : ℝ) ^ j))|
        ≤ ∑ j ∈ S2, Mc / (b : ℝ) ^ ((k + 1) * G) := Finset.sum_le_sum hterm
      _ = S2.card * (Mc / (b : ℝ) ^ ((k + 1) * G)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ S.card * (Mc / (b : ℝ) ^ ((k + 1) * G)) := by
          rcases S2.eq_empty_or_nonempty with h | ⟨j, hj⟩
          · rw [h, Finset.card_empty, Nat.cast_zero, zero_mul]
            have hMc0 : 0 ≤ Mc ∨ S = ∅ := by
              rcases S.eq_empty_or_nonempty with h' | ⟨j', hj'⟩
              · exact Or.inr h'
              · exact Or.inl ((abs_nonneg _).trans (hc j' hj'))
            rcases hMc0 with hMc0 | hS0
            · positivity
            · simp [hS0]
          · have hMc : 0 ≤ Mc := (abs_nonneg _).trans (hc j (Finset.mem_filter.1 hj).1)
            have : (S2.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_filter_le _ _
            exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by ring
  have hθsplit : (b : ℝ) ^ l * θ = (A' : ℝ) / Q' +
      (b : ℝ) ^ l * ∑ j ∈ S2, (c j : ℝ) / ((r0 : ℝ) * (b : ℝ) ^ j) := by
    rw [hθ, ← hlow, ← mul_add, Finset.sum_filter_add_sum_filter_not]
  -- `2 Q' ≤ X0`
  have hQX : 2 * (Q' : ℝ) ≤ X0 := by
    have : 2 * Q' ≤ X0 := by
      refine le_trans ?_ hG2
      simp only [hQ']
      have : b ^ (k * G) ≤ b ^ (S.card * G) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega))
      nlinarith
    exact_mod_cast this
  have hX0R : (0 : ℝ) < X0 := by linarith
  -- the approximation
  have hT : S.card * Mc / (b : ℝ) ^ ((k + 1) * G) < 1 / (2 * v1 * Q') := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    have e : (b : ℝ) ^ ((k + 1) * G) = (b : ℝ) ^ (k * G) * (b : ℝ) ^ G := by
      rw [← pow_add]; congr 1; ring
    rw [e, hQ']
    push_cast
    have hpos : (0 : ℝ) < (b : ℝ) ^ (k * G) := by positivity
    have := mul_lt_mul_of_pos_left hG1 hpos
    linarith
  have hX : 1 / ((v1 : ℝ) * X0) ≤ 1 / (2 * v1 * Q') := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hkey : |(a1 : ℝ) / v1 - (A' : ℝ) / Q'| < 1 / ((v1 : ℝ) * Q') := by
    have e : (a1 : ℝ) / v1 - (A' : ℝ) / Q' =
        -((b : ℝ) ^ l * θ - (a1 : ℝ) / v1) +
          (b : ℝ) ^ l * ∑ j ∈ S2, (c j : ℝ) / ((r0 : ℝ) * (b : ℝ) ^ j) := by
      rw [hθsplit]; ring
    rw [e]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_neg]
    have h2 : 1 / (2 * (v1 : ℝ) * Q') + 1 / (2 * v1 * Q') = 1 / (v1 * Q') := by
      field_simp; ring
    linarith
  have hint : |(a1 * (Q' : ℤ) - A' * v1 : ℤ)| < 1 := by
    have h : |((a1 * (Q' : ℤ) - A' * v1 : ℤ) : ℝ)| < 1 := by
      have e : ((a1 * (Q' : ℤ) - A' * v1 : ℤ) : ℝ) =
          ((a1 : ℝ) / v1 - (A' : ℝ) / Q') * ((v1 : ℝ) * Q') := by
        push_cast; field_simp
      rw [e, abs_mul, abs_of_pos (by positivity : (0:ℝ) < v1 * Q')]
      have := mul_lt_mul_of_pos_right hkey (by positivity : (0:ℝ) < v1 * Q')
      rwa [one_div_mul_cancel (by positivity)] at this
    exact_mod_cast h
  have hz : a1 * (Q' : ℤ) - A' * v1 = 0 := Int.abs_lt_one_iff.1 hint
  have hdvdZ : (v1 : ℤ) ∣ a1 * (Q' : ℤ) := ⟨A', by linarith⟩
  have hdvdN : v1 ∣ a1.natAbs * Q' := by
    have := Int.natAbs_dvd_natAbs.2 hdvdZ
    rwa [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at this
  exact ⟨k * G, Nat.Coprime.dvd_of_dvd_mul_left hcop.symm hdvdN⟩


/-! ## Asymptotics -/

theorem sa_eventually_log_le {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Real.log n ≤ δ * (n : ℝ) ^ r := by
  have h := (isLittleO_log_rpow_atTop hr).bound hδ
  have h2 := tendsto_natCast_atTop_atTop.eventually h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h2
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at this
  exact (le_abs_self _).trans this

/-- A bound valid for `n ≥ n_1` extends to all `n` with a larger constant. -/
theorem sa_bound_of_ge {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 1 ≤ g n) (n1 : ℕ)
    (h : ∀ n, n1 ≤ n → f n ≤ g n) : ∃ K : ℝ, 0 < K ∧ ∀ n, f n ≤ K * g n := by
  refine ⟨1 + ∑ i ∈ Finset.range n1, f i, by
    have := Finset.sum_nonneg (s := Finset.range n1) (fun i _ => hf i); linarith, fun n => ?_⟩
  have hS : 0 ≤ ∑ i ∈ Finset.range n1, f i := Finset.sum_nonneg fun i _ => hf i
  by_cases hn : n1 ≤ n
  · have := h n hn; have := hg n; nlinarith
  · push Not at hn
    have h1 : f n ≤ ∑ i ∈ Finset.range n1, f i :=
      Finset.single_le_sum (fun i _ => hf i) (Finset.mem_range.2 hn)
    have := hg n
    nlinarith

/-- `y = n^{1/4}`: `y^2 = √n`, and `y ≥ T` once `n ≥ T^4`. -/
theorem sa_quarter (n : ℕ) : ((n : ℝ) ^ ((1 : ℝ) / 4)) * ((n : ℝ) ^ ((1 : ℝ) / 4)) = Real.sqrt n := by
  rw [← Real.rpow_add' (Nat.cast_nonneg _) (by norm_num), Real.sqrt_eq_rpow]; norm_num

theorem sa_quarter_ge {T : ℝ} (hT : 0 ≤ T) (n : ℕ) (hn : ⌈T ^ 4⌉₊ ≤ n) :
    T ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
  have h1 : T ^ 4 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h2 : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
  by_contra h
  push Not at h
  have h3 : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 < T ^ 4 :=
    pow_lt_pow_left₀ h (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num)
  linarith

theorem sa_MF_ge_one {BF : ℝ} (hBF : 0 < BF) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ MF BF n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : (1 : ℝ) ≤ (n : ℝ) ^ BF := Real.one_le_rpow hn1 hBF.le
  unfold MF; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by
    intro h; rw [Nat.floor_eq_zero] at h; linarith)

theorem sa_log_MF_le {BF : ℝ} (hBF : 0 < BF) {n : ℕ} (hn : 1 ≤ n) :
    Real.log (MF BF n) ≤ BF * Real.log n := by
  have hM := sa_MF_ge_one hBF hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hle : MF BF n ≤ (n : ℝ) ^ BF := by unfold MF; exact Nat.floor_le (by positivity)
  calc Real.log (MF BF n) ≤ Real.log ((n : ℝ) ^ BF) := Real.log_le_log (by linarith) hle
    _ = BF * Real.log n := Real.log_rpow hn0 _

/-- `𝓜_F (log N)^{C_0} ≪ e^{√n}` (`𝓜_F = exp(O(log n log log n))`, l.1931). -/
theorem massF_Lg_le (b C0 : ℕ) (hb : 2 ≤ b) {Cθ BF : ℝ} (hCθ : 1 ≤ Cθ) (hBF : 0 < BF) :
    ∃ K1 : ℝ, 0 < K1 ∧ ∀ n : ℕ, 1 ≤ n →
      massF Cθ BF n * Lg (b ^ n) ^ C0 ≤ K1 * Real.exp (Real.sqrt n) := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hlb : 0 < Real.log b := Real.log_pos hb1
  set c3 := Real.log (1 + Real.log b) with hc3
  have hc3 : 0 ≤ c3 := Real.log_nonneg (by linarith)
  set A := Real.log Cθ + BF with hA
  have hlC : 0 ≤ Real.log Cθ := Real.log_nonneg hCθ
  have hA0 : 0 < A := by linarith
  set δ := 1 / (4 * Cθ * A + 2 * ((C0 : ℝ) + 1) * (1 + c3) + 1) with hδ
  have hden : 0 < 4 * Cθ * A + 2 * ((C0 : ℝ) + 1) * (1 + c3) + 1 := by positivity
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ * (4 * Cθ * A + 2 * ((C0 : ℝ) + 1) * (1 + c3) + 1) = 1 := by
    rw [hδ]; field_simp
  have hδle : δ ≤ 1 := by
    have : 0 ≤ δ * (4 * Cθ * A + 2 * ((C0 : ℝ) + 1) * (1 + c3)) := by positivity
    linarith [hδ1, this]
  obtain ⟨N1, hN1⟩ := sa_eventually_log_le (r := 1 / 4) (by norm_num) hδ0
  set f : ℕ → ℝ := fun n => massF Cθ BF n * Lg (b ^ n) ^ C0 with hf
  have hf0 : ∀ n, 0 ≤ f n := by
    intro n
    have hL : 0 ≤ Lg (b ^ n) := Lg_nonneg _
    have hM : 0 ≤ Cθ * (1 + Real.log (MF BF n)) := by
      have : 0 ≤ Real.log (MF BF n) := by unfold MF; exact Real.log_natCast_nonneg _
      positivity
    exact mul_nonneg (Real.rpow_nonneg hM _) (pow_nonneg hL _)
  have large : ∀ n, max (max N1 ⌈(1 / δ) ^ 4⌉₊) 1 ≤ n → f n ≤ Real.exp (Real.sqrt n) := by
    intro n hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    set y := (n : ℝ) ^ ((1 : ℝ) / 4) with hy
    set lam := Real.log n with hlam
    have hlam0 : 0 ≤ lam := Real.log_nonneg hnR
    have hlamy : lam ≤ δ * y := hN1 n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
    have hy1 : 1 / δ ≤ y := sa_quarter_ge (by positivity) n
      (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
    have hδy : 1 ≤ δ * y := by rwa [div_le_iff₀ hδ0, mul_comm] at hy1
    have hy0 : 1 ≤ y := by
      have : δ * y ≤ y := mul_le_of_le_one_left (by positivity) hδle
      linarith
    have hyy : y * y = Real.sqrt n := sa_quarter n
    -- the logarithm of `massF`
    have hM1 := sa_MF_ge_one hBF hn1
    have hlogM := sa_log_MF_le hBF hn1
    have hlogM0 : 0 ≤ Real.log (MF BF n) := Real.log_nonneg hM1
    have hbase : 1 ≤ Cθ * (1 + Real.log (MF BF n)) :=
      one_le_mul_of_one_le_of_one_le hCθ (by linarith)
    have hL1 : Real.log (Cθ * (1 + Real.log (MF BF n))) ≤ A * δ * y := by
      rw [Real.log_mul (by linarith) (by linarith)]
      have h1 : Real.log (1 + Real.log (MF BF n)) ≤ Real.log (MF BF n) := by
        have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + Real.log (MF BF n) by linarith)
        linarith
      have h2 : Real.log Cθ ≤ Real.log Cθ * (δ * y) := le_mul_of_one_le_right hlC hδy
      have h3 : BF * lam ≤ BF * (δ * y) := mul_le_mul_of_nonneg_left hlamy hBF.le
      rw [hA]; linarith
    have hmass : massF Cθ BF n = Real.exp (Real.log (Cθ * (1 + Real.log (MF BF n))) *
        (Cθ * (1 + lam))) := by
      unfold massF; rw [Real.rpow_def_of_pos (by linarith)]
    -- the logarithm of `Lg`
    have hLg : Lg (b ^ n) = 1 + n * Real.log b := by
      unfold Lg; rw [Nat.cast_pow, Real.log_pow]
    have hLg1 : 1 ≤ Lg (b ^ n) := one_le_Lg _
    have hLgle : Real.log (Lg (b ^ n)) ≤ (1 + c3) * δ * y := by
      have h1 : Lg (b ^ n) ≤ n * (1 + Real.log b) := by rw [hLg]; linarith
      have h2 : Real.log (Lg (b ^ n)) ≤ lam + c3 := by
        calc Real.log (Lg (b ^ n)) ≤ Real.log (n * (1 + Real.log b)) :=
              Real.log_le_log (by linarith) h1
          _ = lam + c3 := by rw [Real.log_mul (by linarith) (by linarith)]
      have h3 : c3 ≤ c3 * (δ * y) := le_mul_of_one_le_right hc3 hδy
      linarith
    have hpow : Lg (b ^ n) ^ C0 = Real.exp (C0 * Real.log (Lg (b ^ n))) := by
      rw [← Real.log_pow, Real.exp_log (by positivity)]
    show f n ≤ Real.exp (Real.sqrt n)
    simp only [hf]
    rw [hmass, hpow, ← Real.exp_add, ← hyy]
    apply Real.exp_le_exp.2
    -- `Cθ (1 + λ) log(...) + C0 log Lg ≤ y^2`
    have hlog0 : 0 ≤ Real.log (Cθ * (1 + Real.log (MF BF n))) := Real.log_nonneg hbase
    have t1 : Real.log (Cθ * (1 + Real.log (MF BF n))) * (Cθ * (1 + lam)) ≤
        (A * δ * y) * (Cθ * (2 * δ * y)) := by
      apply mul_le_mul hL1 _ (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have t2 : (C0 : ℝ) * Real.log (Lg (b ^ n)) ≤ C0 * ((1 + c3) * δ * y) :=
      mul_le_mul_of_nonneg_left hLgle (Nat.cast_nonneg _)
    have hk1 : 4 * Cθ * A * δ ≤ 1 := by
      have : 0 ≤ δ * (2 * ((C0 : ℝ) + 1) * (1 + c3) + 1) := by positivity
      linarith [hδ1, this]
    have hk2 : 2 * ((C0 : ℝ) + 1) * (1 + c3) * δ ≤ 1 := by
      have : 0 ≤ δ * (4 * Cθ * A + 1) := by positivity
      linarith [hδ1, this]
    have e1 : (A * δ * y) * (Cθ * (2 * δ * y)) = (4 * Cθ * A * δ) * δ * (y * y) / 2 := by ring
    have e1' : (4 * Cθ * A * δ) * δ * (y * y) / 2 ≤ y * y / 2 := by
      have : (4 * Cθ * A * δ) * δ ≤ 1 := mul_le_one₀ hk1 hδ0.le hδle
      have hyy0 : 0 ≤ y * y := by positivity
      have := mul_le_mul_of_nonneg_right this hyy0
      linarith
    have e2 : (C0 : ℝ) * ((1 + c3) * δ * y) ≤ y * y / 2 := by
      have h1 : (C0 : ℝ) * ((1 + c3) * δ) ≤ 1 / 2 := by
        have : (C0 : ℝ) * ((1 + c3) * δ) ≤ ((C0 : ℝ) + 1) * ((1 + c3) * δ) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
      have h2 : (C0 : ℝ) * ((1 + c3) * δ * y) ≤ y / 2 := by
        have := mul_le_mul_of_nonneg_right h1 (by linarith : (0:ℝ) ≤ y)
        linarith
      have h3 : y / 2 ≤ y * y / 2 := by
        have := mul_le_mul_of_nonneg_left hy0 (by linarith : (0:ℝ) ≤ y)
        linarith
      linarith
    linarith

  have hlarge : ∀ n, max (max N1 ⌈(1 / δ) ^ 4⌉₊) 1 ≤ n → f n ≤ Real.exp (Real.sqrt n) := by
    intro n hn
    exact large n hn
  obtain ⟨K, hK, hKb⟩ := sa_bound_of_ge (f := f) (g := fun n => Real.exp (Real.sqrt n)) hf0
    (fun n => Real.one_le_exp (Real.sqrt_nonneg _)) (max (max N1 ⌈(1 / δ) ^ 4⌉₊) 1) hlarge
  exact ⟨K, hK, fun n _ => hKb n⟩

/-- The two size conditions of the gap step hold for large `n` (l.1952-1955), with the
gap length `G = ⌈2√n⌉`. -/
theorem gap_eventually (b : ℕ) (hb : 2 ≤ b) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 100) (R0 : ℕ)
    {Cθ BF : ℝ} (hCθ : 1 ≤ Cθ) (hBF : 0 < BF) :
    ∃ n0 : ℕ, 1 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
      2 * V0 n * ((R0 : ℝ) + 1) * (Cθ * (1 + Real.log n)) * (Cθ * (1 + Real.log n) * MF BF n) <
        (b : ℝ) ^ ⌈2 * Real.sqrt n⌉₊ ∧
      2 * (R0 + 1) * b ^ (⌊Cθ * (1 + Real.log n)⌋₊ * ⌈2 * Real.sqrt n⌉₊) ≤
        X0D b n (collar b ε n) := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < b := by linarith
  have hlb2 : Real.log 2 ≤ Real.log b :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hb)
  have hl2 := Real.log_two_gt_d9
  have hlC : 0 ≤ Real.log Cθ := Real.log_nonneg hCθ
  have hR1 : (1 : ℝ) ≤ (R0 : ℝ) + 1 := by have := (Nat.cast_nonneg R0 : (0:ℝ) ≤ R0); linarith
  have hlR : 0 ≤ Real.log ((R0 : ℝ) + 1) := Real.log_nonneg hR1
  set δ := 1 / (10 * (BF + 2) + 12 * Cθ + 1) with hδ
  have hden : 0 < 10 * (BF + 2) + 12 * Cθ + 1 := by positivity
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ * (10 * (BF + 2) + 12 * Cθ + 1) = 1 := by rw [hδ]; field_simp
  have hδa : δ * (BF + 2) ≤ 1 / 10 := by
    have : 0 ≤ δ * (12 * Cθ + 1) := by positivity
    linarith
  have hδb : 12 * Cθ * δ ≤ 1 := by
    have : 0 ≤ δ * (10 * (BF + 2) + 1) := by positivity
    linarith
  set c1 := Real.log 2 + Real.log ((R0 : ℝ) + 1) + 2 * Real.log Cθ with hc1
  set c2 := Real.log 2 + Real.log ((R0 : ℝ) + 1) with hc2
  have hc10 : 0 ≤ c1 := by rw [hc1]; linarith
  have hc20 : 0 ≤ c2 := by rw [hc2]; linarith
  obtain ⟨N1, hN1⟩ := sa_eventually_log_le (r := 1 / 2) (by norm_num) hδ0
  set T := 1 / δ + 4 * c1 + 10 + 10 * (c2 + 2) with hT
  have hT0 : 0 ≤ T := by positivity
  refine ⟨max (max N1 ⌈T ^ 2⌉₊) 1, le_max_right _ _, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set x := Real.sqrt n with hx
  have hxx : x * x = n := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  set lam := Real.log n with hlam
  have hlam0 : 0 ≤ lam := Real.log_nonneg hnR
  have hlamx : lam ≤ δ * x := by
    have := hN1 n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
    rwa [← Real.sqrt_eq_rpow] at this
  have hxT : T ≤ x := by
    have h1 : T ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
    rw [hx]; exact Real.le_sqrt_of_sq_le h1
  have hδx : 1 ≤ δ * x := by
    have : 1 / δ ≤ x := by linarith
    rwa [div_le_iff₀ hδ0, mul_comm] at this
  have hiδ : 0 ≤ 1 / δ := by positivity
  have hx1 : 10 ≤ x := by linarith
  have hxc1 : 4 * c1 + 1 ≤ x := by linarith
  have hxc2 : 10 * (c2 + 2) ≤ x := by linarith
  set G := ⌈2 * x⌉₊ with hG
  have hG1 : 2 * x ≤ G := Nat.le_ceil _
  have hG2 : (G : ℝ) < 2 * x + 1 := Nat.ceil_lt_add_one (by positivity)
  set K := Cθ * (1 + lam) with hK
  have hK1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le hCθ (by linarith)
  have hM1 := sa_MF_ge_one hBF hn1
  have hlogM := sa_log_MF_le hBF hn1
  constructor
  · -- (G1)
    have hV : V0 n = Real.exp x := rfl
    set Y := 2 * V0 n * ((R0 : ℝ) + 1) * K * (K * MF BF n) with hY
    have hY0 : 0 < Y := by rw [hY, hV]; positivity
    have hK0 : 0 < K := by linarith
    have hMF0 : 0 < MF BF n := by linarith
    have hlogY : Real.log Y = Real.log 2 + x + Real.log ((R0 : ℝ) + 1) + 2 * Real.log K +
        Real.log (MF BF n) := by
      have hR0 : (0:ℝ) < (R0 : ℝ) + 1 := by linarith
      rw [hY, Real.log_mul (x := 2 * V0 n * ((R0 : ℝ) + 1) * K) (y := K * MF BF n)
          (by rw [hV]; positivity) (by positivity),
        Real.log_mul (x := 2 * V0 n * ((R0 : ℝ) + 1)) (y := K) (by rw [hV]; positivity) hK0.ne',
        Real.log_mul (x := 2 * V0 n) (y := (R0 : ℝ) + 1) (by rw [hV]; positivity) hR0.ne',
        Real.log_mul (x := 2) (y := V0 n) (by norm_num) (by rw [hV]; positivity),
        Real.log_mul (x := K) (y := MF BF n) hK0.ne' hMF0.ne', hV, Real.log_exp]
      ring
    have hlogK : Real.log K ≤ Real.log Cθ + lam := by
      rw [hK, Real.log_mul (by linarith) (by linarith)]
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + lam by linarith)
      linarith
    have hbG : 2 * x * Real.log 2 ≤ Real.log ((b : ℝ) ^ G) := by
      rw [Real.log_pow]
      have := mul_le_mul hG1 hlb2 (by linarith) (by positivity)
      linarith
    rw [← Real.log_lt_log_iff hY0 (by positivity)]
    have h1 : (BF + 2) * lam ≤ x / 10 := by
      have := mul_le_mul_of_nonneg_left hlamx (by linarith : (0:ℝ) ≤ BF + 2)
      have h2 := mul_le_mul_of_nonneg_right hδa hx0
      linarith
    have h3 : BF * lam + 2 * lam ≤ x / 10 := by linarith
    have hbx : 1.3862943606 * x ≤ 2 * x * Real.log 2 := by
      have := mul_le_mul_of_nonneg_left hl2.le (by linarith : (0:ℝ) ≤ 2 * x)
      linarith
    rw [hlogY]
    linarith [hlogK, hlogM]
  · -- (G2)
    set m := ⌊K⌋₊ * G with hm
    have hmR : (m : ℝ) ≤ (n : ℝ) / 2 := by
      have hfl : (⌊K⌋₊ : ℝ) ≤ K := Nat.floor_le (by linarith)
      have h1 : K ≤ Cθ * (2 * δ * x) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h2 : (G : ℝ) ≤ 3 * x := by linarith
      have h3 : (m : ℝ) ≤ Cθ * (2 * δ * x) * (3 * x) := by
        rw [hm, Nat.cast_mul]
        exact mul_le_mul (hfl.trans h1) h2 (Nat.cast_nonneg _) (by positivity)
      have h4 : Cθ * (2 * δ * x) * (3 * x) = (12 * Cθ * δ) * (x * x) / 2 := by ring
      rw [h4, hxx] at h3
      have := mul_le_mul_of_nonneg_right hδb (by linarith : (0:ℝ) ≤ n)
      linarith
    have hl := collar_le hb hε n
    set l := collar b ε n with hl'
    have hlR : (2 * l : ℝ) ≤ (n : ℝ) / 100 + 2 := by
      have : ε / 10000 * (n : ℝ) ≤ n / 1000000 := by
        have := mul_le_mul_of_nonneg_right (show ε / 10000 ≤ 1 / 1000000 by linarith)
          (Nat.cast_nonneg n : (0:ℝ) ≤ n)
        linarith
      linarith
    have hnl : (n : ℝ) - 2 * l ≤ ((n - 2 * l : ℕ) : ℝ) := by
      by_cases h : 2 * l ≤ n
      · rw [Nat.cast_sub h]; push_cast; linarith
      · push Not at h
        have : (n : ℝ) < 2 * l := by exact_mod_cast h
        have : (0 : ℝ) ≤ ((n - 2 * l : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
    -- the floor
    have hX : 2 * (R0 + 1) * b ^ m ≤ ⌊((b ^ (n - 2 * l) : ℕ) : ℝ) / V0 n ^ 2⌋₊ := by
      apply Nat.le_floor
      have hV2 : V0 n ^ 2 = Real.exp (2 * x) := by
        rw [show V0 n = Real.exp x from rfl, ← Real.exp_nat_mul]; push_cast; ring_nf
      rw [hV2, le_div_iff₀ (Real.exp_pos _)]
      have hpos : (0 : ℝ) < ((2 * (R0 + 1) * b ^ m : ℕ) : ℝ) * Real.exp (2 * x) := by positivity
      rw [← Real.log_le_log_iff hpos (by positivity)]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]
      push_cast
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow]
      have hlb : 0.69 ≤ Real.log b := by linarith
      have hA : (m : ℝ) * Real.log b ≤ (n : ℝ) / 2 * Real.log b :=
        mul_le_mul_of_nonneg_right hmR (by linarith)
      have hB : ((n : ℝ) * 99 / 100 - 2) * Real.log b ≤ ((n - 2 * l : ℕ) : ℝ) * Real.log b :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h10x : 10 * x ≤ x * x := mul_le_mul_of_nonneg_right hx1 hx0
      have hn100 : (100 : ℝ) ≤ n := by linarith
      have hC : ((n : ℝ) * 49 / 100 - 2) * 0.69 ≤ ((n : ℝ) * 49 / 100 - 2) * Real.log b :=
        mul_le_mul_of_nonneg_left hlb (by linarith)
      have h2x : 2 * x ≤ (n : ℝ) / 5 := by linarith
      have hc2' : c2 + 2 ≤ (n : ℝ) / 100 := by linarith
      linarith
    exact hX.trans (le_max_right _ _)

/-! ## Small facts for the assembly -/

theorem sa_norm_expCell_le (b n l : ℕ) (f : TwCyl) (θ : ℝ) (m : ℕ) :
    ‖expCell b n l f θ m‖ ≤ 1 := by
  unfold expCell; split_ifs
  · rw [norm_ePhase]
  · simp

theorem sa_Mz_le_X0D (b n l : ℕ) :
    ((b ^ (n - 2 * l) : ℕ) : ℝ) ≤ 2 * V0 n ^ 2 * (X0D b n l : ℝ) := by
  have hV : 1 ≤ V0 n := Real.one_le_exp (Real.sqrt_nonneg _)
  have hV2 : 0 < V0 n ^ 2 := by positivity
  set y := ((b ^ (n - 2 * l) : ℕ) : ℝ) / V0 n ^ 2 with hy
  have hMz : ((b ^ (n - 2 * l) : ℕ) : ℝ) = y * V0 n ^ 2 := by rw [hy]; field_simp
  have hX1 : (1 : ℝ) ≤ X0D b n l := by unfold X0D; exact_mod_cast le_max_left _ _
  have hXf : ((⌊y⌋₊ : ℕ) : ℝ) ≤ X0D b n l := by unfold X0D; exact_mod_cast le_max_right _ _
  rw [hMz]
  by_cases h1 : y < 1
  · have : y * V0 n ^ 2 ≤ V0 n ^ 2 := by nlinarith
    nlinarith
  · push Not at h1
    have hfl : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
    have hfl1 : (1 : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff y).2 h1
    have : y ≤ 2 * X0D b n l := by linarith
    nlinarith

theorem sa_coprime_q {q b r r0 : ℕ} (hb : 2 ≤ b) (hr : 2 ≤ r)
    (hq : Nat.Coprime q (radNat (b * r))) (hr0 : ∀ p : ℕ, p.Prime → p ∣ r0 → p ∣ b * r) :
    Nat.Coprime q b ∧ Nat.Coprime q r0 := by
  have hbr : Nat.Coprime q (b * r) := coprime_of_coprime_radNat (by positivity) hq
  refine ⟨Nat.Coprime.coprime_dvd_right (Dvd.intro r rfl) hbr, ?_⟩
  refine Nat.coprime_of_dvd fun p hp hpq hpr => ?_
  have h1 : p ∣ Nat.gcd q (b * r) := Nat.dvd_gcd hpq (hr0 p hp hpr)
  rw [hbr] at h1
  exact hp.one_lt.ne' (Nat.dvd_one.mp h1)

/-! ## Node_PCSubcaseA -/

set_option maxHeartbeats 1600000 in
/-- **Node_PCSubcaseA is proved** (l.1949-1966). -/
theorem node_pcSubcaseA (b r C0 : ℕ) : Node_PCSubcaseA b r C0 := by
  intro hb hr hC0 ε Kc hε hε1 R0 Cθ hCθ BF hBF
  obtain ⟨K1, hK1, hK1b⟩ := massF_Lg_le b C0 hb hCθ hBF
  obtain ⟨n0, hn01, hn0b⟩ := gap_eventually b hb hε hε1 R0 hCθ hBF
  set LB := Lg (b ^ n0) with hLB
  have hLB1 : 1 ≤ LB := one_le_Lg _
  set Cs : ℝ := 2 * ((b ^ n0 : ℕ) : ℝ) * LB ^ (C0 + 1) + 2 * LB ^ C0 with hCs
  have hCs0 : 0 ≤ Cs := by positivity
  refine ⟨K1 * (Cs + 32), by positivity, ?_⟩
  intro n hn L R U0 Q0 α f hctx θ hθ a1 v1 hv1 hcop happ hv1V
  obtain ⟨hL, hLR, hR, hUQ, hα, hWF, hr0R, hint⟩ := hctx
  set l := collar b ε n with hl
  set W := radNat (b * r)
  set αL := alphaLow b (S0F BF n) α with hαL
  have hM0 : 0 < massF Cθ BF n := massF_pos hCθ hBF n hn
  have hRHS0 : 0 ≤ K1 * (Cs + 32) * ((U0 : ℝ) * Q0) * Real.exp (3 * Real.sqrt n) := by positivity
  by_cases h0 : U0 = 0 ∨ Q0 = 0
  · rw [typeISum_eq_zero_of _ _ _ U0 Q0 _ h0, mul_zero]; exact hRHS0
  push Not at h0
  have hU1 : (1 : ℝ) ≤ U0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0.1
  have hQ1 : (1 : ℝ) ≤ Q0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0.2
  set N : ℝ := ((b ^ n : ℕ) : ℝ) with hN
  have hN1 : (1 : ℝ) ≤ N := by simp only [hN]; exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hNle : N ^ (1 - ε) ≤ N := by
    calc N ^ (1 - ε) ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = N := Real.rpow_one _
  have hUN : U0 ≤ b ^ n := by
    have : (U0 : ℝ) ≤ N := by nlinarith
    exact_mod_cast (show (U0 : ℝ) ≤ ((b ^ n : ℕ) : ℝ) from this)
  have hQN : Q0 ≤ b ^ n := by
    have : (Q0 : ℝ) ≤ N := by nlinarith
    exact_mod_cast (show (Q0 : ℝ) ≤ ((b ^ n : ℕ) : ℝ) from this)
  -- the weight
  have hαsum : ∑ u ∈ Finset.Icc 1 U0, ‖αL u‖ ≤ U0 * Lg (b ^ n) ^ C0 := by
    calc ∑ u ∈ Finset.Icc 1 U0, ‖αL u‖ ≤ ∑ u ∈ Finset.Icc 1 U0, (tauK C0 u : ℝ) :=
          Finset.sum_le_sum fun u _ => norm_alphaLow_le hα u
      _ ≤ U0 * Lg U0 ^ C0 := sum_tauK_le U0 C0
      _ ≤ U0 * Lg (b ^ n) ^ C0 := by
          gcongr
          · exact (zero_le_one.trans (one_le_Lg _))
          · exact Lg_mono hUN
  have hK1n := hK1b n hn
  have hLgn1 : 1 ≤ Lg (b ^ n) := one_le_Lg _
  have hmassle : massF Cθ BF n ≤ K1 * Real.exp (Real.sqrt n) := by
    have : massF Cθ BF n ≤ massF Cθ BF n * Lg (b ^ n) ^ C0 :=
      le_mul_of_one_le_right hM0.le (one_le_pow₀ hLgn1)
    linarith
  have hsq0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have he13 : Real.exp (Real.sqrt n) ≤ Real.exp (3 * Real.sqrt n) := Real.exp_le_exp.2 (by linarith)
  by_cases hsmall : n < n0
  · -- small `n`: the trivial bound
    have hI : ∀ m ∈ Finset.Ico L R, m < b ^ n := fun m hm => by
      rw [Finset.mem_Ico] at hm; omega
    have htriv := typeISum_le_gen (X := b ^ n) W (expCell b n l f θ) (Finset.Ico L R) hI
      zero_le_one (fun m _ => sa_norm_expCell_le b n l f θ m) U0 Q0 αL
    have hbn : ((b ^ n : ℕ) : ℝ) ≤ ((b ^ n0 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) hsmall.le
    have hLgn : Lg (b ^ n) ≤ LB := Lg_mono (Nat.pow_le_pow_right (by omega) hsmall.le)
    have hLQ : Lg Q0 ≤ LB := (Lg_mono hQN).trans hLgn
    have hLU : Lg U0 ≤ LB := (Lg_mono hUN).trans hLgn
    have hdiv : ∑ u ∈ Finset.Icc 1 U0, ‖αL u‖ / u ≤ LB ^ C0 := by
      calc ∑ u ∈ Finset.Icc 1 U0, ‖αL u‖ / u ≤ ∑ u ∈ Finset.Icc 1 U0, (tauK C0 u : ℝ) / u :=
            Finset.sum_le_sum fun u _ => div_le_div_of_nonneg_right (norm_alphaLow_le hα u)
              (Nat.cast_nonneg _)
        _ ≤ Lg U0 ^ C0 := sum_tauK_div_le U0 C0
        _ ≤ LB ^ C0 := pow_le_pow_left₀ (zero_le_one.trans (one_le_Lg _)) hLU C0
    have hsum1 : ∑ u ∈ Finset.Icc 1 U0, ‖αL u‖ ≤ U0 * LB ^ C0 :=
      hαsum.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hLgn C0)
        (Nat.cast_nonneg _))
    have hUQ1 : (1 : ℝ) ≤ (U0 : ℝ) * Q0 := one_le_mul_of_one_le_of_one_le hU1 hQ1
    have hT : typeISum W (expCell b n l f θ) (Finset.Ico L R) U0 Q0 αL ≤ Cs * ((U0 : ℝ) * Q0) := by
      refine htriv.trans ?_
      have hS0 : 0 ≤ ∑ u ∈ Finset.Icc 1 U0, ‖αL u‖ / u :=
        Finset.sum_nonneg fun u _ => by positivity
      have t1 : 2 * 1 * ((b ^ n : ℕ) : ℝ) * Lg Q0 * (∑ u ∈ Finset.Icc 1 U0, ‖αL u‖ / u) ≤
          2 * ((b ^ n0 : ℕ) : ℝ) * LB ^ (C0 + 1) * ((U0 : ℝ) * Q0) := by
        have := mul_le_mul (mul_le_mul hbn hLQ (by linarith [one_le_Lg Q0]) (by positivity)) hdiv
          hS0 (by positivity)
        rw [pow_succ]
        have hx0 : 0 ≤ ((b ^ n0 : ℕ) : ℝ) * LB * LB ^ C0 := by positivity
        nlinarith
      have t2 : 2 * 1 * (Q0 : ℝ) * ∑ u ∈ Finset.Icc 1 U0, ‖αL u‖ ≤
          2 * LB ^ C0 * ((U0 : ℝ) * Q0) := by
        have := mul_le_mul_of_nonneg_left hsum1 (by positivity : (0:ℝ) ≤ 2 * Q0)
        nlinarith
      rw [hCs]; nlinarith
    calc massF Cθ BF n * typeISum W (expCell b n l f θ) (Finset.Ico L R) U0 Q0 αL
        ≤ (K1 * Real.exp (Real.sqrt n)) * (Cs * ((U0 : ℝ) * Q0)) :=
          mul_le_mul hmassle hT (typeISum_nonneg _ _ _ _ _ _) (by positivity)
      _ ≤ (K1 * Real.exp (3 * Real.sqrt n)) * ((Cs + 32) * ((U0 : ℝ) * Q0)) := by
          gcongr; linarith
      _ = _ := by ring
  push Not at hsmall
  -- large `n`: the gap step gives `(q, v_1) = 1`
  obtain ⟨hG1', hG2'⟩ := hn0b n hsmall
  obtain ⟨S, c, hSr, hScard, hcj, hθeq⟩ := hθ
  obtain ⟨htop, hrz, hr01, hr0b, hr0p, -, -, -, -⟩ := hWF
  have hsqrt1 : 1 ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]; norm_num; exact_mod_cast hn
  have hGpos : 1 ≤ ⌈2 * Real.sqrt n⌉₊ := Nat.one_le_iff_ne_zero.2 (by
    rw [Ne, Nat.ceil_eq_zero, not_le]; linarith)
  set K := Cθ * (1 + Real.log n) with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    positivity
  have hMF0 : 0 ≤ MF BF n := by unfold MF; positivity
  have hgap := gap_dvd (l := l) (G := ⌈2 * Real.sqrt n⌉₊) (X0 := X0D b n l) S c (K * MF BF n)
    a1 θ hb hr01 hv1 hGpos hcop (fun j hj => (hSr j hj).1) hcj hθeq happ
    (by
      have hcard : (S.card : ℝ) ≤ K := hScard
      have hr0' : (f.r0 : ℝ) ≤ (R0 : ℝ) + 1 := by
        have : (f.r0 : ℝ) ≤ R0 := by exact_mod_cast hr0R
        linarith
      refine lt_of_le_of_lt ?_ hG1'
      have hV0 : 0 ≤ V0 n := (Real.exp_pos _).le
      have hR0' : (0 : ℝ) ≤ (R0 : ℝ) + 1 := by positivity
      have p1 : 0 ≤ 2 * V0 n := by linarith
      have p2 : 0 ≤ 2 * V0 n * ((R0 : ℝ) + 1) := mul_nonneg p1 hR0'
      have p3 : 0 ≤ 2 * V0 n * ((R0 : ℝ) + 1) * K := mul_nonneg p2 hK0
      have h1 : 2 * (v1 : ℝ) * f.r0 ≤ 2 * V0 n * ((R0 : ℝ) + 1) :=
        mul_le_mul (by linarith) hr0' (Nat.cast_nonneg _) p1
      have h2 : 2 * (v1 : ℝ) * f.r0 * S.card ≤ 2 * V0 n * ((R0 : ℝ) + 1) * K :=
        mul_le_mul h1 hcard (Nat.cast_nonneg _) p2
      exact mul_le_mul h2 le_rfl (mul_nonneg hK0 hMF0) p3)
    (by
      refine le_trans ?_ hG2'
      have hc : S.card ≤ ⌊K⌋₊ := Nat.le_floor hScard
      have h1 : 2 * f.r0 ≤ 2 * (R0 + 1) := by omega
      have h2 : b ^ (S.card * ⌈2 * Real.sqrt n⌉₊) ≤ b ^ (⌊K⌋₊ * ⌈2 * Real.sqrt n⌉₊) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ hc)
      exact Nat.mul_le_mul h1 h2)
  obtain ⟨k, hvk⟩ := hgap
  -- the per-`(q,u)` bound
  set β : ℝ := θ - (a1 : ℝ) / ((v1 : ℝ) * ((b ^ l : ℕ) : ℝ)) with hβ
  set Kb : ℝ := 4 + 2 * v1 + 4 * Real.pi * v1 * |β| * ((b ^ (n - l) : ℕ) : ℝ) with hKb
  have hJ : Finset.Ico (f.top * b ^ (n - l)) (f.top * b ^ (n - l) + b ^ (n - l)) ⊆ Finset.Ico L R := by
    intro m hm
    rw [Finset.mem_Ico] at hm ⊢
    have h1 := hint.1; have h2 := hint.2
    rw [Nat.add_mul, one_mul] at h2
    constructor <;> omega
  have hdiff : ∀ q, 1 ≤ q → q ≤ Q0 → Nat.Coprime q W → ∀ u, 1 ≤ u → u ≤ U0 →
      Nat.Coprime u q → ∀ a a',
      ‖(∑ m ∈ (Finset.Ico L R).filter (fun m => u ∣ m ∧ m % q = a % q), expCell b n l f θ m) -
        ∑ m ∈ (Finset.Ico L R).filter (fun m => u ∣ m ∧ m % q = a' % q), expCell b n l f θ m‖
        ≤ Kb := by
    intro q hq1 _ hqW u hu1 _ huq a a'
    obtain ⟨hqb, hqr0⟩ := sa_coprime_q hb hr hqW hr0p
    have hqB : Nat.Coprime q (b ^ l) := Nat.Coprime.pow_right l hqb
    have hqv : Nat.Coprime q v1 :=
      Nat.Coprime.coprime_dvd_right hvk (Nat.Coprime.mul_right hqr0 (Nat.Coprime.pow_right k hqb))
    rw [sum_expCell_eq_shift (by omega) f θ _ hJ u q a,
      sum_expCell_eq_shift (by omega) f θ _ hJ u q a']
    have hθβ : θ = (a1 : ℝ) / ((v1 : ℝ) * ((b ^ l : ℕ) : ℝ)) + β := by rw [hβ]; ring
    rw [hθβ]
    exact shift_diff_le a1 β (by omega) (by omega) (pow_pos (by omega) _) (by omega) huq hqB hqv a a'
  have hKb0 : 0 ≤ Kb := by positivity
  have hTS := typeISum_le_of_diff W (expCell b n l f θ) (Finset.Ico L R) U0 Q0 αL hKb0 hdiff
  -- `Kb ≤ 32 V_0^2`
  have hV1 : 1 ≤ V0 n := Real.one_le_exp (Real.sqrt_nonneg _)
  have hbl : (0 : ℝ) < ((b ^ l : ℕ) : ℝ) := by exact_mod_cast pow_pos (by omega : 0 < b) l
  have hv1R : (0 : ℝ) < v1 := by exact_mod_cast hv1
  have hX0R : (1 : ℝ) ≤ X0D b n l := by unfold X0D; exact_mod_cast le_max_left _ _
  have hβle : |β| ≤ 1 / ((v1 : ℝ) * X0D b n l * ((b ^ l : ℕ) : ℝ)) := by
    have e : β = ((b : ℝ) ^ l * θ - (a1 : ℝ) / v1) / ((b ^ l : ℕ) : ℝ) := by
      rw [hβ]; push_cast; field_simp
    rw [e, abs_div, abs_of_pos hbl, div_le_div_iff₀ hbl (by positivity)]
    have := mul_le_mul_of_nonneg_right happ hbl.le
    calc |(b : ℝ) ^ l * θ - (a1 : ℝ) / v1| * ((v1 : ℝ) * X0D b n l * ((b ^ l : ℕ) : ℝ))
        = (|(b : ℝ) ^ l * θ - (a1 : ℝ) / v1| * ((b ^ l : ℕ) : ℝ)) * ((v1 : ℝ) * X0D b n l) := by
          ring
      _ ≤ (1 / ((v1 : ℝ) * X0D b n l) * ((b ^ l : ℕ) : ℝ)) * ((v1 : ℝ) * X0D b n l) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = 1 * ((b ^ l : ℕ) : ℝ) := by field_simp
  have hXle : ((b ^ (n - l) : ℕ) : ℝ) ≤ ((b ^ l : ℕ) : ℝ) * ((b ^ (n - 2 * l) : ℕ) : ℝ) := by
    push_cast; rw [← pow_add]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ b)) (by omega)
  have hMz := sa_Mz_le_X0D b n l
  have hvbX : (v1 : ℝ) * |β| * ((b ^ (n - l) : ℕ) : ℝ) ≤ 2 * V0 n ^ 2 := by
    have h1 : (v1 : ℝ) * |β| ≤ 1 / (X0D b n l * ((b ^ l : ℕ) : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hβle hv1R.le
      calc (v1 : ℝ) * |β| ≤ v1 * (1 / ((v1 : ℝ) * X0D b n l * ((b ^ l : ℕ) : ℝ))) := this
        _ = 1 / (X0D b n l * ((b ^ l : ℕ) : ℝ)) := by field_simp
    calc (v1 : ℝ) * |β| * ((b ^ (n - l) : ℕ) : ℝ) ≤ 1 / (X0D b n l * ((b ^ l : ℕ) : ℝ)) * ((b ^ (n - l) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
      _ ≤ 1 / (X0D b n l * ((b ^ l : ℕ) : ℝ)) *
            (((b ^ l : ℕ) : ℝ) * ((b ^ (n - 2 * l) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hXle (by positivity)
      _ = ((b ^ (n - 2 * l) : ℕ) : ℝ) / X0D b n l := by field_simp
      _ ≤ 2 * V0 n ^ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hKbV : Kb ≤ 32 * V0 n ^ 2 := by
    have hv1V' : (v1 : ℝ) ≤ V0 n ^ 2 := by nlinarith
    have h4 : 4 * Real.pi * v1 * |β| * ((b ^ (n - l) : ℕ) : ℝ) = 4 * Real.pi * ((v1 : ℝ) * |β| * ((b ^ (n - l) : ℕ) : ℝ)) := by ring
    have h5 : 4 * Real.pi * ((v1 : ℝ) * |β| * ((b ^ (n - l) : ℕ) : ℝ)) ≤ 4 * 3.15 * (2 * V0 n ^ 2) :=
      mul_le_mul (by linarith) hvbX (by positivity) (by norm_num)
    have : (1 : ℝ) ≤ V0 n ^ 2 := one_le_pow₀ hV1
    rw [hKb]; linarith
  have hV2 : V0 n ^ 2 = Real.exp (2 * Real.sqrt n) := by
    rw [show V0 n = Real.exp (Real.sqrt n) from rfl, ← Real.exp_nat_mul]; push_cast; ring_nf
  have hT : typeISum W (expCell b n l f θ) (Finset.Ico L R) U0 Q0 αL ≤
      ((U0 : ℝ) * Q0) * Lg (b ^ n) ^ C0 * (32 * V0 n ^ 2) := by
    refine hTS.trans ?_
    have := mul_le_mul hαsum hKbV hKb0 (by positivity)
    have h2 := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg Q0 : (0:ℝ) ≤ Q0)
    nlinarith
  calc massF Cθ BF n * typeISum W (expCell b n l f θ) (Finset.Ico L R) U0 Q0 αL
      ≤ massF Cθ BF n * (((U0 : ℝ) * Q0) * Lg (b ^ n) ^ C0 * (32 * V0 n ^ 2)) :=
        mul_le_mul_of_nonneg_left hT hM0.le
    _ = (massF Cθ BF n * Lg (b ^ n) ^ C0) * (32 * ((U0 : ℝ) * Q0) * V0 n ^ 2) := by ring
    _ ≤ (K1 * Real.exp (Real.sqrt n)) * (32 * ((U0 : ℝ) * Q0) * V0 n ^ 2) :=
        mul_le_mul_of_nonneg_right hK1n (by positivity)
    _ = 32 * K1 * ((U0 : ℝ) * Q0) * Real.exp (3 * Real.sqrt n) := by
        rw [hV2, mul_comm (32 : ℝ), ← mul_assoc]
        have : Real.exp (Real.sqrt n) * Real.exp (2 * Real.sqrt n) = Real.exp (3 * Real.sqrt n) := by
          rw [← Real.exp_add]; ring_nf
        calc K1 * Real.exp (Real.sqrt n) * (((U0 : ℝ) * Q0) * 32) * Real.exp (2 * Real.sqrt n)
            = 32 * K1 * ((U0 : ℝ) * Q0) * (Real.exp (Real.sqrt n) * Real.exp (2 * Real.sqrt n)) := by
              ring
          _ = _ := by rw [this]
    _ ≤ K1 * (Cs + 32) * ((U0 : ℝ) * Q0) * Real.exp (3 * Real.sqrt n) := by
        have : 0 ≤ K1 * Cs * ((U0 : ℝ) * Q0) * Real.exp (3 * Real.sqrt n) := by positivity
        nlinarith

/-- **Current reduction of `Node_TerminalR0`**: Subcase A is proved, so only Step 2
(`Node_PCFejer`) and Subcase B (`Node_PCSubcaseB`) remain. -/
theorem node_terminalR0_of_fejer_subcaseB (b r C0 : ℕ) (hF : Node_PCFejer b r C0)
    (hB : Node_PCSubcaseB b r C0) : Node_TerminalR0 b r C0 :=
  node_terminalR0_of_steps b r C0 hF (node_pcSubcaseA b r C0) hB

end D1220.B3
