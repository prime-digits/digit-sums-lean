import DigitSums.D5Complete
import DigitSums.D5SmallFreq
import DigitSums.D5Rplus
import DigitSums.FewRunsFourier
import DigitSums.FewRunsMoments

/-!
# D5 completion, part 2 (work package B15b)

* Part A: the last sentence of `cor:M`(b): equidistribution and the function `R₀(L)`.
* Part B: Lemma `lem:e2c-moments` in the printed form.
-/

namespace DigitSums.D5Complete2

open Finset Real ArithmeticFunction DigitSums Filter Topology
open scoped Nat

/-! ## Part A -/

/-- `θ(n-1) ≥ n/2` for large `n`. -/
theorem theta_half_eventually :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n : ℝ) / 2 ≤ Chebyshev.theta ((n : ℝ) - 1) := by
  obtain ⟨X0, hX⟩ := D5SmallFreq.psi_ge_09
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨⌈max X0 ((10 * (|C| + 1)) ^ 2)⌉₊ + 2, fun n hn => ?_⟩
  have hnr : ((⌈max X0 ((10 * (|C| + 1)) ^ 2)⌉₊ : ℝ)) + 2 ≤ n := by exact_mod_cast hn
  have hceil := Nat.le_ceil (max X0 ((10 * (|C| + 1)) ^ 2))
  set x : ℝ := (n : ℝ) - 1 with hx
  have h1 : X0 ≤ x := by
    have := le_max_left X0 ((10 * (|C| + 1)) ^ 2); rw [hx]; linarith
  have h2 : (10 * (|C| + 1)) ^ 2 ≤ x := by
    have := le_max_right X0 ((10 * (|C| + 1)) ^ 2); rw [hx]; linarith
  have hx0 : 0 ≤ x := by nlinarith [sq_nonneg (10 * (|C| + 1))]
  have hs : 10 * (|C| + 1) ≤ Real.sqrt x :=
    Real.le_sqrt_of_sq_le h2
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
  have hps := hX x h1
  have hCx := hC x
  have hCa : C * Real.sqrt x ≤ |C| * Real.sqrt x :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _)
  set s := Real.sqrt x
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hn' : (n : ℝ) / 2 = (x + 1) / 2 := by rw [hx]; ring
  rw [hn']
  nlinarith [abs_nonneg C]

/-- Relative error: for `R ≥ 2` and `ε > 0` there is `N` such that for all `n ≥ N` without runs
longer than `R`, `|Σ_{p<n prime, D(p) even} log p - θ(n-1)/2| ≤ ε θ(n-1)`. -/
theorem relative_error {R : ℕ} (hR : 2 ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → NoRun n n.size R →
      |D5Complete.primeClassSum n 2 0 - Chebyshev.theta ((n : ℝ) - 1) / 2| ≤
        ε * Chebyshev.theta ((n : ℝ) - 1) := by
  obtain ⟨C, hC⟩ := D5Complete.corM_b_printed R hR
  obtain ⟨N1, hN1⟩ := theta_half_eventually
  set δ : ℝ := 1 / (133200 * ((R : ℝ) + 5)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hlo := isLittleO_log_rpow_rpow_atTop (8 / 3 : ℝ) hδ0
  have hc : 0 < ε / (4 * (|C| + 1)) := by positivity
  have hev := hlo.def hc
  obtain ⟨X1, hX1⟩ := eventually_atTop.1 (hev.and (eventually_gt_atTop 0))
  obtain ⟨N2, hN2⟩ := eventually_atTop.1
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop X1)
  refine ⟨max (max N1 N2) 3, le_trans (by norm_num) (le_max_right _ _), fun n hn hrun => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hX := hX1 n (hN2 n hn2)
  have hth := hN1 n hn1
  have hb := hC n (by omega) hrun
  obtain ⟨hlog, _⟩ := hX
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    at hlog
  have hnp : (n : ℝ) ^ (1 - δ) * (n : ℝ) ^ δ = n := by
    rw [← Real.rpow_add (by linarith)]; simp
  have hnpos : 0 < (n : ℝ) ^ (1 - δ) := Real.rpow_pos_of_pos (by linarith) _
  have hCa : C ≤ |C| + 1 := (le_abs_self C).trans (by linarith)
  have hl0 : 0 ≤ Real.log n ^ (8 / 3 : ℝ) := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  calc _ ≤ C * (n : ℝ) ^ (1 - δ) * Real.log n ^ (8 / 3 : ℝ) := hb
    _ ≤ (|C| + 1) * (n : ℝ) ^ (1 - δ) * Real.log n ^ (8 / 3 : ℝ) := by gcongr
    _ ≤ (|C| + 1) * (n : ℝ) ^ (1 - δ) * (ε / (4 * (|C| + 1)) * (n : ℝ) ^ δ) := by gcongr
    _ = ε / 4 * n := by
        rw [show (|C| + 1) * (n : ℝ) ^ (1 - δ) * (ε / (4 * (|C| + 1)) * (n : ℝ) ^ δ) =
          (|C| + 1) * (ε / (4 * (|C| + 1))) * ((n : ℝ) ^ (1 - δ) * (n : ℝ) ^ δ) by ring, hnp]
        field_simp
    _ ≤ ε * Chebyshev.theta ((n : ℝ) - 1) := by nlinarith


/-- The predicate "relative error at most `ε` from size `L` on" used for the diagonal choice. -/
def Good (R : ℕ) (ε : ℝ) (L : ℕ) : Prop :=
  ∀ n : ℕ, L ≤ n.size → NoRun n n.size R →
    |D5Complete.primeClassSum n 2 0 - Chebyshev.theta ((n : ℝ) - 1) / 2| ≤
      ε * Chebyshev.theta ((n : ℝ) - 1)

theorem exists_good {R : ℕ} (hR : 2 ≤ R) {ε : ℝ} (hε : 0 < ε) : ∃ L, Good R ε L := by
  obtain ⟨N, hN2, hN⟩ := relative_error hR hε
  refine ⟨N + 1, fun n hL hrun => hN n ?_ hrun⟩
  have h1 : N < n.size := hL
  have h2 : 2 ^ N ≤ n := Nat.lt_size.1 h1
  exact (Nat.lt_two_pow_self).le.trans h2

/-- **Paper: D5 Proposition `cor:M` (b), last sentence (label `cor:M`).** There is a function
`R₀ : ℕ → ℕ` with `R₀(L) → ∞` such that, uniformly for the `n` whose runs have length at most
`R₀(L(n))`, `L(n) = n.size`, the sum over primes `p < n` with `D(p)` even is `(1/2 + o(1)) θ(n-1)`:
for every `ε > 0` there is `L₁` with `|Σ - θ(n-1)/2| ≤ ε θ(n-1)` for all such `n` with `L(n) ≥ L₁`. -/
theorem corM_b_R0 :
    ∃ R0 : ℕ → ℕ, Tendsto R0 atTop atTop ∧ ∀ ε : ℝ, 0 < ε → ∃ L1 : ℕ, ∀ n : ℕ, L1 ≤ n.size →
      NoRun n n.size (R0 n.size) →
        |D5Complete.primeClassSum n 2 0 - Chebyshev.theta ((n : ℝ) - 1) / 2| ≤
          ε * Chebyshev.theta ((n : ℝ) - 1) := by
  classical
  have hex : ∀ R : ℕ, ∃ L, 2 ≤ R → Good R (1 / (R : ℝ)) L := by
    intro R
    by_cases hR : 2 ≤ R
    · obtain ⟨L, hL⟩ := exists_good hR (by positivity : (0 : ℝ) < 1 / (R : ℝ)) 
      exact ⟨L, fun _ => hL⟩
    · exact ⟨0, fun h => absurd h hR⟩
  choose LL hLL using hex
  set R0 : ℕ → ℕ := fun L => Nat.findGreatest (fun R => 2 ≤ R ∧ LL R ≤ L) L with hR0
  have hge : ∀ R L : ℕ, 2 ≤ R → R ≤ L → LL R ≤ L → R ≤ R0 L := fun R L h2 hRL hLR =>
    Nat.le_findGreatest hRL ⟨h2, hLR⟩
  refine ⟨R0, ?_, fun ε hε => ?_⟩
  · refine tendsto_atTop_atTop.2 fun R => ?_
    refine ⟨max (max R 2) (LL (max R 2)), fun L hL => ?_⟩
    have h1 : max R 2 ≤ L := (le_max_left _ _).trans hL
    have h2 : LL (max R 2) ≤ L := (le_max_right _ _).trans hL
    exact (le_max_left R 2).trans (hge _ L (le_max_right _ _) h1 h2)
  · set R : ℕ := max 2 ⌈1 / ε⌉₊ with hR
    have hR2 : 2 ≤ R := le_max_left _ _
    refine ⟨max R (LL R), fun n hn hrun => ?_⟩
    set L := n.size
    have hRL : R ≤ L := (le_max_left _ _).trans hn
    have hLR : LL R ≤ L := (le_max_right _ _).trans hn
    have hbig : R ≤ R0 L := hge R L hR2 hRL hLR
    have hspec : 2 ≤ R0 L ∧ LL (R0 L) ≤ L :=
      Nat.findGreatest_spec (P := fun R => 2 ≤ R ∧ LL R ≤ L) (m := R) hRL ⟨hR2, hLR⟩
    have hg := hLL (R0 L) hspec.1 n hspec.2 hrun
    have hθ : 0 ≤ Chebyshev.theta ((n : ℝ) - 1) := Chebyshev.theta_nonneg _
    refine hg.trans ?_
    apply mul_le_mul_of_nonneg_right _ hθ
    have hRr : 1 / ε ≤ (R0 L : ℝ) := by
      have : (⌈1 / ε⌉₊ : ℝ) ≤ R := by exact_mod_cast le_max_right _ _
      have h2 : (R : ℝ) ≤ R0 L := by exact_mod_cast hbig
      linarith [Nat.le_ceil (1 / ε)]
    have hpos : 0 < (R0 L : ℝ) := by exact_mod_cast (by omega : 0 < R0 L)
    rw [div_le_iff₀ hpos]
    rw [div_le_iff₀ hε] at hRr
    linarith


/-! ### Equidistribution modulo a fixed `m` -/

theorem count_one (m' : ℕ) (hm : 0 < m') (k : ℤ) :
    ((range m').filter (fun j : ℕ => ((2 * m' : ℕ) : ℤ) ∣ 2 * k - 2 * (j : ℤ))).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨(k % (m' : ℤ)).toNat, ?_⟩
  have hm' : (0 : ℤ) < m' := by exact_mod_cast hm
  have h0 : 0 ≤ k % (m' : ℤ) := Int.emod_nonneg _ hm'.ne'
  have h1 : k % (m' : ℤ) < m' := Int.emod_lt_of_pos _ hm'
  ext j
  simp only [mem_filter, mem_range, mem_singleton]
  have e : (2 : ℤ) * k - 2 * j = 2 * (k - j) := by ring
  have hd : (((2 * m' : ℕ) : ℤ) ∣ 2 * k - 2 * (j : ℤ)) ↔ (m' : ℤ) ∣ k - j := by
    rw [e]; push_cast; exact Int.mul_dvd_mul_iff_left (by norm_num)
  rw [hd]
  constructor
  · rintro ⟨hj, hdv⟩
    have : (j : ℤ) ≡ k [ZMOD m'] := (Int.modEq_iff_dvd.2 hdv)
    have hjm : (j : ℤ) % m' = j := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hj)
    have : (j : ℤ) = k % m' := by rw [← hjm]; exact this
    omega
  · intro hj
    have hj' : (j : ℤ) = k % m' := by omega
    refine ⟨by omega, ?_⟩
    apply Int.modEq_iff_dvd.1
    show (j : ℤ) % m' = k % m'
    rw [hj']; exact Int.emod_emod_of_dvd _ (dvd_refl _)

theorem sum_classes (m' : ℕ) (hm : 0 < m') (n : ℕ) (r : ℤ) :
    ∑ j ∈ range m', D5Complete.primeClassSum n (2 * m') (r + 2 * j) =
      D5Complete.primeClassSum n 2 r := by
  unfold D5Complete.primeClassSum
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun u _ => ?_
  by_cases hp : u.Prime
  · simp only [hp, true_and]
    rw [← Finset.sum_filter]
    by_cases hd : (2 : ℤ) ∣ (D5Rplus.Dn n u - r)
    · obtain ⟨k, hk⟩ := hd
      have hf : (range m').filter (fun j : ℕ => ((2 * m' : ℕ) : ℤ) ∣ D5Rplus.Dn n u - (r + 2 * j)) =
          (range m').filter (fun j : ℕ => ((2 * m' : ℕ) : ℤ) ∣ 2 * k - 2 * (j : ℤ)) := by
        refine filter_congr fun j _ => ?_
        rw [show D5Rplus.Dn n u - (r + 2 * j) = 2 * k - 2 * j by omega]
      rw [hf, sum_const, count_one m' hm k, if_pos ⟨k, hk⟩]; simp
    · have hf : (range m').filter (fun j : ℕ => ((2 * m' : ℕ) : ℤ) ∣ D5Rplus.Dn n u - (r + 2 * j)) = ∅ := by
        refine filter_eq_empty_iff.2 fun j _ hdv => hd ?_
        obtain ⟨c, hc⟩ := hdv
        exact ⟨(m' : ℤ) * c + j, by push_cast at hc; linarith⟩
      rw [hf]; simp [hd]
  · simp [hp]


/-- `n^{1-δ} (log n)^{8/3}`. -/
noncomputable def Xf (δ : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (1 - δ) * Real.log n ^ (8 / 3 : ℝ)

theorem Xf_nonneg (δ : ℝ) {n : ℕ} (hn : 2 ≤ n) : 0 ≤ Xf δ n := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  unfold Xf
  have := Real.log_nonneg this
  positivity

theorem Xf_mono {δ δ' : ℝ} (h : δ' ≤ δ) {n : ℕ} (hn : 2 ≤ n) : Xf δ n ≤ Xf δ' n := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hl := Real.log_nonneg h1
  unfold Xf
  have : (n : ℝ) ^ (1 - δ) ≤ (n : ℝ) ^ (1 - δ') :=
    Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  have := Real.rpow_nonneg hl (8 / 3 : ℝ)
  gcongr

theorem primeClassSum_one (n : ℕ) (r : ℤ) :
    D5Complete.primeClassSum n 1 r = Chebyshev.theta ((n : ℝ) - 1) := by
  rw [DigitSums.D5TheoremG.theta_eq_range]
  unfold D5Complete.primeClassSum
  simp

theorem parity_all {R : ℕ} (hR : 2 ≤ R) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → NoRun n n.size R → ∀ r : ℤ,
      |D5Complete.primeClassSum n 2 r - Chebyshev.theta ((n : ℝ) - 1) / 2| ≤
        C * Xf (1 / (133200 * ((R : ℝ) + 5))) n := by
  obtain ⟨C, hC⟩ := D5Complete.corM_b_printed R hR
  refine ⟨C, fun n hn hrun r => ?_⟩
  have h0 := hC n hn hrun
  have hsplit : D5Complete.primeClassSum n 2 0 + D5Complete.primeClassSum n 2 1 =
      Chebyshev.theta ((n : ℝ) - 1) := by
    rw [DigitSums.D5TheoremG.theta_eq_range]
    unfold D5Complete.primeClassSum
    have := Finset.sum_filter_add_sum_filter_not ((range n).filter Nat.Prime)
      (fun u => ((2 : ℕ) : ℤ) ∣ D5Rplus.Dn n u - 0) (fun u => Real.log u)
    simp only [Finset.filter_filter] at this
    rw [← this]
    congr 1
    refine sum_congr (filter_congr fun u _ => and_congr Iff.rfl ?_) fun _ _ => rfl
    push_cast; omega
  have hq : ∀ r' : ℤ, D5Complete.primeClassSum n 2 (r' * 2) = D5Complete.primeClassSum n 2 0 := by
    intro r'
    unfold D5Complete.primeClassSum
    exact sum_congr (filter_congr fun u _ => and_congr Iff.rfl (by push_cast; omega)) fun _ _ => rfl
  have hq1 : ∀ r' : ℤ, D5Complete.primeClassSum n 2 (r' * 2 + 1) = D5Complete.primeClassSum n 2 1 := by
    intro r'
    unfold D5Complete.primeClassSum
    exact sum_congr (filter_congr fun u _ => and_congr Iff.rfl (by push_cast; omega)) fun _ _ => rfl
  have hX := Xf_nonneg (1 / (133200 * ((R : ℝ) + 5))) hn
  have e : C * (n : ℝ) ^ (1 - 1 / (133200 * ((R : ℝ) + 5))) * Real.log n ^ (8 / 3 : ℝ) =
      C * Xf (1 / (133200 * ((R : ℝ) + 5))) n := by unfold Xf; ring
  rw [e] at h0
  obtain ⟨r', hr' | hr'⟩ : ∃ r' : ℤ, r = r' * 2 ∨ r = r' * 2 + 1 := ⟨r / 2, by omega⟩
  · rw [hr', hq]; exact h0
  · rw [hr', hq1]
    have : D5Complete.primeClassSum n 2 1 - Chebyshev.theta ((n : ℝ) - 1) / 2 =
        -(D5Complete.primeClassSum n 2 0 - Chebyshev.theta ((n : ℝ) - 1) / 2) := by linarith
    rw [this, abs_neg]; exact h0


theorem equidist_even {m' : ℕ} (hm : 0 < m') {R : ℕ} (hR : 2 ≤ R) (r : ℤ) :
    ∃ C : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 2 ≤ n → NoRun n n.size R →
      |D5Complete.primeClassSum n (2 * m') r - Chebyshev.theta ((n : ℝ) - 1) / ((2 * m' : ℕ) : ℝ)| ≤
        C * Xf δ n := by
  obtain ⟨Cb, hCb⟩ := parity_all hR
  set δb : ℝ := 1 / (133200 * ((R : ℝ) + 5)) with hδb
  have hδb0 : 0 < δb := by positivity
  by_cases hm1 : m' = 1
  · subst hm1
    refine ⟨Cb, δb, hδb0, fun n hn hrun => ?_⟩
    have := hCb n hn hrun r
    simpa using this
  have hm4 : 4 ≤ 2 * m' := by omega
  set δa : ℝ := 1 / (25600 * ((2 * m' : ℕ) : ℝ) ^ 2) with hδa
  have hδa0 : 0 < δa := by
    have : (0 : ℝ) < ((2 * m' : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m')
    positivity
  have hCa : ∀ i : ℕ, ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      |D5Complete.primeClassSum n (2 * m') (r + 2 * i) -
        D5Complete.primeClassSum n (2 * m') (r + 2 * i + 2)| ≤ C * Xf δa n := by
    intro i
    obtain ⟨C, hC⟩ := D5Complete.corM_a_even_printed hm4 ⟨m', by ring⟩ (r + 2 * i)
    exact ⟨C, fun n hn => by
      have := hC n hn
      unfold Xf; linarith [show C * (n : ℝ) ^ (1 - 1 / (25600 * ((2 * m' : ℕ) : ℝ) ^ 2)) *
        Real.log n ^ (8 / 3 : ℝ) = C * ((n : ℝ) ^ (1 - δa) * Real.log n ^ (8 / 3 : ℝ)) by
          rw [hδa]; ring]⟩
  choose Ci hCi using hCa
  set T : ℝ := ∑ i ∈ range m', |Ci i| with hT
  set δ : ℝ := min δa δb with hδ
  have hδ0 : 0 < δ := lt_min hδa0 hδb0
  refine ⟨T + |Cb|, δ, hδ0, fun n hn hrun => ?_⟩
  have hXa := Xf_nonneg δa hn
  have hXa' : Xf δa n ≤ Xf δ n := Xf_mono (min_le_left _ _) hn
  have hXb' : Xf δb n ≤ Xf δ n := Xf_mono (min_le_right _ _) hn
  have hX0 := Xf_nonneg δ hn
  have hXb0 := Xf_nonneg δb hn
  set P : ℤ → ℝ := fun s => D5Complete.primeClassSum n (2 * m') s with hP
  have htel : ∀ j : ℕ, |P (r + 2 * j) - P r| ≤ (∑ i ∈ range j, |Ci i|) * Xf δa n := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := hCi j n hn
      have e : r + 2 * ((j + 1 : ℕ) : ℤ) = r + 2 * j + 2 := by push_cast; ring
      rw [e, sum_range_succ, add_mul]
      have : |P (r + 2 * j + 2) - P r| ≤ |P (r + 2 * j) - P (r + 2 * j + 2)| + |P (r + 2 * j) - P r| := by
        rw [abs_sub_comm (P (r + 2 * j))]
        exact (abs_sub_le (P (r + 2 * j + 2)) (P (r + 2 * j)) (P r))
      have h2 : |Ci j| * Xf δa n ≥ Ci j * Xf δa n := mul_le_mul_of_nonneg_right (le_abs_self _) hXa
      simp only [hP] at this ih ⊢
      linarith
  have htelT : ∀ j : ℕ, j ∈ range m' → |P (r + 2 * j) - P r| ≤ T * Xf δa n := by
    intro j hj
    refine (htel j).trans (mul_le_mul_of_nonneg_right ?_ hXa)
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (mem_range.1 hj).le)
      (fun i _ _ => abs_nonneg _)
  have hS := sum_classes m' hm n r
  have hm0 : (0 : ℝ) < m' := by exact_mod_cast hm
  have hdiff : |(m' : ℝ) * P r - ∑ j ∈ range m', P (r + 2 * j)| ≤ m' * (T * Xf δa n) := by
    have : (m' : ℝ) * P r - ∑ j ∈ range m', P (r + 2 * j) = ∑ j ∈ range m', (P r - P (r + 2 * j)) := by
      rw [sum_sub_distrib]; simp
    rw [this]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ j ∈ range m', T * Xf δa n := sum_le_sum fun j hj => by
          rw [abs_sub_comm]; exact htelT j hj
      _ = _ := by simp
  have hSb := hCb n hn hrun r
  simp only [hP] at hdiff
  rw [hS] at hdiff
  have hmR : ((2 * m' : ℕ) : ℝ) = 2 * m' := by push_cast; ring
  rw [hmR]
  have key : D5Complete.primeClassSum n (2 * m') r - Chebyshev.theta ((n : ℝ) - 1) / (2 * m') =
      ((m' : ℝ) * D5Complete.primeClassSum n (2 * m') r - D5Complete.primeClassSum n 2 r) / m' +
        (D5Complete.primeClassSum n 2 r - Chebyshev.theta ((n : ℝ) - 1) / 2) / m' := by
    field_simp; ring
  rw [key]
  have h1 : |((m' : ℝ) * D5Complete.primeClassSum n (2 * m') r - D5Complete.primeClassSum n 2 r) / m'| ≤
      T * Xf δa n := by
    rw [abs_div, abs_of_pos hm0, div_le_iff₀ hm0]; linarith
  have h2 : |(D5Complete.primeClassSum n 2 r - Chebyshev.theta ((n : ℝ) - 1) / 2) / m'| ≤
      |Cb| * Xf δ n := by
    rw [abs_div, abs_of_pos hm0]
    have hm1 : (1 : ℝ) ≤ m' := by exact_mod_cast hm
    have : |D5Complete.primeClassSum n 2 r - Chebyshev.theta ((n : ℝ) - 1) / 2| ≤ |Cb| * Xf δ n :=
      hSb.trans ((mul_le_mul_of_nonneg_right (le_abs_self Cb) hXb0).trans
        (mul_le_mul_of_nonneg_left hXb' (abs_nonneg _)))
    calc _ ≤ |D5Complete.primeClassSum n 2 r - Chebyshev.theta ((n : ℝ) - 1) / 2| :=
          div_le_self (abs_nonneg _) hm1
      _ ≤ _ := this
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ T * Xf δa n + |Cb| * Xf δ n := add_le_add h1 h2
    _ ≤ T * Xf δ n + |Cb| * Xf δ n := by
        have hT0 : 0 ≤ T := sum_nonneg fun _ _ => abs_nonneg _
        gcongr
    _ = _ := by ring


/-- **Paper: D5 Proposition `cor:M` (b), "so that for these `n` the values `D(p)` are
equidistributed modulo every fixed `m`" (label `cor:M`).** For `R ≥ 2`, `m ≥ 1` and every class `r`
there are `C` and `δ > 0` with `|Σ_{p<n prime, D(p) ≡ r (m)} log p - θ(n-1)/m| ≤ C n^{1-δ}(log n)^{8/3}`
for every `n ≥ 2` without runs longer than `R`. -/
theorem equidistributed {m R : ℕ} (hm : 1 ≤ m) (hR : 2 ≤ R) (r : ℤ) :
    ∃ C : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 2 ≤ n → NoRun n n.size R →
      |D5Complete.primeClassSum n m r - Chebyshev.theta ((n : ℝ) - 1) / m| ≤ C * Xf δ n := by
  rcases Nat.even_or_odd m with ⟨m', hm'⟩ | hodd
  · have : m = 2 * m' := by omega
    subst this
    obtain ⟨C, δ, h0, h⟩ := equidist_even (m' := m') (by omega) hR r
    exact ⟨C, δ, h0, fun n hn hrun => by simpa using h n hn hrun⟩
  · by_cases h1 : m = 1
    · subst h1
      refine ⟨0, 1 / 2, by norm_num, fun n hn _ => ?_⟩
      rw [primeClassSum_one]; simp
    · obtain ⟨C, hC⟩ := D5Complete.corM_a_odd_printed (m := m) (by obtain ⟨k, hk⟩ := hodd; omega) hodd r
      refine ⟨C, 1 / (25600 * (m : ℝ) ^ 2), by positivity, fun n hn _ => ?_⟩
      have := hC n hn
      unfold Xf
      calc _ ≤ _ := this
        _ = _ := by ring


/-! ## Part B: `lem:e2c-moments` in the printed form -/

section PartB
open DigitSums.D5Rplus

theorem bit_add_two_mul_succ' (a w j : ℕ) (ha : a ≤ 1) : bit (a + 2 * w) (j + 1) = bit w j := by
  unfold bit
  rw [pow_succ, mul_comm (2 ^ j) 2, ← Nat.div_div_eq_div_mul]
  congr 2
  omega

/-- Flipping digit `j` (when it is `0`) changes no other digit. -/
theorem bit_flip_ne {u j i : ℕ} (hb : bit u j = 0) (hi : i ≠ j) :
    bit (u + 2 ^ j) i = bit u i := by
  have hu : u = u % 2 ^ j + 2 ^ j * (u / 2 ^ j) := (Nat.mod_add_div u (2 ^ j)).symm
  have hr : u % 2 ^ j < 2 ^ j := Nat.mod_lt _ (by positivity)
  have hq : (u / 2 ^ j) % 2 = 0 := hb
  have e2 : u + 2 ^ j = u % 2 ^ j + 2 ^ j * (u / 2 ^ j + 1) := by
    conv_lhs => rw [hu]
    ring
  rw [e2]
  conv_rhs => rw [hu]
  rcases lt_or_gt_of_ne hi with h | h
  · rw [bit_add_mul_lt h, bit_add_mul_lt h]
  · rw [bit_add_mul_ge hr h.le, bit_add_mul_ge hr h.le]
    obtain ⟨k, hk⟩ : ∃ k, i - j = k + 1 := ⟨i - j - 1, by omega⟩
    rw [hk]
    have hq2 : u / 2 ^ j = 0 + 2 * (u / 2 ^ j / 2) := by omega
    have hq3 : u / 2 ^ j + 1 = 1 + 2 * (u / 2 ^ j / 2) := by omega
    rw [hq3, bit_add_two_mul_succ' _ _ _ (by norm_num)]
    conv_rhs => rw [hq2, bit_add_two_mul_succ' _ _ _ (by norm_num)]

theorem bit_flip_self {u j : ℕ} (hb : bit u j = 0) : bit (u + 2 ^ j) j = 1 := by
  have hu : u = u % 2 ^ j + 2 ^ j * (u / 2 ^ j) := (Nat.mod_add_div u (2 ^ j)).symm
  have hr : u % 2 ^ j < 2 ^ j := Nat.mod_lt _ (by positivity)
  have hq : (u / 2 ^ j) % 2 = 0 := hb
  have e2 : u + 2 ^ j = u % 2 ^ j + 2 ^ j * (u / 2 ^ j + 1) := by
    conv_lhs => rw [hu]
    ring
  rw [e2, bit_add_mul_ge hr le_rfl, Nat.sub_self, bit_zero_eq]
  omega

theorem flip_lt {u j lam : ℕ} (hu : u < 2 ^ lam) (hj : j < lam) (hb : bit u j = 0) :
    u + 2 ^ j < 2 ^ lam := by
  have hq : (u / 2 ^ j) % 2 = 0 := hb
  have h1 : u / 2 ^ j < 2 ^ (lam - j) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show lam - j + j = lam by omega]
    exact hu
  have h2 : 2 ^ (lam - j) = 2 * 2 ^ (lam - j - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h3 : u / 2 ^ j + 1 < 2 ^ (lam - j) := by omega
  have h4 : (u + 2 ^ j) / 2 ^ j < 2 ^ (lam - j) := by
    rw [Nat.add_div_right _ (by positivity)]; exact h3
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add] at h4
  rwa [show lam - j + j = lam by omega] at h4


theorem bit_unflip {u j : ℕ} (hb : bit u j = 1) : 2 ^ j ≤ u ∧ bit (u - 2 ^ j) j = 0 := by
  have hu : u = u % 2 ^ j + 2 ^ j * (u / 2 ^ j) := (Nat.mod_add_div u (2 ^ j)).symm
  have hr : u % 2 ^ j < 2 ^ j := Nat.mod_lt _ (by positivity)
  have hq : (u / 2 ^ j) % 2 = 1 := hb
  have hq1 : 1 ≤ u / 2 ^ j := Nat.pos_of_ne_zero (fun h => by rw [h] at hq; simp at hq)
  have e2 : u - 2 ^ j = u % 2 ^ j + 2 ^ j * (u / 2 ^ j - 1) := by
    have : 2 ^ j * (u / 2 ^ j) = 2 ^ j * (u / 2 ^ j - 1) + 2 ^ j := by
      rw [← Nat.mul_succ]; congr 1; omega
    omega
  refine ⟨?_, ?_⟩
  · have : 2 ^ j ≤ 2 ^ j * (u / 2 ^ j) := Nat.le_mul_of_pos_right _ hq1
    omega
  · rw [e2, bit_add_mul_ge hr le_rfl, Nat.sub_self, bit_zero_eq]
    omega

/-- Averaging over the digit `j ≥ 1` of the odd residues: if `H` does not see the digit `j`,
`2 Σ_w H(2w+1) f(ε_j(2w+1)) = (f 0 + f 1) Σ_w H(2w+1)`. -/
theorem flip_sum {R : Type*} [CommRing R] {m j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m)
    (H : ℕ → R) (f : ℕ → R)
    (hH : ∀ u, u < 2 ^ (m + 1) → bit u j = 0 → H (u + 2 ^ j) = H u) :
    (∑ w ∈ range (2 ^ m), H (2 * w + 1) * f (bit (2 * w + 1) j)) * 2 =
      (f 0 + f 1) * ∑ w ∈ range (2 ^ m), H (2 * w + 1) := by
  classical
  have h2j : 2 ^ j = 2 * 2 ^ (j - 1) := by rw [← pow_succ']; congr 1; omega
  set A0 := (range (2 ^ m)).filter (fun w => bit (2 * w + 1) j = 0) with hA0
  set A1 := (range (2 ^ m)).filter (fun w => ¬ bit (2 * w + 1) j = 0) with hA1
  have hsplit : ∀ g : ℕ → R, ∑ w ∈ range (2 ^ m), g w = ∑ w ∈ A0, g w + ∑ w ∈ A1, g w := fun g =>
    (sum_filter_add_sum_filter_not _ _ _).symm
  have hlt : ∀ w, w < 2 ^ m → 2 * w + 1 < 2 ^ (m + 1) := fun w hw => by rw [pow_succ]; omega
  have hbij : ∑ w ∈ A1, H (2 * w + 1) = ∑ w ∈ A0, H (2 * w + 1) := by
    symm
    refine sum_nbij' (fun w => w + 2 ^ (j - 1)) (fun w => w - 2 ^ (j - 1)) ?_ ?_ ?_ ?_ ?_
    · intro w hw
      rw [hA0, mem_filter, mem_range] at hw
      rw [hA1, mem_filter, mem_range]
      have hl := flip_lt (hlt w hw.1) (by omega : j < m + 1) hw.2
      have e : 2 * (w + 2 ^ (j - 1)) + 1 = 2 * w + 1 + 2 ^ j := by omega
      refine ⟨?_, ?_⟩
      · rw [pow_succ] at hl; omega
      · rw [e, bit_flip_self hw.2]; norm_num
    · intro w hw
      rw [hA1, mem_filter, mem_range] at hw
      rw [hA0, mem_filter, mem_range]
      have hb1 : bit (2 * w + 1) j = 1 := by have := bit_le_one (2 * w + 1) j; omega
      obtain ⟨hge, hb0⟩ := bit_unflip hb1
      have e : 2 * (w - 2 ^ (j - 1)) + 1 = 2 * w + 1 - 2 ^ j := by omega
      refine ⟨?_, ?_⟩
      · omega
      · rw [e]; exact hb0
    · intro w hw; simp
    · intro w hw
      rw [hA1, mem_filter, mem_range] at hw
      have hb1 : bit (2 * w + 1) j = 1 := by have := bit_le_one (2 * w + 1) j; omega
      obtain ⟨hge, _⟩ := bit_unflip hb1
      omega
    · intro w hw
      rw [hA0, mem_filter, mem_range] at hw
      have e : 2 * (w + 2 ^ (j - 1)) + 1 = 2 * w + 1 + 2 ^ j := by omega
      rw [e]
      exact (hH _ (hlt w hw.1) hw.2).symm
  have e0 : ∑ w ∈ A0, H (2 * w + 1) * f (bit (2 * w + 1) j) = f 0 * ∑ w ∈ A0, H (2 * w + 1) := by
    rw [mul_sum]
    exact sum_congr rfl fun w hw => by
      rw [hA0, mem_filter] at hw; rw [hw.2]; ring
  have e1 : ∑ w ∈ A1, H (2 * w + 1) * f (bit (2 * w + 1) j) = f 1 * ∑ w ∈ A1, H (2 * w + 1) := by
    rw [mul_sum]
    exact sum_congr rfl fun w hw => by
      rw [hA1, mem_filter] at hw
      have hb1 : bit (2 * w + 1) j = 1 := by have := bit_le_one (2 * w + 1) j; omega
      rw [hb1]; ring
  rw [hsplit (fun w => H (2 * w + 1) * f (bit (2 * w + 1) j)), hsplit (fun w => H (2 * w + 1)),
    e0, e1, hbij]
  ring


/-- Independence of the digits in `I` from a function `P` that does not see them. -/
theorem prodavg {R : Type*} [CommRing R] {m : ℕ} {I : Finset ℕ} (hI : I ⊆ Ico 1 (m + 1))
    (P : ℕ → R) (hP : ∀ i ∈ I, ∀ u, u < 2 ^ (m + 1) → bit u i = 0 → P (u + 2 ^ i) = P u)
    (f : ℕ → ℕ → R) :
    ∀ S : Finset ℕ, S ⊆ I →
      (∑ w ∈ range (2 ^ m), P (2 * w + 1) * ∏ i ∈ S, f i (bit (2 * w + 1) i)) * 2 ^ S.card =
        (∑ w ∈ range (2 ^ m), P (2 * w + 1)) * ∏ i ∈ S, (f i 0 + f i 1) := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | insert a S ha ih =>
    intro hS
    have hSI : S ⊆ I := fun x hx => hS (mem_insert_of_mem hx)
    have haI : a ∈ I := hS (mem_insert_self a S)
    have ha' := hI haI
    rw [mem_Ico] at ha'
    have hflip := flip_sum (m := m) (j := a) ha'.1 (by omega)
      (fun u => P u * ∏ i ∈ S, f i (bit u i)) (f a) (fun u hu hb => by
        rw [hP a haI u hu hb]
        congr 1
        exact prod_congr rfl fun i hi => by
          rw [bit_flip_ne hb (fun h => ha (h ▸ hi))])
    have h1 := ih hSI
    rw [card_insert_of_notMem ha]
    simp_rw [prod_insert ha]
    have e : ∀ w, P (2 * w + 1) * (f a (bit (2 * w + 1) a) * ∏ i ∈ S, f i (bit (2 * w + 1) i)) =
        P (2 * w + 1) * (∏ i ∈ S, f i (bit (2 * w + 1) i)) * f a (bit (2 * w + 1) a) := fun w => by
      ring
    simp_rw [e]
    calc (∑ w ∈ range (2 ^ m), P (2 * w + 1) * (∏ i ∈ S, f i (bit (2 * w + 1) i)) *
            f a (bit (2 * w + 1) a)) * 2 ^ (S.card + 1)
        = ((∑ w ∈ range (2 ^ m), P (2 * w + 1) * (∏ i ∈ S, f i (bit (2 * w + 1) i)) *
            f a (bit (2 * w + 1) a)) * 2) * 2 ^ S.card := by ring
      _ = (f a 0 + f a 1) * ((∑ w ∈ range (2 ^ m), P (2 * w + 1) * ∏ i ∈ S, f i (bit (2 * w + 1) i)) *
            2 ^ S.card) := by rw [hflip]; ring
      _ = _ := by rw [h1]; ring


/-- `P` does not see the digits in `I`. -/
def DepOutside (I : Finset ℕ) (P : ℕ → ℝ) : Prop :=
  ∀ u v : ℕ, (∀ j, j ∉ I → bit u j = bit v j) → P u = P v

theorem DepOutside.flip {I : Finset ℕ} {P : ℕ → ℝ} (h : DepOutside I P) :
    ∀ i ∈ I, ∀ u : ℕ, bit u i = 0 → P (u + 2 ^ i) = P u := by
  intro i hi u hb
  refine h _ _ fun j hj => ?_
  exact bit_flip_ne hb (fun hji => hj (hji ▸ hi))

theorem EVr_P_prod {lam0 : ℕ} (hlam : 1 ≤ lam0) {I : Finset ℕ} (hI : I ⊆ Ico 1 lam0) {P : ℕ → ℝ}
    (hP : DepOutside I P) (f : ℕ → ℕ → ℝ) :
    EVr lam0 (fun u => P u * ∏ i ∈ I, f i (bit u i)) =
      EVr lam0 P * ∏ i ∈ I, ((f i 0 + f i 1) / 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, lam0 = m + 1 := ⟨lam0 - 1, by omega⟩
  have h := prodavg (m := m) hI P (fun i hi u _ hb => hP.flip i hi u hb) f I subset_rfl
  unfold EVr
  simp only [Nat.add_sub_cancel]
  rw [prod_div_distrib, prod_const]
  have h2 : (0 : ℝ) < 2 ^ I.card := by positivity
  field_simp
  linarith [h]

theorem EV_P_prod {lam0 : ℕ} (hlam : 1 ≤ lam0) {I : Finset ℕ} (hI : I ⊆ Ico 1 lam0) {P : ℕ → ℝ}
    (hP : DepOutside I P) (f : ℕ → ℕ → ℂ) :
    EV lam0 (fun u => (P u : ℂ) * ∏ i ∈ I, f i (bit u i)) =
      (EVr lam0 P : ℂ) * ∏ i ∈ I, ((f i 0 + f i 1) / 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, lam0 = m + 1 := ⟨lam0 - 1, by omega⟩
  have h := prodavg (m := m) hI (fun u => (P u : ℂ)) (fun i hi u _ hb => by
    rw [hP.flip i hi u hb]) f I subset_rfl
  unfold EV EVr
  simp only [Nat.add_sub_cancel]
  rw [prod_div_distrib, prod_const]
  have h2 : (2 : ℂ) ^ I.card ≠ 0 := pow_ne_zero _ two_ne_zero
  push_cast
  field_simp
  linear_combination h


open DigitSums
/-- **One centred binary digit**: `u ↦ ε_j(u) - 1/2` has an expansion modulo `2^{j+1}` with norm
`≤ j + 1` (the paper's `‖ĝ_j‖₁ ≤ j+1`; `FewRunsFourier.hasExp_bit` has `j + 2` for `ε_j`). -/
theorem hasExp_gbit (j : ℕ) :
    HasExp (2 ^ (j + 1)) (fun u => ((bit u j : ℕ) : ℂ) - 1 / 2) (j + 1) := by
  set N := 2 ^ (j + 1) with hNdef
  set B := 2 ^ j with hBdef
  have hB : 0 < B := by positivity
  have hN : 0 < N := by positivity
  have hNB : N = B + B := by rw [hNdef, hBdef, pow_succ]; ring
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  set c : ℕ → ℂ := fun h =>
    (1 / N : ℂ) * ∑ v ∈ range N, ((bit v j : ℕ) : ℂ) * ee (-((h : ℝ) * v / N)) with hc
  have hrep : ∀ u : ℕ, ((bit u j : ℕ) : ℂ) = ∑ h ∈ range N, c h * ee ((h : ℝ) * u / N) :=
    fun u => dft_inversion hN (fun u => ((bit u j : ℕ) : ℂ)) (fun u => by
    show ((bit u j : ℕ) : ℂ) = ((bit (u % N) j : ℕ) : ℂ)
    rw [hNdef, bit_mod_two_pow (by omega : j < j + 1)]) u
  have hsplit : ∀ h : ℕ, ∑ v ∈ range N, ((bit v j : ℕ) : ℂ) * ee (-((h : ℝ) * v / N)) =
      ∑ w ∈ range B, ee (-((h : ℝ) * (B + w) / N)) := by
    intro h
    rw [hNB, sum_range_add]
    have h1 : ∑ v ∈ range B, ((bit v j : ℕ) : ℂ) * ee (-((h : ℝ) * v / (B + B : ℕ))) = 0 :=
      sum_eq_zero fun v hv => by
        rw [bit, Nat.div_eq_of_lt (mem_range.1 hv)]; simp
    rw [h1, zero_add]
    refine sum_congr rfl fun w hw => ?_
    have hb : bit (B + w) j = 1 := by
      unfold bit
      rw [← hBdef, add_comm, Nat.add_div_right _ hB, Nat.div_eq_of_lt (mem_range.1 hw)]
    rw [hb]; push_cast; ring_nf
  -- the coefficient at `h = 0`
  have hc0 : c 0 = 1 / 2 := by
    rw [hc]; dsimp only
    rw [hsplit]
    simp only [Nat.cast_zero, zero_mul, zero_div, neg_zero, ee_zero, sum_const, card_range,
      nsmul_eq_mul, mul_one]
    rw [hNB]
    push_cast
    have : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
    field_simp
    ring
  -- the coefficients at `0 < h < N`
  have hch : ∀ h ∈ Ico 1 N, ‖c h‖ ≤ 1 / (2 * h) + 1 / (2 * ((N - h : ℕ) : ℝ)) := by
    intro h hh
    rw [mem_Ico] at hh
    have hhR : (0 : ℝ) < h := by exact_mod_cast hh.1
    have hhN : (h : ℝ) < N := by exact_mod_cast hh.2
    set z := ee (-((h : ℝ) / N)) with hz
    have hzn : ‖z‖ = 1 := norm_ee _
    have hsin : 0 < Real.sin (Real.pi * (h / N)) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · positivity
      · have : (h : ℝ) / N < 1 := (div_lt_one hNR).2 hhN
        nlinarith [Real.pi_pos]
    have hz1 : ‖z - 1‖ = 2 * Real.sin (Real.pi * (h / N)) := by
      rw [hz, norm_ee_sub_one, show Real.pi * -((h : ℝ) / N) = -(Real.pi * (h / N)) by ring,
        Real.sin_neg, abs_neg, abs_of_pos hsin]
    have hz1' : z ≠ 1 := by
      intro h1; rw [h1, sub_self, norm_zero] at hz1; linarith
    have hsum : ∑ w ∈ range B, ee (-((h : ℝ) * (B + w) / N)) =
        ee (-((h : ℝ) * B / N)) * ∑ w ∈ range B, z ^ w := by
      rw [mul_sum]
      refine sum_congr rfl fun w _ => ?_
      rw [hz, ← ee_mul_nat, ← ee_add]
      congr 1; ring
    have hcn : ‖c h‖ ≤ 1 / (N * Real.sin (Real.pi * (h / N))) := by
      rw [hc]; dsimp only
      rw [hsplit, hsum, norm_mul, norm_mul, norm_ee, one_mul]
      have hNC : ‖(1 / N : ℂ)‖ = 1 / N := by
        rw [norm_div, norm_one]; simp
      rw [hNC]
      calc 1 / (N : ℝ) * ‖∑ w ∈ range B, z ^ w‖ ≤ 1 / N * (2 / ‖z - 1‖) :=
            mul_le_mul_of_nonneg_left (norm_geom_le hzn hz1' B) (by positivity)
        _ = 1 / (N * Real.sin (Real.pi * (h / N))) := by rw [hz1]; field_simp
    refine hcn.trans ?_
    rcases le_or_gt (2 * h) N with h2 | h2
    · -- `sin(πh/N) ≥ 2h/N`
      have hj := Real.mul_le_sin (x := Real.pi * (h / N)) (by positivity) (by
        have : (h : ℝ) / N ≤ 1 / 2 := by
          rw [div_le_iff₀ hNR]; have : (2 * h : ℝ) ≤ N := by exact_mod_cast h2
          linarith
        nlinarith [Real.pi_pos])
      have : 2 * (h : ℝ) / N ≤ Real.sin (Real.pi * (h / N)) := by
        calc 2 * (h : ℝ) / N = 2 / Real.pi * (Real.pi * (h / N)) := by
              field_simp
          _ ≤ _ := hj
      have hNh : (0 : ℝ) < ((N - h : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - h)
      have h3 : 1 / (N * Real.sin (Real.pi * (h / N))) ≤ 1 / (2 * h) := by
        apply one_div_le_one_div_of_le (by positivity)
        calc (2 * h : ℝ) = N * (2 * h / N) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left this hNR.le
      have : 0 ≤ 1 / (2 * ((N - h : ℕ) : ℝ)) := by positivity
      linarith
    · -- reflect: `sin(πh/N) = sin(π(N-h)/N) ≥ 2(N-h)/N`
      have hk : ((N - h : ℕ) : ℝ) = N - h := by rw [Nat.cast_sub hh.2.le]
      have hNh : (0 : ℝ) < ((N - h : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - h)
      have hrefl : Real.sin (Real.pi * (h / N)) = Real.sin (Real.pi * (((N - h : ℕ) : ℝ) / N)) := by
        rw [hk, show Real.pi * (((N : ℝ) - h) / N) = Real.pi - Real.pi * (h / N) by
          field_simp, Real.sin_pi_sub]
      have hj := Real.mul_le_sin (x := Real.pi * (((N - h : ℕ) : ℝ) / N)) (by positivity) (by
        have : ((N - h : ℕ) : ℝ) / N ≤ 1 / 2 := by
          rw [div_le_iff₀ hNR, hk]; have : (N : ℝ) < 2 * h := by exact_mod_cast h2
          linarith
        nlinarith [Real.pi_pos])
      have : 2 * ((N - h : ℕ) : ℝ) / N ≤ Real.sin (Real.pi * (h / N)) := by
        rw [hrefl]
        calc 2 * ((N - h : ℕ) : ℝ) / N = 2 / Real.pi * (Real.pi * (((N - h : ℕ) : ℝ) / N)) := by
              field_simp
          _ ≤ _ := hj
      have h3 : 1 / (N * Real.sin (Real.pi * (h / N))) ≤ 1 / (2 * ((N - h : ℕ) : ℝ)) := by
        apply one_div_le_one_div_of_le (by positivity)
        calc (2 * ((N - h : ℕ) : ℝ)) = N * (2 * ((N - h : ℕ) : ℝ) / N) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left this hNR.le
      have : 0 ≤ 1 / (2 * (h : ℝ)) := by positivity
      linarith
  -- summing
  have hrefl : ∑ h ∈ Ico 1 N, (1 / (2 * ((N - h : ℕ) : ℝ))) = ∑ h ∈ Ico 1 N, (1 / (2 * (h : ℝ))) := by
    have := sum_Ico_reflect (fun k : ℕ => (1 / (2 * (k : ℝ)))) 1 (m := N) (n := N) (by omega)
    rw [this, show N + 1 - N = 1 by omega, show N + 1 - 1 = N by omega]
  have hharm := harmonic_dyadic (j + 1)
  rw [← hNdef] at hharm
  have hIco : ∑ h ∈ Ico 1 N, ‖c h‖ ≤ j + 1 := by
    calc ∑ h ∈ Ico 1 N, ‖c h‖ ≤ ∑ h ∈ Ico 1 N, (1 / (2 * (h : ℝ)) + 1 / (2 * ((N - h : ℕ) : ℝ))) :=
          sum_le_sum fun h hh => hch h hh
      _ = ∑ h ∈ Ico 1 N, (1 / (h : ℝ)) := by
          rw [sum_add_distrib, hrefl, ← sum_add_distrib]
          refine sum_congr rfl fun h hh => ?_
          rw [mem_Ico] at hh
          have : (0 : ℝ) < h := by exact_mod_cast hh.1
          field_simp; ring
      _ ≤ ((j + 1 : ℕ) : ℝ) := hharm
      _ = j + 1 := by push_cast; ring
  have hee0 : ∀ u : ℕ, ee ((((0 : ℕ) : ℝ)) * u / N) = 1 := by intro u; simp
  refine ⟨fun h => if h = 0 then 0 else c h, fun u => ?_, ?_⟩
  · show ((bit u j : ℕ) : ℂ) - 1 / 2 =
      ∑ h ∈ range N, (if h = 0 then (0 : ℂ) else c h) * ee ((h : ℝ) * u / N)
    rw [hrep u, range_eq_Ico, sum_eq_sum_Ico_succ_bot hN, sum_eq_sum_Ico_succ_bot hN, hc0, hee0]
    have hcong : ∑ h ∈ Ico 1 N, (if h = 0 then (0 : ℂ) else c h) * ee ((h : ℝ) * u / N) =
        ∑ h ∈ Ico 1 N, c h * ee ((h : ℝ) * u / N) :=
      sum_congr rfl fun h hh => by rw [if_neg (by rw [mem_Ico] at hh; omega)]
    rw [if_pos rfl, zero_mul, zero_add, hcong]; ring
  · show ∑ h ∈ range N, ‖(if h = 0 then (0 : ℂ) else c h)‖ ≤ j + 1
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hN]
    have hcong : ∑ h ∈ Ico 1 N, ‖(if h = 0 then (0 : ℂ) else c h)‖ = ∑ h ∈ Ico 1 N, ‖c h‖ :=
      sum_congr rfl fun h hh => by rw [if_neg (by rw [mem_Ico] at hh; omega)]
    rw [if_pos rfl, norm_zero, zero_add, hcong]; exact hIco


/-- `Y' = Σ_{j∈I}(ε_j - 1/2)` has an expansion modulo `2^{λ₀}` of norm `|I| λ₀`
(the paper's `ℓ' a*` with `a* = λ₀`). -/
theorem hasExp_Y_tight {lam0 : ℕ} {I : Finset ℕ} (hI : I ⊆ Ico 1 lam0) :
    HasExp (2 ^ lam0) (fun u => ∑ j ∈ I, ((bit u j : ℂ) - 1 / 2)) (I.card * lam0) := by
  have hN : 0 < 2 ^ lam0 := by positivity
  have h1 : ∀ j ∈ I, HasExp (2 ^ lam0) (fun u => (bit u j : ℂ) - 1 / 2) ((j : ℝ) + 1) := by
    intro j hj
    have hjl : j + 1 ≤ lam0 := by have := hI hj; rw [mem_Ico] at this; omega
    have := (hasExp_gbit j).lift_pow hjl
    exact this
  refine (HasExp.sum hN I _ _ h1).mono ?_
  calc ∑ j ∈ I, ((j : ℝ) + 1) ≤ ∑ j ∈ I, (lam0 : ℝ) := by
        apply sum_le_sum; intro j hj
        have := hI hj; rw [mem_Ico] at this
        have : (j : ℝ) + 1 ≤ lam0 := by exact_mod_cast (by omega : j + 1 ≤ lam0)
        linarith
    _ = I.card * lam0 := by rw [sum_const, nsmul_eq_mul]

theorem EVr_P_exp_gen {lam0 : ℕ} (hlam : 1 ≤ lam0) {I : Finset ℕ} (hI : I ⊆ Ico 1 lam0) {P : ℕ → ℝ}
    (hP : DepOutside I P) (t : ℝ) :
    EVr lam0 (fun u => P u * Real.exp (t * ∑ j ∈ I, ((bit u j : ℝ) - 1 / 2))) =
      EVr lam0 P * Real.cosh (t / 2) ^ I.card := by
  have h := EVr_P_prod hlam hI hP (fun j b => Real.exp (t * ((b : ℝ) - 1 / 2)))
  have e : (fun u => P u * Real.exp (t * ∑ j ∈ I, ((bit u j : ℝ) - 1 / 2))) =
      fun u => P u * ∏ i ∈ I, Real.exp (t * ((bit u i : ℝ) - 1 / 2)) := by
    funext u; rw [mul_sum, Real.exp_sum]
  rw [e, h, prod_congr rfl (fun i _ => (by
    have : (Real.exp (t * (((0 : ℕ) : ℝ) - 1 / 2)) + Real.exp (t * (((1 : ℕ) : ℝ) - 1 / 2))) / 2 =
        Real.cosh (t / 2) := by
      rw [Real.cosh_eq]; push_cast
      congr 1; rw [add_comm]; congr 2 <;> ring
    exact this)), prod_const]

theorem EVr_P_Y_pow_gen {lam0 : ℕ} (hlam : 1 ≤ lam0) {I : Finset ℕ} (hI : I ⊆ Ico 1 lam0)
    {P : ℕ → ℝ} (hP : DepOutside I P) (hP0 : ∀ u, 0 ≤ P u) {t : ℝ} (ht : 0 < t) (K : ℕ) :
    EVr lam0 (fun u => P u * (∑ j ∈ I, ((bit u j : ℝ) - 1 / 2)) ^ (2 * K)) ≤
      2 * ((2 * K)! / t ^ (2 * K)) * Real.cosh (t / 2) ^ I.card * EVr lam0 P := by
  set Y : ℕ → ℝ := fun u => ∑ j ∈ I, ((bit u j : ℝ) - 1 / 2) with hY
  calc EVr lam0 (fun u => P u * Y u ^ (2 * K))
      ≤ EVr lam0 (fun u => (2 * K)! / t ^ (2 * K) *
          (P u * Real.exp (t * Y u) + P u * Real.exp (-t * Y u))) :=
        EVr_mono fun u => by
          have h := pow_le_exp_add (Y u) t ht K
          rw [← mul_add, neg_mul]
          calc P u * Y u ^ (2 * K) ≤ P u * ((2 * K)! / t ^ (2 * K) *
                (Real.exp (t * Y u) + Real.exp (-(t * Y u)))) :=
                mul_le_mul_of_nonneg_left h (hP0 u)
            _ = _ := by ring
    _ = (2 * K)! / t ^ (2 * K) * (EVr lam0 (fun u => P u * Real.exp (t * Y u)) +
          EVr lam0 (fun u => P u * Real.exp (-t * Y u))) := by
        rw [EVr_mul_const, EVr_add]
    _ = _ := by
        rw [hY, EVr_P_exp_gen hlam hI hP t, EVr_P_exp_gen hlam hI hP (-t),
          show -t / 2 = -(t / 2) by ring, Real.cosh_neg]
        ring

theorem EV_model_gen {lam0 : ℕ} (hlam : 1 ≤ lam0) {I : Finset ℕ} (hI : I ⊆ Ico 1 lam0) {P : ℕ → ℝ}
    (hP : DepOutside I P) (θ : ℝ) :
    EV lam0 (fun u => (P u : ℂ) * ee (θ * ∑ j ∈ I, ((bit u j : ℝ) - 1 / 2))) =
      (EVr lam0 P : ℂ) * (Real.cos (Real.pi * θ) : ℂ) ^ I.card := by
  have h := EV_P_prod hlam hI hP (fun j b => ee (θ * ((b : ℝ) - 1 / 2)))
  have e : (fun u => (P u : ℂ) * ee (θ * ∑ j ∈ I, ((bit u j : ℝ) - 1 / 2))) =
      fun u => (P u : ℂ) * ∏ i ∈ I, ee (θ * ((bit u i : ℝ) - 1 / 2)) := by
    funext u; rw [mul_sum, ee_sum]
  rw [e, h, prod_congr rfl (fun i _ => ee_half_sum θ), prod_const]


/-- **`lem:e2c-moments` before the choice of parameters, for an arbitrary `P`.** `P : ℕ → [0,1]`
does not see the digits in `I` (`DepOutside I P`) and has an expansion modulo `2^{λ₀}` of norm `M_P`;
`Y' = Σ_{j∈I}(ε_j - 1/2)` has norm `|I| λ₀` (tight, `hasExp_Y_tight`). -/
theorem moments_general {lam0 : ℕ} (hlam : 1 ≤ lam0) {y x : ℕ} {B : ℝ}
    (hT : ∀ (F : ℕ → ℂ) (M : ℝ), HasExp (2 ^ lam0) F M →
      ‖∑ u ∈ Ioc y x, (Λ u : ℂ) * F u - (psiJ y x : ℂ) * EV lam0 F‖ ≤ M * B)
    (hB : 0 ≤ B) {I : Finset ℕ} (hI : I ⊆ Ico 1 lam0) {P : ℕ → ℝ}
    (hP0 : ∀ u, 0 ≤ P u) (hP1 : ∀ u, P u ≤ 1) (hdep : DepOutside I P)
    {MP : ℝ} (hMP : HasExp (2 ^ lam0) (fun u => (P u : ℂ)) MP)
    (θ : ℝ) {t : ℝ} (ht : 0 < t) (K : ℕ) :
    ‖∑ u ∈ Ioc y x, (Λ u : ℂ) * ((P u : ℂ) *
        ee (θ * ∑ j ∈ I, ((bit u j : ℝ) - 1 / 2))) -
      (psiJ y x : ℂ) * ((EVr lam0 P : ℂ) * (Real.cos (Real.pi * θ) : ℂ) ^ I.card)‖ ≤
      MP * (∑ k ∈ range (2 * K), (2 * Real.pi * |θ| * (I.card * lam0)) ^ k / k !) * B +
      MP * ((2 * Real.pi * |θ| * (I.card * lam0)) ^ (2 * K) / (2 * K)!) * B +
      4 * psiJ y x * EVr lam0 P *
        ((2 * Real.pi * |θ| / t) ^ (2 * K) * Real.cosh (t / 2) ^ I.card) := by
  set Y : ℕ → ℝ := fun u => ∑ j ∈ I, ((bit u j : ℝ) - 1 / 2) with hYdef
  set A : ℝ := I.card * lam0 with hA
  have hN : 0 < 2 ^ lam0 := by positivity
  have hA0 : 0 ≤ A := by positivity
  have hψ := psiJ_nonneg y x
  have hYexp : HasExp (2 ^ lam0) (fun u => (Y u : ℂ)) A :=
    (hasExp_Y_tight hI).congr fun u => by rw [hYdef]; push_cast; rfl
  -- the Taylor polynomial
  set c : ℕ → ℂ := fun k => (2 * Real.pi * Complex.I) ^ k / (k ! : ℂ) with hc
  have hcn : ∀ k, ‖c k‖ = (2 * Real.pi) ^ k / k ! := by
    intro k
    rw [hc]; dsimp only
    rw [norm_div, norm_pow, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_natCast]
    have : ‖(2 : ℂ)‖ = 2 := by simp
    rw [this, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  set Tf : ℕ → ℂ := fun u => (P u : ℂ) * ∑ k ∈ range (2 * K), c k * ((θ : ℂ) * Y u) ^ k with hTf
  have hTexp : HasExp (2 ^ lam0) Tf
      (MP * ∑ k ∈ range (2 * K), (2 * Real.pi * |θ| * A) ^ k / k !) := by
    have hXi : HasExp (2 ^ lam0) (fun u => (θ : ℂ) * Y u) (|θ| * A) := by
      have := hYexp.smul (θ : ℂ)
      rwa [Complex.norm_real, Real.norm_eq_abs] at this
    have hsum := HasExp.sum hN (range (2 * K)) (fun k u => c k * ((θ : ℂ) * Y u) ^ k)
      (fun k => ‖c k‖ * (|θ| * A) ^ k) (fun k _ => (hXi.pow hN k).smul (c k))
    have := hMP.mul hN hsum
    refine (this.congr fun u => rfl).mono (le_of_eq ?_)
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [hcn, show 2 * Real.pi * |θ| * A = (2 * Real.pi) * (|θ| * A) by ring, mul_pow]
    ring
  set Rf : ℕ → ℂ := fun u => (P u : ℂ) * taylorRem (2 * K) (2 * Real.pi * (θ * Y u)) with hRf
  have hsplit : ∀ u, (P u : ℂ) * ee (θ * Y u) = Tf u + Rf u := by
    intro u
    rw [hTf, hRf]; dsimp only
    rw [← mul_add]
    congr 1
    unfold taylorRem ee
    have e1 : ∀ k ∈ range (2 * K), c k * ((θ : ℂ) * Y u) ^ k =
        (Complex.I * ((2 * Real.pi * (θ * Y u) : ℝ) : ℂ)) ^ k / (k ! : ℂ) := by
      intro k _
      rw [hc]; dsimp only; push_cast; ring
    rw [sum_congr rfl e1]
    push_cast
    ring_nf
  -- the decomposition
  have hEVsplit : EV lam0 (fun u => (P u : ℂ) * ee (θ * Y u)) = EV lam0 Tf + EV lam0 Rf := by
    rw [← EV_add]; congr 1; funext u; exact hsplit u
  have hmodel : EV lam0 (fun u => (P u : ℂ) * ee (θ * Y u)) =
      (EVr lam0 P : ℂ) * (Real.cos (Real.pi * θ) : ℂ) ^ I.card := EV_model_gen hlam hI hdep θ
  have hsumsplit : ∑ u ∈ Ioc y x, (Λ u : ℂ) * ((P u : ℂ) * ee (θ * Y u)) =
      ∑ u ∈ Ioc y x, (Λ u : ℂ) * Tf u + ∑ u ∈ Ioc y x, (Λ u : ℂ) * Rf u := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun u _ => by rw [hsplit u]; ring
  rw [hsumsplit, ← hmodel, hEVsplit]
  rw [show ∑ u ∈ Ioc y x, (Λ u : ℂ) * Tf u + ∑ u ∈ Ioc y x, (Λ u : ℂ) * Rf u -
      (psiJ y x : ℂ) * (EV lam0 Tf + EV lam0 Rf) =
      (∑ u ∈ Ioc y x, (Λ u : ℂ) * Tf u - (psiJ y x : ℂ) * EV lam0 Tf) +
        ∑ u ∈ Ioc y x, (Λ u : ℂ) * Rf u - (psiJ y x : ℂ) * EV lam0 Rf by ring]
  -- the pieces
  set cK : ℝ := (2 * Real.pi * |θ|) ^ (2 * K) / (2 * K)! with hcK
  have hcK0 : 0 ≤ cK := by positivity
  have hRfu : ∀ u, ‖Rf u‖ ≤ cK * (P u * Y u ^ (2 * K)) := by
    intro u
    rw [hRf]; dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hP0 u)]
    have h := taylor_cexp (2 * K) (2 * Real.pi * (θ * Y u))
    have hpow : |2 * Real.pi * (θ * Y u)| ^ (2 * K) = (2 * Real.pi * |θ|) ^ (2 * K) * Y u ^ (2 * K) := by
      rw [show 2 * Real.pi * (θ * Y u) = (2 * Real.pi * θ) * Y u by ring, abs_mul, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), mul_pow, pow_mul |Y u|, sq_abs,
        ← pow_mul]
    rw [hpow] at h
    calc P u * ‖taylorRem (2 * K) (2 * Real.pi * (θ * Y u))‖
        ≤ P u * ((2 * Real.pi * |θ|) ^ (2 * K) * Y u ^ (2 * K) / (2 * K)!) :=
          mul_le_mul_of_nonneg_left h (hP0 u)
      _ = cK * (P u * Y u ^ (2 * K)) := by rw [hcK]; ring
  -- the moment `Σ_J Λ P Y^{2K}` through the transfer
  have hGexp : HasExp (2 ^ lam0) (fun u => ((P u * Y u ^ (2 * K) : ℝ) : ℂ)) (MP * A ^ (2 * K)) :=
    (hMP.mul hN (hYexp.pow hN (2 * K))).congr fun u => by push_cast; ring
  have hGT := hT _ _ hGexp
  rw [EV_ofReal] at hGT
  have hGreal : ∑ u ∈ Ioc y x, Λ u * (P u * Y u ^ (2 * K)) ≤
      psiJ y x * EVr lam0 (fun u => P u * Y u ^ (2 * K)) + MP * A ^ (2 * K) * B := by
    have : ∑ u ∈ Ioc y x, (Λ u : ℂ) * ((P u * Y u ^ (2 * K) : ℝ) : ℂ) -
        (psiJ y x : ℂ) * (EVr lam0 (fun u => P u * Y u ^ (2 * K)) : ℂ) =
        ((∑ u ∈ Ioc y x, Λ u * (P u * Y u ^ (2 * K)) -
          psiJ y x * EVr lam0 (fun u => P u * Y u ^ (2 * K)) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs] at hGT
    linarith [le_abs_self (∑ u ∈ Ioc y x, Λ u * (P u * Y u ^ (2 * K)) -
      psiJ y x * EVr lam0 (fun u => P u * Y u ^ (2 * K)))]
  have hEY : EVr lam0 (fun u => P u * Y u ^ (2 * K)) ≤
      2 * ((2 * K)! / t ^ (2 * K)) * Real.cosh (t / 2) ^ I.card * EVr lam0 P :=
    EVr_P_Y_pow_gen hlam hI hdep hP0 ht K
  have hR1 : ‖∑ u ∈ Ioc y x, (Λ u : ℂ) * Rf u‖ ≤
      cK * (psiJ y x * EVr lam0 (fun u => P u * Y u ^ (2 * K)) + MP * A ^ (2 * K) * B) := by
    calc ‖∑ u ∈ Ioc y x, (Λ u : ℂ) * Rf u‖ ≤ ∑ u ∈ Ioc y x, ‖(Λ u : ℂ) * Rf u‖ := norm_sum_le _ _
      _ ≤ ∑ u ∈ Ioc y x, cK * (Λ u * (P u * Y u ^ (2 * K))) := by
          apply sum_le_sum; intro u _
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
          calc Λ u * ‖Rf u‖ ≤ Λ u * (cK * (P u * Y u ^ (2 * K))) :=
                mul_le_mul_of_nonneg_left (hRfu u) vonMangoldt_nonneg
            _ = _ := by ring
      _ = cK * ∑ u ∈ Ioc y x, Λ u * (P u * Y u ^ (2 * K)) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hGreal hcK0
  have hR2 : ‖(psiJ y x : ℂ) * EV lam0 Rf‖ ≤
      cK * (psiJ y x * EVr lam0 (fun u => P u * Y u ^ (2 * K))) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hψ]
    calc psiJ y x * ‖EV lam0 Rf‖ ≤ psiJ y x * EVr lam0 (fun u => ‖Rf u‖) :=
          mul_le_mul_of_nonneg_left (norm_EV_le _ _) hψ
      _ ≤ psiJ y x * EVr lam0 (fun u => cK * (P u * Y u ^ (2 * K))) :=
          mul_le_mul_of_nonneg_left (EVr_mono hRfu) hψ
      _ = _ := by rw [EVr_mul_const]; ring
  have hT1 := hT Tf _ hTexp
  have hfin : cK * ((2 * K)! / t ^ (2 * K)) = (2 * Real.pi * |θ| / t) ^ (2 * K) := by
    rw [hcK, div_pow]
    have : ((2 * K)! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    field_simp
  have hfin2 : cK * A ^ (2 * K) = (2 * Real.pi * |θ| * A) ^ (2 * K) / (2 * K)! := by
    rw [hcK, mul_pow]; ring
  calc ‖(∑ u ∈ Ioc y x, (Λ u : ℂ) * Tf u - (psiJ y x : ℂ) * EV lam0 Tf) +
        ∑ u ∈ Ioc y x, (Λ u : ℂ) * Rf u - (psiJ y x : ℂ) * EV lam0 Rf‖
      ≤ ‖∑ u ∈ Ioc y x, (Λ u : ℂ) * Tf u - (psiJ y x : ℂ) * EV lam0 Tf‖ +
          ‖∑ u ∈ Ioc y x, (Λ u : ℂ) * Rf u‖ + ‖(psiJ y x : ℂ) * EV lam0 Rf‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ MP * (∑ k ∈ range (2 * K), (2 * Real.pi * |θ| * A) ^ k / k !) * B +
          cK * (psiJ y x * EVr lam0 (fun u => P u * Y u ^ (2 * K)) + MP * A ^ (2 * K) * B) +
          cK * (psiJ y x * EVr lam0 (fun u => P u * Y u ^ (2 * K))) := by
        gcongr
    _ = MP * (∑ k ∈ range (2 * K), (2 * Real.pi * |θ| * A) ^ k / k !) * B +
          MP * (cK * A ^ (2 * K)) * B +
          2 * psiJ y x * (cK * EVr lam0 (fun u => P u * Y u ^ (2 * K))) := by ring
    _ ≤ MP * (∑ k ∈ range (2 * K), (2 * Real.pi * |θ| * A) ^ k / k !) * B +
          MP * (cK * A ^ (2 * K)) * B +
          2 * psiJ y x * (cK * (2 * ((2 * K)! / t ^ (2 * K)) * Real.cosh (t / 2) ^ I.card *
            EVr lam0 P)) := by
        gcongr
    _ = _ := by
        rw [hfin2]
        have : cK * (2 * ((2 * K)! / t ^ (2 * K)) * Real.cosh (t / 2) ^ I.card * EVr lam0 P) =
            2 * ((cK * ((2 * K)! / t ^ (2 * K))) * Real.cosh (t / 2) ^ I.card) * EVr lam0 P := by
          ring
        rw [this, hfin]
        ring




theorem moments_params_gen {lam0 : ℕ} (hlam : 1 ≤ lam0) {y x : ℕ} {B : ℝ}
    (hT : ∀ (F : ℕ → ℂ) (M : ℝ), HasExp (2 ^ lam0) F M →
      ‖∑ u ∈ Ioc y x, (Λ u : ℂ) * F u - (psiJ y x : ℂ) * EV lam0 F‖ ≤ M * B)
    (hB : 0 ≤ B) {I : Finset ℕ} (hI : I ⊆ Ico 1 lam0) {P : ℕ → ℝ}
    (hP0 : ∀ u, 0 ≤ P u) (hP1 : ∀ u, P u ≤ 1) (hdep : DepOutside I P)
    {MP : ℝ} (hMP1 : 1 ≤ MP)
    (hMP : HasExp (2 ^ lam0) (fun u => (P u : ℂ)) MP)
    {L η1 θ : ℝ} (hL : 0 < L) (hθ : |θ| ≤ η1) {K : ℕ} (hK1 : 1 ≤ K) (hℓ : 1 ≤ I.card)
    (hZ : 1 ≤ 2 * π * I.card * η1 * lam0)
    (hK : Real.exp 1 ^ 2 * π ^ 2 * η1 ^ 2 * I.card ≤ K) (hK3 : 3 * Real.log L ≤ K) :
    ‖∑ u ∈ Ioc y x, (Λ u : ℂ) * ((P u : ℂ) *
        ee (θ * ∑ j ∈ I, ((bit u j : ℝ) - 1 / 2))) -
      (psiJ y x : ℂ) * ((EVr lam0 P : ℂ) *
        (Real.cos (Real.pi * θ) : ℂ) ^ I.card)‖ ≤
      4 * L ^ (-3 : ℝ) * psiJ y x * EVr lam0 P +
        3 * K * (2 * π * I.card * η1 * lam0) ^ (2 * K) * MP * B := by
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hℓr : (1 : ℝ) ≤ I.card := by exact_mod_cast hℓ
  set Z : ℝ := 2 * π * I.card * η1 * lam0 with hZdef
  set t := Real.sqrt (8 * (K : ℝ) / I.card) with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 (by positivity)
  have key := moments_general hlam hT hB hI hP0 hP1 hdep hMP θ ht0 K
  have hEP : 0 ≤ EVr lam0 P := by
    unfold EVr; exact mul_nonneg (by positivity) (sum_nonneg fun w _ => hP0 _)
  have hψ := psiJ_nonneg y x
  have hη0 : 0 ≤ η1 := (abs_nonneg θ).trans hθ
  have hz : 2 * π * |θ| * (I.card * lam0) ≤ Z := by
    rw [hZdef]
    have : 2 * π * |θ| * (I.card * (lam0 : ℝ)) ≤ 2 * π * η1 * (I.card * (lam0 : ℝ)) := by
      gcongr
    linarith
  have hz0 : 0 ≤ 2 * π * |θ| * (I.card * (lam0 : ℝ)) := by positivity
  have hZ1 : (1 : ℝ) ≤ Z := hZ
  -- the Taylor-polynomial terms
  have hterm : ∀ k ∈ range (2 * K),
      (2 * π * |θ| * (I.card * (lam0 : ℝ))) ^ k / k ! ≤ Z ^ (2 * K) := by
    intro k hk
    rw [mem_range] at hk
    have hf : (1 : ℝ) ≤ k ! := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero k)
    calc _ ≤ (2 * π * |θ| * (I.card * (lam0 : ℝ))) ^ k := div_le_self (by positivity) hf
      _ ≤ Z ^ k := pow_le_pow_left₀ hz0 hz k
      _ ≤ Z ^ (2 * K) := pow_le_pow_right₀ hZ1 hk.le
  have hsum : ∑ k ∈ range (2 * K),
      (2 * π * |θ| * (I.card * (lam0 : ℝ))) ^ k / k ! ≤ 2 * K * Z ^ (2 * K) := by
    calc _ ≤ ∑ k ∈ range (2 * K), Z ^ (2 * K) := sum_le_sum hterm
      _ = 2 * K * Z ^ (2 * K) := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have hlast : (2 * π * |θ| * (I.card * (lam0 : ℝ))) ^ (2 * K) / (2 * K)! ≤ Z ^ (2 * K) := by
    have hf : (1 : ℝ) ≤ (2 * K)! := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
    calc _ ≤ (2 * π * |θ| * (I.card * (lam0 : ℝ))) ^ (2 * K) := div_le_self (by positivity) hf
      _ ≤ Z ^ (2 * K) := pow_le_pow_left₀ hz0 hz _
  have hrem := D5Complete.remainder_param hℓ hK1 hL hθ hK hK3
  have hZK : 0 ≤ Z ^ (2 * K) := by positivity
  have hMP0 : 0 ≤ MP := by linarith
  refine key.trans ?_
  have h1 : MP * (∑ k ∈ range (2 * K), (2 * π * |θ| * (I.card * (lam0 : ℝ))) ^ k / k !) * B ≤
      MP * (2 * K * Z ^ (2 * K)) * B := by gcongr
  have h2 : MP * ((2 * π * |θ| * (I.card * (lam0 : ℝ))) ^ (2 * K) / (2 * K)!) * B ≤
      MP * Z ^ (2 * K) * B := by gcongr
  have h3 : 4 * psiJ y x * EVr lam0 P *
      ((2 * π * |θ| / t) ^ (2 * K) * Real.cosh (t / 2) ^ I.card) ≤
      4 * L ^ (-3 : ℝ) * psiJ y x * EVr lam0 P := by
    have := mul_le_mul_of_nonneg_left hrem
      (by positivity : 0 ≤ 4 * psiJ y x * EVr lam0 P)
    calc _ ≤ _ := this
      _ = _ := by ring
  have h4 : MP * (2 * K * Z ^ (2 * K)) * B + MP * Z ^ (2 * K) * B ≤
      3 * K * Z ^ (2 * K) * MP * B := by
    have : 0 ≤ Z ^ (2 * K) * MP * B := by positivity
    nlinarith
  linarith



theorem rpow_neg_half_eq (μ : ℕ) : (2 : ℝ) ^ (-(μ : ℝ) / 2) = 1 / Real.sqrt (2 ^ μ) := by
  rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg (by norm_num), ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num)]
  congr 1; ring

/-- Condition (C) gives the transfer property: the three numerical conditions of
`FewRunsTransfer.transfer` hold with `B = B₃ = 5 C₂ L⁴ X 2^{-μ/2}`. -/
theorem transfer_C {c₃ c₄ C0 C₂ C5 : ℝ} (hPNT : PNT2K c₃ c₄ C0) (hC0 : 0 ≤ C0) (hc₃ : 0 < c₃)
    (hc₄ : 0 ≤ c₄) (hP2 : P2K C₂) (hC₂ : 0 ≤ C₂) (hC5a : C0 ≤ C5) (hC5b : 7 ≤ C5)
    {L lam0 μ : ℕ} (hlam0 : 1 ≤ lam0) (hμ1 : 1 ≤ μ) (hL : lam0 + μ = L)
    (hX45 : ((2 : ℝ) ^ L) ^ (4 / 5 : ℝ) ≤ 1 / 2 * (2 ^ L * (2 : ℝ) ^ (-(μ : ℝ) / 2)))
    (hμexp : (2 : ℝ) ^ μ ≤ Real.exp (c₃ * Real.sqrt (L * Real.log 2 / 2)))
    (hE : (2 : ℝ) ^ μ * (C5 * (2 ^ L * Real.exp (-(c₄ * Real.sqrt (L * Real.log 2 / 2))) +
        Real.sqrt (2 ^ L)) + L) ≤ 5 * C₂ * (L : ℝ) ^ 4 * (2 ^ L * (2 : ℝ) ^ (-(μ : ℝ) / 2)))
    {y x : ℕ} (hyx : y ≤ x) (hx : x ≤ 2 ^ L) {F : ℕ → ℂ} {M : ℝ} (hF : HasExp (2 ^ lam0) F M) :
    ‖∑ u ∈ Ioc y x, (Λ u : ℂ) * F u - (psiJ y x : ℂ) * EV lam0 F‖ ≤
      M * (5 * C₂ * (L : ℝ) ^ 4 * (2 ^ L * (2 : ℝ) ^ (-(μ : ℝ) / 2))) := by
  have hs0 : 0 < Real.sqrt ((2 : ℝ) ^ μ) := Real.sqrt_pos.2 (by positivity)
  rw [rpow_neg_half_eq] at hX45 hE ⊢
  set s := Real.sqrt ((2 : ℝ) ^ μ) with hs
  have hs2 : s * s = 2 ^ μ := Real.mul_self_sqrt (by positivity)
  have h2L : (2 : ℝ) ^ L = 2 ^ lam0 * 2 ^ μ := by rw [← hL, pow_add]
  have hsL : Real.sqrt ((2 : ℝ) ^ L) = Real.sqrt ((2 : ℝ) ^ lam0) * s := by
    rw [h2L, Real.sqrt_mul (by positivity)]
  have hsl : Real.sqrt ((2 : ℝ) ^ lam0) * Real.sqrt ((2 : ℝ) ^ lam0) = 2 ^ lam0 :=
    Real.mul_self_sqrt (by positivity)
  have hQ : Real.sqrt ((2 : ℝ) ^ L) * Real.sqrt ((2 : ℝ) ^ lam0) = 2 ^ L * (1 / s) := by
    rw [hsL, h2L]
    field_simp
    nlinarith [hs2, hsl]
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hln2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have hln2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2μ : (2 : ℝ) ≤ 2 ^ μ := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ μ := pow_le_pow_right₀ (by norm_num) hμ1
  have hXpos : 0 < (2 : ℝ) ^ L := by positivity
  have hEexp : 0 ≤ Real.exp (-(c₄ * Real.sqrt (L * Real.log 2 / 2))) := (Real.exp_pos _).le
  have hE1 : 0 ≤ C5 * (2 ^ L * Real.exp (-(c₄ * Real.sqrt (L * Real.log 2 / 2))) +
        Real.sqrt (2 ^ L)) := by
    have : 0 ≤ C5 := by linarith
    positivity
  refine DigitSums.transfer hPNT hC0 hc₃ hc₄ hP2 hC₂ hlam0 hyx hx hμexp ?_ ?_ ?_ hF
  · -- hB1
    calc 2 * L * Real.log 2 ≤ 2 * L * 1 := by gcongr
      _ ≤ 2 ^ μ * L := by nlinarith
      _ ≤ 2 ^ μ * (C5 * (2 ^ L * Real.exp (-(c₄ * Real.sqrt (L * Real.log 2 / 2))) +
          Real.sqrt (2 ^ L)) + L) := by nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) μ]
      _ ≤ _ := hE
  · -- hB2
    have hM : C0 * 2 ^ L * Real.exp (-(c₄ * Real.sqrt (L * Real.log 2 / 2))) + 7 * Real.sqrt (2 ^ L) ≤
        C5 * (2 ^ L * Real.exp (-(c₄ * Real.sqrt (L * Real.log 2 / 2))) + Real.sqrt (2 ^ L)) := by
      have h1 : C0 * 2 ^ L * Real.exp (-(c₄ * Real.sqrt (L * Real.log 2 / 2))) ≤
          C5 * (2 ^ L * Real.exp (-(c₄ * Real.sqrt (L * Real.log 2 / 2)))) := by
        rw [mul_assoc]; gcongr
      have h2 : 7 * Real.sqrt ((2 : ℝ) ^ L) ≤ C5 * Real.sqrt (2 ^ L) := by gcongr
      linarith
    have h3 : (2 : ℝ) ^ μ * (C0 * 2 ^ L * Real.exp (-(c₄ * Real.sqrt (L * Real.log 2 / 2))) +
        7 * Real.sqrt (2 ^ L)) ≤ 2 ^ μ * (C5 * (2 ^ L * Real.exp (-(c₄ * Real.sqrt (L * Real.log 2 / 2))) +
          Real.sqrt (2 ^ L))) := mul_le_mul_of_nonneg_left hM (by positivity)
    have h4 : L * Real.log 2 ≤ 2 ^ μ * L := by nlinarith
    nlinarith
  · -- hB3
    have hq : (0 : ℝ) ≤ C₂ * (L : ℝ) ^ 4 := by positivity
    have e : 2 ^ L * (1 / s) = 2 ^ L * (1 / s) := rfl
    have hsq : (2 : ℝ) ^ L / Real.sqrt (2 ^ μ) = 2 ^ L * (1 / s) := by rw [← hs]; ring
    have hmain : 2 ^ L / Real.sqrt (2 ^ μ) + ((2 : ℝ) ^ L) ^ (4 / 5 : ℝ) +
        Real.sqrt (2 ^ L) * Real.sqrt (2 ^ lam0) ≤ 5 / 2 * (2 ^ L * (1 / s)) := by
      rw [hsq, hQ]; linarith
    calc 2 * (C₂ * (L : ℝ) ^ 4 * (2 ^ L / Real.sqrt (2 ^ μ) + ((2 : ℝ) ^ L) ^ (4 / 5 : ℝ) +
          Real.sqrt (2 ^ L) * Real.sqrt (2 ^ lam0))) ≤ 2 * (C₂ * (L : ℝ) ^ 4 * (5 / 2 * (2 ^ L * (1 / s)))) := by
          gcongr
      _ = 5 * C₂ * (L : ℝ) ^ 4 * (2 ^ L * (1 / s)) := by ring


/-- The Fourier norm `‖P̂‖₁` of `P` modulo `2^{λ₀}`: `Σ_h |2^{-λ₀} Σ_{v<2^{λ₀}} P(v) e(-hv/2^{λ₀})|`. -/
noncomputable def fnorm (lam0 : ℕ) (P : ℕ → ℝ) : ℝ :=
  ∑ h ∈ range (2 ^ lam0),
    ‖(1 / (2 ^ lam0 : ℕ) : ℂ) * ∑ v ∈ range (2 ^ lam0), (P v : ℂ) *
      ee (-((h : ℝ) * v / (2 ^ lam0 : ℕ)))‖

theorem hasExp_fnorm {lam0 : ℕ} {P : ℕ → ℝ} (hper : ∀ u, P u = P (u % 2 ^ lam0)) :
    HasExp (2 ^ lam0) (fun u => (P u : ℂ)) (max 1 (fnorm lam0 P)) := by
  have hN : 0 < 2 ^ lam0 := by positivity
  refine HasExp.mono ⟨fun h => (1 / (2 ^ lam0 : ℕ) : ℂ) * ∑ v ∈ range (2 ^ lam0), (P v : ℂ) *
      ee (-((h : ℝ) * v / (2 ^ lam0 : ℕ))), fun u => ?_, le_rfl⟩ (le_max_right _ _)
  exact dft_inversion hN (fun u => (P u : ℂ)) (fun u => by
    show (P u : ℂ) = (P (u % 2 ^ lam0) : ℂ)
    rw [← hper u]) u

/-- **Paper: D5 §11.8, Lemma `lem:e2c-moments` (label `lem:e2c-moments`), as printed.**

Setting of the paper (§`sec:fr-param`, `sec:fr-transfer`): `X = 2^L`, `λ₀ = L - μ`, `a* = λ₀`,
`I' = I ⊆ {μ, …, λ₀ - 1}`, `ℓ' = |I|`, `η₁ = 2η`, `η = K₂ (ln L / L)^{1/2}`,
`K = ⌈(4e²π²K₂² + 3) ln L⌉`, `Z = 2πℓ'η₁a*`, `B₃ = 5 C₂ L⁴ X 2^{-μ/2}`,
`E₁ = C₅ (X exp(-c₄ √(L ln 2 / 2)) + √X)`. Condition (C) as printed:
`μ₀ ≥ r₀T + 8` (with `μ₀ ≤ μ`), `ℓ' ≥ L/2`, `Z ≥ 1`, `X^{4/5} ≤ ½ X 2^{-μ/2}`,
`2^μ ≤ exp(c₃ √((L ln 2)/2))`, `2^μ (E₁ + L) ≤ B₃`.
Published inputs, taken as hypotheses exactly as for `lem:transfer2`: Vinogradov's estimate P2
(`P2K C₂`) and the prime number theorem for the moduli `2^k` (`PNT2K c₃ c₄ C₀`), with `C₅` any
constant `≥ max(C₀, 7)` (the paper's `C₅ ≥ 1` "determined by the implied constant in PNT").
`P : ℕ → [0,1]` has period `2^{λ₀}` (`hper`) and depends only on the binary digits outside `I'`
(`DepOutside`), `M_P = max(1, ‖P̂‖₁)` (`fnorm`). Conclusion: for every interval `J = (y, x] ⊆ [1, X]`
and every real `θ` with `|θ| ≤ η₁`,
`|Σ_{u∈J} Λ(u) P(u) e(θY'(u)) - ψ(J) E P(V) cos(πθ)^{ℓ'}| ≤ 4 L^{-3} ψ(J) E P(V) + 3 K Z^{2K} M_P B₃`,
`Y'(u) = Σ_{j∈I}(ε_j(u) - 1/2)`, `E P(V) = EVr λ₀ P` (uniform over the odd residues mod `2^{λ₀}`).
What differs: `K₂` is any real `≥ 0` (the paper fixes it from `c₁`, `r₀`); `T`, `r₀`, `μ₀` enter
only through `μ₀ ≥ r₀T + 8`, which is used for `μ ≥ 1`. -/
theorem lemma_e2c_moments {c₃ c₄ C0 C₂ C5 : ℝ} (hPNT : PNT2K c₃ c₄ C0) (hC0 : 0 ≤ C0)
    (hc₃ : 0 < c₃) (hc₄ : 0 ≤ c₄) (hP2 : P2K C₂) (hC₂ : 0 ≤ C₂) (hC5a : C0 ≤ C5) (hC5b : 7 ≤ C5)
    {r0 T μ0 L lam0 μ : ℕ} (hL : lam0 + μ = L) (hL2 : 2 ≤ L)
    (hμ0 : r0 * T + 8 ≤ μ0) (hμμ0 : μ0 ≤ μ)
    {I : Finset ℕ} (hIsub : I ⊆ Ico μ lam0) {K2 : ℝ} (hK2 : 0 ≤ K2)
    (hℓ : (L : ℝ) / 2 ≤ I.card)
    (hZ : 1 ≤ 2 * π * I.card * (2 * (K2 * Real.sqrt (Real.log L / L))) * lam0)
    (hX45 : ((2 : ℝ) ^ L) ^ (4 / 5 : ℝ) ≤ 1 / 2 * (2 ^ L * (2 : ℝ) ^ (-(μ : ℝ) / 2)))
    (hμexp : (2 : ℝ) ^ μ ≤ Real.exp (c₃ * Real.sqrt (L * Real.log 2 / 2)))
    (hE : (2 : ℝ) ^ μ * (C5 * (2 ^ L * Real.exp (-(c₄ * Real.sqrt (L * Real.log 2 / 2))) +
        Real.sqrt (2 ^ L)) + L) ≤ 5 * C₂ * (L : ℝ) ^ 4 * (2 ^ L * (2 : ℝ) ^ (-(μ : ℝ) / 2)))
    {P : ℕ → ℝ} (hP0 : ∀ u, 0 ≤ P u) (hP1 : ∀ u, P u ≤ 1)
    (hper : ∀ u, P u = P (u % 2 ^ lam0)) (hdep : DepOutside I P)
    {y x : ℕ} (hyx : y ≤ x) (hx : x ≤ 2 ^ L) {θ : ℝ} (hθ : |θ| ≤ 2 * (K2 * Real.sqrt (Real.log L / L))) :
    ‖∑ u ∈ Ioc y x, (Λ u : ℂ) * ((P u : ℂ) * ee (θ * ∑ j ∈ I, ((bit u j : ℝ) - 1 / 2))) -
      (psiJ y x : ℂ) * ((EVr lam0 P : ℂ) * (Real.cos (Real.pi * θ) : ℂ) ^ I.card)‖ ≤
      4 * (L : ℝ) ^ (-3 : ℝ) * psiJ y x * EVr lam0 P +
        3 * (⌈(4 * Real.exp 1 ^ 2 * π ^ 2 * K2 ^ 2 + 3) * Real.log L⌉₊ : ℕ) *
          (2 * π * I.card * (2 * (K2 * Real.sqrt (Real.log L / L))) * lam0) ^
            (2 * ⌈(4 * Real.exp 1 ^ 2 * π ^ 2 * K2 ^ 2 + 3) * Real.log L⌉₊) *
          max 1 (fnorm lam0 P) * (5 * C₂ * (L : ℝ) ^ 4 * (2 ^ L * (2 : ℝ) ^ (-(μ : ℝ) / 2))) := by
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL2
  have hμ1 : 1 ≤ μ := by nlinarith [Nat.zero_le (r0 * T)]
  have hcard : 1 ≤ I.card := by
    have : (1 : ℝ) ≤ I.card := by linarith
    exact_mod_cast this
  have hlam0 : 1 ≤ lam0 := by
    obtain ⟨j, hj⟩ := card_pos.1 (by omega : 0 < I.card)
    have := hIsub hj; rw [mem_Ico] at this; omega
  have hIsub1 : I ⊆ Ico 1 lam0 := fun j hj => by
    have := hIsub hj; rw [mem_Ico] at this ⊢; omega
  have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
  set η1 : ℝ := 2 * (K2 * Real.sqrt (Real.log L / L)) with hη1
  set K : ℕ := ⌈(4 * Real.exp 1 ^ 2 * π ^ 2 * K2 ^ 2 + 3) * Real.log L⌉₊ with hKdef
  have hKval : (4 * Real.exp 1 ^ 2 * π ^ 2 * K2 ^ 2 + 3) * Real.log L ≤ K := Nat.le_ceil _
  have hK1 : 1 ≤ K := Nat.ceil_pos.2 (by positivity)
  have hη2 : η1 ^ 2 = 4 * K2 ^ 2 * (Real.log L / L) := by
    rw [hη1, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hcardL : (I.card : ℝ) ≤ L := by
    have h1 : I.card ≤ (Ico μ lam0).card := card_le_card hIsub
    have h2 : (Ico μ lam0).card = lam0 - μ := Nat.card_Ico _ _
    have : I.card ≤ L := by omega
    exact_mod_cast this
  have hK : Real.exp 1 ^ 2 * π ^ 2 * η1 ^ 2 * I.card ≤ K := by
    have hLpos : (0 : ℝ) < L := by linarith
    set A : ℝ := Real.exp 1 ^ 2 * π ^ 2 * (4 * K2 ^ 2) with hA
    have hA0 : 0 ≤ A := by positivity
    have e1 : Real.exp 1 ^ 2 * π ^ 2 * η1 ^ 2 * I.card = A * Real.log L * ((I.card : ℝ) / L) := by
      rw [hη2, hA]; ring
    have e2 : ((I.card : ℝ) / L) ≤ 1 := by rw [div_le_one hLpos]; exact hcardL
    have e3 : A * Real.log L * ((I.card : ℝ) / L) ≤ A * Real.log L := by
      have : 0 ≤ A * Real.log L := by positivity
      nlinarith
    have e4 : A * Real.log L ≤ (4 * Real.exp 1 ^ 2 * π ^ 2 * K2 ^ 2 + 3) * Real.log L := by
      rw [hA]; nlinarith [hlogL]
    linarith
  have hK3 : 3 * Real.log L ≤ K := by
    refine le_trans ?_ hKval
    have : 0 ≤ 4 * Real.exp 1 ^ 2 * π ^ 2 * K2 ^ 2 := by positivity
    nlinarith
  have hB3 : 0 ≤ 5 * C₂ * (L : ℝ) ^ 4 * (2 ^ L * (2 : ℝ) ^ (-(μ : ℝ) / 2)) := by positivity
  have hMP := hasExp_fnorm hper
  have hMP1 : (1 : ℝ) ≤ max 1 (fnorm lam0 P) := le_max_left _ _
  have := moments_params_gen hlam0 (y := y) (x := x)
    (B := 5 * C₂ * (L : ℝ) ^ 4 * (2 ^ L * (2 : ℝ) ^ (-(μ : ℝ) / 2)))
    (fun F M hF => transfer_C hPNT hC0 hc₃ hc₄ hP2 hC₂ hC5a hC5b hlam0 hμ1 hL hX45 hμexp hE hyx hx hF)
    hB3 hIsub1 hP0 hP1 hdep hMP1 hMP (L := (L : ℝ)) (η1 := η1) (θ := θ) (by linarith) hθ hK1 hcard
    hZ hK hK3
  exact this


end PartB

#print axioms DigitSums.D5Complete2.corM_b_R0
#print axioms DigitSums.D5Complete2.equidistributed
#print axioms DigitSums.D5Complete2.hasExp_gbit
#print axioms DigitSums.D5Complete2.hasExp_Y_tight
#print axioms DigitSums.D5Complete2.prodavg
#print axioms DigitSums.D5Complete2.EVr_P_prod
#print axioms DigitSums.D5Complete2.EV_P_prod
#print axioms DigitSums.D5Complete2.moments_general
#print axioms DigitSums.D5Complete2.moments_params_gen
#print axioms DigitSums.D5Complete2.transfer_C
#print axioms DigitSums.D5Complete2.hasExp_fnorm
#print axioms DigitSums.D5Complete2.lemma_e2c_moments
#print axioms DigitSums.D5Complete2.relative_error
#print axioms DigitSums.D5Complete2.theta_half_eventually

end DigitSums.D5Complete2
