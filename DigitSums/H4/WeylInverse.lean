import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs
import DigitSums.H4.GeomSum
import DigitSums.H4.WeylDiff

open Finset Polynomial

namespace H4

/-! ### `dist1` helpers -/

lemma wi_dist1_nonneg (x : ℝ) : 0 ≤ dist1 x := abs_nonneg _

lemma wi_dist1_le_abs (x : ℝ) (z : ℤ) : dist1 x ≤ |x - z| := round_le x z

lemma wi_dist1_neg (x : ℝ) : dist1 (-x) = dist1 x := by
  apply le_antisymm
  · calc dist1 (-x) ≤ |-x - ((-round x : ℤ) : ℝ)| := wi_dist1_le_abs _ _
      _ = dist1 x := by
          unfold dist1; rw [← abs_neg]; congr 1; push_cast; ring
  · calc dist1 x ≤ |x - ((-round (-x) : ℤ) : ℝ)| := wi_dist1_le_abs _ _
      _ = dist1 (-x) := by
          unfold dist1; rw [← abs_neg]; congr 1; push_cast; ring

lemma wi_dist1_sub_le (x y : ℝ) : dist1 (x - y) ≤ dist1 x + dist1 y := by
  calc dist1 (x - y) ≤ |x - y - ((round x - round y : ℤ) : ℝ)| := wi_dist1_le_abs _ _
    _ = |(x - round x) - (y - round y)| := by push_cast; congr 1; ring
    _ ≤ |x - round x| + |y - round y| := abs_sub _ _

/-! ### `e` helpers -/

lemma wi_e_add (x y : ℝ) : Spec.e (x + y) = Spec.e x * Spec.e y := by
  unfold Spec.e; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma wi_e_conj (x : ℝ) : (starRingEnd ℂ) (Spec.e x) = Spec.e (-x) := by
  unfold Spec.e; rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast; ring

/-! ### reindexing -/

lemma wi_sum_Ico_int (a : ℤ) (M : ℕ) (f : ℤ → ℂ) :
    ∑ n ∈ Finset.Ico a (a + M), f n = ∑ t ∈ Finset.range M, f (a + t) := by
  symm
  apply Finset.sum_nbij' (fun t : ℕ => a + t) (fun n : ℤ => (n - a).toNat)
  · intro t ht; simp only [mem_range, mem_Ico] at ht ⊢; omega
  · intro n hn; simp only [mem_range, mem_Ico] at hn ⊢; omega
  · intro t _; simp
  · intro n hn; simp only [mem_Ico, coe_Ico, Set.mem_Ico] at hn; omega
  · intro t _; rfl

/-! ### polynomial helpers -/

lemma wi_taylor_coeff_top (p : ℝ[X]) (d : ℕ) (hp : p.natDegree ≤ d) (r : ℝ) :
    (taylor r p).coeff d = p.coeff d := by
  rw [taylor_coeff]
  have : hasseDeriv d p = C (p.coeff d) := by
    ext n
    rw [hasseDeriv_coeff, coeff_C]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · rw [if_neg (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  rw [this, eval_C]

lemma wi_taylor_coeff_sub (p : ℝ[X]) (d : ℕ) (hp : p.natDegree ≤ d + 1) (r : ℝ) :
    (taylor r p).coeff d = p.coeff d + (d + 1) * p.coeff (d + 1) * r := by
  rw [taylor_coeff]
  have : hasseDeriv d p = C (p.coeff d) + C ((d + 1) * p.coeff (d + 1)) * X := by
    ext n
    rw [hasseDeriv_coeff, coeff_add, coeff_C, coeff_C_mul_X]
    rcases n with _ | _ | n
    · simp
    · simp only [one_ne_zero, if_false, if_true, zero_add]
      rw [add_comm 1 d, Nat.choose_succ_self_right]; push_cast; ring
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  rw [this]; simp

lemma wi_diff_poly (p : ℝ[X]) (d : ℕ) (hp : p.natDegree ≤ d + 1) (r s : ℝ) :
    (taylor r p - taylor s p).natDegree ≤ d ∧
    (taylor r p - taylor s p).coeff d = (d + 1) * (r - s) * p.coeff (d + 1) := by
  constructor
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [coeff_sub]
    rcases Nat.lt_or_ge (d + 1) m with h | h
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; omega),
          coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; omega)]; simp
    · have : m = d + 1 := by omega
      subst this
      rw [wi_taylor_coeff_top p _ hp, wi_taylor_coeff_top p _ hp]; simp
  · rw [coeff_sub, wi_taylor_coeff_sub p d hp, wi_taylor_coeff_sub p d hp]; ring

/-! ### the differenced sums -/

/-- `e(p(n))` on `[0, N)`, zero elsewhere. -/
noncomputable def wiA (N : ℕ) (p : ℝ[X]) (n : ℤ) : ℂ :=
  if 0 ≤ n ∧ n < N then Spec.e (p.eval (n : ℝ)) else 0

lemma wi_R_repr (N : ℕ) (p : ℝ[X]) (d : ℕ) (hp : p.natDegree ≤ d + 1) (k : ℤ) :
    ∃ M : ℕ, M ≤ N ∧ ∃ q : ℝ[X], q.natDegree ≤ d ∧ q.coeff d = (d + 1) * k * p.coeff (d + 1) ∧
      ∑ n ∈ Ico (-(N : ℤ)) ((N : ℤ) + N), wiA N p (n + k) * (starRingEnd ℂ) (wiA N p n)
        = ∑ t ∈ range M, Spec.e (q.eval (t : ℝ)) := by
  obtain ⟨lo, M, hMN, hiff⟩ : ∃ lo : ℤ, ∃ M : ℕ, M ≤ N ∧
      ∀ n : ℤ, ((0 ≤ n + k ∧ n + k < N) ∧ (0 ≤ n ∧ n < N)) ↔ (lo ≤ n ∧ n < lo + M) := by
    rcases le_or_gt 0 k with hk | hk
    · exact ⟨0, (N - k).toNat, by omega, fun n => by omega⟩
    · exact ⟨-k, (N + k).toNat, by omega, fun n => by omega⟩
  refine ⟨M, hMN, taylor ((lo + k : ℤ) : ℝ) p - taylor (lo : ℝ) p, ?_, ?_, ?_⟩
  · exact (wi_diff_poly p d hp _ _).1
  · rw [(wi_diff_poly p d hp _ _).2]; push_cast; ring
  · have h1 : ∑ n ∈ Ico (-(N : ℤ)) ((N : ℤ) + N), wiA N p (n + k) * (starRingEnd ℂ) (wiA N p n)
        = ∑ n ∈ Ico lo (lo + M), wiA N p (n + k) * (starRingEnd ℂ) (wiA N p n) := by
      symm
      apply sum_subset
      · intro n hn
        have := (hiff n).mpr (mem_Ico.mp hn)
        rw [mem_Ico]; omega
      · intro n _ hn
        unfold wiA
        split_ifs with ha hb hb
        · exfalso; exact hn (mem_Ico.mpr ((hiff n).mp ⟨ha, hb⟩))
        · simp
        · simp
        · simp
    have h2 : ∀ n ∈ Ico lo (lo + M), wiA N p (n + k) * (starRingEnd ℂ) (wiA N p n)
        = Spec.e (p.eval ((n + k : ℤ) : ℝ) - p.eval (n : ℝ)) := by
      intro n hn
      have := (hiff n).mpr (mem_Ico.mp hn)
      unfold wiA
      rw [if_pos this.1, if_pos this.2, wi_e_conj, ← wi_e_add, sub_eq_add_neg]
    rw [h1, sum_congr rfl h2, wi_sum_Ico_int]
    refine sum_congr rfl (fun t _ => ?_)
    congr 1
    rw [eval_sub, taylor_eval, taylor_eval]; push_cast; ring_nf

lemma wi_vdc (N : ℕ) (hN : 1 ≤ N) (p : ℝ[X]) :
    ‖∑ t ∈ range N, Spec.e (p.eval (t : ℝ))‖ ^ 2 ≤
      2 * ∑ k ∈ Ioo (-(N : ℤ)) N,
        ‖∑ n ∈ Ico (-(N : ℤ)) ((N : ℤ) + N), wiA N p (n + k) * (starRingEnd ℂ) (wiA N p n)‖ := by
  have hv := van_der_corput N N hN (wiA N p) (by
    intro n hn; unfold wiA; rw [if_neg]; omega)
  have hL : ∑ n ∈ Ico (0 : ℤ) N, wiA N p n = ∑ t ∈ range N, Spec.e (p.eval (t : ℝ)) := by
    have := wi_sum_Ico_int 0 N (wiA N p)
    rw [zero_add] at this
    rw [this]
    refine sum_congr rfl (fun t ht => ?_)
    have ht' := mem_range.mp ht
    unfold wiA; rw [if_pos (by omega)]; simp
  rw [hL] at hv
  refine hv.trans ?_
  set F : ℤ → ℝ := fun k =>
    ‖∑ n ∈ Ico (-(N : ℤ)) ((N : ℤ) + N), wiA N p (n + k) * (starRingEnd ℂ) (wiA N p n)‖ with hF
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hfac : ((N : ℝ) + N - 1) / N ≤ 2 := by rw [div_le_iff₀ hNpos]; linarith
  have hw : ∀ k ∈ Ioo (-(N : ℤ)) N, 0 ≤ 1 - |(k : ℝ)| / N ∧ 1 - |(k : ℝ)| / N ≤ 1 := by
    intro k hk
    have hk' := mem_Ioo.mp hk
    have h1 : (-(N : ℤ)) ≤ k := by omega
    have h2 : k ≤ (N : ℤ) := by omega
    have h1' : (-(N : ℝ)) ≤ k := by exact_mod_cast h1
    have h2' : (k : ℝ) ≤ N := by exact_mod_cast h2
    have : |(k : ℝ)| ≤ N := abs_le.mpr ⟨h1', h2'⟩
    constructor
    · rw [sub_nonneg, div_le_one hNpos]; exact this
    · have : 0 ≤ |(k : ℝ)| / N := by positivity
      linarith
  have hsum : ∑ k ∈ Ioo (-(N : ℤ)) N, (1 - |(k : ℝ)| / N) * F k ≤ ∑ k ∈ Ioo (-(N : ℤ)) N, F k := by
    apply sum_le_sum; intro k hk
    have := hw k hk
    have hn : 0 ≤ F k := norm_nonneg _
    nlinarith
  have hnn : 0 ≤ ∑ k ∈ Ioo (-(N : ℤ)) N, (1 - |(k : ℝ)| / N) * F k := by
    apply sum_nonneg; intro k hk
    exact mul_nonneg (hw k hk).1 (norm_nonneg _)
  calc ((N : ℝ) + N - 1) / N * ∑ k ∈ Ioo (-(N : ℤ)) N, (1 - |(k : ℝ)| / N) * F k
      ≤ 2 * ∑ k ∈ Ioo (-(N : ℤ)) N, (1 - |(k : ℝ)| / N) * F k :=
        mul_le_mul_of_nonneg_right hfac hnn
    _ ≤ 2 * ∑ k ∈ Ioo (-(N : ℤ)) N, F k := by linarith

/-! ### linear hits (own copy) -/

/-! Copied (renamed) from the parallel LinearHits node. -/

lemma wi_lh_card_int_le (S : Finset ℤ) (a ℓ : ℝ)
    (h : ∀ s ∈ S, a ≤ (s:ℝ) ∧ (s:ℝ) ≤ a + ℓ) : S.card ≤ ⌊ℓ⌋₊ + 1 := by
  by_cases hS : S.Nonempty
  · have hℓ : 0 ≤ ℓ := by
      obtain ⟨s, hs⟩ := hS
      have := h s hs
      linarith [this.1, this.2]
    have hsub : S ⊆ Icc ⌈a⌉ ⌊a + ℓ⌋ := by
      intro s hs
      rw [mem_Icc]
      exact ⟨Int.ceil_le.mpr (h s hs).1, Int.le_floor.mpr (h s hs).2⟩
    have h1 := card_le_card hsub
    rw [Int.card_Icc] at h1
    have h2 : ⌊a + ℓ⌋ - ⌈a⌉ ≤ ⌊ℓ⌋ := by
      apply Int.le_floor.mpr
      push_cast
      have := Int.floor_le (a+ℓ)
      have := Int.le_ceil a
      linarith
    have h4 : (⌊ℓ⌋₊ : ℤ) = ⌊ℓ⌋ := Int.natCast_floor_eq_floor hℓ
    omega
  · rw [not_nonempty_iff_eq_empty.mp hS]; simp

lemma wi_lh_class_bound (α θ ε : ℝ) (k : ℤ) (q N r : ℕ) (hq : 1 ≤ q) (hθ : θ ≠ 0)
    (hε : 0 ≤ ε) (hθq : (q:ℝ) * α = k + θ)
    (H : Finset ℕ) (hH : ∀ n ∈ H, n ≤ N ∧ |(n:ℝ) * α - round ((n:ℝ) * α)| ≤ ε) :
    (((H.filter (fun n => n % q = r)).card : ℕ) : ℝ) ≤
      (2 * ε / |θ| + 1) * (2 * ε + 2 * |θ| * ((N:ℝ) / q) + 1) := by
  have hqpos : (0:ℝ) < q := by exact_mod_cast hq
  have hs : 0 < |θ| := abs_pos.mpr hθ
  set Hr := H.filter (fun n => n % q = r) with hHr
  set f : ℕ → ℤ := fun n => round ((n:ℝ) * α) - ((n / q : ℕ) : ℤ) * k with hf
  -- key fact
  have key : ∀ n ∈ Hr, |(r:ℝ) * α + ((n / q : ℕ):ℝ) * θ - (f n : ℝ)| ≤ ε := by
    intro n hn
    rw [hHr, mem_filter] at hn
    obtain ⟨hnH, hmod⟩ := hn
    have hn' : (n:ℝ) = (r:ℝ) + q * ((n / q : ℕ):ℝ) := by
      have := Nat.mod_add_div n q
      rw [hmod] at this
      exact_mod_cast this.symm
    have e1 : (n:ℝ) * α = r * α + ((n / q : ℕ):ℝ) * (k + θ) := by
      rw [hn', ← hθq]; ring
    have e2 : (r:ℝ) * α + ((n / q : ℕ):ℝ) * θ - (f n : ℝ) = (n:ℝ) * α - round ((n:ℝ) * α) := by
      simp only [hf, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      rw [e1]; ring
    rw [e2]
    exact (hH n hnH).2
  have hfib : ∀ m ∈ Hr.image f, (Hr.filter (fun x => f x = m)).card ≤ ⌊2 * ε / |θ|⌋₊ + 1 := by
    intro m _
    set F := Hr.filter (fun x => f x = m) with hF
    have hinj : Set.InjOn (fun n : ℕ => ((n / q : ℕ) : ℤ)) (F : Set ℕ) := by
      intro x hx y hy hxy
      simp only [hF, coe_filter, hHr, Set.mem_setOf_eq, mem_filter] at hx hy
      have hxy' : ((x / q : ℕ) : ℤ) = ((y / q : ℕ) : ℤ) := hxy
      have h1 : x / q = y / q := Nat.cast_injective hxy'
      have hx' := Nat.mod_add_div x q
      have hy' := Nat.mod_add_div y q
      rw [hx.1.2, h1] at hx'
      rw [hy.1.2] at hy'
      omega
    rw [← card_image_of_injOn hinj]
    apply wi_lh_card_int_le _ (((m:ℝ) - r * α) / θ - ε / |θ|) (2 * ε / |θ|)
    intro s hs'
    rw [mem_image] at hs'
    obtain ⟨n, hn, rfl⟩ := hs'
    have hnF := hn
    rw [hF, mem_filter] at hnF
    have hk := key n hnF.1
    rw [hnF.2] at hk
    set t : ℝ := ((n / q : ℕ):ℝ) with ht
    have hcast : (((n / q : ℕ) : ℤ) : ℝ) = t := Int.cast_natCast _
    rw [hcast]
    have h5 : |t - ((m:ℝ) - r * α) / θ| * |θ| = |(r:ℝ) * α + t * θ - m| := by
      rw [← abs_mul]
      congr 1
      field_simp
      ring
    have h6 : |t - ((m:ℝ) - r * α) / θ| ≤ ε / |θ| := by
      rw [le_div_iff₀ hs]
      rw [h5]; exact hk
    have h7 := abs_le.mp h6
    constructor <;> [linarith [h7.1]; (have : 2 * ε / |θ| = ε / |θ| + ε / |θ| := by ring
                                       linarith [h7.2])]
  have himg : (Hr.image f).card ≤ ⌊2 * ε + 2 * |θ| * ((N:ℝ) / q)⌋₊ + 1 := by
    apply wi_lh_card_int_le _ ((r:ℝ) * α - ε - |θ| * ((N:ℝ)/q))
    intro s hs'
    rw [mem_image] at hs'
    obtain ⟨n, hn, rfl⟩ := hs'
    have hk := key n hn
    have hnH : n ∈ H := (mem_filter.mp hn).1
    have ht : ((n / q : ℕ):ℝ) ≤ (N:ℝ) / q := by
      rw [le_div_iff₀ hqpos]
      have h1 : (n / q) * q ≤ n := Nat.div_mul_le_self n q
      have h2 : ((n / q : ℕ):ℝ) * q ≤ n := by exact_mod_cast h1
      have h3 : (n:ℝ) ≤ N := by exact_mod_cast (hH n hnH).1
      linarith
    have ht0 : (0:ℝ) ≤ ((n / q : ℕ):ℝ) := Nat.cast_nonneg _
    have h8 : |((n / q : ℕ):ℝ) * θ| ≤ |θ| * ((N:ℝ)/q) := by
      rw [abs_mul, abs_of_nonneg ht0, mul_comm]
      exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
    have h9 := abs_le.mp hk
    have h10 := abs_le.mp h8
    constructor <;> nlinarith [h9.1, h9.2, h10.1, h10.2]
  have hmain := card_le_mul_card_image Hr (⌊2 * ε / |θ|⌋₊ + 1) hfib
  have hA : (0:ℝ) ≤ 2 * ε / |θ| := by positivity
  have hL : (0:ℝ) ≤ 2 * ε + 2 * |θ| * ((N:ℝ) / q) := by positivity
  have c1 : ((⌊2 * ε / |θ|⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * ε / |θ| + 1 := by
    push_cast; linarith [Nat.floor_le hA]
  have c2 : (((Hr.image f).card : ℕ) : ℝ) ≤ 2 * ε + 2 * |θ| * ((N:ℝ) / q) + 1 := by
    have : (((Hr.image f).card : ℕ) : ℝ) ≤ ((⌊2 * ε + 2 * |θ| * ((N:ℝ) / q)⌋₊ + 1 : ℕ) : ℝ) := by
      exact_mod_cast himg
    push_cast at this
    linarith [Nat.floor_le hL]
  calc ((Hr.card : ℕ) : ℝ) ≤ (((⌊2 * ε / |θ|⌋₊ + 1) * (Hr.image f).card : ℕ) : ℝ) := by
        exact_mod_cast hmain
    _ = ((⌊2 * ε / |θ|⌋₊ + 1 : ℕ) : ℝ) * (((Hr.image f).card : ℕ) : ℝ) := by push_cast; ring
    _ ≤ (2 * ε / |θ| + 1) * (2 * ε + 2 * |θ| * ((N:ℝ) / q) + 1) := by
        apply mul_le_mul c1 c2 (Nat.cast_nonneg _) (by linarith)

lemma wi_lh_close_pair (H : Finset ℕ) (N : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hHN : ∀ n ∈ H, n ≤ N) (hN : 64 / δ ^ 2 ≤ N) (hcard : δ * N ≤ H.card) :
    ∃ n1 ∈ H, ∃ n2 ∈ H, n1 < n2 ∧ (((n2 - n1 : ℕ)) : ℝ) ≤ 2 / δ := by
  have hN2 : 64 ≤ (N:ℝ) * δ ^ 2 := (div_le_iff₀ (by positivity)).mp hN
  have h2δ : 2 ≤ 2 / δ := by
    rw [le_div_iff₀ hδ0]; linarith
  set b := ⌈2 / δ⌉₊ with hb
  have hb1 : 2 / δ ≤ (b:ℝ) := Nat.le_ceil _
  have hb2 : (b:ℝ) < 2 / δ + 1 := Nat.ceil_lt_add_one (by linarith)
  have hbpos : 0 < b := by
    have : (0:ℝ) < b := by linarith
    exact_mod_cast this
  have hbR : (0:ℝ) < b := by exact_mod_cast hbpos
  have hNb : ((N / b : ℕ) : ℝ) ≤ δ * N / 2 := by
    calc ((N / b : ℕ) : ℝ) ≤ (N:ℝ) / b := Nat.cast_div_le
      _ ≤ (N:ℝ) / (2 / δ) := by
          apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hb1
      _ = δ * N / 2 := by field_simp
  have hδN : 2 < δ * N := by
    have : 64 ≤ (δ * N) * δ := by nlinarith
    nlinarith
  have hlt : (range (N / b + 1)).card < H.card := by
    rw [card_range]
    have : ((N / b + 1 : ℕ) : ℝ) < (H.card : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  obtain ⟨x, hx, y, hy, hxy, hfxy⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hlt
    (f := fun n => n / b) (by
      intro n hn
      show n / b ∈ range (N / b + 1)
      rw [mem_range]
      have := Nat.div_le_div_right (c := b) (hHN n hn)
      omega)
  have key : ∀ x ∈ H, ∀ y ∈ H, x < y → x / b = y / b → (((y - x : ℕ)) : ℝ) ≤ 2 / δ := by
    intro x _ y _ hlt' hxy'
    have hx' := Nat.mod_add_div x b
    have hy' := Nat.mod_add_div y b
    have hxm := Nat.mod_lt x hbpos
    have hym := Nat.mod_lt y hbpos
    rw [← hxy'] at hy'
    have hdiff : y - x < b := by
      generalize b * (x / b) = c at hx' hy'
      omega
    have : ((y - x : ℕ) : ℝ) + 1 ≤ b := by exact_mod_cast hdiff
    linarith
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨x, hx, y, hy, h, key x hx y hy h hfxy⟩
  · exact ⟨y, hy, x, hx, h, key y hy x hx h hfxy.symm⟩

lemma wi_linear_hits (α δ ε : ℝ) (N : ℕ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 ≤ ε)
    (hε : ε ≤ δ / 32) (hN : 64 / δ ^ 2 ≤ N)
    (hcount : δ * N ≤ (((Finset.Icc 1 N).filter (fun n : ℕ => dist1 (n * α) ≤ ε)).card : ℝ)) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ 2 / δ ∧ dist1 (q * α) ≤ 64 * ε / (δ ^ 2 * N) := by
  set H := (Finset.Icc 1 N).filter (fun n : ℕ => dist1 (n * α) ≤ ε) with hHdef
  have hmem : ∀ n ∈ H, 1 ≤ n ∧ n ≤ N ∧ |(n:ℝ) * α - round ((n:ℝ) * α)| ≤ ε := by
    intro n hn
    rw [hHdef, mem_filter, mem_Icc] at hn
    exact ⟨hn.1.1, hn.1.2, hn.2⟩
  have hN2 : 64 ≤ (N:ℝ) * δ ^ 2 := (div_le_iff₀ (by positivity)).mp hN
  have hNpos : (0:ℝ) < N := by
    by_contra h
    push Not at h
    nlinarith [sq_nonneg δ]
  obtain ⟨n1, hn1, n2, hn2, h12, hq2⟩ :=
    wi_lh_close_pair H N δ hδ0 hδ1 (fun n hn => (hmem n hn).2.1) hN hcount
  set q := n2 - n1 with hqdef
  have hq1 : 1 ≤ q := by omega
  refine ⟨q, hq1, hq2, ?_⟩
  by_contra hlt
  push Not at hlt
  set k : ℤ := round ((q:ℝ) * α) with hk
  set θ : ℝ := (q:ℝ) * α - k with hθdef
  have hθq : (q:ℝ) * α = k + θ := by rw [hθdef]; ring
  have hdist : dist1 ((q:ℝ) * α) = |θ| := rfl
  rw [hdist] at hlt
  -- |θ| ≤ 2ε
  have hθ2 : |θ| ≤ 2 * ε := by
    have h1 := (hmem n1 hn1).2.2
    have h2 := (hmem n2 hn2).2.2
    have hqc : (q:ℝ) = (n2:ℝ) - n1 := by
      rw [hqdef, Nat.cast_sub h12.le]
    have hr := round_le ((q:ℝ) * α) (round ((n2:ℝ) * α) - round ((n1:ℝ) * α))
    have e : (q:ℝ) * α - ((round ((n2:ℝ) * α) - round ((n1:ℝ) * α) : ℤ) : ℝ)
        = ((n2:ℝ) * α - round ((n2:ℝ) * α)) - ((n1:ℝ) * α - round ((n1:ℝ) * α)) := by
      rw [hqc]; push_cast; ring
    rw [e] at hr
    have := abs_sub ((n2:ℝ) * α - round ((n2:ℝ) * α)) ((n1:ℝ) * α - round ((n1:ℝ) * α))
    have h3 : |θ| ≤ |(q:ℝ) * α - round ((q:ℝ) * α)| := le_refl _
    linarith
  have hBnn : 0 ≤ 64 * ε / (δ ^ 2 * N) := by positivity
  have hs : 0 < |θ| := lt_of_le_of_lt hBnn hlt
  have hθ : θ ≠ 0 := abs_pos.mp hs
  set s := |θ| with hsdef
  -- sum over classes
  have hmaps : ∀ n ∈ H, n % q ∈ range q := by
    intro n _; rw [mem_range]; exact Nat.mod_lt _ (by omega)
  have hsum := card_eq_sum_card_fiberwise hmaps
  have hqpos : (0:ℝ) < q := by exact_mod_cast hq1
  have hcls : ∀ r ∈ range q, (((H.filter (fun n => n % q = r)).card : ℕ) : ℝ) ≤
      (2 * ε / s + 1) * (2 * ε + 2 * s * ((N:ℝ) / q) + 1) := by
    intro r _
    exact wi_lh_class_bound α θ ε k q N r hq1 hθ hε0 hθq H
      (fun n hn => ⟨(hmem n hn).2.1, (hmem n hn).2.2⟩)
  have htot : ((H.card : ℕ) : ℝ) ≤ q * ((2 * ε / s + 1) * (2 * ε + 2 * s * ((N:ℝ) / q) + 1)) := by
    rw [hsum]
    push_cast
    calc ∑ r ∈ range q, (((H.filter (fun n => n % q = r)).card : ℕ) : ℝ)
        ≤ ∑ r ∈ range q, (2 * ε / s + 1) * (2 * ε + 2 * s * ((N:ℝ) / q) + 1) :=
          sum_le_sum hcls
      _ = _ := by simp
  -- arithmetic
  set A := 2 * ε / s with hA
  have hAs : A * s = 2 * ε := by rw [hA]; field_simp
  have hA0 : 0 ≤ A := by positivity
  have hB : 64 * ε < s * (δ ^ 2 * N) := by
    have := (div_lt_iff₀ (by positivity : (0:ℝ) < δ ^ 2 * N)).mp hlt
    exact this
  have hAle : A ≤ δ ^ 2 * N / 32 := by
    rw [hA, div_le_iff₀ hs]; nlinarith
  have hqN : (q:ℝ) * ((N:ℝ) / q) = N := by field_simp
  have hexp : (q:ℝ) * ((A + 1) * (2 * ε + 2 * s * ((N:ℝ) / q) + 1))
      = (A + 1) * q * (2 * ε + 1) + 2 * (A + 1) * s * ((q:ℝ) * ((N:ℝ) / q)) := by ring
  rw [hqN] at hexp
  have hAs2 : 2 * (A + 1) * s * N = 2 * N * (2 * ε + s) := by
    have : 2 * (A + 1) * s * N = 2 * N * (A * s + s) := by ring
    rw [this, hAs]
  have h2δ : 2 / δ ≤ δ * N / 32 := by
    rw [div_le_iff₀ hδ0]; nlinarith
  have hqle : (q:ℝ) * δ ≤ 2 := by
    have := (le_div_iff₀ hδ0).mp hq2
    exact this
  have hqA : (q:ℝ) * (A + 1) ≤ 3 * δ * N / 32 := by
    have h1 : (q:ℝ) * (A + 1) ≤ q * (δ ^ 2 * N / 32 + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hqpos.le
    have h2 : (q:ℝ) * (δ ^ 2 * N / 32 + 1) ≤ (2 / δ) * (δ ^ 2 * N / 32 + 1) :=
      mul_le_mul_of_nonneg_right hq2 (by positivity)
    have h3 : (2 / δ) * (δ ^ 2 * N / 32 + 1) = δ * N / 16 + 2 / δ := by
      field_simp; ring
    linarith
  have hterm1 : (A + 1) * q * (2 * ε + 1) ≤ (3 * δ * N / 32) * (17 / 16) := by
    have : (A + 1) * q = q * (A + 1) := by ring
    rw [this]
    apply mul_le_mul hqA (by linarith) (by linarith) (by positivity)
  have hNδ : 0 < δ * N := by positivity
  have hterm2 : 2 * N * (2 * ε + s) ≤ δ * N / 4 := by
    have : 2 * N * (2 * ε + s) ≤ 2 * N * (4 * ε) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have : (H.card : ℝ) < δ * N := by
    calc (H.card : ℝ) ≤ _ := htot
      _ = _ := hexp
      _ ≤ (3 * δ * N / 32) * (17 / 16) + δ * N / 4 := by linarith
      _ < δ * N := by linarith
  linarith

/-! ### the induction -/

/-- Internal form of the inverse estimate at degree `h`, natural exponent. -/
def WIP (h : ℕ) : Prop :=
  ∃ C : ℝ, ∃ K : ℕ, 1 ≤ C ∧ ∀ (N : ℕ) (T : ℝ) (p : ℝ[X]), p.natDegree ≤ h → 2 ≤ T →
    C * T ^ K ≤ N → (N : ℝ) / T ≤ ‖∑ t ∈ Finset.range N, Spec.e (p.eval (t : ℝ))‖ →
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ C * T ^ K ∧ dist1 (q * p.coeff h) ≤ C * T ^ K / (N : ℝ) ^ h

lemma wip_one : WIP 1 := by
  refine ⟨1, 1, le_refl _, ?_⟩
  intro N T p hp hT hN hS
  have hNpos : (0 : ℝ) < N := by linarith
  refine ⟨1, le_refl _, by simp; linarith, ?_⟩
  have heval : ∀ t : ℝ, p.eval t = p.coeff 0 + p.coeff 1 * t := by
    intro t; rw [eval_eq_sum_range' (n := 2) (by omega)]; simp [Finset.sum_range_succ]
  have hsum : ‖∑ t ∈ range N, Spec.e (p.eval (t : ℝ))‖
      = ‖∑ n ∈ Ico 0 (0 + N), Spec.e (p.coeff 1 * n)‖ := by
    simp_rw [heval, wi_e_add, ← Finset.mul_sum, norm_mul, norm_e_eq_one, one_mul, zero_add,
      Finset.range_eq_Ico]
  simp only [Nat.cast_one, one_mul, pow_one]
  by_cases hz : ∃ z : ℤ, p.coeff 1 = z
  · obtain ⟨z, hz⟩ := hz
    have : dist1 (p.coeff 1) = 0 := by unfold dist1; rw [hz, round_intCast]; simp
    rw [this]; positivity
  · push_neg at hz
    have hd : 0 < dist1 (p.coeff 1) := abs_pos.mpr (sub_ne_zero.mpr (hz _))
    have hb := norm_sum_e_le_inv (p.coeff 1) hz 0 N
    rw [← hsum] at hb
    have h2 := hS.trans hb
    rw [div_le_div_iff₀ (by linarith) (by positivity)] at h2
    rw [le_div_iff₀ hNpos]
    nlinarith

lemma wi_mul_le {a b A B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : a ≤ A) (hB : b ≤ B) :
    a * b ≤ A * B := mul_le_mul hA hB hb (ha.trans hA)

set_option maxHeartbeats 1000000 in
lemma wip_succ (d : ℕ) (hd : 1 ≤ d) (IH : WIP d) : WIP (d + 1) := by
  obtain ⟨C1, K1, hC1, hIH⟩ := IH
  have h8K : (1 : ℝ) ≤ 8 ^ K1 := one_le_pow₀ (by norm_num)
  have h8d : (1 : ℝ) ≤ 8 ^ d := one_le_pow₀ (by norm_num)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  set B : ℝ := 2 ^ 14 * C1 * 8 ^ K1 * 8 ^ d * ((d : ℝ) + 1) with hB
  set m : ℕ := 2 * K1 + 2 * d + 4 with hm
  have hB1 : 1 ≤ B := by
    have : (1 : ℝ) ≤ 2 ^ 14 := by norm_num
    have := one_le_mul_of_one_le_of_one_le this hC1
    have := one_le_mul_of_one_le_of_one_le this h8K
    have := one_le_mul_of_one_le_of_one_le this h8d
    exact one_le_mul_of_one_le_of_one_le this hd1
  refine ⟨B ^ 6, 6 * m, one_le_pow₀ hB1, ?_⟩
  intro N T p hp hT hN hS
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  set W : ℝ := B * T ^ m with hW
  have hCT : B ^ 6 * T ^ (6 * m) = W ^ 6 := by rw [hW, pow_mul]; ring
  rw [hCT] at hN ⊢
  have hTm1 : 1 ≤ T ^ m := one_le_pow₀ hT1
  have hW1 : 1 ≤ W := one_le_mul_of_one_le_of_one_le hB1 hTm1
  have hW0 : 0 < W := by linarith
  have hBW : B ≤ W := le_mul_of_one_le_right (by linarith) hTm1
  have hTW : ∀ j ≤ m, T ^ j ≤ W := by
    intro j hj
    calc T ^ j ≤ T ^ m := pow_le_pow_right₀ hT1 hj
      _ ≤ W := le_mul_of_one_le_left (by positivity) hB1
  -- the pieces
  have hWc : (2 : ℝ) ^ 14 ≤ W := by
    refine le_trans ?_ hBW
    have : B = 2 ^ 14 * (C1 * 8 ^ K1 * 8 ^ d * ((d : ℝ) + 1)) := by rw [hB]; ring
    rw [this]
    apply le_mul_of_one_le_right (by norm_num)
    have := one_le_mul_of_one_le_of_one_le hC1 h8K
    have := one_le_mul_of_one_le_of_one_le this h8d
    exact one_le_mul_of_one_le_of_one_le this hd1
  have hWT4 : T ^ 4 ≤ W := hTW 4 (by omega)
  have hW8 : 8 * T ^ 2 ≤ W := by
    have h1 : (8 : ℝ) ≤ B := by
      have : B = 8 * (2 ^ 11 * C1 * 8 ^ K1 * 8 ^ d * ((d : ℝ) + 1)) := by rw [hB]; ring
      rw [this]
      apply le_mul_of_one_le_right (by norm_num)
      have : (1 : ℝ) ≤ 2 ^ 11 := by norm_num
      have := one_le_mul_of_one_le_of_one_le this hC1
      have := one_le_mul_of_one_le_of_one_le this h8K
      have := one_le_mul_of_one_le_of_one_le this h8d
      exact one_le_mul_of_one_le_of_one_le this hd1
    have h2 : T ^ 2 ≤ T ^ m := pow_le_pow_right₀ hT1 (by omega)
    calc 8 * T ^ 2 ≤ B * T ^ m := mul_le_mul h1 h2 (by positivity) (by linarith)
      _ = W := rfl
  set Q : ℝ := C1 * (8 * T ^ 2) ^ K1 with hQ
  have hWQ : Q ≤ W := by
    have h1 : C1 * 8 ^ K1 ≤ B := by
      have : B = C1 * 8 ^ K1 * (2 ^ 14 * 8 ^ d * ((d : ℝ) + 1)) := by rw [hB]; ring
      rw [this]
      apply le_mul_of_one_le_right (by positivity)
      have : (1 : ℝ) ≤ 2 ^ 14 := by norm_num
      have := one_le_mul_of_one_le_of_one_le this h8d
      exact one_le_mul_of_one_le_of_one_le this hd1
    have h2 : T ^ (2 * K1) ≤ T ^ m := pow_le_pow_right₀ hT1 (by omega)
    calc Q = (C1 * 8 ^ K1) * T ^ (2 * K1) := by rw [hQ, mul_pow, ← pow_mul]; ring
      _ ≤ B * T ^ m := mul_le_mul h1 h2 (by positivity) (by linarith)
      _ = W := rfl
  have hWd : (8 * T ^ 2) ^ d ≤ W := by
    have h1 : (8 : ℝ) ^ d ≤ B := by
      have : B = 8 ^ d * (2 ^ 14 * C1 * 8 ^ K1 * ((d : ℝ) + 1)) := by rw [hB]; ring
      rw [this]
      apply le_mul_of_one_le_right (by positivity)
      have : (1 : ℝ) ≤ 2 ^ 14 := by norm_num
      have := one_le_mul_of_one_le_of_one_le this hC1
      have := one_le_mul_of_one_le_of_one_le this h8K
      exact one_le_mul_of_one_le_of_one_le this hd1
    have h2 : T ^ (2 * d) ≤ T ^ m := pow_le_pow_right₀ hT1 (by omega)
    calc (8 * T ^ 2) ^ d = 8 ^ d * T ^ (2 * d) := by rw [mul_pow, ← pow_mul]
      _ ≤ B * T ^ m := mul_le_mul h1 h2 (by positivity) (by linarith)
      _ = W := rfl
  have hWd1 : (d : ℝ) + 1 ≤ W := by
    refine le_trans ?_ hBW
    have : B = ((d : ℝ) + 1) * (2 ^ 14 * C1 * 8 ^ K1 * 8 ^ d) := by rw [hB]; ring
    rw [this]
    apply le_mul_of_one_le_right (by positivity)
    have : (1 : ℝ) ≤ 2 ^ 14 := by norm_num
    have := one_le_mul_of_one_le_of_one_le this hC1
    have := one_le_mul_of_one_le_of_one_le this h8K
    exact one_le_mul_of_one_le_of_one_le this h8d
  have hQ1 : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hC1 (one_le_pow₀ (by nlinarith))
  have hQ0 : 0 < Q := by linarith
  have hWN : ∀ j ≤ 6, W ^ j ≤ (N : ℝ) := fun j hj => (pow_le_pow_right₀ hW1 hj).trans hN
  clear_value W
  have hN1 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hW1) hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hN1nat : 1 ≤ N := by exact_mod_cast hN1
  have hQ8N : Q * (8 * T ^ 2) ≤ N := by
    calc Q * (8 * T ^ 2) ≤ W * W := mul_le_mul hWQ hW8 (by positivity) (by linarith)
      _ = W ^ 2 := by ring
      _ ≤ N := hWN 2 (by omega)
  -- van der Corput
  set R : ℤ → ℂ := fun k =>
    ∑ n ∈ Ico (-(N : ℤ)) ((N : ℤ) + N), wiA N p (n + k) * (starRingEnd ℂ) (wiA N p n) with hR
  have hvdc : ‖∑ t ∈ range N, Spec.e (p.eval (t : ℝ))‖ ^ 2 ≤ 2 * ∑ k ∈ Ioo (-(N : ℤ)) N, ‖R k‖ :=
    wi_vdc N hN1nat p
  choose M hMN q hqdeg hqcoeff hRq' using fun k => wi_R_repr N p d hp k
  have hRq : ∀ k, R k = ∑ t ∈ range (M k), Spec.e ((q k).eval (t : ℝ)) := fun k => hRq' k
  have hRle : ∀ k, ‖R k‖ ≤ M k := by
    intro k
    rw [hRq k]
    refine (norm_sum_le _ _).trans ?_
    simp [norm_e_eq_one]
  set G := (Ioo (-(N : ℤ)) N).filter (fun k => (N : ℝ) / (8 * T ^ 2) ≤ ‖R k‖) with hG
  have hGcard : (N : ℝ) / (4 * T ^ 2) ≤ G.card := by
    have hS2 : ((N : ℝ) / T) ^ 2 ≤ ‖∑ t ∈ range N, Spec.e (p.eval (t : ℝ))‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hS 2
    have hsplit := Finset.sum_filter_add_sum_filter_not (Ioo (-(N : ℤ)) N)
      (fun k => (N : ℝ) / (8 * T ^ 2) ≤ ‖R k‖) (fun k => ‖R k‖)
    have h1 : ∑ k ∈ G, ‖R k‖ ≤ G.card * (N : ℝ) := by
      have := Finset.sum_le_card_nsmul G (fun k => ‖R k‖) (N : ℝ)
        (fun k _ => (hRle k).trans (by exact_mod_cast hMN k))
      simpa [nsmul_eq_mul] using this
    have hIoo : ((Ioo (-(N : ℤ)) N).card : ℝ) ≤ 2 * N := by
      rw [Int.card_Ioo]
      have : ((N : ℤ) - -(N : ℤ) - 1).toNat ≤ 2 * N := by omega
      exact_mod_cast this
    have h2 : ∑ k ∈ (Ioo (-(N : ℤ)) N).filter (fun k => ¬ ((N : ℝ) / (8 * T ^ 2) ≤ ‖R k‖)), ‖R k‖
        ≤ 2 * N * ((N : ℝ) / (8 * T ^ 2)) := by
      have := Finset.sum_le_card_nsmul
        ((Ioo (-(N : ℤ)) N).filter (fun k => ¬ ((N : ℝ) / (8 * T ^ 2) ≤ ‖R k‖)))
        (fun k => ‖R k‖) ((N : ℝ) / (8 * T ^ 2))
        (fun k hk => le_of_lt (not_le.mp (mem_filter.mp hk).2))
      rw [nsmul_eq_mul] at this
      refine this.trans ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (Nat.cast_le.mpr (card_filter_le _ _)).trans hIoo
    have hsum : (N : ℝ) ^ 2 / T ^ 2 ≤ 2 * ∑ k ∈ Ioo (-(N : ℤ)) N, ‖R k‖ := by
      calc (N : ℝ) ^ 2 / T ^ 2 = ((N : ℝ) / T) ^ 2 := by ring
        _ ≤ _ := hS2.trans hvdc
    rw [← hsplit] at hsum
    have e1 : 2 * N * ((N : ℝ) / (8 * T ^ 2)) = (N : ℝ) ^ 2 / T ^ 2 / 4 := by
      field_simp; ring
    have h3 : (N : ℝ) ^ 2 / T ^ 2 / 4 ≤ G.card * N := by linarith
    have h4 : (N : ℝ) * ((N : ℝ) / (4 * T ^ 2)) ≤ N * G.card := by
      have : (N : ℝ) * ((N : ℝ) / (4 * T ^ 2)) = (N : ℝ) ^ 2 / T ^ 2 / 4 := by
        field_simp
      rw [this]; linarith
    exact le_of_mul_le_mul_left h4 hNpos
  -- apply the induction hypothesis on good shifts
  set ε : ℝ := Q * (8 * T ^ 2) ^ d / (N : ℝ) ^ d with hε
  have hstep : ∀ k : ℤ, ∃ r : ℕ, k ∈ G →
      (1 ≤ r ∧ (r : ℝ) ≤ Q ∧ dist1 (r * (q k).coeff d) ≤ ε) := by
    intro k
    by_cases hk : k ∈ G
    · have hkR : (N : ℝ) / (8 * T ^ 2) ≤ ‖R k‖ := (mem_filter.mp hk).2
      have hMk : (N : ℝ) / (8 * T ^ 2) ≤ M k := hkR.trans (hRle k)
      have hMpos : 0 < (M k : ℝ) := lt_of_lt_of_le (by positivity) hMk
      have hcond1 : C1 * (8 * T ^ 2) ^ K1 ≤ (M k : ℝ) := by
        calc C1 * (8 * T ^ 2) ^ K1 = Q := rfl
          _ ≤ N / (8 * T ^ 2) := by rw [le_div_iff₀ (by positivity)]; exact hQ8N
          _ ≤ M k := hMk
      have hcond2 : (M k : ℝ) / (8 * T ^ 2) ≤
          ‖∑ t ∈ Finset.range (M k), Spec.e ((q k).eval (t : ℝ))‖ := by
        rw [← hRq k]
        refine le_trans ?_ hkR
        gcongr
        exact_mod_cast hMN k
      obtain ⟨r, hr1, hrQ, hrd⟩ :=
        hIH (M k) (8 * T ^ 2) (q k) (hqdeg k) (by nlinarith) hcond1 hcond2
      refine ⟨r, fun _ => ⟨hr1, hrQ, hrd.trans ?_⟩⟩
      have hNM : (N : ℝ) ≤ 8 * T ^ 2 * M k := by
        rw [div_le_iff₀ (by positivity)] at hMk; linarith
      rw [hε, div_le_div_iff₀ (by positivity) (by positivity)]
      calc C1 * (8 * T ^ 2) ^ K1 * (N : ℝ) ^ d
          ≤ C1 * (8 * T ^ 2) ^ K1 * (8 * T ^ 2 * M k) ^ d := by gcongr
        _ = Q * (8 * T ^ 2) ^ d * (M k : ℝ) ^ d := by rw [hQ, mul_pow]; ring
    · exact ⟨0, fun h => absurd h hk⟩
  choose r hr using hstep
  -- pigeonhole the multiplier
  set Qn : ℕ := ⌊Q⌋₊ with hQn
  have hQn1 : 1 ≤ Qn := Nat.le_floor (by simpa using hQ1)
  have hQnQ : (Qn : ℝ) ≤ Q := Nat.floor_le (by linarith)
  have hQnpos : (0 : ℝ) < Qn := by exact_mod_cast hQn1
  have hmaps : ∀ k ∈ G, r k ∈ Icc 1 Qn := by
    intro k hk
    obtain ⟨h1, h2, _⟩ := hr k hk
    simp only [mem_Icc]
    exact ⟨h1, Nat.le_floor h2⟩
  obtain ⟨q0, hq0, hfib⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps
    ⟨1, by simp [hQn1]⟩ (b := (G.card : ℝ) / Qn) (by
      rw [Nat.card_Icc, nsmul_eq_mul]
      have : Qn + 1 - 1 = Qn := by omega
      rw [this]
      field_simp
      rfl)
  set F := G.filter (fun k => r k = q0) with hF
  have hFcard : (N : ℝ) / (4 * T ^ 2 * Q) ≤ F.card := by
    calc (N : ℝ) / (4 * T ^ 2 * Q) = (N / (4 * T ^ 2)) / Q := by field_simp
      _ ≤ G.card / Q := by gcongr
      _ ≤ G.card / Qn := by gcongr
      _ ≤ F.card := hfib
  have hq01 : 1 ≤ q0 := (mem_Icc.mp hq0).1
  have hq0Q : (q0 : ℝ) ≤ Q := le_trans (by exact_mod_cast (mem_Icc.mp hq0).2) hQnQ
  -- linear hits
  set α : ℝ := q0 * (((d : ℝ) + 1) * p.coeff (d + 1)) with hα
  have hkF : ∀ k ∈ F, k ∈ Ioo (-(N : ℤ)) N ∧ dist1 (k * α) ≤ ε := by
    intro k hk
    have hk' := mem_filter.mp hk
    have hkG := hk'.1
    refine ⟨(mem_filter.mp hkG).1, ?_⟩
    have := (hr k hkG).2.2
    rw [hk'.2, hqcoeff k] at this
    have e : (k : ℝ) * α = (q0 : ℝ) * ((d + 1) * k * p.coeff (d + 1)) := by rw [hα]; ring
    rw [e]; exact this
  set Hs := (Finset.Icc 1 N).filter (fun n : ℕ => dist1 (n * α) ≤ ε) with hHs
  have hFH : F.card ≤ 1 + 2 * Hs.card := by
    have hsub : F ⊆ insert 0 (F.filter (fun k => 0 < k) ∪ F.filter (fun k => k < 0)) := by
      intro k hk
      rcases lt_trichotomy k 0 with h | h | h
      · apply mem_insert_of_mem; apply mem_union_right; exact mem_filter.mpr ⟨hk, h⟩
      · rw [h]; exact mem_insert_self _ _
      · apply mem_insert_of_mem; apply mem_union_left; exact mem_filter.mpr ⟨hk, h⟩
    have hpos : (F.filter (fun k => 0 < k)).card ≤ Hs.card := by
      apply card_le_card_of_injOn (fun k => k.toNat)
      · intro k hk
        have hk' := mem_filter.mp hk
        obtain ⟨hI, hdk⟩ := hkF k hk'.1
        have hI' := mem_Ioo.mp hI
        have h0 := hk'.2
        show k.toNat ∈ Hs
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        have e : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
          have : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg h0.le
          exact_mod_cast this
        rw [e]; exact hdk
      · intro a ha b hb hab
        have ha' := (mem_filter.mp (mem_coe.mp ha)).2
        have hb' := (mem_filter.mp (mem_coe.mp hb)).2
        simp only at hab
        omega
    have hneg : (F.filter (fun k => k < 0)).card ≤ Hs.card := by
      apply card_le_card_of_injOn (fun k => (-k).toNat)
      · intro k hk
        have hk' := mem_filter.mp hk
        obtain ⟨hI, hdk⟩ := hkF k hk'.1
        have hI' := mem_Ioo.mp hI
        have h0 := hk'.2
        show (-k).toNat ∈ Hs
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        have e : (((-k).toNat : ℕ) : ℝ) = -(k : ℝ) := by
          have : (((-k).toNat : ℕ) : ℤ) = -k := Int.toNat_of_nonneg (by omega)
          have : ((((-k).toNat : ℕ) : ℤ) : ℝ) = ((-k : ℤ) : ℝ) := by rw [this]
          push_cast at this; exact this
        rw [e, neg_mul, wi_dist1_neg]; exact hdk
      · intro a ha b hb hab
        have ha' := (mem_filter.mp (mem_coe.mp ha)).2
        have hb' := (mem_filter.mp (mem_coe.mp hb)).2
        simp only at hab
        omega
    calc F.card ≤ (insert 0 (F.filter (fun k => 0 < k) ∪ F.filter (fun k => k < 0))).card :=
          card_le_card hsub
      _ ≤ (F.filter (fun k => 0 < k) ∪ F.filter (fun k => k < 0)).card + 1 := card_insert_le _ _
      _ ≤ (F.filter (fun k => 0 < k)).card + (F.filter (fun k => k < 0)).card + 1 := by
          gcongr; exact card_union_le _ _
      _ ≤ 1 + 2 * Hs.card := by omega
  set δ : ℝ := 1 / (16 * T ^ 2 * Q) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ T ^ 2 := one_le_pow₀ hT1
    nlinarith
  have hε0 : 0 ≤ ε := by positivity
  have hεδ : ε ≤ δ / 32 := by
    have e : δ / 32 = 1 / (512 * T ^ 2 * Q) := by rw [hδ]; field_simp; ring
    rw [e, hε, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc Q * (8 * T ^ 2) ^ d * (512 * T ^ 2 * Q) = 64 * (8 * T ^ 2) * Q * Q * (8 * T ^ 2) ^ d := by
          ring
      _ ≤ W * W * W * W * W := by
          have h64 : (64 : ℝ) ≤ W := by linarith
          refine wi_mul_le (by positivity) (by positivity) ?_ hWd
          refine wi_mul_le (by positivity) (by positivity) ?_ hWQ
          refine wi_mul_le (by positivity) (by positivity) ?_ hWQ
          exact wi_mul_le (by positivity) (by positivity) h64 hW8
      _ ≤ W ^ 6 := by
          have : W ^ 5 ≤ W ^ 6 := pow_le_pow_right₀ hW1 (by omega)
          calc W * W * W * W * W = W ^ 5 := by ring
            _ ≤ W ^ 6 := this
      _ ≤ N := hN
      _ ≤ (N : ℝ) ^ d := le_self_pow₀ hN1 (by omega)
  have hNδ : 64 / δ ^ 2 ≤ N := by
    have e : 64 / δ ^ 2 = 16384 * T ^ 4 * Q ^ 2 := by rw [hδ]; field_simp; ring
    rw [e]
    calc 16384 * T ^ 4 * Q ^ 2 ≤ W * W * W ^ 2 := by
          have h1 : (16384 : ℝ) ≤ W := by linarith
          refine wi_mul_le (by positivity) (by positivity) ?_
            (pow_le_pow_left₀ (by positivity) hWQ 2)
          exact wi_mul_le (by positivity) (by positivity) h1 hWT4
      _ = W ^ 4 := by ring
      _ ≤ N := hWN 4 (by omega)
  have hF2 : (2 : ℝ) ≤ F.card := by
    refine le_trans ?_ hFcard
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hcount : δ * N ≤ (Hs.card : ℝ) := by
    have hFH' : (F.card : ℝ) ≤ 1 + 2 * Hs.card := by exact_mod_cast hFH
    have e : δ * N = (N : ℝ) / (4 * T ^ 2 * Q) / 4 := by rw [hδ]; field_simp; ring
    rw [e]
    linarith
  obtain ⟨q', hq'1, hq'δ, hq'd⟩ := wi_linear_hits α δ ε N hδ0 hδ1 hε0 hεδ hNδ hcount
  -- conclusion
  refine ⟨q' * q0 * (d + 1), ?_, ?_, ?_⟩
  · have := Nat.mul_le_mul (Nat.mul_le_mul hq'1 hq01) (by omega : 1 ≤ d + 1)
    simpa using this
  · have e2 : 2 / δ = 4 * (8 * T ^ 2) * Q := by rw [hδ]; field_simp; ring
    rw [e2] at hq'δ
    push_cast
    calc (q' : ℝ) * q0 * ((d : ℝ) + 1) ≤ (4 * (8 * T ^ 2) * Q) * Q * ((d : ℝ) + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact wi_mul_le (by positivity) (by positivity) hq'δ hq0Q
      _ ≤ (W * W * W) * W * W := by
          have h4 : (4 : ℝ) ≤ W := by linarith
          refine wi_mul_le (by positivity) (by positivity) ?_ hWd1
          refine wi_mul_le (by positivity) (by positivity) ?_ hWQ
          refine wi_mul_le (by positivity) (by positivity) ?_ hWQ
          exact wi_mul_le (by positivity) (by positivity) h4 hW8
      _ ≤ W ^ 6 := by
          calc W * W * W * W * W = W ^ 5 := by ring
            _ ≤ W ^ 6 := pow_le_pow_right₀ hW1 (by omega)
  · have e3 : ((q' * q0 * (d + 1) : ℕ) : ℝ) * p.coeff (d + 1) = (q' : ℝ) * α := by
      rw [hα]; push_cast; ring
    rw [e3]
    refine hq'd.trans ?_
    have e4 : 64 * ε / (δ ^ 2 * N)
        = 16384 * T ^ 4 * Q ^ 3 * (8 * T ^ 2) ^ d / (N : ℝ) ^ (d + 1) := by
      rw [hε, hδ]; field_simp; ring
    rw [e4]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc 16384 * T ^ 4 * Q ^ 3 * (8 * T ^ 2) ^ d ≤ W * W * W ^ 3 * W := by
          have h1 : (16384 : ℝ) ≤ W := by linarith
          refine wi_mul_le (by positivity) (by positivity) ?_ hWd
          refine wi_mul_le (by positivity) (by positivity) ?_
            (pow_le_pow_left₀ (by positivity) hWQ 3)
          exact wi_mul_le (by positivity) (by positivity) h1 hWT4
      _ = W ^ 6 := by ring

lemma wip_all (h : ℕ) (hh : 1 ≤ h) : WIP h := by
  induction h with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0; exact wip_one
    · exact wip_succ n hn (ih hn)

/-- Weyl inverse estimate for the top coefficient (INT eq. (3), one variable). -/
theorem weyl_inverse (h : ℕ) (hh : 1 ≤ h) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ (N : ℕ) (T : ℝ) (c : ℕ → ℝ), 2 ≤ T → C * T ^ K ≤ N →
      (N : ℝ) / T ≤ ‖∑ t ∈ Finset.range N, Spec.e (∑ i ∈ Finset.range (h + 1), c i * (t : ℝ) ^ i)‖ →
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ C * T ^ K ∧ dist1 (q * c h) ≤ C * T ^ K / (N : ℝ) ^ h := by
  obtain ⟨C0, K0, hC0, hW⟩ := wip_all h hh
  refine ⟨C0, ((K0 + 1 : ℕ) : ℝ), by linarith, by positivity, ?_⟩
  intro N T c hT hN hS
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hK : T ^ ((K0 + 1 : ℕ) : ℝ) = T ^ (K0 + 1) := Real.rpow_natCast T (K0 + 1)
  rw [hK] at hN ⊢
  have hmono : C0 * T ^ K0 ≤ C0 * T ^ (K0 + 1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT1 (by omega)) (by linarith)
  set p : ℝ[X] := ∑ i ∈ range (h + 1), Polynomial.C (c i) * X ^ i with hp
  have hpdeg : p.natDegree ≤ h := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.mp hi; omega)
  have hpe : ∀ t : ℝ, p.eval t = ∑ i ∈ range (h + 1), c i * t ^ i := by
    intro t; simp [hp, eval_finsetSum]
  have hpc : p.coeff h = c h := by
    simp [hp, finsetSum_coeff, coeff_C_mul_X_pow]
  have hS' : (N : ℝ) / T ≤ ‖∑ t ∈ Finset.range N, Spec.e (p.eval (t : ℝ))‖ := by
    simp_rw [hpe]; exact hS
  obtain ⟨q, hq1, hqC, hqd⟩ := hW N T p hpdeg hT (le_trans hmono hN) hS'
  refine ⟨q, hq1, hqC.trans hmono, ?_⟩
  rw [← hpc]
  refine hqd.trans ?_
  gcongr

end H4
