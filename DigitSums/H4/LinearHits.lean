import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs

open Finset

namespace H4

lemma lh_card_int_le (S : Finset ℤ) (a ℓ : ℝ)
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

lemma lh_class_bound (α θ ε : ℝ) (k : ℤ) (q N r : ℕ) (hq : 1 ≤ q) (hθ : θ ≠ 0)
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
    apply lh_card_int_le _ (((m:ℝ) - r * α) / θ - ε / |θ|) (2 * ε / |θ|)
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
    apply lh_card_int_le _ ((r:ℝ) * α - ε - |θ| * ((N:ℝ)/q))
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

lemma lh_close_pair (H : Finset ℕ) (N : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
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

theorem linear_hits (α δ ε : ℝ) (N : ℕ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 ≤ ε)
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
    lh_close_pair H N δ hδ0 hδ1 (fun n hn => (hmem n hn).2.1) hN hcount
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
    exact lh_class_bound α θ ε k q N r hq1 hθ hε0 hθq H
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
end H4
