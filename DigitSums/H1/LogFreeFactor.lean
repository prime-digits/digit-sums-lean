import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.FreeFactor
import DigitSums.H1.DiophantineMean
import DigitSums.H1.P2Subpower

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace LogFreeFactorAux

open FreeFactorAux

lemma log_nat_mono (m n : ℕ) (h : m ≤ n) : Real.log (m : ℝ) ≤ Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using Real.log_natCast_nonneg n
  · exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)

/-- Abel summation with a monotone nonnegative weight. -/
lemma abel (w : ℕ → ℝ) (z : ℕ → ℂ) (hw : Monotone w) (hw0 : ∀ t, 0 ≤ w t)
    (t1 t2 : ℕ) (h12 : t1 ≤ t2) (B : ℝ)
    (hB : ∀ k, t1 ≤ k → k ≤ t2 → ‖∑ t ∈ Finset.Icc k t2, z t‖ ≤ B) :
    ‖∑ t ∈ Finset.Icc t1 t2, (w t : ℂ) * z t‖ ≤ w t2 * B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB t2 h12 le_rfl)
  have key : ∀ m k, k + m = t2 → t1 ≤ k →
      ‖∑ t ∈ Finset.Icc k t2, (w t : ℂ) * z t - (w k : ℂ) * ∑ t ∈ Finset.Icc k t2, z t‖
        ≤ (w t2 - w k) * B := by
    intro m
    induction m with
    | zero =>
      intro k hk _
      simp only [add_zero] at hk
      subst hk
      simp
    | succ m ih =>
      intro k hk ht1
      have h := ih (k + 1) (by omega) (by omega)
      have hkt : k ≤ t2 := by omega
      rw [← Finset.insert_Icc_add_one_left_eq_Icc hkt,
        Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      set A := ∑ t ∈ Finset.Icc (k + 1) t2, (w t : ℂ) * z t
      set Z := ∑ t ∈ Finset.Icc (k + 1) t2, z t
      have hid : (w k : ℂ) * z k + A - (w k : ℂ) * (z k + Z)
          = (A - (w (k + 1) : ℂ) * Z) + (((w (k + 1) - w k : ℝ)) : ℂ) * Z := by
        push_cast; ring
      rw [hid]
      have hmono : w k ≤ w (k + 1) := hw (by omega)
      have hZ : ‖Z‖ ≤ B := hB (k + 1) (by omega) (by omega)
      calc _ ≤ ‖A - (w (k + 1) : ℂ) * Z‖ + ‖(((w (k + 1) - w k : ℝ)) : ℂ) * Z‖ :=
            norm_add_le _ _
        _ ≤ (w t2 - w (k + 1)) * B + (w (k + 1) - w k) * B := by
            gcongr
            rw [norm_mul, Complex.norm_of_nonneg (by linarith)]
            exact mul_le_mul_of_nonneg_left hZ (by linarith)
        _ = (w t2 - w k) * B := by ring
  have h := key (t2 - t1) t1 (by omega) le_rfl
  have hsplit : ∑ t ∈ Finset.Icc t1 t2, (w t : ℂ) * z t
      = (∑ t ∈ Finset.Icc t1 t2, (w t : ℂ) * z t - (w t1 : ℂ) * ∑ t ∈ Finset.Icc t1 t2, z t)
        + (w t1 : ℂ) * ∑ t ∈ Finset.Icc t1 t2, z t := by ring
  rw [hsplit]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ (w t2 - w t1) * B + w t1 * B := by
        gcongr
        rw [norm_mul, Complex.norm_of_nonneg (hw0 _)]
        exact mul_le_mul_of_nonneg_left (hB t1 le_rfl h12) (hw0 _)
    _ = w t2 * B := by ring

/-- The inner sum over `v` for fixed `q, u`, with the weight `log v`. -/
lemma inner_log (V Q x L R : ℝ) (q u a : ℕ) (hQ : 0 < Q) (hQq : Q < q) (hVQ : Q ≤ V)
    (hV1 : 1 ≤ V) (ha : Nat.Coprime a q) :
    ‖∑ v ∈ Spec.dy V, (if L ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R ∧ u * v ≡ a [MOD q]
        then (Real.log v : ℂ) * Spec.e (x * ((u * v : ℕ) : ℝ)) else 0)‖
      ≤ Real.log (2 * V) * ((2 * (V / Q)) * sawMin (V / Q) (((u * q : ℕ) : ℝ) * x)) := by
  classical
  have hJ : 0 < V / Q := div_pos (by linarith) hQ
  have hlog0 : 0 ≤ Real.log (2 * V) := Real.log_nonneg (by linarith)
  have hB : 0 ≤ Real.log (2 * V) * ((2 * (V / Q)) * sawMin (V / Q) (((u * q : ℕ) : ℝ) * x)) :=
    mul_nonneg hlog0 (mul_nonneg (by linarith) (sawMin_nonneg _ _ hJ.le))
  have hq0 : 0 < q := by
    have : (0 : ℝ) < q := lt_trans hQ hQq
    exact_mod_cast this
  rw [← Finset.sum_filter]
  set S := (Spec.dy V).filter (fun v => L ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R ∧
    u * v ≡ a [MOD q]) with hS
  have hmemS : ∀ v, v ∈ S ↔ v ∈ Spec.dy V ∧ (L ≤ ((u * v : ℕ) : ℝ) ∧
      ((u * v : ℕ) : ℝ) ≤ R ∧ u * v ≡ a [MOD q]) := by
    intro v; rw [hS, Finset.mem_filter]
  rcases S.eq_empty_or_nonempty with h | hne
  · rw [h, Finset.sum_empty, norm_zero]; exact hB
  set v0 := S.min' hne with hv0def
  have hv0 : v0 ∈ S := S.min'_mem hne
  obtain ⟨_, _, _, hv0a⟩ := (hmemS v0).1 hv0
  have hcop : Nat.Coprime u q := by
    have h1 : Nat.gcd (u * v0) q = Nat.gcd a q := Nat.ModEq.gcd_eq hv0a
    have h2 : Nat.Coprime (u * v0) q := by
      unfold Nat.Coprime; rw [h1]; exact ha
    exact Nat.Coprime.coprime_dvd_left (dvd_mul_right u v0) h2
  have hmod : ∀ v ∈ S, v % q = v0 % q := by
    intro v hv
    obtain ⟨_, _, _, hva⟩ := (hmemS v).1 hv
    have : u * v ≡ u * v0 [MOD q] := hva.trans hv0a.symm
    exact Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hcop) this
  set r := v0 % q with hr
  have hrq : r < q := Nat.mod_lt _ hq0
  clear_value r
  have hrepr : ∀ v ∈ S, v = r + q * (v / q) := by
    intro v hv; rw [← hmod v hv]; exact (Nat.mod_add_div v q).symm
  have hdivr : ∀ j : ℕ, (r + q * j) / q = j := by
    intro j
    rw [Nat.add_mul_div_left r j hq0, Nat.div_eq_of_lt hrq, zero_add]
  have hmodr : ∀ j : ℕ, (r + q * j) % q = r := by
    intro j
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrq]
  have hinj : Set.InjOn (fun v => v / q) (S : Set ℕ) := by
    intro v hv w hw h
    simp only at h
    rw [hrepr v hv, hrepr w hw, h]
  set F : ℕ → ℂ := fun v => (Real.log v : ℂ) * Spec.e (x * ((u * v : ℕ) : ℝ)) with hF
  have hsum1 : ∑ v ∈ S, F v = ∑ t ∈ S.image (fun v => v / q), F (r + q * t) := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl (fun v hv => by rw [← hrepr v hv])
  set T := S.image (fun v => v / q) with hT
  have hTmem : ∀ t ∈ T, r + q * t ∈ S := by
    intro t ht
    rw [hT, Finset.mem_image] at ht
    obtain ⟨v, hv, rfl⟩ := ht
    rw [← hrepr v hv]; exact hv
  have hconv : ∀ i ∈ T, ∀ k ∈ T, ∀ j, i ≤ j → j ≤ k → j ∈ T := by
    intro i hi k hk j hij hjk
    have hi' := hTmem i hi
    have hk' := hTmem k hk
    obtain ⟨hidy, hiL, _, hia⟩ := (hmemS _).1 hi'
    obtain ⟨hkdy, _, hkR, _⟩ := (hmemS _).1 hk'
    have hle1 : r + q * i ≤ r + q * j := by
      have := Nat.mul_le_mul_left q hij; omega
    have hle2 : r + q * j ≤ r + q * k := by
      have := Nat.mul_le_mul_left q hjk; omega
    have hjS : r + q * j ∈ S := by
      rw [hmemS]
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold Spec.dy at hidy hkdy ⊢
        rw [Finset.mem_filter, Finset.mem_range] at hidy hkdy ⊢
        refine ⟨by omega, ?_⟩
        have : ((r + q * i : ℕ) : ℝ) ≤ ((r + q * j : ℕ) : ℝ) := by exact_mod_cast hle1
        linarith [hidy.2]
      · have : u * (r + q * i) ≤ u * (r + q * j) := Nat.mul_le_mul_left u hle1
        have : ((u * (r + q * i) : ℕ) : ℝ) ≤ ((u * (r + q * j) : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      · have : u * (r + q * j) ≤ u * (r + q * k) := Nat.mul_le_mul_left u hle2
        have : ((u * (r + q * j) : ℕ) : ℝ) ≤ ((u * (r + q * k) : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      · have hm : r + q * j ≡ r + q * i [MOD q] := by
          unfold Nat.ModEq; rw [hmodr, hmodr]
        exact (Nat.ModEq.mul_left u hm).trans hia
    rw [hT, Finset.mem_image]
    exact ⟨_, hjS, hdivr j⟩
  have hTne : T.Nonempty := hne.image _
  have hTeq := convex_eq_Icc T hTne hconv
  set t1 := T.min' hTne with ht1
  set t2 := T.max' hTne with ht2
  have ht12 : t1 ≤ t2 := T.min'_le _ (T.max'_mem hTne)
  have ht1mem : t1 ∈ T := T.min'_mem hTne
  have ht2mem : t2 ∈ T := T.max'_mem hTne
  clear_value t1 t2
  rw [hsum1, hTeq]
  set w : ℕ → ℝ := fun t => Real.log ((r + q * t : ℕ) : ℝ) with hw
  have hsum2 : ∑ t ∈ Finset.Icc t1 t2, F (r + q * t)
      = Spec.e (x * ((u * r : ℕ) : ℝ)) *
          ∑ t ∈ Finset.Icc t1 t2, (w t : ℂ) * Spec.e (t * (((u * q : ℕ) : ℝ) * x)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [hF, hw]
    simp only
    rw [mul_left_comm, ← e_add]
    congr 2
    push_cast; ring
  rw [hsum2, norm_mul, Step4BoundAux.norm_e, one_mul]
  have h1S := hTmem t1 ht1mem
  have h2S := hTmem t2 ht2mem
  have hV0 : 0 ≤ V := by linarith
  have hw1 := mem_dy_real V hV0 _ ((hmemS _).1 h1S).1
  have hw2 := mem_dy_real V hV0 _ ((hmemS _).1 h2S).1
  -- the length bound
  have hlen : (t2 : ℝ) + 1 - t1 ≤ 2 * (V / Q) := by
    push_cast at hw1 hw2
    have hdiff : (q : ℝ) * ((t2 : ℝ) - t1) < V := by nlinarith
    have hnn : (0 : ℝ) ≤ (t2 : ℝ) - t1 := by
      have : (t1 : ℝ) ≤ t2 := by exact_mod_cast ht12
      linarith
    have hQle : ((t2 : ℝ) - t1) * Q ≤ ((t2 : ℝ) - t1) * q :=
      mul_le_mul_of_nonneg_left hQq.le hnn
    rw [mul_div_assoc', le_div_iff₀ hQ]
    nlinarith
  set y := ((u * q : ℕ) : ℝ) * x with hy
  have hwmono : Monotone w := by
    intro i j hij
    apply log_nat_mono
    have := Nat.mul_le_mul_left q hij; omega
  have hwnn : ∀ t, 0 ≤ w t := fun t => Real.log_natCast_nonneg _
  have habel := abel w (fun t => Spec.e (t * y)) hwmono hwnn t1 t2 ht12
    (geomMin (2 * (V / Q)) y) (fun k hk1 hk2 => by
      apply geom_Icc k t2 hk2
      have : (t1 : ℝ) ≤ k := by exact_mod_cast hk1
      linarith)
  have hG0 : 0 ≤ geomMin (2 * (V / Q)) y := by
    have ht12r : (t1 : ℝ) ≤ t2 := by exact_mod_cast ht12
    have hgc := geom_Icc t2 t2 le_rfl y (2 * (V / Q)) (by linarith)
    exact (norm_nonneg _).trans hgc
  have hwt2 : w t2 ≤ Real.log (2 * V) := by
    rw [hw]
    simp only
    apply Real.log_le_log
    · have := hw2.1; linarith
    · exact hw2.2
  calc _ ≤ w t2 * geomMin (2 * (V / Q)) y := habel
    _ ≤ Real.log (2 * V) * ((2 * (V / Q)) * sawMin (V / Q) y) :=
        mul_le_mul hwt2 (geomMin_le_saw _ _ hJ) hG0 hlog0

end LogFreeFactorAux

open FreeFactorAux LogFreeFactorAux in
theorem log_free_factor (σ η κ : ℝ) (hσ : 0 < σ) (hη : 0 < η) (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ (N ξ Q U V : ℝ), 2 ≤ N → Spec.heightAtLeast N ξ (N ^ σ) →
      N ^ κ ≤ Q → 1 ≤ U → Q * N ^ η ≤ V → N ≤ U * V → U * V ≤ 4 * N →
    ∀ (α : ℕ → ℂ), (∀ u, ‖α u‖ ≤ 1) →
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) → ∀ (L R : ℕ → ℝ),
      ∑ q ∈ Spec.dyadic Q,
          ‖∑ u ∈ Spec.dy U, ∑ v ∈ Spec.dy V,
              if L q ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R q ∧ u * v ≡ a q [MOD q]
              then α u * (Real.log v : ℂ) * Spec.e (ξ * (u * v : ℕ)) else 0‖
        ≤ C * Real.log (4 * N) * N ^ (1 - c) := by
  obtain ⟨c0, hc0, C0, hDM⟩ := diophantine_mean σ (min η κ) hσ (lt_min hη hκ)
  set ε := c0 / 2 with hε
  have hεpos : 0 < ε := by positivity
  obtain ⟨Cτ, hCτ, hτ⟩ := P2SubpowerAux.tau_bound ε hεpos
  set C0' := max C0 0 with hC0'
  refine ⟨c0 / 2, by positivity, 2 * (32 * Cτ * (16 : ℝ) ^ ε * C0'), ?_⟩
  intro N ξ Q U V hN hH hQ hU hV hUV1 hUV2 α hα a ha L R
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hNκ : 0 < N ^ κ := Real.rpow_pos_of_pos hN0 κ
  have hNκ1 : 1 ≤ N ^ κ := Real.one_le_rpow hN1 hκ.le
  have hQpos : 0 < Q := lt_of_lt_of_le hNκ hQ
  have hNη1 : 1 ≤ N ^ η := Real.one_le_rpow hN1 hη.le
  have hQV : Q ≤ V := by nlinarith
  have hV1 : 1 ≤ V := by linarith
  have hU0 : 0 < U := by linarith
  set J := V / Q with hJdef
  set Y := 4 * Q * U with hYdef
  have hJpos : 0 < J := div_pos (by linarith) hQpos
  have hY0 : 0 ≤ Y := by positivity
  have hminη : N ^ (min η κ) ≤ N ^ η :=
    Real.rpow_le_rpow_of_exponent_le hN1 (min_le_left _ _)
  have hminκ : N ^ (min η κ) ≤ N ^ κ :=
    Real.rpow_le_rpow_of_exponent_le hN1 (min_le_right _ _)
  have hJ : N ^ (min η κ) ≤ J := by
    refine hminη.trans ?_
    rw [hJdef, le_div_iff₀ hQpos]; linarith
  have hY : N ^ (min η κ) ≤ Y := by
    refine hminκ.trans (hQ.trans ?_)
    rw [hYdef]; nlinarith
  have hJY' : J * Y = 4 * (U * V) := by
    rw [hJdef, hYdef]; field_simp
  have hJY : N ≤ J * Y := by rw [hJY']; nlinarith
  have hdm := hDM N ξ J Y hN hH hJ hY hJY
  set M := ⌊Y⌋₊ with hMdef
  set g : ℕ → ℝ := fun j => sawMin J ((j : ℝ) * ξ) with hg
  have hgnn : ∀ j, 0 ≤ g j := fun j => sawMin_nonneg _ _ hJpos.le
  set lg := Real.log (2 * V) with hlg
  have hlg0 : 0 ≤ lg := Real.log_nonneg (by linarith)
  -- Step A: inner bound
  have stepA : ∀ q ∈ Spec.dyadic Q,
      ‖∑ u ∈ Spec.dy U, ∑ v ∈ Spec.dy V,
          if L q ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R q ∧ u * v ≡ a q [MOD q]
          then α u * (Real.log v : ℂ) * Spec.e (ξ * (u * v : ℕ)) else 0‖
        ≤ ∑ u ∈ Spec.dy U, lg * ((2 * J) * g (u * q)) := by
    intro q hq
    have hqr := mem_dyadic_real Q hQpos.le q hq
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun u _ => ?_))
    have hfac : (∑ v ∈ Spec.dy V,
          if L q ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R q ∧ u * v ≡ a q [MOD q]
          then α u * (Real.log v : ℂ) * Spec.e (ξ * (u * v : ℕ)) else 0)
        = α u * ∑ v ∈ Spec.dy V,
          (if L q ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R q ∧ u * v ≡ a q [MOD q]
          then (Real.log v : ℂ) * Spec.e (ξ * ((u * v : ℕ) : ℝ)) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      split_ifs <;> ring
    rw [hfac, norm_mul]
    have hin := inner_log V Q ξ (L q) (R q) q u (a q) hQpos hqr.1 hQV hV1 (ha q)
    have hαu := hα u
    calc ‖α u‖ * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hαu (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hin
  have hgroup := group (Spec.dyadic Q) (Spec.dy U) M g hgnn
    (fun q hq => by
      have := (mem_dyadic_real Q hQpos.le q hq).1
      have h0 : (0 : ℝ) < q := lt_trans hQpos this
      have : 0 < q := by exact_mod_cast h0
      omega)
    (fun u hu => by
      have := (mem_dy_real U hU0.le u hu).1
      have h0 : (0 : ℝ) < u := lt_trans hU0 this
      have : 0 < u := by exact_mod_cast h0
      omega)
    (fun q hq u hu => by
      have h1 := (mem_dyadic_real Q hQpos.le q hq).2
      have h2 := (mem_dy_real U hU0.le u hu).2
      rw [hMdef]
      apply Nat.le_floor
      push_cast
      have : (u : ℝ) * q ≤ (2 * U) * (2 * Q) :=
        mul_le_mul h2 h1 (by positivity) (by positivity)
      rw [hYdef]; linarith)
  -- tau step
  have hMY : (M : ℝ) ≤ Y := Nat.floor_le hY0
  have hY16 : Y ≤ 16 * N := by
    rw [hYdef]
    have : Q * U ≤ V * U := mul_le_mul_of_nonneg_right hQV hU0.le
    nlinarith
  have hMε : (M : ℝ) ^ ε ≤ (16 : ℝ) ^ ε * N ^ ε := by
    rw [← Real.mul_rpow (by norm_num) hN0.le]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (hMY.trans hY16) hεpos.le
  have htau : ∑ j ∈ Finset.Icc 1 M, ((j.divisors.card : ℕ) : ℝ) * g j
      ≤ Cτ * ((16 : ℝ) ^ ε * N ^ ε) * ∑ j ∈ Finset.Icc 1 M, g j := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [Finset.mem_Icc] at hj
    apply mul_le_mul_of_nonneg_right _ (hgnn j)
    refine (hτ j hj.1).trans ?_
    apply mul_le_mul_of_nonneg_left _ hCτ.le
    refine le_trans ?_ hMε
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hj.2) hεpos.le
  have hdm' : ∑ j ∈ Finset.Icc 1 M, g j ≤ C0' * N ^ (-c0) * Y := by
    refine hdm.trans ?_
    apply mul_le_mul_of_nonneg_right _ hY0
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hN0.le _)
  have hC0' : 0 ≤ C0' := le_max_right _ _
  have hexp : N ^ (1 - c0 / 2) = N * (N ^ ε * N ^ (-c0)) := by
    rw [← Real.rpow_add hN0]
    have h1 : (1 - c0 / 2) = 1 + (ε + -c0) := by rw [hε]; ring
    rw [h1, Real.rpow_add hN0, Real.rpow_one]
  have hP : 0 ≤ Cτ * (16 : ℝ) ^ ε * C0' * (N ^ ε * N ^ (-c0)) := by positivity
  have hmain : (2 * J) * ∑ q ∈ Spec.dyadic Q, ∑ u ∈ Spec.dy U, g (u * q)
      ≤ 32 * Cτ * (16 : ℝ) ^ ε * C0' * N ^ (1 - c0 / 2) := by
    calc (2 * J) * ∑ q ∈ Spec.dyadic Q, ∑ u ∈ Spec.dy U, g (u * q)
        ≤ (2 * J) * ∑ j ∈ Finset.Icc 1 M, ((j.divisors.card : ℕ) : ℝ) * g j :=
          mul_le_mul_of_nonneg_left hgroup (by linarith)
      _ ≤ (2 * J) * (Cτ * ((16 : ℝ) ^ ε * N ^ ε) * (C0' * N ^ (-c0) * Y)) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          refine htau.trans ?_
          apply mul_le_mul_of_nonneg_left hdm'
          positivity
      _ = (Cτ * (16 : ℝ) ^ ε * C0' * (N ^ ε * N ^ (-c0))) * (2 * (J * Y)) := by ring
      _ ≤ (Cτ * (16 : ℝ) ^ ε * C0' * (N ^ ε * N ^ (-c0))) * (32 * N) := by
          apply mul_le_mul_of_nonneg_left _ hP
          rw [hJY']; linarith
      _ = 32 * Cτ * (16 : ℝ) ^ ε * C0' * N ^ (1 - c0 / 2) := by rw [hexp]; ring
  -- log bound
  have hV4 : V ≤ 4 * N := by nlinarith
  have hlgN : lg ≤ 2 * Real.log (4 * N) := by
    have h8 : lg ≤ Real.log (2 * (4 * N)) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at h8
    have h2 : Real.log 2 ≤ Real.log (4 * N) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hK : 0 ≤ 32 * Cτ * (16 : ℝ) ^ ε * C0' * N ^ (1 - c0 / 2) := by positivity
  calc _ ≤ ∑ q ∈ Spec.dyadic Q, ∑ u ∈ Spec.dy U, lg * ((2 * J) * g (u * q)) :=
        Finset.sum_le_sum stepA
    _ = lg * ((2 * J) * ∑ q ∈ Spec.dyadic Q, ∑ u ∈ Spec.dy U, g (u * q)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun q _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ (2 * Real.log (4 * N)) * (32 * Cτ * (16 : ℝ) ^ ε * C0' * N ^ (1 - c0 / 2)) :=
        mul_le_mul hlgN hmain (mul_nonneg (by linarith)
          (Finset.sum_nonneg (fun q _ => Finset.sum_nonneg (fun u _ => hgnn _)))) (by linarith)
    _ = 2 * (32 * Cτ * (16 : ℝ) ^ ε * C0') * Real.log (4 * N) * N ^ (1 - c0 / 2) := by ring

end DigitSums.H1
