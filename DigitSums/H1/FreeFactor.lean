import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.DiophantineMean
import DigitSums.H1.P2Subpower
import DigitSums.H1.Step4Bound

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace FreeFactorAux

lemma sawMin_nonneg (J x : ℝ) (hJ : 0 ≤ J) : 0 ≤ sawMin J x := by
  unfold sawMin; split_ifs
  · exact zero_le_one
  · exact le_min zero_le_one (div_nonneg zero_le_one (mul_nonneg hJ (abs_nonneg _)))

lemma e_add (a b : ℝ) : Spec.e (a + b) = Spec.e a * Spec.e b := by
  unfold Spec.e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma convex_eq_Icc (T : Finset ℕ) (hT : T.Nonempty)
    (hconv : ∀ i ∈ T, ∀ k ∈ T, ∀ j, i ≤ j → j ≤ k → j ∈ T) :
    T = Finset.Icc (T.min' hT) (T.max' hT) := by
  ext j
  rw [Finset.mem_Icc]
  constructor
  · intro hj; exact ⟨T.min'_le j hj, T.le_max' j hj⟩
  · intro hj; exact hconv _ (T.min'_mem hT) _ (T.max'_mem hT) j hj.1 hj.2

lemma geom_Icc (t1 t2 : ℕ) (h : t1 ≤ t2) (y L : ℝ) (hL : (t2 : ℝ) + 1 - t1 ≤ L) :
    ‖∑ t ∈ Finset.Icc t1 t2, Spec.e (t * y)‖ ≤ geomMin L y := by
  have hset : Finset.Ioc t1 (t2 + 1) = (Finset.Icc t1 t2).map (addRightEmbedding 1) := by
    rw [Finset.map_add_right_Icc]
    ext m; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  have hsum : ∑ m ∈ Finset.Ioc t1 (t2 + 1), Spec.e (m * y)
      = Spec.e y * ∑ t ∈ Finset.Icc t1 t2, Spec.e (t * y) := by
    rw [hset, Finset.sum_map, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [← e_add]
    congr 1
    simp only [addRightEmbedding_apply]
    push_cast; ring
  have hg := Step4BoundAux.geom_min t1 (t2 + 1) (by omega) y L (by push_cast; linarith)
  rw [hsum, norm_mul, Step4BoundAux.norm_e, one_mul] at hg
  exact hg

lemma geomMin_le_saw (J y : ℝ) (hJ : 0 < J) :
    geomMin (2 * J) y ≤ (2 * J) * sawMin J y := by
  unfold geomMin sawMin
  split_ifs with h
  · rw [mul_one]
  · have hd : 0 < Spec.dnint y := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h)
    rw [mul_min_of_nonneg _ _ (by linarith), mul_one]
    apply min_le_min le_rfl
    rw [show 2 * J * (1 / (J * Spec.dnint y)) = 2 / Spec.dnint y by field_simp]
    rw [div_le_div_iff₀ (by positivity) hd]
    nlinarith

lemma mem_dy_real (V : ℝ) (hV : 0 ≤ V) (v : ℕ) (hv : v ∈ Spec.dy V) :
    V < v ∧ (v : ℝ) ≤ 2 * V := by
  unfold Spec.dy at hv
  rw [Finset.mem_filter, Finset.mem_range] at hv
  refine ⟨hv.2, ?_⟩
  have h1 : v ≤ ⌊2 * V⌋₊ := by omega
  have h2 : (v : ℝ) ≤ ⌊2 * V⌋₊ := by exact_mod_cast h1
  exact h2.trans (Nat.floor_le (by linarith))

/-- The inner sum over `v` for fixed `q, u`. -/
lemma inner (V Q x L R : ℝ) (q u a : ℕ) (hQ : 0 < Q) (hQq : Q < q) (hVQ : Q ≤ V)
    (ha : Nat.Coprime a q) :
    ‖∑ v ∈ Spec.dy V, (if L ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R ∧ u * v ≡ a [MOD q]
        then Spec.e (x * ((u * v : ℕ) : ℝ)) else 0)‖
      ≤ (2 * (V / Q)) * sawMin (V / Q) (((u * q : ℕ) : ℝ) * x) := by
  classical
  have hJ : 0 < V / Q := div_pos (by linarith) hQ
  have hJ1 : 1 ≤ V / Q := by rw [le_div_iff₀ hQ]; linarith
  have hB : 0 ≤ (2 * (V / Q)) * sawMin (V / Q) (((u * q : ℕ) : ℝ) * x) :=
    mul_nonneg (by linarith) (sawMin_nonneg _ _ hJ.le)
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
  set F : ℕ → ℂ := fun v => Spec.e (x * ((u * v : ℕ) : ℝ)) with hF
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
  have hsum2 : ∑ t ∈ Finset.Icc t1 t2, F (r + q * t)
      = Spec.e (x * ((u * r : ℕ) : ℝ)) *
          ∑ t ∈ Finset.Icc t1 t2, Spec.e (t * (((u * q : ℕ) : ℝ) * x)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [hF, ← e_add]
    exact congrArg Spec.e (by push_cast; ring)
  rw [hsum2, norm_mul, Step4BoundAux.norm_e, one_mul]
  -- the length bound
  have hlen : (t2 : ℝ) + 1 - t1 ≤ 2 * (V / Q) := by
    have h1S := hTmem t1 ht1mem
    have h2S := hTmem t2 ht2mem
    have hV0 : 0 ≤ V := by linarith
    have hw1 := mem_dy_real V hV0 _ ((hmemS _).1 h1S).1
    have hw2 := mem_dy_real V hV0 _ ((hmemS _).1 h2S).1
    push_cast at hw1 hw2
    have hdiff : (q : ℝ) * ((t2 : ℝ) - t1) < V := by nlinarith
    have hnn : (0 : ℝ) ≤ (t2 : ℝ) - t1 := by
      have : (t1 : ℝ) ≤ t2 := by exact_mod_cast ht12
      linarith
    have hQle : ((t2 : ℝ) - t1) * Q ≤ ((t2 : ℝ) - t1) * q :=
      mul_le_mul_of_nonneg_left hQq.le hnn
    rw [mul_div_assoc', le_div_iff₀ hQ]
    nlinarith
  calc ‖∑ t ∈ Finset.Icc t1 t2, Spec.e (t * (((u * q : ℕ) : ℝ) * x))‖
      ≤ geomMin (2 * (V / Q)) (((u * q : ℕ) : ℝ) * x) := geom_Icc t1 t2 ht12 _ _ hlen
    _ ≤ _ := geomMin_le_saw _ _ hJ

/-- Grouping `j = u q`: fibres have size at most `τ(j)`. -/
lemma group (D E : Finset ℕ) (M : ℕ) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j)
    (hD : ∀ q ∈ D, 1 ≤ q) (hE : ∀ u ∈ E, 1 ≤ u) (hM : ∀ q ∈ D, ∀ u ∈ E, u * q ≤ M) :
    ∑ q ∈ D, ∑ u ∈ E, f (u * q) ≤
      ∑ j ∈ Finset.Icc 1 M, ((j.divisors.card : ℕ) : ℝ) * f j := by
  classical
  have step1 : ∀ q ∈ D, ∑ u ∈ E, f (u * q) ≤
      ∑ j ∈ Finset.Icc 1 M, (if q ∣ j then f j else 0) := by
    intro q hq
    have hq1 := hD q hq
    have hinj : Set.InjOn (fun u => u * q) (E : Set ℕ) := by
      intro u _ w _ h
      exact Nat.eq_of_mul_eq_mul_right (by omega) h
    rw [← Finset.sum_image (f := f) hinj, ← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      rw [Finset.mem_image] at hj
      obtain ⟨u, hu, rfl⟩ := hj
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hu1 := hE u hu
      refine ⟨⟨?_, hM q hq u hu⟩, dvd_mul_left q u⟩
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    · intro i _ _; exact hf i
  calc ∑ q ∈ D, ∑ u ∈ E, f (u * q)
      ≤ ∑ q ∈ D, ∑ j ∈ Finset.Icc 1 M, (if q ∣ j then f j else 0) :=
        Finset.sum_le_sum step1
    _ = ∑ j ∈ Finset.Icc 1 M, ∑ q ∈ D, (if q ∣ j then f j else 0) := Finset.sum_comm
    _ ≤ ∑ j ∈ Finset.Icc 1 M, ((j.divisors.card : ℕ) : ℝ) * f j := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Finset.mem_Icc] at hj
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (hf j)
        have : D.filter (fun q => q ∣ j) ⊆ j.divisors := by
          intro q hq
          rw [Finset.mem_filter] at hq
          rw [Nat.mem_divisors]
          exact ⟨hq.2, by omega⟩
        exact_mod_cast Finset.card_le_card this

lemma mem_dyadic_real (Q : ℝ) (hQ : 0 ≤ Q) (q : ℕ) (hq : q ∈ Spec.dyadic Q) :
    Q < q ∧ (q : ℝ) ≤ 2 * Q := by
  unfold Spec.dyadic at hq
  rw [Finset.mem_Ioc] at hq
  refine ⟨Nat.lt_of_floor_lt hq.1, ?_⟩
  have h2 : (q : ℝ) ≤ ⌊2 * Q⌋₊ := by exact_mod_cast hq.2
  exact h2.trans (Nat.floor_le (by linarith))

end FreeFactorAux

open FreeFactorAux in
theorem free_factor (σ η κ : ℝ) (hσ : 0 < σ) (hη : 0 < η) (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ (N ξ Q U V : ℝ), 2 ≤ N → Spec.heightAtLeast N ξ (N ^ σ) →
      N ^ κ ≤ Q → 1 ≤ U → Q * N ^ η ≤ V → N ≤ U * V → U * V ≤ 4 * N →
    ∀ (α : ℕ → ℂ), (∀ u, ‖α u‖ ≤ 1) →
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) → ∀ (L R : ℕ → ℝ),
      ∑ q ∈ Spec.dyadic Q,
          ‖∑ u ∈ Spec.dy U, ∑ v ∈ Spec.dy V,
              if L q ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R q ∧ u * v ≡ a q [MOD q]
              then α u * Spec.e (ξ * (u * v : ℕ)) else 0‖
        ≤ C * N ^ (1 - c) := by
  obtain ⟨c0, hc0, C0, hDM⟩ := diophantine_mean σ (min η κ) hσ (lt_min hη hκ)
  set ε := c0 / 2 with hε
  have hεpos : 0 < ε := by positivity
  obtain ⟨Cτ, hCτ, hτ⟩ := P2SubpowerAux.tau_bound ε hεpos
  set C0' := max C0 0 with hC0'
  refine ⟨c0 / 2, by positivity, 32 * Cτ * (16 : ℝ) ^ ε * C0', ?_⟩
  intro N ξ Q U V hN hH hQ hU hV hUV1 hUV2 α hα a ha L R
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hNκ : 0 < N ^ κ := Real.rpow_pos_of_pos hN0 κ
  have hQpos : 0 < Q := lt_of_lt_of_le hNκ hQ
  have hNη1 : 1 ≤ N ^ η := Real.one_le_rpow hN1 hη.le
  have hQV : Q ≤ V := by nlinarith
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
  -- Step A: inner bound
  have stepA : ∀ q ∈ Spec.dyadic Q,
      ‖∑ u ∈ Spec.dy U, ∑ v ∈ Spec.dy V,
          if L q ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R q ∧ u * v ≡ a q [MOD q]
          then α u * Spec.e (ξ * (u * v : ℕ)) else 0‖
        ≤ ∑ u ∈ Spec.dy U, (2 * J) * g (u * q) := by
    intro q hq
    have hqr := mem_dyadic_real Q hQpos.le q hq
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun u _ => ?_))
    have hfac : (∑ v ∈ Spec.dy V,
          if L q ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R q ∧ u * v ≡ a q [MOD q]
          then α u * Spec.e (ξ * (u * v : ℕ)) else 0)
        = α u * ∑ v ∈ Spec.dy V,
          (if L q ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R q ∧ u * v ≡ a q [MOD q]
          then Spec.e (ξ * ((u * v : ℕ) : ℝ)) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      split_ifs <;> simp
    rw [hfac, norm_mul]
    have hin := inner V Q ξ (L q) (R q) q u (a q) hQpos hqr.1 hQV (ha q)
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
  calc _ ≤ ∑ q ∈ Spec.dyadic Q, ∑ u ∈ Spec.dy U, (2 * J) * g (u * q) :=
        Finset.sum_le_sum stepA
    _ = (2 * J) * ∑ q ∈ Spec.dyadic Q, ∑ u ∈ Spec.dy U, g (u * q) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun q _ => by rw [Finset.mul_sum])
    _ ≤ (2 * J) * ∑ j ∈ Finset.Icc 1 M, ((j.divisors.card : ℕ) : ℝ) * g j :=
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

end DigitSums.H1
