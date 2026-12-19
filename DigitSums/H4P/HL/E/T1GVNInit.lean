import DigitSums.H4P.HL.E.T1GVNTerm

/-!
# T1GVN (initial system): Peluse's operator as the average of a polynomial system

`S0 d k` : the nodes `z^i` at slot `i`, `i ∈ {0} ∪ [k, d]`, all active, no fine variables. In the
`z`-coordinates `z = Wm + r` the realized positions are `W⁻¹((Wm + r)^i - r^i) = P_i(m)`, so
`Λ(S0) = (N/N_t) Λ^{N,M_0}_{P_k,…,P_d}` when there is no wraparound (`pelOp_eq_lam`).
-/

open Finset MvPolynomial
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8 H4P.HL.E.R9
open H4P.HL.E.R9f.CFZBox H4P.HL.E.T1Dens

namespace H4P.HL.E.T1GVN

/-- The initial system of Peluse's operator. -/
noncomputable def S0 (d k : ℕ) : Sys where
  s := 0
  kind := Fin.elim0
  nodes := (0 :: (Finset.Icc k d).toList).map fun i => (⟨X none ^ i, i, true⟩ : Node 0)

theorem nc_pow {s : ℕ} (i j : ℕ) (hij : i ≠ j) : NCf ((X none ^ i - X none ^ j : Pol s)) := by
  refine ⟨fun _ => 0, fun _ => 2, ?_⟩
  simp only [map_sub, map_pow, eval_X]
  rcases Nat.eq_zero_or_pos i with hi | hi <;> rcases Nat.eq_zero_or_pos j with hj | hj
  · omega
  · subst hi
    rw [pow_zero, pow_zero, zero_pow hj.ne']
    have : (2 : ℤ) ≤ 2 ^ j := by
      calc (2 : ℤ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
    intro h; linarith
  · subst hj
    rw [pow_zero, pow_zero, zero_pow hi.ne']
    have : (2 : ℤ) ≤ 2 ^ i := by
      calc (2 : ℤ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ i := pow_le_pow_right₀ (by norm_num) hi
    intro h; linarith
  · rw [zero_pow hi.ne', zero_pow hj.ne', sub_zero]
    rcases lt_or_gt_of_ne hij with h | h
    · have := pow_lt_pow_right₀ (by norm_num : (1 : ℤ) < 2) h
      intro e; linarith
    · have := pow_lt_pow_right₀ (by norm_num : (1 : ℤ) < 2) h
      intro e; linarith

/-- **The invariants hold for the initial system.** -/
theorem inv_S0 (d k : ℕ) (hk : 1 ≤ k) : Inv d (S0 d k) := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
    have hid : i ≤ d := by
      rcases List.mem_cons.mp hi with rfl | h
      · omega
      · simp only [mem_toList, mem_Icc] at h; omega
    refine ⟨?_, hid⟩
    show (X none ^ i : Pol 0).totalDegree ≤ d
    rw [totalDegree_X_pow]; exact hid
  · show List.Pairwise NodeNC ((0 :: (Finset.Icc k d).toList).map fun i => (⟨X none ^ i, i, true⟩ : Node 0))
    rw [List.pairwise_map]
    have hnd : (0 :: (Finset.Icc k d).toList).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, Finset.nodup_toList _⟩
      simp only [mem_toList, mem_Icc]; omega
    refine hnd.pairwise_of_forall_ne fun a _ b _ hab => ?_
    exact nc_pow a b hab

section Pos

variable {Nt : ℕ} [NeZero Nt]

/-- The realized position of `z^i` at slot `i` is `P_i(m)`. -/
theorem rpos_pow (W r i : ℕ) (hWu : (W : ZMod Nt) * (W : ZMod Nt)⁻¹ = 1) (m : ℤ) (hm : 0 ≤ m)
    (h : Fin 0 → ℤ) :
    rpos Nt W r (X none ^ i) i m h = ((Ppoly W r i m.toNat : ℤ) : ZMod Nt) := by
  unfold rpos
  have e : eval (ptv W r m h) (X none ^ i : Pol 0) = ((W : ℤ) * (m.toNat : ℕ) + r) ^ i := by
    simp only [map_pow, eval_X, ptv, Option.elim]
    rw [Int.toNat_of_nonneg hm]; ring
  rw [e]
  have hP := C3.W_mul_Ppoly W r i m.toNat
  have h2 : (W : ZMod Nt) * ((Ppoly W r i m.toNat : ℤ) : ZMod Nt) =
      (((((W : ℤ) * (m.toNat : ℕ) + r) ^ i - (r : ℤ) ^ i : ℤ)) : ZMod Nt) := by
    rw [← hP]; push_cast; ring
  have : (((((W : ℤ) * (m.toNat : ℕ) + r) ^ i : ℤ)) : ZMod Nt) - (r : ZMod Nt) ^ i =
      (W : ZMod Nt) * ((Ppoly W r i m.toNat : ℤ) : ZMod Nt) := by
    rw [h2]; push_cast; ring
  rw [this, ← mul_assoc, mul_comm ((W : ZMod Nt)⁻¹), hWu, one_mul]

/-- **`Λ(S0)`**: `E_x E_{m ∈ [M₀]} f_0(x) ∏_{i ∈ [k,d]} f_i(x + P_i(m))`. -/
theorem lam_S0 (d k W r M0 M : ℕ) (hWu : (W : ZMod Nt) * (W : ZMod Nt)⁻¹ = 1)
    (f G : ℕ → ZMod Nt → ℝ) :
    lam Nt W r M0 M f G (S0 d k) = avg univ (fun x : ZMod Nt => avg (Icc (1 : ℤ) M0) (fun m =>
      f 0 x * ∏ i ∈ Icc k d, f i (x + ((Ppoly W r i m.toNat : ℤ) : ZMod Nt)))) := by
  unfold lam
  have hne : (fbox (S0 d k).kind M).Nonempty := by
    refine ⟨fun i => Fin.elim0 i, ?_⟩
    simp only [fbox, Fintype.mem_piFinset]; intro i; exact Fin.elim0 i
  rw [← avg_const hne (avg univ (fun x : ZMod Nt => avg (Icc (1 : ℤ) M0) (fun m =>
      f 0 x * ∏ i ∈ Icc k d, f i (x + ((Ppoly W r i m.toNat : ℤ) : ZMod Nt)))))]
  refine avg_congr' fun h _ => avg_congr' fun x _ => avg_congr' fun m hm => ?_
  have hm0 : 0 ≤ m := by simp only [mem_Icc] at hm; omega
  have key : ∀ h' : Fin 0 → ℤ, (((0 :: (Finset.Icc k d).toList).map
      fun i => (⟨X none ^ i, i, true⟩ : Node 0)).map
      fun n => nfun f G n (x + rpos Nt W r n.pos n.slot m h')).prod =
      f 0 x * ∏ i ∈ Icc k d, f i (x + ((Ppoly W r i m.toNat : ℤ) : ZMod Nt)) := by
    intro h'
    rw [List.map_map, List.map_cons, List.prod_cons]
    have e : ∀ i, (((fun n : Node 0 => nfun f G n (x + rpos Nt W r n.pos n.slot m h')) ∘
        fun i => (⟨X none ^ i, i, true⟩ : Node 0)) i) =
        f i (x + ((Ppoly W r i m.toNat : ℤ) : ZMod Nt)) := by
      intro i
      simp only [Function.comp, nfun, ite_true]
      rw [rpos_pow W r i hWu m hm0 h']
    rw [e 0, List.map_congr_left (fun i _ => e i), prod_map_toList]
    have h0 : Ppoly W r 0 m.toNat = 0 := by simp [Ppoly]
    rw [h0]; simp
  exact key h

end Pos

/-- **Peluse's operator is the average of the initial system** (no wraparound):
`Λ^{N,M₀}_{P_k,…,P_d}(g_0, g) = (N_t/N) Λ(S0)` for `g_0` supported on `[N]`, when
`N + P_i(m) < N_t` for `m ∈ [M₀]`. -/
theorem pelOp_eq_lam (d k W r N M0 M Nt : ℕ) [NeZero Nt] (hN : 1 ≤ N) (hM0 : 1 ≤ M0)
    (hWu : (W : ZMod Nt) * (W : ZMod Nt)⁻¹ = 1) (hNt : N < Nt)
    (hP : ∀ i ∈ Icc k d, ∀ m : ℕ, m ∈ Icc 1 M0 → 0 ≤ Ppoly W r i m ∧ (N : ℤ) + Ppoly W r i m < Nt)
    (g : ℕ → ℤ → ℝ) (hg : ∀ n, n ∉ Icc (1 : ℤ) N → g 0 n = 0) (G : ℕ → ZMod Nt → ℝ) :
    pelOp N M0 (Icc k d) (Ppoly W r) (g 0) g =
      ((Nt : ℝ) / N) * lam Nt W r M0 M (fun i z => g i (z.val : ℤ)) G (S0 d k) := by
  rw [pelOp_eq_sum _ _ _ _ _ _ hg, lam_S0 d k W r M0 M hWu]
  set T : ℤ → ℕ → ℝ := fun x y => g 0 x * ∏ i ∈ Icc k d, g i (x + Ppoly W r i y)
  -- the value at a lifted point
  have hval : ∀ x : ℤ, 0 ≤ x → x < Nt → (((x : ZMod Nt).val : ℕ) : ℤ) = x := by
    intro x hx hxN
    rw [ZMod.val_intCast]; exact Int.emod_eq_of_lt hx hxN
  have hterm : ∀ x ∈ Icc (1 : ℤ) N, ∀ y ∈ Icc (1 : ℤ) M0,
      g 0 (((x : ZMod Nt).val : ℕ) : ℤ) * ∏ i ∈ Icc k d, g i ((((x : ZMod Nt) +
        ((Ppoly W r i y.toNat : ℤ) : ZMod Nt)).val : ℕ) : ℤ) = T x y.toNat := by
    intro x hx y hy
    simp only [mem_Icc] at hx hy
    simp only [T]
    rw [hval x (by omega) (by omega)]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    have hy' : y.toNat ∈ Icc 1 M0 := by simp only [mem_Icc]; omega
    obtain ⟨h1, h2⟩ := hP i hi y.toNat hy'
    rw [← Int.cast_add, hval _ (by omega) (by omega)]
  -- the sum over `ZMod N_t` reduces to `[1, N]`
  have hsum : ∑ z : ZMod Nt, ∑ y ∈ Icc (1 : ℤ) M0, g 0 ((z.val : ℕ) : ℤ) * ∏ i ∈ Icc k d,
      g i (((z + ((Ppoly W r i y.toNat : ℤ) : ZMod Nt)).val : ℕ) : ℤ) =
      ∑ x ∈ Icc (1 : ℤ) N, ∑ y ∈ Icc 1 M0, T x y := by
    rw [← sum_filter_of_ne (p := fun z : ZMod Nt => 1 ≤ z.val ∧ z.val ≤ N)]
    · refine sum_nbij' (fun z => ((z.val : ℕ) : ℤ)) (fun x => (x : ZMod Nt)) ?_ ?_ ?_ ?_ ?_
      · intro z hz
        simp only [mem_filter, mem_univ, true_and] at hz
        simp only [mem_Icc]; omega
      · intro x hx
        simp only [mem_Icc] at hx
        simp only [mem_filter, mem_univ, true_and]
        have := hval x (by omega) (by omega)
        omega
      · intro z _; simp
      · intro x hx
        simp only [mem_Icc] at hx
        exact hval x (by omega) (by omega)
      · intro z hz
        simp only [mem_filter, mem_univ, true_and] at hz
        have hz' : (((z.val : ℕ) : ℤ) : ZMod Nt) = z := by simp
        have hx : ((z.val : ℕ) : ℤ) ∈ Icc (1 : ℤ) N := by simp only [mem_Icc]; omega
        rw [show ∑ y ∈ Icc (1 : ℤ) M0, g 0 ((z.val : ℕ) : ℤ) * ∏ i ∈ Icc k d,
            g i (((z + ((Ppoly W r i y.toNat : ℤ) : ZMod Nt)).val : ℕ) : ℤ) =
            ∑ y ∈ Icc (1 : ℤ) M0, T ((z.val : ℕ) : ℤ) y.toNat from by
          refine sum_congr rfl fun y hy => ?_
          rw [← hterm _ hx y hy, hz']]
        refine sum_nbij' (fun y => y.toNat) (fun y => (y : ℤ)) ?_ ?_ ?_ ?_ ?_
        · intro y hy; simp only [mem_Icc] at hy ⊢; omega
        · intro y hy; simp only [mem_Icc] at hy ⊢; omega
        · intro y hy; simp only [mem_Icc] at hy; omega
        · intro y _; simp
        · intro y _; rfl
    · intro z _ hz
      by_contra hp
      apply hz
      have h0 : g 0 ((z.val : ℕ) : ℤ) = 0 := by
        apply hg; simp only [mem_Icc]; omega
      simp only [h0, zero_mul, sum_const_zero]
  have hc : ((Icc (1 : ℤ) M0).card : ℝ) = M0 := by rw [Int.card_Icc]; simp
  unfold avg
  rw [hc, card_univ, ZMod.card]
  beta_reduce
  conv_rhs => rw [← mul_sum, hsum]
  simp only [T]
  have hNt0 : (Nt : ℝ) ≠ 0 := by have := NeZero.ne Nt; exact_mod_cast this
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hM00 : (M0 : ℝ) ≠ 0 := by exact_mod_cast (show M0 ≠ 0 by omega)
  field_simp

end H4P.HL.E.T1GVN

#print axioms H4P.HL.E.T1GVN.inv_S0
#print axioms H4P.HL.E.T1GVN.lam_S0
#print axioms H4P.HL.E.T1GVN.pelOp_eq_lam
