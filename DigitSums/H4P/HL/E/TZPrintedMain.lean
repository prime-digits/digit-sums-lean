import DigitSums.H4P.HL.E.TZPrintedEnergy

/-!
# The tuple form `R9f.TZ18_Thm2_6T` from the printed [TZ18, Thm 2.6]

`tz18T_of_printed : TZ18_Thm2_6_printed → R9f.TZ18_Thm2_6T`.

The printed theorem is for a single `1`-bounded `f`; the tuple form (each vertex `ω ≠ 0` with
its own `f_ω`, as applied in the proof of [TZ18, Prop. 3.4], tex l.820–823) follows by the
energy-increment argument of the printed proof of Thm 2.6 (tex l.562–626), with the printed
single-`f` Thm 2.6 itself (applied to `(F - F̃)/3`) in the role that Thm 2.5 plays there:

* stopping condition (`Term`): `u = F - F̃` is `δ₂`-orthogonal to `F̃` and `δ'`-orthogonal to every
  product of `≤ K₁` duals `𝒟^{D_*}_{q[A^{-2D_*}M^{d_0}]}(g)` (`K₁` from the printed theorem at
  accuracy `η`);
* then `|⟨u, F⟩|^{2^D} ≤ ⟨u, E_h 𝒟_h(u)⟩` (Cauchy–Schwarz–Gowers, `csg_avg`; `|f_ω| ≤ 1`), and
  `⟨u, E_h 𝒟_h(u)⟩ = 3^{2^D} ⟨v, E_h 𝒟_h(v)⟩` with `v = u/3` `1`-bounded; the printed theorem
  approximates `E_h 𝒟_h(v)` within `η` in `L²` by `∑ c_i G_i` with `|⟨v, G_i⟩| ≤ δ'/3`, so
  `⟨v, E_h 𝒟_h(v)⟩ ≤ K₁ δ'/3 + η = 2η` and `‖u‖² = ⟨u, F⟩ - ⟨u, F̃⟩ ≤ ε²/2 + ε²/2`.
-/

open Finset

namespace H4P.HL.E.TZPrinted

open H4P.HL.E.R9f.CFZBox (avg avg_add avg_sub avg_const_mul avg_nonneg avg_le_avg abs_avg_le
  boxDualGen avg_cauchy_schwarz avg_const_le_one)

variable {N : ℕ}

theorem abs_le_of_sq_le {x e : ℝ} (he : 0 ≤ e) (h : x ^ 2 ≤ e ^ 2) : |x| ≤ e := by
  rw [← sq_abs] at h
  exact (pow_le_pow_iff_left₀ (abs_nonneg x) he two_ne_zero).1 h

/-- **The stopping condition gives the `L²` bound.** -/
theorem term_small [NeZero N] {D Dstar : ℕ} (hD : 1 ≤ D) {ι : Type*} (Hs : Finset ι)
    (a : ι → Fin D → ℤ) (S : Fin D → Finset ℤ) (f : (Fin D → Bool) → ZMod N → ℝ)
    (hf : ∀ ω y, |f ω y| ≤ 1) (L qmax : ℝ) (K₁ : ℕ) {η δ' δ₂ ε : ℝ} (hη : 0 ≤ η)
    (hδ' : 0 ≤ δ') (hK₁δ : (K₁ : ℝ) * δ' / 3 ≤ η) (hη3 : 3 ^ (2 ^ D) * (2 * η) ≤ (ε ^ 2 / 2) ^ (2 ^ D))
    (hδ₂ : δ₂ ≤ ε ^ 2 / 2) (hε : 0 ≤ ε)
    (hApprox : ∀ v : ZMod N → ℝ, (∀ x, |v x| ≤ 1) →
      ∃ (k : ℕ) (c : Fin k → ℝ) (kk : Fin k → ℕ) (q : (i : Fin k) → Fin (kk i) → ℕ)
        (g : (i : Fin k) → Fin (kk i) → ZMod N → ℝ),
        (k : ℝ) ≤ K₁ ∧ (∀ i, |c i| ≤ 1) ∧ (∀ i, (kk i : ℝ) ≤ K₁) ∧
        (∀ i j, 1 ≤ q i j ∧ (q i j : ℝ) ≤ qmax) ∧ (∀ i j x, |g i j x| ≤ 1) ∧
        R9f.L2 (fun x => avg Hs (fun h => boxDualGen (a h) S (fun _ => v) x) -
          ∑ i, c i * ∏ j, R9f.dual (m := Dstar) (fun _ => (q i j : ℤ)) (fun _ => R9f.nI L)
            (g i j) x) ≤ η)
    (Ft : ZMod N → ℝ) (hFt : ∀ x, |Ft x| ≤ 2)
    (hT : Term Dstar L qmax K₁ δ' δ₂ (fun x => avg Hs (fun h => boxDualGen (a h) S f x)) Ft) :
    R9f.L2 (fun x => avg Hs (fun h => boxDualGen (a h) S f x) - Ft x) ≤ ε := by
  set Fw : ZMod N → ℝ := fun x => avg Hs (fun h => boxDualGen (a h) S f x)
  set u : ZMod N → ℝ := fun x => Fw x - Ft x
  have hFw : ∀ x, |Fw x| ≤ 1 := by
    intro x
    refine (abs_avg_le _ _).trans ((avg_le_avg fun h _ => ?_).trans (avg_const_le_one _))
    exact R9f.abs_dualT_le_one (a h) S f hf x
  have hu3 : ∀ x, |u x| ≤ 3 := fun x => by
    have h1 := abs_le.1 (hFw x); have h2 := abs_le.1 (hFt x)
    exact abs_le.2 ⟨by simp only [u]; linarith, by simp only [u]; linarith⟩
  set v : ZMod N → ℝ := fun x => u x / 3
  have hv : ∀ x, |v x| ≤ 1 := fun x => by
    simp only [v, abs_div]; rw [div_le_one (by norm_num)]; simpa using hu3 x
  have huv : ∀ x, u x = 3 * v x := fun x => by simp only [v]; ring
  obtain ⟨k, c, kk, q, g, hk, hc, hkk, hq, hg, hL2⟩ := hApprox v hv
  set Fv : ZMod N → ℝ := fun x => avg Hs (fun h => boxDualGen (a h) S (fun _ => v) x)
  set Gi : Fin k → ZMod N → ℝ := fun i x => ∏ j, R9f.dual (m := Dstar) (fun _ => (q i j : ℤ))
    (fun _ => R9f.nI L) (g i j) x
  set Ftv : ZMod N → ℝ := fun x => ∑ i, c i * Gi i x
  -- `|⟨v, G_i⟩| ≤ δ'/3`
  have hvG : ∀ i, |avg univ (fun x => v x * Gi i x)| ≤ δ' / 3 := by
    intro i
    have hfl := hT.2 (List.ofFn fun j => (q i j, g i j))
      (by rw [List.length_ofFn]; exact_mod_cast (hkk i))
      (fun qg hqg => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hqg
        exact ⟨(hq i j).1, (hq i j).2, hg i j⟩)
    have e : (fun x => (Fw x - Ft x) * prodEv Dstar L (List.ofFn fun j => (q i j, g i j)) x) =
        fun x => 3 * (v x * Gi i x) := by
      ext x; rw [prodEv_ofFn]; simp only [Gi, v, u]; ring
    rw [e, avg_const_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at hfl
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]; linarith
  have hvFt : |avg univ (fun x => v x * Ftv x)| ≤ η := by
    have e : (fun x => v x * Ftv x) = fun x => ∑ i, c i * (v x * Gi i x) := by
      ext x; simp only [Ftv, mul_sum]; refine sum_congr rfl fun i _ => by ring
    rw [e, avg_sum]
    simp_rw [avg_const_mul]
    calc |∑ i, c i * avg univ (fun x => v x * Gi i x)|
        ≤ ∑ i : Fin k, |c i * avg univ (fun x => v x * Gi i x)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin k, δ' / 3 := sum_le_sum fun i _ => by
          rw [abs_mul]
          exact (mul_le_mul (hc i) (hvG i) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
      _ = k * (δ' / 3) := by simp
      _ ≤ K₁ * (δ' / 3) := mul_le_mul_of_nonneg_right hk (by positivity)
      _ ≤ η := by linarith
  have hvE : |avg univ (fun x => v x * (Fv x - Ftv x))| ≤ η := by
    apply abs_le_of_sq_le hη
    have hcs := avg_cauchy_schwarz (univ : Finset (ZMod N)) v (fun x => Fv x - Ftv x)
    have hv2 : avg univ (fun x => v x ^ 2) ≤ 1 :=
      (avg_le_avg fun x _ => by have := abs_le.1 (hv x); nlinarith).trans (avg_const_le_one _)
    have he2 : avg univ (fun x => (Fv x - Ftv x) ^ 2) ≤ η ^ 2 := by
      have h0 : 0 ≤ avg univ (fun x => (Fv x - Ftv x) ^ 2) := avg_nonneg fun _ _ => sq_nonneg _
      have hs : Real.sqrt (avg univ (fun x => (Fv x - Ftv x) ^ 2)) ≤ η := hL2
      calc avg univ (fun x => (Fv x - Ftv x) ^ 2)
          = Real.sqrt (avg univ (fun x => (Fv x - Ftv x) ^ 2)) ^ 2 := (Real.sq_sqrt h0).symm
        _ ≤ η ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
    have h0v : 0 ≤ avg univ (fun x => v x ^ 2) := avg_nonneg fun _ _ => sq_nonneg _
    calc _ ≤ _ := hcs
      _ ≤ 1 * η ^ 2 := mul_le_mul hv2 he2 (avg_nonneg fun _ _ => sq_nonneg _) zero_le_one
      _ = η ^ 2 := one_mul _
  have hvFv : avg univ (fun x => v x * Fv x) ≤ 2 * η := by
    have e : (fun x => v x * Fv x) = fun x => v x * Ftv x + v x * (Fv x - Ftv x) := by
      ext x; ring
    rw [e, avg_add]
    linarith [le_abs_self (avg univ (fun x => v x * Ftv x)),
      le_abs_self (avg univ (fun x => v x * (Fv x - Ftv x)))]
  -- Cauchy–Schwarz–Gowers
  have hcsg := csg_avg hD Hs a S f hf u
  have hhom : (fun x => u x * avg Hs (fun h => boxDualGen (a h) S (fun _ => u) x)) =
      fun x => 3 ^ (2 ^ D) * (v x * Fv x) := by
    ext x
    have hu' : (fun _ : Fin D → Bool => u) = fun _ y => 3 * v y := by ext _ y; exact huv y
    simp only [Fv, hu', boxDualGen_smul_const, avg_const_mul, huv x]
    have : (3 : ℝ) ^ (2 ^ D) = 3 * 3 ^ (2 ^ D - 1) := by
      rw [← pow_succ']; congr 1; have := Nat.one_le_two_pow (n := D); omega
    rw [this]; ring
  rw [hhom, avg_const_mul] at hcsg
  have hn0 : 2 ^ D ≠ 0 := by positivity
  have huF : |avg univ (fun x => u x * Fw x)| ≤ ε ^ 2 / 2 := by
    refine (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) hn0).1 ?_
    refine hcsg.trans ?_
    calc (3 : ℝ) ^ (2 ^ D) * avg univ (fun x => v x * Fv x) ≤ 3 ^ (2 ^ D) * (2 * η) :=
          mul_le_mul_of_nonneg_left hvFv (by positivity)
      _ ≤ _ := hη3
  -- `‖u‖² = ⟨u, F⟩ - ⟨u, F̃⟩`
  have hu2 : avg univ (fun x => u x ^ 2) ≤ ε ^ 2 := by
    have e : (fun x => u x ^ 2) = fun x => u x * Fw x - (Fw x - Ft x) * Ft x := by
      ext x; simp only [u]; ring
    rw [e, avg_sub]
    have h1 := hT.1
    linarith [le_abs_self (avg univ (fun x => u x * Fw x)),
      neg_abs_le (avg univ (fun x => (Fw x - Ft x) * Ft x))]
  show Real.sqrt (avg univ (fun x => u x ^ 2)) ≤ ε
  calc Real.sqrt (avg univ (fun x => u x ^ 2)) ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt hu2
    _ = ε := Real.sqrt_sq hε

end H4P.HL.E.TZPrinted
