import DigitSums.H4P.HL.C3.R5_WTrickBU
import DigitSums.H4P.HL.C3.R6_FubiniPeluse
import DigitSums.H4P.HL.C3.R7_ExceptionalSet
import DigitSums.H4P.HL.D.R16_Assembly
import DigitSums.H4P.HL.C3.R14_SlowW

/-!
# Node R15 (Duet D): the contradiction at the end of `sec:bottom-up`

Paper: `notes/duet/out/lean-h4c/final-papers/v7.1/H4-final-v7.1.tex`, proof of Theorems 1.1/1.2,
l.531–558 ("Suppose for contradiction that there exist `δ > 0` … contradicting `δ^{C_2(d)} > 0`").

The paper's argument, for one `k ∈ {1,…,d}`:

1. `eq:fubini-peluse` (R6) bounds `Ṽ^bu_k` by `(4/X'²) ∑_{|y|<X'} ∑_{u} Λ(F_{·,u}^{(y)})`.
2. The `y ∈ E_w^cont` terms contribute `o(1)` (R7: Cauchy–Schwarz against `|E_w^cont|/X' = o(1)`
   and the second-moment bound from Selberg's upper sieve).
3. On the remaining pairs `(y,u)` with `|Λ| ≥ δ`, the transference lemma (R9, `lem:transfer-T1`),
   Peluse's theorem (R10, [Pel20, Thm 3.3]) and the averaging/Cauchy–Schwarz/triangle-inequality
   step (R11, `eq:tz-coro-u1` and the paragraph after it) give
   `‖F_{k,u}^{(y)}‖_{U¹_{q[L_0]}} ≫ δ^{C_0}` for some `q = q' W^b`, `q' ≤ Q_Pel`, `b ≤ B_Pel`.
4. Pigeonholing `(q', b)` (R12) and the sharp-box Parseval bound (R13, with the boundary strip
   and the change of variables `z = u + n`) give a contradiction.

## What this file proves

* `Vbu_le_fubini` — **step 1 in the objects of R5**: `Ṽ^bu_k(X;b,r,w)` of `C3/R5_WTrickBU` is
  bounded by the right side of `eq:fubini-peluse` for the concrete `Λ̃_j`, `f` of R5 (a bridge
  from R5's ℕ-indexed definitions to R6's ℤ-indexed statement).
* `U1sq`, `U1sq_sqrt_add_le` — the local `U¹_{q[L]}` seminorm (squared), with the triangle
  inequality used at l.548.
* `peluse_to_U1` — **node R11** (l.546–548): from Peluse's conclusion
  `N_*⁻¹ ∑_n |E_{z∈[N']} g(n+qz)| ≥ c₀` for a `1`-bounded `g` supported on `[N_*]`, averaging
  over subintervals of length `L_0` and Cauchy–Schwarz give `√2 · ‖g‖_{U¹_{q[L_0]}} ≥ c₀ - 2L_0/N'`.
* `vbuSmall_k_of_nodes` — **node R15** for one `k`: `max_{(b,r) adm} Ṽ^bu_k = o(1)` uniformly in
  `X^η ≤ H ≤ X^{1/d}`, from the statements of the child nodes, each a named `Prop` in the concrete
  objects of the paper (`NodeHyps`):
  - `SecondMoment` (Selberg's upper sieve, used in step 2 as in R7),
  - `TransferT1` (R9 applied to `G_j = F_{j,u}^{(y)}`, whose admissibility is R8),
  - `PeluseStep` (R10: Peluse [Pel20, Thm 3.3] applied to the `1`-bounded models),
  - `ParsevalSum` (R13 together with the boundary-strip bound and the change of variables),
  - the choice of `κ(d)` (R14's hierarchy `D_*/κ > B_Pel + 1`, `2D_*/κ > C_Pel + 2`).
  The pigeonhole of R12 is replaced by a union bound over the `Q_Pel · B_Pel` pairs `(q', b)`,
  which is the same counting argument written forwards.
* `vbuGoal_of_nodes` — `D.VbuGoal` (the conclusion of R15 that `D/R16_Assembly` assumes) from
  the node statements for every `k`.
-/

open Finset Filter Topology Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3

namespace H4P.HL.D.R15

/-! ## The objects of l.515–527 for one admissible pair -/

/-- `X' = X / W`. -/
noncomputable def Xp (w : ℕ) (X : ℝ) : ℝ := X / primorial w

/-- `H' = ⌊H / W⌋`. -/
noncomputable def Hp (w H : ℕ) : ℕ := ⌊(H : ℝ) / primorial w⌋₊

/-- `N_* = W^{d-1} (H_*')^d`, `H_*' = 2H'`. -/
noncomputable def Ns (d w H : ℕ) : ℕ := primorial w ^ (d - 1) * (2 * Hp w H) ^ d

/-- `Λ̃_j` on `ℤ`, with `Λ̃_0` cut to `(X', 2X']` (as at l.337: "`Λ̃_0` supported on
`(X', 2X']`"). -/
noncomputable def LtZ (w b r : ℕ) (X : ℝ) (j : ℕ) (z : ℤ) : ℝ :=
  if j = 0 then (if z ∈ xWin (Xp w X) then LamTilde w b r 0 z.toNat else 0)
  else LamTilde w b r j z.toNat

/-- `f(n) = (Λ̃_k(n) - 1) 1_{(X', C_d X']}(n)` on `ℤ` (it vanishes for `n ≤ 0`). -/
noncomputable def fZ (d k w b r : ℕ) (X : ℝ) (z : ℤ) : ℝ := C3.R5BU.fbu d k w b r X z.toNat

/-- `Λ^{N_*,H_*'}_{P_k,…,P_d}(F_{0,u}^{(y)}, F_{k,u}^{(y)}, …, F_{d,u}^{(y)})`, the summand of
`eq:fubini-peluse` (l.525). -/
noncomputable def Phi (d k w : ℕ) (X : ℝ) (H b r : ℕ) (y u : ℤ) : ℝ :=
  pelOp (Ns d w H) (2 * Hp w H) (Icc k d) (Ppoly (primorial w) r)
    (locU (Ns d w H) (fun z => LtZ w b r X 0 z * LtZ w b r X 0 (z + y)) u)
    (fun j => locU (Ns d w H) (Fy k (fZ d k w b r X) (LtZ w b r X) y j) u)

/-- `F_{k,u}^{(y)}(n) = f(u+n) f(u+n+y) 1_{[N_*]}(n)` (l.527). -/
noncomputable def FkU (d k w : ℕ) (X : ℝ) (H b r : ℕ) (y u : ℤ) : ℤ → ℝ :=
  locU (Ns d w H) (Fy k (fZ d k w b r X) (LtZ w b r X) y k) u

/-- The right side of `eq:fubini-peluse` without the factor `4`:
`X'^{-1} ∑_{|y|<X'} X'^{-1} ∑_{u ∈ (X'-N_*, 2X']} Λ(…)`. -/
noncomputable def RHS (d k w : ℕ) (X : ℝ) (H b r : ℕ) : ℝ :=
  (1 / Xp w X) * ∑ y ∈ yWin (Xp w X), (1 / Xp w X) * ∑ u ∈ uWin (Xp w X) (Ns d w H),
    Phi d k w X H b r y u

/-! ## Step 1: the bridge from R5's `Ṽ^bu_k` to R6's `eq:fubini-peluse` -/

theorem Pj_cast (w r j m : ℕ) (hj : j ≠ 0) :
    ((Pj w r j m : ℕ) : ℤ) = Ppoly (primorial w) r j m := by
  unfold Pj Ppoly
  simp only [shift, hj, ite_false]
  have hle : r ^ j ≤ (primorial w * m + r) ^ j := Nat.pow_le_pow_left (by omega) j
  rw [Int.natCast_ediv, Nat.cast_sub hle]
  push_cast
  rfl

theorem win_cast (X' : ℝ) (hX : 0 < X') :
    (win X').map Nat.castEmbedding = xWin X' := by
  ext z
  simp only [win, xWin, Finset.mem_map, mem_Ioc, Nat.castEmbedding_apply]
  rw [← Int.natCast_floor_eq_floor hX.le, ← Int.natCast_floor_eq_floor (by linarith : (0:ℝ) ≤ 2 * X')]
  constructor
  · rintro ⟨a, ⟨h1, h2⟩, rfl⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨z.toNat, ⟨?_, ?_⟩, ?_⟩
    · have : (0 : ℤ) ≤ z := le_trans (Int.natCast_nonneg _) h1.le
      omega
    · omega
    · have : (0 : ℤ) ≤ z := le_trans (Int.natCast_nonneg _) h1.le
      exact Int.toNat_of_nonneg this

/-- **Step 1 (l.515–527) for R5's objects.** For `X > 0`, `1 ≤ r ≤ W`, `2 ≤ d`, `1 ≤ k ≤ d`
and `H' ≥ 3`, `Ṽ^bu_k(X;b,r,w) ≤ 4 · RHS`, where `RHS` is the right side of
`eq:fubini-peluse` for the concrete `Λ̃_j` and `f` of `C3/R5_WTrickBU`. -/
theorem Vbu_le_fubini (d k w : ℕ) (X : ℝ) (hX : 0 < X) (H b r : ℕ) (hr : 1 ≤ r)
    (hrW : r ≤ primorial w) (hd : 2 ≤ d) (hk : 1 ≤ k) (hkd : k ≤ d) (hH : 3 ≤ Hp w H) :
    C3.R5BU.Vbu d k w X H b r ≤ 4 * RHS d k w X H b r := by
  have hW : (0 : ℝ) < primorial w := by exact_mod_cast HL2a.primorial_pos w
  have hX' : 0 < Xp w X := div_pos hX hW
  have hF := fubini_peluse (Xp w X) hX' (primorial w) r hr hrW d k hd hkd (Hp w H) hH
    (LtZ w b r X) (fZ d k w b r X) (fun n hn => by simp [LtZ, hn])
  have hk0 : k ≠ 0 := by omega
  -- identify the inner sums
  have hinner : ∀ m, ∑ x' ∈ win (Xp w X), LamTilde w b r 0 x' *
        C3.R5BU.fbu d k w b r X (x' + Pj w r k m) *
          ∏ j ∈ Ioc k d, LamTilde w b r j (x' + Pj w r j m) =
      ∑ x ∈ xWin (Xp w X), LtZ w b r X 0 x * fZ d k w b r X (x + Ppoly (primorial w) r k m) *
          ∏ j ∈ Ioc k d, LtZ w b r X j (x + Ppoly (primorial w) r j m) := by
    intro m
    rw [← win_cast _ hX', sum_map]
    refine sum_congr rfl fun x hx => ?_
    simp only [Nat.castEmbedding_apply]
    have hxw : ((x : ℕ) : ℤ) ∈ xWin (Xp w X) := by
      rw [← win_cast _ hX']; exact mem_map_of_mem _ hx
    have e0 : LtZ w b r X 0 (x : ℤ) = LamTilde w b r 0 x := by simp [LtZ, hxw]
    have ek : fZ d k w b r X ((x : ℤ) + Ppoly (primorial w) r k m) =
        C3.R5BU.fbu d k w b r X (x + Pj w r k m) := by
      unfold fZ; rw [← Pj_cast w r k m hk0]; congr 1
    have ej : ∀ j ∈ Ioc k d, LtZ w b r X j ((x : ℤ) + Ppoly (primorial w) r j m) =
        LamTilde w b r j (x + Pj w r j m) := by
      intro j hj
      have hj0 : j ≠ 0 := by simp only [mem_Ioc] at hj; omega
      simp only [LtZ, hj0, ite_false]
      rw [← Pj_cast w r j m hj0]; congr 1
    rw [e0, ek, prod_congr rfl ej]
  calc C3.R5BU.Vbu d k w X H b r = (1 / (Hp w H : ℝ)) * ∑ m ∈ Icc 1 (Hp w H),
        ((1 / Xp w X) * ∑ x ∈ xWin (Xp w X), LtZ w b r X 0 x *
          fZ d k w b r X (x + Ppoly (primorial w) r k m) *
          ∏ j ∈ Ioc k d, LtZ w b r X j (x + Ppoly (primorial w) r j m)) ^ 2 := by
        unfold C3.R5BU.Vbu
        refine congrArg _ (sum_congr rfl fun m _ => ?_)
        rw [← hinner m]; rfl
    _ ≤ _ := hF
    _ = 4 * RHS d k w X H b r := by
        unfold RHS Phi Ns
        rw [← mul_assoc]; congr 1; ring

/-! ## The local `U¹_{q[L]}` seminorm

For `g` supported on `[N] = {1,…,N}`, `‖g‖²_{U¹_{q[L]}(ℤ/N_{TZ}ℤ)} = E_{x∈ℤ/N_{TZ}}|E_{t∈[L]} g(x+qt)|²`
(TZ18's local Gowers norm of order `1`). With `N_{TZ} ≥ N + qL` there is no wraparound, and this
equals `(N/N_{TZ}) · U1sq N q L g` below (`N_{TZ} ∈ [8N_*,16N_*]` in the paper, so the two differ
by a factor in `[1/16, 1/8]`). We normalise by `N` and sum over the `x` with a nonzero term. -/

/-- `E_{t∈[L]} g(x + qt)`. -/
noncomputable def avgL (q L : ℕ) (g : ℤ → ℝ) (x : ℤ) : ℝ :=
  (1 / (L : ℝ)) * ∑ t ∈ Icc 1 L, g (x + (q : ℤ) * t)

/-- The `x`-range `[1 - qL, N]`, outside which `avgL q L g x = 0` for `g` supported on `[N]`. -/
def U1win (N q L : ℕ) : Finset ℤ := Icc (1 - ((q * L : ℕ) : ℤ)) N

/-- `‖g‖²_{U¹_{q[L]}}`, normalised by `N`. -/
noncomputable def U1sq (N q L : ℕ) (g : ℤ → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ x ∈ U1win N q L, avgL q L g x ^ 2

theorem U1sq_nonneg (N q L : ℕ) (g : ℤ → ℝ) : 0 ≤ U1sq N q L g := by
  unfold U1sq; positivity

theorem avgL_add (q L : ℕ) (g h : ℤ → ℝ) (x : ℤ) :
    avgL q L (fun n => g n + h n) x = avgL q L g x + avgL q L h x := by
  unfold avgL; rw [sum_add_distrib]; ring

theorem avgL_smul (q L : ℕ) (c : ℝ) (g : ℤ → ℝ) (x : ℤ) :
    avgL q L (fun n => c * g n) x = c * avgL q L g x := by
  unfold avgL; rw [← mul_sum]; ring

/-- Minkowski: `√(∑(a+b)²) ≤ √(∑a²) + √(∑b²)`. -/
theorem sqrt_sum_sq_add_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, a i ^ 2) + Real.sqrt (∑ i ∈ s, b i ^ 2) := by
  have hA : 0 ≤ ∑ i ∈ s, a i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ ∑ i ∈ s, b i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt s a b
  rw [Real.sqrt_le_left (by positivity)]
  have e : ∑ i ∈ s, (a i + b i) ^ 2 =
      ∑ i ∈ s, a i ^ 2 + 2 * ∑ i ∈ s, a i * b i + ∑ i ∈ s, b i ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e, add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
  nlinarith

/-- **Triangle inequality in `U¹_{q[L]}`** (used at l.548). -/
theorem U1sq_sqrt_add_le (N q L : ℕ) (g h : ℤ → ℝ) :
    Real.sqrt (U1sq N q L (fun n => g n + h n)) ≤
      Real.sqrt (U1sq N q L g) + Real.sqrt (U1sq N q L h) := by
  unfold U1sq
  simp only [avgL_add]
  rw [Real.sqrt_mul' _ (sum_nonneg fun _ _ => sq_nonneg _),
    Real.sqrt_mul' _ (sum_nonneg fun _ _ => sq_nonneg _),
    Real.sqrt_mul' _ (sum_nonneg fun _ _ => sq_nonneg _), ← mul_add]
  exact mul_le_mul_of_nonneg_left (sqrt_sum_sq_add_le _ _ _) (Real.sqrt_nonneg _)

theorem U1sq_smul (N q L : ℕ) (c : ℝ) (g : ℤ → ℝ) :
    U1sq N q L (fun n => c * g n) = c ^ 2 * U1sq N q L g := by
  unfold U1sq
  simp only [avgL_smul, mul_pow]
  rw [← mul_sum]; ring

theorem U1sq_neg_sub (N q L : ℕ) (g h : ℤ → ℝ) :
    U1sq N q L (fun n => h n - g n) = U1sq N q L (fun n => g n - h n) := by
  have : (fun n => h n - g n) = fun n => (-1) * (g n - h n) := by funext n; ring
  rw [this, U1sq_smul]; norm_num

/-- `‖C G‖ ≤ ‖F‖ + ‖F - C G‖`, the form used at l.548. -/
theorem sqrt_U1sq_smul_le (N q L : ℕ) (C : ℝ) (F G : ℤ → ℝ) :
    Real.sqrt (U1sq N q L (fun n => C * G n)) ≤
      Real.sqrt (U1sq N q L F) + Real.sqrt (U1sq N q L (fun n => F n - C * G n)) := by
  have h := U1sq_sqrt_add_le N q L F (fun n => C * G n - F n)
  have e : (fun n => F n + (C * G n - F n)) = fun n => C * G n := by funext n; ring
  rw [e, U1sq_neg_sub] at h
  exact h

/-! ## Node R11: from Peluse's conclusion to a `U¹_{q[L_0]}` lower bound (l.546–548)

"Averaging `[N'(y,u)]` over overlapping subintervals of length `L_0` (boundary error
`O(L_0/N') = o(1)`) and applying Cauchy–Schwarz in `n` … gives
`‖F̃_{k,u}^{(y)}‖_{U¹_{q[L_0]}} ≫ δ^{C_0(d)}`." -/

/-- Shifting an `ℤ`-indexed sum: if `φ` vanishes off `T`, then `∑_{n∈S} |φ(n+c)| ≤ ∑_{x∈T} |φ x|`. -/
theorem sum_abs_shift_le (S T : Finset ℤ) (φ : ℤ → ℝ) (c : ℤ) (hφ : ∀ x, x ∉ T → φ x = 0) :
    ∑ n ∈ S, |φ (n + c)| ≤ ∑ x ∈ T, |φ x| := by
  classical
  have e : ∑ n ∈ S, |φ (n + c)| = ∑ x ∈ S.map (addRightEmbedding c), |φ x| := by
    rw [sum_map]; rfl
  rw [e, ← sum_filter_of_ne (p := fun x => x ∈ T) (fun x _ hx => by
    by_contra h; exact hx (by rw [hφ x h, abs_zero]))]
  exact sum_le_sum_of_subset_of_nonneg (fun x hx => (mem_filter.1 hx).2)
    fun _ _ _ => abs_nonneg _

/-- A `1`-bounded `g` supported on `[N]`: `∑_{n∈S} |g(n+c)| ≤ N`. -/
theorem sum_abs_shift_le_N (N : ℕ) (S : Finset ℤ) (g : ℤ → ℝ) (c : ℤ)
    (hg1 : ∀ n, |g n| ≤ 1) (hgs : ∀ n, n ∉ Icc (1 : ℤ) N → g n = 0) :
    ∑ n ∈ S, |g (n + c)| ≤ N := by
  refine (sum_abs_shift_le S (Icc 1 N) g c hgs).trans ?_
  calc ∑ x ∈ Icc (1 : ℤ) N, |g x| ≤ ∑ _x ∈ Icc (1 : ℤ) N, (1 : ℝ) := sum_le_sum fun x _ => hg1 x
    _ = N := by simp

theorem avgL_eq_zero (N q L : ℕ) (g : ℤ → ℝ) (hgs : ∀ n, n ∉ Icc (1 : ℤ) N → g n = 0)
    (x : ℤ) (hx : x ∉ U1win N q L) : avgL q L g x = 0 := by
  unfold avgL
  rw [sum_eq_zero, mul_zero]
  intro t ht
  apply hgs
  simp only [U1win, mem_Icc, not_and_or, not_le] at hx ⊢
  simp only [mem_Icc] at ht
  have hq : (0 : ℤ) ≤ q := Int.natCast_nonneg q
  have h1 : (q : ℤ) * t ≤ (q : ℤ) * L := by
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht.2) hq
  have h2 : (0 : ℤ) ≤ (q : ℤ) * t := mul_nonneg hq (by positivity)
  push_cast at hx
  rcases hx with hx | hx
  · left; linarith
  · right; linarith

/-- The window-averaging identity behind "averaging `[N']` over subintervals of length `L`":
for `1 ≤ t`, `∑_{z∈[1,N']} a z - ∑_{s<N'} a(s+t) = ∑_{z∈[1,t)} a z - ∑_{z∈[N'+1,N'+t)} a z`. -/
theorem window_shift (a : ℕ → ℝ) (N' t : ℕ) (ht : 1 ≤ t) :
    ∑ z ∈ Icc 1 N', a z - ∑ s ∈ range N', a (s + t) =
      ∑ z ∈ Ico 1 t, a z - ∑ z ∈ Ico (N' + 1) (N' + t), a z := by
  have e1 : ∑ s ∈ range N', a (s + t) = ∑ z ∈ Ico t (N' + t), a z := by
    rw [sum_Ico_eq_sum_range]
    rw [show N' + t - t = N' by omega]
    exact sum_congr rfl fun s _ => by rw [add_comm]
  have e2 : ∑ z ∈ Icc 1 N', a z = ∑ z ∈ Ico 1 (N' + 1), a z := rfl
  have h3 := sum_Ico_consecutive a (show 1 ≤ t from ht) (show t ≤ N' + t by omega)
  have h4 := sum_Ico_consecutive a (show 1 ≤ N' + 1 by omega) (show N' + 1 ≤ N' + t by omega)
  rw [e1, e2]
  linarith

/-- Per-`n` estimate: `|E_{z∈[N']} a z| ≤ N'⁻¹ ∑_{s<N'} |E_{t∈[L]} a(s+t)| + N'⁻¹ E`, with
`E = ∑_{z∈[1,L+1)} |a z| + ∑_{z∈[N'+1,N'+L+1)} |a z|`. -/
theorem abs_avg_le_windows (a : ℕ → ℝ) (N' L : ℕ) (hN : 1 ≤ N') (hL : 1 ≤ L) :
    |(1 / (N' : ℝ)) * ∑ z ∈ Icc 1 N', a z| ≤
      (1 / (N' : ℝ)) * ∑ s ∈ range N', |(1 / (L : ℝ)) * ∑ t ∈ Icc 1 L, a (s + t)| +
        (1 / (N' : ℝ)) * (∑ z ∈ Ico 1 (L + 1), |a z| + ∑ z ∈ Ico (N' + 1) (N' + L + 1), |a z|) := by
  set E := ∑ z ∈ Ico 1 (L + 1), |a z| + ∑ z ∈ Ico (N' + 1) (N' + L + 1), |a z|
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hNpos : (0 : ℝ) < N' := by exact_mod_cast hN
  -- `L ∑_z a z = ∑_t ∑_s a(s+t) + ∑_t D_t`
  have hD : ∀ t ∈ Icc 1 L, |∑ z ∈ Icc 1 N', a z - ∑ s ∈ range N', a (s + t)| ≤ E := by
    intro t ht
    have ht' := mem_Icc.1 ht
    rw [window_shift a N' t ht'.1]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · refine (abs_sum_le_sum_abs _ _).trans ?_
      exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl (by omega))
        fun _ _ _ => abs_nonneg _
    · refine (abs_sum_le_sum_abs _ _).trans ?_
      exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl (by omega))
        fun _ _ _ => abs_nonneg _
  have hsplit : (L : ℝ) * ∑ z ∈ Icc 1 N', a z =
      ∑ s ∈ range N', ∑ t ∈ Icc 1 L, a (s + t) +
        ∑ t ∈ Icc 1 L, (∑ z ∈ Icc 1 N', a z - ∑ s ∈ range N', a (s + t)) := by
    rw [sum_sub_distrib, sum_comm (s := range N')]
    simp
  have hmain : (1 / (N' : ℝ)) * ∑ z ∈ Icc 1 N', a z =
      (1 / (N' : ℝ)) * ∑ s ∈ range N', (1 / (L : ℝ)) * ∑ t ∈ Icc 1 L, a (s + t) +
        (1 / (N' : ℝ)) * ((1 / (L : ℝ)) *
          ∑ t ∈ Icc 1 L, (∑ z ∈ Icc 1 N', a z - ∑ s ∈ range N', a (s + t))) := by
    rw [← mul_sum, ← mul_add, ← mul_add]
    congr 1
    field_simp
    linarith [hsplit]
  rw [hmain]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
  · rw [abs_mul, abs_of_pos (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [abs_mul, abs_of_pos (by positivity)]
    calc (1 / (L : ℝ)) * |∑ t ∈ Icc 1 L, (∑ z ∈ Icc 1 N', a z - ∑ s ∈ range N', a (s + t))|
        ≤ (1 / (L : ℝ)) * ∑ _t ∈ Icc 1 L, E :=
          mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hD))
            (by positivity)
      _ = E := by simp; field_simp

/-- **Node R11 (l.546–548).** Let `g` be `1`-bounded and supported on `[N]`, `q, L, N' ≥ 1`
with `qL ≤ N`, and `S` any finite set of `n`. Then
`N⁻¹ ∑_{n∈S} |E_{z∈[N']} g(n+qz)| ≤ √2 · ‖g‖_{U¹_{q[L]}} + 2L/N'`.
So Peluse's lower bound `≥ c₀` gives `‖g‖_{U¹_{q[L_0]}} ≥ (c₀ - 2L_0/N')/√2`. -/
theorem peluse_to_U1 (N q L N' : ℕ) (hN : 1 ≤ N) (hL : 1 ≤ L) (hN' : 1 ≤ N')
    (hqL : q * L ≤ N) (g : ℤ → ℝ) (hg1 : ∀ n, |g n| ≤ 1)
    (hgs : ∀ n, n ∉ Icc (1 : ℤ) N → g n = 0) (S : Finset ℤ) :
    (1 / (N : ℝ)) * ∑ n ∈ S, |(1 / (N' : ℝ)) * ∑ z ∈ Icc 1 N', g (n + (q : ℤ) * z)| ≤
      Real.sqrt 2 * Real.sqrt (U1sq N q L g) + 2 * L / N' := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN'pos : (0 : ℝ) < N' := by exact_mod_cast hN'
  set A := avgL q L g
  -- per `n`
  have hper : ∀ n ∈ S, |(1 / (N' : ℝ)) * ∑ z ∈ Icc 1 N', g (n + (q : ℤ) * z)| ≤
      (1 / (N' : ℝ)) * ∑ s ∈ range N', |A (n + (q : ℤ) * s)| +
        (1 / (N' : ℝ)) * (∑ z ∈ Ico 1 (L + 1), |g (n + (q : ℤ) * z)| +
          ∑ z ∈ Ico (N' + 1) (N' + L + 1), |g (n + (q : ℤ) * z)|) := by
    intro n _
    have h := abs_avg_le_windows (fun z => g (n + (q : ℤ) * z)) N' L hN' hL
    refine h.trans (le_of_eq ?_)
    congr 2
    refine sum_congr rfl fun s _ => ?_
    simp only [A, avgL]
    congr 2
    refine sum_congr rfl fun t _ => ?_
    congr 1; push_cast; ring
  have hsum := sum_le_sum hper
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  -- main part
  have hmainS : ∑ n ∈ S, ∑ s ∈ range N', |A (n + (q : ℤ) * s)| ≤
      N' * ∑ x ∈ U1win N q L, |A x| := by
    rw [sum_comm]
    calc ∑ s ∈ range N', ∑ n ∈ S, |A (n + (q : ℤ) * s)|
        ≤ ∑ _s ∈ range N', ∑ x ∈ U1win N q L, |A x| :=
          sum_le_sum fun s _ => sum_abs_shift_le S _ A _ (avgL_eq_zero N q L g hgs)
      _ = N' * ∑ x ∈ U1win N q L, |A x| := by simp
  -- boundary part
  have hbdS : ∑ n ∈ S, (∑ z ∈ Ico 1 (L + 1), |g (n + (q : ℤ) * z)| +
      ∑ z ∈ Ico (N' + 1) (N' + L + 1), |g (n + (q : ℤ) * z)|) ≤ 2 * L * N := by
    rw [sum_add_distrib, sum_comm, sum_comm (s := S)]
    have h1 : ∑ z ∈ Ico 1 (L + 1), ∑ n ∈ S, |g (n + (q : ℤ) * z)| ≤ L * N := by
      calc _ ≤ ∑ _z ∈ Ico 1 (L + 1), (N : ℝ) :=
            sum_le_sum fun z _ => sum_abs_shift_le_N N S g _ hg1 hgs
        _ = L * N := by simp
    have h2 : ∑ z ∈ Ico (N' + 1) (N' + L + 1), ∑ n ∈ S, |g (n + (q : ℤ) * z)| ≤ L * N := by
      calc _ ≤ ∑ _z ∈ Ico (N' + 1) (N' + L + 1), (N : ℝ) :=
            sum_le_sum fun z _ => sum_abs_shift_le_N N S g _ hg1 hgs
        _ = L * N := by simp
    linarith
  -- Cauchy–Schwarz
  have hcard : ((#(U1win N q L) : ℕ) : ℝ) ≤ 2 * N := by
    have : #(U1win N q L) = N + q * L := by
      unfold U1win; rw [Int.card_Icc]; omega
    rw [this]; push_cast
    have : ((q * L : ℕ) : ℝ) ≤ N := by exact_mod_cast hqL
    push_cast at this; linarith
  have hcs := sum_abs_le_sqrt_card_mul (U1win N q L) A
  have hU : ∑ x ∈ U1win N q L, A x ^ 2 = N * U1sq N q L g := by
    unfold U1sq; field_simp; rfl
  rw [hU] at hcs
  have hfin : (1 / (N : ℝ)) * ∑ x ∈ U1win N q L, |A x| ≤
      Real.sqrt 2 * Real.sqrt (U1sq N q L g) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hNpos]
    calc ∑ x ∈ U1win N q L, |A x|
        ≤ Real.sqrt (#(U1win N q L)) * Real.sqrt (N * U1sq N q L g) := hcs
      _ ≤ Real.sqrt (2 * N) * Real.sqrt (N * U1sq N q L g) := by gcongr
      _ = Real.sqrt 2 * Real.sqrt (U1sq N q L g) * N := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul hNpos.le]
          have := Real.mul_self_sqrt hNpos.le
          calc Real.sqrt 2 * Real.sqrt N * (Real.sqrt N * Real.sqrt (U1sq N q L g))
              = Real.sqrt 2 * Real.sqrt (U1sq N q L g) * (Real.sqrt N * Real.sqrt N) := by ring
            _ = _ := by rw [this]
  calc (1 / (N : ℝ)) * ∑ n ∈ S, |(1 / (N' : ℝ)) * ∑ z ∈ Icc 1 N', g (n + (q : ℤ) * z)|
      ≤ (1 / (N : ℝ)) * ((1 / (N' : ℝ)) * (N' * ∑ x ∈ U1win N q L, |A x|) +
          (1 / (N' : ℝ)) * (2 * L * N)) := by
        refine mul_le_mul_of_nonneg_left (hsum.trans (add_le_add ?_ ?_)) (by positivity)
        · exact mul_le_mul_of_nonneg_left hmainS (by positivity)
        · exact mul_le_mul_of_nonneg_left hbdS (by positivity)
    _ = (1 / (N : ℝ)) * ∑ x ∈ U1win N q L, |A x| + 2 * L / N' := by
        field_simp
    _ ≤ _ := by linarith [hfin]

/-! ## The counting core of the contradiction (l.531–558), on finite sets -/

/-- Markov on a finite set: `σ · #{p : σ ≤ f p} ≤ ∑ f` for `f ≥ 0`. -/
theorem card_filter_le_sum_div {α : Type*} (s : Finset α) (f : α → ℝ) (hf : ∀ p ∈ s, 0 ≤ f p)
    (σ : ℝ) : σ * ((#(s.filter fun p => σ ≤ f p) : ℕ) : ℝ) ≤ ∑ p ∈ s, f p := by
  classical
  calc σ * ((#(s.filter fun p => σ ≤ f p) : ℕ) : ℝ) = ∑ _p ∈ s.filter (fun p => σ ≤ f p), σ := by
        simp [mul_comm]
    _ ≤ ∑ p ∈ s.filter (fun p => σ ≤ f p), f p := sum_le_sum fun p hp => (mem_filter.1 hp).2
    _ ≤ ∑ p ∈ s, f p := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun p hp _ => hf p hp

/-- **Union bound replacing the pigeonhole of R12 (l.550–552).** If every `p` in `B ⊆ S` has some
`(q', b') ∈ [1,Q] × [1,B₀]` with `σ ≤ U p q' b'`, and `∑_{p∈S} U p q' b' ≤ M` for each `(q',b')`,
then `σ · #B ≤ Q B₀ M`. -/
theorem card_bad_le {α : Type*} [DecidableEq α] (S B : Finset α) (hBS : B ⊆ S) (Q B₀ : ℕ)
    (U : α → ℕ → ℕ → ℝ) (hU : ∀ p ∈ S, ∀ q b, 0 ≤ U p q b) (σ M : ℝ) (hσ : 0 < σ)
    (hcov : ∀ p ∈ B, ∃ q ∈ Icc 1 Q, ∃ b ∈ Icc 1 B₀, σ ≤ U p q b)
    (hsum : ∀ q ∈ Icc 1 Q, ∀ b ∈ Icc 1 B₀, ∑ p ∈ S, U p q b ≤ M) :
    σ * ((#B : ℕ) : ℝ) ≤ Q * B₀ * M := by
  classical
  have hsub : B ⊆ (Icc 1 Q ×ˢ Icc 1 B₀).biUnion
      (fun qb => S.filter fun p => σ ≤ U p qb.1 qb.2) := by
    intro p hp
    obtain ⟨q, hq, b, hb, h⟩ := hcov p hp
    exact mem_biUnion.2 ⟨(q, b), mem_product.2 ⟨hq, hb⟩, mem_filter.2 ⟨hBS hp, h⟩⟩
  have hc := (card_le_card hsub).trans card_biUnion_le
  have hc' : ((#B : ℕ) : ℝ) ≤ ∑ qb ∈ Icc 1 Q ×ˢ Icc 1 B₀,
      ((#(S.filter fun p => σ ≤ U p qb.1 qb.2) : ℕ) : ℝ) := by exact_mod_cast hc
  calc σ * ((#B : ℕ) : ℝ) ≤ σ * ∑ qb ∈ Icc 1 Q ×ˢ Icc 1 B₀,
        ((#(S.filter fun p => σ ≤ U p qb.1 qb.2) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hc' hσ.le
    _ = ∑ qb ∈ Icc 1 Q ×ˢ Icc 1 B₀, σ * ((#(S.filter fun p => σ ≤ U p qb.1 qb.2) : ℕ) : ℝ) :=
        mul_sum _ _ _
    _ ≤ ∑ _qb ∈ Icc 1 Q ×ˢ Icc 1 B₀, M := by
        refine sum_le_sum fun qb hqb => ?_
        have hqb' := mem_product.1 hqb
        exact (card_filter_le_sum_div S _ (fun p hp => hU p hp _ _) σ).trans
          (hsum _ hqb'.1 _ hqb'.2)
    _ = Q * B₀ * M := by simp

/-- Cauchy–Schwarz against the second moment: for `S ⊆ T`, `∑_S |Φ| ≤ √#S · √(∑_T Φ²)`. -/
theorem sum_abs_le_of_subset {α : Type*} (S T : Finset α) (hST : S ⊆ T) (Φ : α → ℝ) :
    ∑ p ∈ S, |Φ p| ≤ Real.sqrt (#S) * Real.sqrt (∑ p ∈ T, Φ p ^ 2) := by
  refine (sum_abs_le_sqrt_card_mul S Φ).trans ?_
  gcongr

/-- **The split of l.531–553 on finite sets.** With `Y ⊇ E`, `U`, the second moment
`∑_{Y×U} Φ² ≤ C X'²`, `#Y #U ≤ K₀ X'²`, `#E #U ≤ e₁ X'²` and `#{(y,u) ∈ (Y∖E)×U : |Φ| ≥ δ} ≤ e₂ X'²`:
`X'⁻² ∑_{y∈Y} ∑_{u∈U} Φ(y,u) ≤ √(e₁ C) + δ K₀ + √(e₂ C)`. -/
theorem split_bound (Y E U : Finset ℤ) (hEY : E ⊆ Y) (Φ : ℤ → ℤ → ℝ) (X' C K₀ e₁ e₂ δ : ℝ)
    (hX : 0 < X') (hδ : 0 ≤ δ) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (hSM : ∑ y ∈ Y, ∑ u ∈ U, Φ y u ^ 2 ≤ C * X' ^ 2)
    (hYU : ((#Y : ℕ) : ℝ) * #U ≤ K₀ * X' ^ 2) (hEU : ((#E : ℕ) : ℝ) * #U ≤ e₁ * X' ^ 2)
    (hbad : (((((Y \ E) ×ˢ U).filter fun p => δ ≤ |Φ p.1 p.2|) : Finset (ℤ × ℤ)).card : ℝ) ≤
      e₂ * X' ^ 2) :
    (1 / X' ^ 2) * ∑ y ∈ Y, ∑ u ∈ U, Φ y u ≤
      Real.sqrt (e₁ * C) + δ * K₀ + Real.sqrt (e₂ * C) := by
  classical
  set F : ℤ × ℤ → ℝ := fun p => Φ p.1 p.2
  set Bd := ((Y \ E) ×ˢ U).filter fun p => δ ≤ |F p|
  have hC : 0 ≤ C := by
    have : 0 ≤ ∑ y ∈ Y, ∑ u ∈ U, Φ y u ^ 2 :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    have h2 : 0 < X' ^ 2 := by positivity
    by_contra hc; push_neg at hc; nlinarith
  have hSM' : ∑ p ∈ Y ×ˢ U, F p ^ 2 ≤ C * X' ^ 2 := by rw [sum_product]; exact hSM
  have hYsplit : Y ×ˢ U = E ×ˢ U ∪ (Y \ E) ×ˢ U := by
    rw [← union_product, union_sdiff_of_subset hEY]
  have hdisj : Disjoint (E ×ˢ U) ((Y \ E) ×ˢ U) :=
    disjoint_product.2 (Or.inl disjoint_sdiff)
  have hsum : ∑ y ∈ Y, ∑ u ∈ U, Φ y u ≤
      ∑ p ∈ E ×ˢ U, |F p| + δ * (#Y * #U) + ∑ p ∈ Bd, |F p| := by
    rw [← sum_product' (f := fun y u => Φ y u)]
    change ∑ p ∈ Y ×ˢ U, F p ≤ _
    rw [hYsplit, sum_union hdisj]
    have h1 : ∑ p ∈ E ×ˢ U, F p ≤ ∑ p ∈ E ×ˢ U, |F p| := sum_le_sum fun _ _ => le_abs_self _
    have h2 : ∑ p ∈ (Y \ E) ×ˢ U, F p ≤ δ * (#Y * #U) + ∑ p ∈ Bd, |F p| := by
      rw [← sum_filter_add_sum_filter_not ((Y \ E) ×ˢ U) (fun p => δ ≤ |F p|)]
      have ha : ∑ p ∈ Bd, F p ≤ ∑ p ∈ Bd, |F p| := sum_le_sum fun _ _ => le_abs_self _
      have hb : ∑ p ∈ ((Y \ E) ×ˢ U).filter (fun p => ¬ δ ≤ |F p|), F p ≤ δ * (#Y * #U) := by
        calc _ ≤ ∑ _p ∈ ((Y \ E) ×ˢ U).filter (fun p => ¬ δ ≤ |F p|), δ := by
              refine sum_le_sum fun p hp => ?_
              have := (mem_filter.1 hp).2; push_neg at this
              exact (le_abs_self _).trans this.le
          _ ≤ ∑ _p ∈ Y ×ˢ U, δ := by
              refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hδ
              exact (filter_subset _ _).trans (product_subset_product_left sdiff_subset)
          _ = δ * (#Y * #U) := by simp [card_product]; ring
      linarith
    linarith
  have hE : ∑ p ∈ E ×ˢ U, |F p| ≤ Real.sqrt (e₁ * C) * X' ^ 2 := by
    refine (sum_abs_le_of_subset _ _ (product_subset_product_left hEY) F).trans ?_
    calc Real.sqrt (#(E ×ˢ U)) * Real.sqrt (∑ p ∈ Y ×ˢ U, F p ^ 2)
        ≤ Real.sqrt (e₁ * X' ^ 2) * Real.sqrt (C * X' ^ 2) := by
          gcongr
          rw [card_product]; push_cast; exact hEU
      _ = Real.sqrt (e₁ * C) * X' ^ 2 := by
          rw [← Real.sqrt_mul (by positivity),
            show e₁ * X' ^ 2 * (C * X' ^ 2) = (e₁ * C) * (X' ^ 2) ^ 2 by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hB : ∑ p ∈ Bd, |F p| ≤ Real.sqrt (e₂ * C) * X' ^ 2 := by
    have hBsub : Bd ⊆ Y ×ˢ U :=
      (filter_subset _ _).trans (product_subset_product_left sdiff_subset)
    refine (sum_abs_le_of_subset _ _ hBsub F).trans ?_
    calc Real.sqrt (#Bd) * Real.sqrt (∑ p ∈ Y ×ˢ U, F p ^ 2)
        ≤ Real.sqrt (e₂ * X' ^ 2) * Real.sqrt (C * X' ^ 2) := by gcongr
      _ = Real.sqrt (e₂ * C) * X' ^ 2 := by
          rw [← Real.sqrt_mul (by positivity),
            show e₂ * X' ^ 2 * (C * X' ^ 2) = (e₂ * C) * (X' ^ 2) ^ 2 by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hX2 : 0 < X' ^ 2 := by positivity
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hX2]
  have : δ * (((#Y : ℕ) : ℝ) * #U) ≤ δ * K₀ * X' ^ 2 := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hYU hδ
  nlinarith

/-! ## Size facts for large `X` -/

theorem ev_logs (η : ℝ) (hη : 0 < η) (e : ℝ) :
    ∀ᶠ X : ℝ in atTop, 1 ≤ Real.log X ∧ Real.log X ^ 2 ≤ X ∧
      4 * Real.log X ^ (e + 1) ≤ X ^ η := by
  have h2 := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) one_pos).bound one_pos
  have h3 := (isLittleO_log_rpow_rpow_atTop (e + 1) hη).bound (by norm_num : (0 : ℝ) < 1 / 4)
  filter_upwards [h2, h3, tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℝ)]
    with X hX2 hX3 hlog hX1
  have hlog0 : 0 ≤ Real.log X := by linarith
  refine ⟨hlog, ?_, ?_⟩
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, Real.rpow_one,
      abs_of_nonneg (by positivity), abs_of_nonneg (by linarith)] at hX2
    have : Real.log X ^ (2 : ℝ) = Real.log X ^ 2 := by exact_mod_cast Real.rpow_natCast _ 2
    calc Real.log X ^ 2 = Real.log X ^ (2 : ℝ) := this.symm
      _ ≤ X := hX2
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog0 _),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hX3
    linarith

/-- The deterministic size facts at one `(X, H)` (`W ≤ log X`, `X^η ≤ H ≤ X^{1/d}`). -/
theorem inst_facts (d : ℕ) (hd : 1 ≤ d) (X η e : ℝ) (he : 0 ≤ e) (w H : ℕ)
    (hlog : 1 ≤ Real.log X) (h2 : Real.log X ^ 2 ≤ X) (h3 : 4 * Real.log X ^ (e + 1) ≤ X ^ η)
    (hW : (primorial w : ℝ) ≤ Real.log X) (hH1 : X ^ η ≤ (H : ℝ))
    (hH2 : (H : ℝ) ≤ X ^ (1 / (d : ℝ))) :
    0 < X ∧ 1 ≤ Xp w X ∧ (primorial w : ℝ) ≤ Xp w X ∧ 3 ≤ Hp w H ∧
      (primorial w : ℝ) ^ e ≤ 2 * (Hp w H : ℝ) ∧ (Ns d w H : ℝ) ≤ 2 ^ d * Xp w X ∧
      1 ≤ Ns d w H := by
  set W : ℝ := ((primorial w : ℕ) : ℝ) with hWdef
  have hW1 : 1 ≤ W := by
    have := HL2a.primorial_pos w
    rw [hWdef]; exact_mod_cast this
  have hW0 : 0 < W := by linarith
  have hL0 : 0 < Real.log X := by linarith
  have hX1 : 1 ≤ X := by nlinarith
  have hX0 : 0 < X := by linarith
  -- `X' ≥ log X`
  have hXp : Real.log X ≤ Xp w X := by
    unfold Xp; rw [le_div_iff₀ hW0]
    calc Real.log X * W ≤ Real.log X * Real.log X := mul_le_mul_of_nonneg_left hW hL0.le
      _ = Real.log X ^ 2 := by ring
      _ ≤ X := h2
  -- `H/W ≥ 4 W^e`
  have hlogpow : Real.log X ^ (e + 1) = Real.log X ^ e * Real.log X :=
    Real.rpow_add_one hL0.ne' e
  have hWe : W ^ e ≤ Real.log X ^ e := Real.rpow_le_rpow hW0.le hW he
  have hHW : 4 * W ^ e ≤ (H : ℝ) / W := by
    rw [le_div_iff₀ hW0]
    calc 4 * W ^ e * W ≤ 4 * Real.log X ^ e * Real.log X := by
          have : 0 ≤ W ^ e := Real.rpow_nonneg hW0.le e
          have : 0 ≤ Real.log X ^ e := Real.rpow_nonneg hL0.le e
          gcongr
      _ = 4 * Real.log X ^ (e + 1) := by rw [hlogpow]; ring
      _ ≤ X ^ η := h3
      _ ≤ H := hH1
  have hWe1 : 1 ≤ W ^ e := Real.one_le_rpow hW1 he
  have hHW4 : 4 ≤ (H : ℝ) / W := by linarith
  have hHp3 : 3 ≤ Hp w H := by
    unfold Hp; apply Nat.le_floor; push_cast; linarith
  have hfl : (Hp w H : ℝ) ≤ (H : ℝ) / W := Nat.floor_le (by positivity)
  have hfl2 : (H : ℝ) / W ≤ 2 * (Hp w H : ℝ) := by
    have := Nat.lt_floor_add_one ((H : ℝ) / W)
    unfold Hp; linarith
  -- `H^d ≤ X`
  have hHd : (H : ℝ) ^ d ≤ X := by
    have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
    calc (H : ℝ) ^ d ≤ (X ^ (1 / (d : ℝ))) ^ d := pow_le_pow_left₀ hH0 hH2 d
      _ = X := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
          have : (1 / (d : ℝ)) * d = 1 := by
            have : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
            field_simp
          rw [this, Real.rpow_one]
  refine ⟨hX0, by linarith, by linarith, hHp3, by linarith, ?_, ?_⟩
  · -- `N_* = W^{d-1} (2H')^d ≤ W^{d-1} (2H/W)^d = 2^d H^d / W ≤ 2^d X'`
    unfold Ns Xp
    push_cast
    have hd' : d = (d - 1) + 1 := by omega
    have h2H : (2 * (Hp w H : ℝ)) ^ d ≤ (2 * ((H : ℝ) / W)) ^ d :=
      pow_le_pow_left₀ (by positivity) (by linarith) d
    calc W ^ (d - 1) * (2 * (Hp w H : ℝ)) ^ d ≤ W ^ (d - 1) * (2 * ((H : ℝ) / W)) ^ d :=
          mul_le_mul_of_nonneg_left h2H (by positivity)
      _ = 2 ^ d * ((H : ℝ) ^ d / W) := by
          rw [mul_pow, div_pow]
          conv_lhs => rw [hd']
          rw [pow_succ W (d - 1)]
          field_simp
          rw [← hd']
      _ ≤ 2 ^ d * (X / W) := by gcongr
  · unfold Ns
    have : 1 ≤ primorial w ^ (d - 1) := Nat.one_le_pow _ _ (HL2a.primorial_pos w)
    have : 1 ≤ (2 * Hp w H) ^ d := Nat.one_le_pow _ _ (by omega)
    nlinarith

/-! ## The child-node statements, in the concrete objects of l.515–558 -/

/-- `E_w^cont` at `X' = X/W` (`lem:majorant-m4`, l.456). -/
noncomputable def Ew (w : ℕ) (X : ℝ) : Finset ℤ := EwCont (w : ℝ) (Xp w X)

/-- `L_0 = ⌊A^{-2D_*-k} (H_*')^k⌋`, `A = W^{1/κ}` (`lem:transfer-T1`, l.483). -/
noncomputable def L0 (K : KappaData) (κ : ℝ) (k w H : ℕ) : ℕ :=
  ⌊(primorial w : ℝ) ^ (-((2 * K.Dstar + k) / κ)) * (2 * (Hp w H : ℝ)) ^ k⌋₊

/-- `A^{D_*} = (W^{1/κ})^{D_*}`, the range `1 ≤ q ≤ A^{D_*}` of `lem:transfer-T1`. -/
noncomputable def qMax (K : KappaData) (κ : ℝ) (w : ℕ) : ℝ :=
  ((primorial w : ℝ) ^ (1 / κ)) ^ (K.Dstar : ℝ)

/-- Peluse's operator `Λ^{N_*,H_*'}_{P_k,…,P_d}(G_0, G_k, …, G_d)` (R6's `pelOp`). -/
noncomputable def pelG (d k w H r : ℕ) (G : ℕ → ℤ → ℝ) : ℝ :=
  pelOp (Ns d w H) (2 * Hp w H) (Icc k d) (Ppoly (primorial w) r) (G 0) G

/-- `G_j : ℤ → [-1,1]` supported on `[N]` (the `1`-bounded models of `lem:transfer-T1`). -/
def Bounded1 (N : ℕ) (G : ℕ → ℤ → ℝ) : Prop :=
  (∀ j n, |G j n| ≤ 1) ∧ ∀ j n, n ∉ Icc (1 : ℤ) N → G j n = 0

/-- The data of l.531: `X^η ≤ H ≤ X^{1/d}` and `(b, r)` admissible mod `W(X)` (R5's pairs). -/
def Valid (d : ℕ) (η : ℝ) (w : ℝ → ℕ) (X : ℝ) (H b r : ℕ) : Prop :=
  X ^ η ≤ (H : ℝ) ∧ (H : ℝ) ≤ X ^ (1 / (d : ℝ)) ∧ (r, b) ∈ C3.R5BU.admPairsBU d (w X)

/-- "For all large `X`, uniformly in the data of l.531". -/
def EvU (d : ℕ) (η : ℝ) (w : ℝ → ℕ) (P : ℝ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ H b r : ℕ, Valid d η w X H b r → P X H b r

/-- **Second moment (Selberg's upper sieve, l.534; the hypothesis `hL2` of R7).**
`∑_{|y|<X'} ∑_{u} Λ(F^{(y)}_{·,u})² ≤ C X'²`. -/
def SecondMoment (d k : ℕ) (η : ℝ) (w : ℝ → ℕ) : Prop :=
  ∃ C : ℝ, EvU d η w fun X H b r =>
    ∑ y ∈ yWin (Xp (w X) X), ∑ u ∈ uWin (Xp (w X) X) (Ns d (w X) H),
      Phi d k (w X) X H b r y u ^ 2 ≤ C * Xp (w X) X ^ 2

/-- **Node R9 applied at l.538–543** (`lem:transfer-T1` with `G_j = F_{j,u}^{(y)}`, which are
admissible by R8, `lem:majorant-m4`): there is `C_* > 0` such that for `δ, ε ∈ (0,1]`, for large
`X`, every `y ∉ E_w^cont`, `u ∈ (X'-N_*, 2X']` with `|Λ(F^{(y)}_{·,u})| ≥ δ` has `1`-bounded models
`G̃_j` on `[N_*]` with `|Λ(G̃)| ≥ ½ C_*^{-(d+1)} δ` and
`‖F_{k,u}^{(y)} - C_* G̃_k‖²_{U¹_{q[L_0]}} ≤ ε` for all `1 ≤ q ≤ A^{D_*}`. -/
def TransferT1 (K : KappaData) (κ : ℝ) (d k : ℕ) (η : ℝ) (w : ℝ → ℕ) : Prop :=
  ∃ Cs : ℝ, 0 < Cs ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → EvU d η w fun X H b r =>
    ∀ y ∈ yWin (Xp (w X) X) \ Ew (w X) X, ∀ u ∈ uWin (Xp (w X) X) (Ns d (w X) H),
      δ ≤ |Phi d k (w X) X H b r y u| →
        ∃ G : ℕ → ℤ → ℝ, Bounded1 (Ns d (w X) H) G ∧
          (Cs ^ (d + 1))⁻¹ * δ / 2 ≤ |pelG d k (w X) H r G| ∧
          ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ qMax K κ (w X) →
            U1sq (Ns d (w X) H) q (L0 K κ k (w X) H)
              (fun n => FkU d k (w X) X H b r y u n - Cs * G k n) ≤ ε

/-- **Node R10 (l.545)**: Peluse [Pel20, Thm 3.3] applied to `1`-bounded `G̃_j` on `[N_*]` with
`|Λ(G̃)| ≥ δ` gives `1 ≤ q' ≤ Q_Pel(δ)`, `1 ≤ b ≤ B_Pel`, `N' ≥ c (H_*')^k (δ/W)^{C_Pel}` with
`N_*⁻¹ ∑_n |E_{z∈[N']} G̃_k(n + q' W^b z)| ≥ c₀(δ) > 0`. -/
def PeluseStep (K : KappaData) (d k : ℕ) (η : ℝ) (w : ℝ → ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ Q : ℕ, ∃ c c₀ : ℝ, 0 < c ∧ 0 < c₀ ∧ EvU d η w fun X H _b r =>
    ∀ G : ℕ → ℤ → ℝ, Bounded1 (Ns d (w X) H) G → δ ≤ |pelG d k (w X) H r G| →
      ∃ q' ∈ Icc 1 Q, ∃ b' ∈ Icc 1 ⌊K.Bpel⌋₊, ∃ N' : ℕ, 1 ≤ N' ∧
        c * (2 * (Hp (w X) H : ℝ)) ^ k * (δ / primorial (w X)) ^ K.Cpel ≤ N' ∧
        c₀ ≤ (1 / (Ns d (w X) H : ℝ)) *
          ∑ n ∈ Icc (1 - ((q' * primorial (w X) ^ b' * N' : ℕ) : ℤ)) (Ns d (w X) H),
            |(1 / (N' : ℝ)) * ∑ z ∈ Icc 1 N',
              G k (n + ((q' * primorial (w X) ^ b' : ℕ) : ℤ) * z)|

/-- **Node R13 with the boundary strip and the change of variables `z = u + n` (l.552–558)**:
for fixed `Q, B`, uniformly in `q = q' W^b` (`q' ≤ Q`, `b ≤ B`),
`X'^{-2} ∑_{y ∉ E} ∑_u ‖F_{k,u}^{(y)}‖²_{U¹_{q[L_0]}} = o(1)`. -/
def ParsevalSum (K : KappaData) (κ : ℝ) (d k : ℕ) (η : ℝ) (w : ℝ → ℕ) : Prop :=
  ∀ Q B : ℕ, ∀ ε : ℝ, 0 < ε → EvU d η w fun X H b r =>
    ∀ q' ∈ Icc 1 Q, ∀ b' ∈ Icc 1 B,
      ∑ y ∈ yWin (Xp (w X) X) \ Ew (w X) X, ∑ u ∈ uWin (Xp (w X) X) (Ns d (w X) H),
        U1sq (Ns d (w X) H) (q' * primorial (w X) ^ b') (L0 K κ k (w X) H)
          (FkU d k (w X) X H b r y u) ≤ ε * Xp (w X) X ^ 2

/-- **Node R13, `lem:parseval-sharp` (l.414–421), at the parameters of l.556**: for fixed
`Q_0, B_0`, uniformly in `q = q' W^b` (`1 ≤ q' ≤ Q_0`, `1 ≤ b ≤ B_0`, which lie in the window
`H^k W^{-C_1} ≤ q L_0 ≤ H^k` by R14's `qL0_window`),
`X'^{-2} ∑_{|y|<X'} ∑_{z∈ℤ} |E_{t∈[L_0]} f(z+qt) f(z+qt+y)|² = o(1)`, with
`f = (Λ̃_k - 1) 1_{(X', C_d X']}`. The sum over `z ∈ ℤ` (of nonnegative terms) is written as a
bound for every finite set of `z`. -/
def ParsevalSharp (K : KappaData) (κ : ℝ) (d k : ℕ) (η : ℝ) (w : ℝ → ℕ) : Prop :=
  ∀ Q B : ℕ, ∀ ε : ℝ, 0 < ε → EvU d η w fun X H b r =>
    ∀ q' ∈ Icc 1 Q, ∀ b' ∈ Icc 1 B, ∀ Z : Finset ℤ,
      ∑ y ∈ yWin (Xp (w X) X), ∑ z ∈ Z,
        ((1 / (L0 K κ k (w X) H : ℝ)) * ∑ t ∈ Icc 1 (L0 K κ k (w X) H),
          fZ d k (w X) b r X (z + ((q' * primorial (w X) ^ b' : ℕ) : ℤ) * t) *
            fZ d k (w X) b r X (z + ((q' * primorial (w X) ^ b' : ℕ) : ℤ) * t + y)) ^ 2 ≤
        ε * Xp (w X) X ^ 2

/-- The boundary strip `[1 - qL_0, 0] ∪ (N_* - qL_0, N_*]` of l.553. -/
def strip (N q L : ℕ) : Finset ℤ :=
  (U1win N q L).filter fun x => ¬ (1 ≤ x ∧ x + ((q * L : ℕ) : ℤ) ≤ N)

/-- **The boundary-strip bound of l.553** (`lem:majorant-m4` for the `2`-form average of
`μ_{u,k}^{(y)}` at scale `L_0`): the strip contributes `o(1)` to
`X'^{-2} ∑_{y ∉ E} ∑_u ‖F_{k,u}^{(y)}‖²_{U¹_{q[L_0]}}`. -/
def BoundaryStrip (K : KappaData) (κ : ℝ) (d k : ℕ) (η : ℝ) (w : ℝ → ℕ) : Prop :=
  ∀ Q B : ℕ, ∀ ε : ℝ, 0 < ε → EvU d η w fun X H b r =>
    ∀ q' ∈ Icc 1 Q, ∀ b' ∈ Icc 1 B,
      ∑ y ∈ yWin (Xp (w X) X) \ Ew (w X) X, ∑ u ∈ uWin (Xp (w X) X) (Ns d (w X) H),
        (1 / (Ns d (w X) H : ℝ)) * ∑ x ∈ strip (Ns d (w X) H) (q' * primorial (w X) ^ b')
            (L0 K κ k (w X) H),
          avgL (q' * primorial (w X) ^ b') (L0 K κ k (w X) H) (FkU d k (w X) X H b r y u) x ^ 2
        ≤ ε * Xp (w X) X ^ 2

/-- **The change of variables `z = u + n` (l.553–555)**: on the interior `[1, N_* - qL_0]`,
`E_{t∈[L]} F_{k,u}^{(y)}(n+qt) = E_{t∈[L]} F_k^{(y)}(u+n+qt)`, and each `z` arises from at most
`N_*` pairs `(u,n)`, so
`∑_u N_*⁻¹ ∑_{n interior} |…|² ≤ ∑_{z∈Z} |E_t f(z+qt)f(z+qt+y)|²` with `Z = U + [1,N_*]`. -/
theorem interior_le (d k w : ℕ) (X : ℝ) (H b r : ℕ) (q L : ℕ) (y : ℤ) (U : Finset ℤ) :
    ∑ u ∈ U, (1 / (Ns d w H : ℝ)) *
        ∑ x ∈ (U1win (Ns d w H) q L).filter (fun x => 1 ≤ x ∧ x + ((q * L : ℕ) : ℤ) ≤ Ns d w H),
          avgL q L (FkU d k w X H b r y u) x ^ 2 ≤
      ∑ z ∈ (U ×ˢ Icc (1 : ℤ) (Ns d w H)).image (fun p => p.1 + p.2),
        ((1 / (L : ℝ)) * ∑ t ∈ Icc 1 L,
          fZ d k w b r X (z + (q : ℤ) * t) * fZ d k w b r X (z + (q : ℤ) * t + y)) ^ 2 := by
  classical
  set N := Ns d w H
  set A : ℤ → ℝ := fun z => ((1 / (L : ℝ)) * ∑ t ∈ Icc 1 L,
    fZ d k w b r X (z + (q : ℤ) * t) * fZ d k w b r X (z + (q : ℤ) * t + y)) ^ 2
  set Z := (U ×ˢ Icc (1 : ℤ) N).image (fun p => p.1 + p.2)
  set I := (U1win N q L).filter (fun x => 1 ≤ x ∧ x + ((q * L : ℕ) : ℤ) ≤ N)
  have hA0 : ∀ z, 0 ≤ A z := fun z => sq_nonneg _
  -- on the interior the average is `A(u + x)`
  have hint : ∀ u, ∀ x ∈ I, avgL q L (FkU d k w X H b r y u) x ^ 2 = A (u + x) := by
    intro u x hx
    obtain ⟨_, hx1, hx2⟩ := mem_filter.1 hx
    simp only [A, avgL, FkU, locU]
    congr 2
    refine sum_congr rfl fun t ht => ?_
    have ht' := mem_Icc.1 ht
    have hq0 : (0 : ℤ) ≤ (q : ℤ) * t := by positivity
    have hqt : (q : ℤ) * t ≤ ((q * L : ℕ) : ℤ) := by
      push_cast; exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht'.2) (by positivity)
    have hind : indN N (x + (q : ℤ) * t) = 1 := by
      unfold indN; rw [if_pos]; constructor <;> omega
    rw [hind, mul_one]
    simp only [Fy, ite_true]
    rw [show u + (x + (q : ℤ) * t) = u + x + (q : ℤ) * t by ring]
  have hN0 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  calc ∑ u ∈ U, (1 / (N : ℝ)) * ∑ x ∈ I, avgL q L (FkU d k w X H b r y u) x ^ 2
      = (1 / (N : ℝ)) * ∑ x ∈ I, ∑ u ∈ U, A (u + x) := by
        rw [← mul_sum, sum_comm]
        congr 1
        refine sum_congr rfl fun x hx => sum_congr rfl fun u _ => hint u x hx
    _ ≤ (1 / (N : ℝ)) * ∑ _x ∈ Icc (1 : ℤ) N, ∑ z ∈ Z, A z := by
        refine mul_le_mul_of_nonneg_left ?_ hN0
        have hIsub : I ⊆ Icc (1 : ℤ) N := by
          intro x hx
          obtain ⟨_, hx1, hx2⟩ := mem_filter.1 hx
          have : (0 : ℤ) ≤ ((q * L : ℕ) : ℤ) := Int.natCast_nonneg _
          exact mem_Icc.2 ⟨hx1, by omega⟩
        refine (sum_le_sum fun x hx => ?_).trans
          (sum_le_sum_of_subset_of_nonneg hIsub fun _ _ _ => sum_nonneg fun z _ => hA0 z)
        have hxN : x ∈ Icc (1 : ℤ) N := hIsub hx
        have e : ∑ u ∈ U, A (u + x) = ∑ z ∈ U.map (addRightEmbedding x), A z := by
          rw [sum_map]; rfl
        rw [e]
        refine sum_le_sum_of_subset_of_nonneg ?_ fun z _ _ => hA0 z
        intro z hz
        obtain ⟨u, hu, rfl⟩ := mem_map.1 hz
        exact mem_image.2 ⟨(u, x), mem_product.2 ⟨hu, hxN⟩, rfl⟩
    _ = ∑ z ∈ Z, A z := by
        rw [sum_const, Int.card_Icc, nsmul_eq_mul]
        have : ((N + 1 - 1 : ℤ).toNat : ℝ) = N := by simp
        rw [this]
        by_cases hN : (N : ℝ) = 0
        · have hN' : N = 0 := by exact_mod_cast hN
          have : Z = ∅ := by
            simp only [Z, hN', Nat.cast_zero, Icc_eq_empty_of_lt (show (1 : ℤ) > 0 by norm_num),
              product_empty, image_empty]
          rw [this, sum_empty]; simp [hN]
        · field_simp

/-- **R13 + the boundary strip give `ParsevalSum`** (l.552–556): split `U¹`-window into interior
and strip, change variables on the interior (`interior_le`), and use R13 on the interior and
the strip bound on the strip. -/
theorem parsevalSum_of (K : KappaData) (κ : ℝ) (d k : ℕ) (η : ℝ) (w : ℝ → ℕ)
    (h13 : ParsevalSharp K κ d k η w) (hbd : BoundaryStrip K κ d k η w) :
    ParsevalSum K κ d k η w := by
  classical
  intro Q B ε hε
  filter_upwards [h13 Q B (ε / 2) (by positivity), hbd Q B (ε / 2) (by positivity)]
    with X h13X hbdX
  intro H b r hval q' hq' b' hb'
  set q := q' * primorial (w X) ^ b'
  set L := L0 K κ k (w X) H
  set N := Ns d (w X) H
  set Y := yWin (Xp (w X) X)
  set E := Ew (w X) X
  set U := uWin (Xp (w X) X) N
  set Z := (U ×ˢ Icc (1 : ℤ) N).image (fun p => p.1 + p.2)
  have hsplit : ∀ y u, U1sq N q L (FkU d k (w X) X H b r y u) =
      (1 / (N : ℝ)) * ∑ x ∈ (U1win N q L).filter
          (fun x => 1 ≤ x ∧ x + ((q * L : ℕ) : ℤ) ≤ N),
          avgL q L (FkU d k (w X) X H b r y u) x ^ 2 +
        (1 / (N : ℝ)) * ∑ x ∈ strip N q L, avgL q L (FkU d k (w X) X H b r y u) x ^ 2 := by
    intro y u
    unfold U1sq strip
    rw [← mul_add, sum_filter_add_sum_filter_not]
  have hint : ∑ y ∈ Y \ E, ∑ u ∈ U, (1 / (N : ℝ)) * ∑ x ∈ (U1win N q L).filter
      (fun x => 1 ≤ x ∧ x + ((q * L : ℕ) : ℤ) ≤ N),
        avgL q L (FkU d k (w X) X H b r y u) x ^ 2 ≤ ε / 2 * Xp (w X) X ^ 2 := by
    refine le_trans ?_ (h13X H b r hval q' hq' b' hb' Z)
    refine (sum_le_sum fun y _ => interior_le d k (w X) X H b r q L y U).trans ?_
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ =>
      sum_nonneg fun _ _ => sq_nonneg _
  have hbd' := hbdX H b r hval q' hq' b' hb'
  calc ∑ y ∈ Y \ E, ∑ u ∈ U, U1sq N q L (FkU d k (w X) X H b r y u)
      = ∑ y ∈ Y \ E, ∑ u ∈ U, (1 / (N : ℝ)) * ∑ x ∈ (U1win N q L).filter
          (fun x => 1 ≤ x ∧ x + ((q * L : ℕ) : ℤ) ≤ N),
            avgL q L (FkU d k (w X) X H b r y u) x ^ 2 +
        ∑ y ∈ Y \ E, ∑ u ∈ U, (1 / (N : ℝ)) * ∑ x ∈ strip N q L,
            avgL q L (FkU d k (w X) X H b r y u) x ^ 2 := by
        simp only [hsplit, sum_add_distrib]
    _ ≤ ε / 2 * Xp (w X) X ^ 2 + ε / 2 * Xp (w X) X ^ 2 := add_le_add hint hbd'
    _ = ε * Xp (w X) X ^ 2 := by ring

/-- The child statements of node R15 at one `k`. -/
structure NodeHyps (K : KappaData) (κ : ℝ) (d k : ℕ) (η : ℝ) (w : ℝ → ℕ) : Prop where
  /-- Selberg's upper sieve (l.534). -/
  second : SecondMoment d k η w
  /-- R9, applied with R8's admissibility (l.538–543). -/
  transfer : TransferT1 K κ d k η w
  /-- R10, Peluse [Pel20, Thm 3.3] (l.545). -/
  peluse : PeluseStep K d k η w
  /-- R13, `lem:parseval-sharp` (l.556). -/
  sharp : ParsevalSharp K κ d k η w
  /-- The boundary strip, from R8 (l.553). -/
  boundary : BoundaryStrip K κ d k η w

/-! ## Card bounds for the windows -/

theorem card_yWin_le (X' : ℝ) (hX : 1 ≤ X') : ((#(yWin X') : ℕ) : ℝ) ≤ 3 * X' := by
  have hc : (1 : ℤ) ≤ ⌈X'⌉ := Int.one_le_ceil_iff.2 (by linarith)
  have h : ((#(yWin X') : ℕ) : ℤ) = 2 * ⌈X'⌉ - 1 := by
    unfold yWin; rw [Int.card_Ioo]; omega
  have h' : ((#(yWin X') : ℕ) : ℝ) = 2 * (⌈X'⌉ : ℝ) - 1 := by exact_mod_cast h
  have := Int.ceil_lt_add_one X'
  rw [h']; linarith

theorem card_uWin_le (X' : ℝ) (N : ℕ) (hX : 0 ≤ X') :
    ((#(uWin X' N) : ℕ) : ℝ) ≤ X' + N + 1 := by
  have h1 : ⌊X' - N⌋ ≤ ⌊2 * X'⌋ := Int.floor_mono (by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith)
  have h : ((#(uWin X' N) : ℕ) : ℤ) = ⌊2 * X'⌋ - ⌊X' - N⌋ := by
    unfold uWin; rw [Int.card_Ioc]; omega
  have h' : ((#(uWin X' N) : ℕ) : ℝ) = (⌊2 * X'⌋ : ℝ) - (⌊X' - N⌋ : ℝ) := by exact_mod_cast h
  have := Int.floor_le (2 * X')
  have := Int.sub_one_lt_floor (X' - N)
  rw [h']; linarith

theorem Ew_subset_yWin (w : ℕ) (X : ℝ) (hX : 0 ≤ Xp w X) : Ew w X ⊆ yWin (Xp w X) := by
  intro y hy
  have := EwCont_subset _ _ hy
  unfold yWin
  rwa [Int.natCast_ceil_eq_ceil hX] at this

/-! ## Node R15 -/

set_option maxHeartbeats 1600000 in
/-- **Node R15 (l.531–558), for one `k`.** Under the child statements `NodeHyps` (Selberg's
second moment, R9 applied, R10, R13 with the boundary strip) and the choice of `κ` (R14's
`Admissible`), with `w(X) → ∞` and `W(X) ≤ log X`:
`max_{(b,r) adm} Ṽ^bu_k(X;b,r,w(X)) → 0` uniformly in integers `X^η ≤ H ≤ X^{1/d}`. -/
theorem vbuSmall_k_of_nodes (K : KappaData) (κ : ℝ) (hκ : K.Admissible κ) (d k : ℕ)
    (hd : 2 ≤ d) (hk : 1 ≤ k) (hkd : k ≤ d) (η : ℝ) (hη : 0 < η) (w : ℝ → ℕ)
    (hw : Tendsto w atTop atTop)
    (hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X)
    (hN : NodeHyps K κ d k η w) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ H : ℕ,
      X ^ η ≤ (H : ℝ) → (H : ℝ) ≤ X ^ (1 / (d : ℝ)) →
        C3.R5BU.VmaxAllBU d k (w X) X H ≤ ε := by
  classical
  intro ε hε
  obtain ⟨C, hSMev⟩ := hN.second
  obtain ⟨Cs, hCs, hTall⟩ := hN.transfer
  set C' : ℝ := max C 0 with hC'def
  have hC' : 0 ≤ C' := le_max_right _ _
  set K0 : ℝ := 3 * (2 ^ d + 2) with hK0def
  have hK0 : 0 < K0 := by positivity
  set δ : ℝ := min 1 (ε / (12 * K0)) with hδdef
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδle : δ ≤ 1 := min_le_left _ _
  set δ1 : ℝ := min 1 ((Cs ^ (d + 1))⁻¹ * δ / 2) with hδ1def
  have hδ1 : 0 < δ1 := lt_min one_pos (by positivity)
  obtain ⟨Q, c, c0, hc, hc0, hPev⟩ := hN.peluse δ1 hδ1 (min_le_left _ _)
  set σ : ℝ := Cs * c0 / (4 * Real.sqrt 2) with hσdef
  have hσ : 0 < σ := by positivity
  set εT : ℝ := min 1 (σ ^ 2) with hεTdef
  have hεT : 0 < εT := lt_min one_pos (by positivity)
  have hTev := hTall δ hδ hδle εT hεT (min_le_left _ _)
  set Bn : ℕ := ⌊K.Bpel⌋₊ with hBndef
  set εP : ℝ := σ ^ 2 * (ε / 12) ^ 2 / ((Q * Bn + 1) * (C' + 1)) with hεPdef
  have hεP : 0 < εP := by positivity
  have hParev := parsevalSum_of K κ d k η w hN.sharp hN.boundary Q Bn εP hεP
  set e : ℝ := (2 * K.Dstar + k) / κ with hedef
  have he : 0 ≤ e := div_nonneg (by positivity) hκ.pos.le
  -- thresholds for `W(X)` and `w(X)`
  have hcδ : 0 < c * δ1 ^ K.Cpel := mul_pos hc (Real.rpow_pos_of_pos hδ1 _)
  set Wthr : ℝ := max (Q : ℝ) (max 1 (4 / (c * δ1 ^ K.Cpel * c0))) with hWthr
  set T1 : ℝ := 9 * (2 ^ d + 2) * (C' + 1) / (ε / 12) ^ 2 with hT1def
  have hT1 : 0 < T1 := by positivity
  have hWtend : Tendsto (fun X => (primorial (w X) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun X => ?_) (tendsto_natCast_atTop_atTop.comp hw)
    show (w X : ℝ) ≤ _
    exact_mod_cast (le_primorial_self (n := w X))
  have hwR : Tendsto (fun X => (w X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hw
  filter_upwards [hSMev, hTev, hPev, hParev, hWlog, ev_logs η hη e,
    hWtend.eventually_ge_atTop Wthr, hwR.eventually_ge_atTop (max 1 (T1 ^ 2))]
    with X hSMX hTX hPX hParX hWX hlogs hWb hwb
  obtain ⟨hlog, h2, h3⟩ := hlogs
  intro H hH1 hH2
  unfold C3.R5BU.VmaxAllBU
  split_ifs with hne
  swap; · exact hε.le
  refine sup'_le _ _ fun p hp => ?_
  obtain ⟨r, b⟩ := p
  have hval : Valid d η w X H b r := ⟨hH1, hH2, hp⟩
  obtain ⟨hX0, hXp1, hWXp, hHp3, hWe2, hNsX, hNs1⟩ :=
    inst_facts d (by omega) X η e he (w X) H hlog h2 h3 hWX hH1 hH2
  have hrr : r ∈ Icc 1 (primorial (w X)) := by
    unfold C3.R5BU.admPairsBU at hp
    exact (mem_product.1 (mem_filter.1 hp).1).1
  have hV := Vbu_le_fubini d k (w X) X hX0 H b r (mem_Icc.1 hrr).1 (mem_Icc.1 hrr).2 hd hk hkd hHp3
  -- notation
  set W : ℝ := ((primorial (w X) : ℕ) : ℝ) with hWdef
  have hW1 : 1 ≤ W := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hWb)
  have hW0 : 0 < W := by linarith
  set X' := Xp (w X) X with hX'def
  have hX'0 : 0 < X' := by linarith
  set Y := yWin X' with hYdef
  set E := Ew (w X) X with hEdef
  set U := uWin X' (Ns d (w X) H) with hUdef
  set Φ := Phi d k (w X) X H b r with hΦdef
  have hEY : E ⊆ Y := Ew_subset_yWin (w X) X hX'0.le
  -- second moment
  have hSM : ∑ y ∈ Y, ∑ u ∈ U, Φ y u ^ 2 ≤ C' * X' ^ 2 :=
    (hSMX H b r hval).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  -- cards
  have hYc := card_yWin_le X' hXp1
  have hUc : ((#U : ℕ) : ℝ) ≤ (2 ^ d + 2) * X' := by
    have := card_uWin_le X' (Ns d (w X) H) hX'0.le
    nlinarith
  have hYU : ((#Y : ℕ) : ℝ) * #U ≤ K0 * X' ^ 2 := by
    rw [hK0def]
    calc ((#Y : ℕ) : ℝ) * #U ≤ (3 * X') * ((2 ^ d + 2) * X') :=
          mul_le_mul hYc hUc (Nat.cast_nonneg _) (by positivity)
      _ = 3 * (2 ^ d + 2) * X' ^ 2 := by ring
  have hw1 : (1 : ℝ) ≤ w X := le_trans (le_max_left _ _) hwb
  have hsqw : Real.sqrt (w X) ≤ X' := by
    have h1 : Real.sqrt (w X) ≤ w X := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have h2 : (w X : ℝ) ≤ W := by rw [hWdef]; exact_mod_cast (le_primorial_self (n := w X))
    linarith
  have hsqw0 : 0 < Real.sqrt (w X) := Real.sqrt_pos.2 (by linarith)
  have hEc : ((#E : ℕ) : ℝ) ≤ 9 * X' / Real.sqrt (w X) := card_EwCont_le_mul _ _ hw1 hsqw
  set e1 : ℝ := 9 * (2 ^ d + 2) / Real.sqrt (w X) with he1def
  have he1 : 0 ≤ e1 := by positivity
  have hEU : ((#E : ℕ) : ℝ) * #U ≤ e1 * X' ^ 2 := by
    calc ((#E : ℕ) : ℝ) * #U ≤ (9 * X' / Real.sqrt (w X)) * ((2 ^ d + 2) * X') :=
          mul_le_mul hEc hUc (Nat.cast_nonneg _) (by positivity)
      _ = e1 * X' ^ 2 := by rw [he1def]; ring
  -- `L_0` facts
  set Lz := L0 K κ k (w X) H with hLzdef
  set Hk : ℝ := (2 * (Hp (w X) H : ℝ)) ^ k with hHkdef
  have h2Hp1 : (1 : ℝ) ≤ 2 * (Hp (w X) H : ℝ) := by
    have : (3 : ℝ) ≤ Hp (w X) H := by exact_mod_cast hHp3
    linarith
  have hHk0 : 0 < Hk := by positivity
  have hHk1 : 2 * (Hp (w X) H : ℝ) ≤ Hk := by
    rw [hHkdef]
    calc 2 * (Hp (w X) H : ℝ) = (2 * (Hp (w X) H : ℝ)) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ h2Hp1 hk
  have hWneg : W ^ (-e) = (W ^ e)⁻¹ := Real.rpow_neg hW0.le e
  have hLzle : (Lz : ℝ) ≤ W ^ (-e) * Hk := Nat.floor_le (by positivity)
  have hLz1 : 1 ≤ Lz := by
    apply Nat.le_floor
    rw [hWneg, Nat.cast_one, ← div_eq_inv_mul, le_div_iff₀ (Real.rpow_pos_of_pos hW0 e), one_mul]
    linarith
  have hHkNs : Hk ≤ Ns d (w X) H := by
    unfold Ns; push_cast
    calc Hk ≤ (2 * (Hp (w X) H : ℝ)) ^ d := pow_le_pow_right₀ h2Hp1 hkd
      _ = 1 * (2 * (Hp (w X) H : ℝ)) ^ d := (one_mul _).symm
      _ ≤ W ^ (d - 1) * (2 * (Hp (w X) H : ℝ)) ^ d :=
          mul_le_mul_of_nonneg_right (one_le_pow₀ hW1) (by positivity)
  -- the covering of the bad set
  have hcov : ∀ p ∈ ((Y \ E) ×ˢ U).filter (fun p => δ ≤ |Φ p.1 p.2|),
      ∃ q ∈ Icc 1 Q, ∃ b' ∈ Icc 1 Bn, σ ^ 2 ≤
        U1sq (Ns d (w X) H) (q * primorial (w X) ^ b') Lz (FkU d k (w X) X H b r p.1 p.2) := by
    rintro ⟨y, u⟩ hp
    obtain ⟨hp1, hδΦ⟩ := mem_filter.1 hp
    obtain ⟨hy, hu⟩ := mem_product.1 hp1
    obtain ⟨G, hGb, hGlow, hGcl⟩ := hTX H b r hval y hy u hu hδΦ
    have hG1 : δ1 ≤ |pelG d k (w X) H r G| := (min_le_right _ _).trans hGlow
    obtain ⟨q', hq', b', hb', N', hN'1, hN'lb, hpel⟩ := hPX H b r hval G hGb hG1
    refine ⟨q', hq', b', hb', ?_⟩
    set q : ℕ := q' * primorial (w X) ^ b' with hqdef
    have hq'1 := (mem_Icc.1 hq').1
    have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2
      (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (HL2a.primorial_pos _).ne'))
    have hqR : (q : ℝ) ≤ qMax K κ (w X) := by
      unfold qMax; rw [hqdef]; push_cast
      refine hκ.q_le_A_pow hW1 (le_trans (le_max_left _ _) hWb)
        (by exact_mod_cast (mem_Icc.1 hq').2) ?_
      exact (Nat.cast_le.2 (mem_Icc.1 hb').2).trans (Nat.floor_le K.Bpel_nonneg)
    -- `q L_0 ≤ N_*`
    have hqmax_eq : qMax K κ (w X) = W ^ ((K.Dstar : ℝ) / κ) := by
      unfold qMax; rw [← Real.rpow_mul hW0.le]; congr 1; ring
    have hqL : q * Lz ≤ Ns d (w X) H := by
      have hD : (K.Dstar : ℝ) / κ ≤ e := by
        rw [hedef]; apply div_le_div_of_nonneg_right _ hκ.pos.le
        have : (0 : ℝ) ≤ K.Dstar := Nat.cast_nonneg _
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
        linarith
      have hR : (q : ℝ) * Lz ≤ Ns d (w X) H := by
        calc (q : ℝ) * Lz ≤ W ^ ((K.Dstar : ℝ) / κ) * (W ^ (-e) * Hk) := by
              rw [← hqmax_eq]
              exact mul_le_mul hqR hLzle (Nat.cast_nonneg _)
                (le_trans (by positivity) hqR)
          _ = W ^ ((K.Dstar : ℝ) / κ - e) * Hk := by
              rw [← mul_assoc, ← Real.rpow_add hW0]; ring_nf
          _ ≤ 1 * Hk := by
              refine mul_le_mul_of_nonneg_right ?_ hHk0.le
              exact Real.rpow_le_one_of_one_le_of_nonpos hW1 (by linarith)
          _ ≤ Ns d (w X) H := by rw [one_mul]; exact hHkNs
      exact_mod_cast hR
    -- R11
    have hR11 := peluse_to_U1 (Ns d (w X) H) q Lz N' hNs1 hLz1 hN'1 hqL (G k) (hGb.1 k)
      (hGb.2 k) (Icc (1 - ((q' * primorial (w X) ^ b' * N' : ℕ) : ℤ)) (Ns d (w X) H))
    have hpel' := hpel.trans hR11
    -- `L_0 / N' ≤ c₀/4`
    have hratio := hκ.L0_div_N'_le (W := W) (c := c) (δ := δ1) (Hk := Hk) (L0 := (Lz : ℝ))
      (N' := (N' : ℝ)) (k := (k : ℝ)) hW1 (Nat.cast_nonneg _) hc hδ1 hHk0 (Nat.cast_nonneg _)
      hLzle hN'lb
    have hW2 : W ^ (-2 : ℝ) / (c * δ1 ^ K.Cpel) ≤ c0 / 4 := by
      have hWt : 4 / (c * δ1 ^ K.Cpel * c0) ≤ W :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hWb)
      have hWm2 : W ^ (-2 : ℝ) ≤ W⁻¹ := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hW1 (by norm_num)
      rw [div_le_iff₀ hcδ]
      calc W ^ (-2 : ℝ) ≤ W⁻¹ := hWm2
        _ ≤ (4 / (c * δ1 ^ K.Cpel * c0))⁻¹ := inv_anti₀ (by positivity) hWt
        _ = c0 / 4 * (c * δ1 ^ K.Cpel) := by field_simp
    have hN'0 : (0 : ℝ) < N' := by exact_mod_cast hN'1
    have hLN : 2 * (Lz : ℝ) / N' ≤ c0 / 2 := by
      have := hratio.trans hW2
      rw [mul_div_assoc]; linarith
    have hsqG : c0 / (2 * Real.sqrt 2) ≤ Real.sqrt (U1sq (Ns d (w X) H) q Lz (G k)) := by
      have hs2 : 0 < Real.sqrt 2 := by positivity
      rw [div_le_iff₀ (by positivity)]
      have h := hpel'
      calc c0 ≤ 2 * (Real.sqrt 2 * Real.sqrt (U1sq (Ns d (w X) H) q Lz (G k))) := by linarith
        _ = _ := by ring
    -- triangle inequality with R9's closeness
    have hcl := hGcl q hq1 hqR
    have htri := sqrt_U1sq_smul_le (Ns d (w X) H) q Lz Cs (FkU d k (w X) X H b r y u) (G k)
    rw [U1sq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hCs.le] at htri
    have hsqT : Real.sqrt (U1sq (Ns d (w X) H) q Lz
        (fun n => FkU d k (w X) X H b r y u n - Cs * G k n)) ≤ σ := by
      rw [Real.sqrt_le_left hσ.le]
      exact hcl.trans (min_le_right _ _)
    have hkey : σ ≤ Real.sqrt (U1sq (Ns d (w X) H) q Lz (FkU d k (w X) X H b r y u)) := by
      have h2σ : Cs * (c0 / (2 * Real.sqrt 2)) = 2 * σ := by
        rw [hσdef]; field_simp; ring
      have := mul_le_mul_of_nonneg_left hsqG hCs.le
      linarith
    exact (Real.le_sqrt hσ.le (U1sq_nonneg _ _ _ _)).1 hkey
  -- the union bound
  have hbad := card_bad_le ((Y \ E) ×ˢ U) (((Y \ E) ×ˢ U).filter (fun p => δ ≤ |Φ p.1 p.2|))
    (filter_subset _ _) Q Bn
    (fun p q b' => U1sq (Ns d (w X) H) (q * primorial (w X) ^ b') Lz
      (FkU d k (w X) X H b r p.1 p.2))
    (fun _ _ _ _ => U1sq_nonneg _ _ _ _) (σ ^ 2) (εP * X' ^ 2) (by positivity) hcov
    (fun q hq b' hb' => by
      rw [sum_product' (f := fun y u => U1sq (Ns d (w X) H) (q * primorial (w X) ^ b') Lz
        (FkU d k (w X) X H b r y u))]
      exact hParX H b r hval q hq b' hb')
  set e2 : ℝ := Q * Bn * εP / σ ^ 2 with he2def
  have hbad' : ((((Y \ E) ×ˢ U).filter fun p => δ ≤ |Φ p.1 p.2|).card : ℝ) ≤ e2 * X' ^ 2 := by
    rw [he2def, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have hsplit := split_bound Y E U hEY Φ X' C' K0 e1 e2 δ hX'0 hδ.le he1 (by positivity) hSM
    hYU hEU hbad'
  -- assemble
  have hRHS : RHS d k (w X) X H b r = (1 / X' ^ 2) * ∑ y ∈ Y, ∑ u ∈ U, Φ y u := by
    unfold RHS; rw [← mul_sum, ← mul_assoc]; congr 1; ring
  have hA : Real.sqrt (e1 * C') ≤ ε / 12 := by
    rw [Real.sqrt_le_left (by positivity)]
    have hT1w : T1 ≤ Real.sqrt (w X) := by
      rw [Real.le_sqrt hT1.le (by positivity)]; exact le_trans (le_max_right _ _) hwb
    rw [he1def, div_mul_eq_mul_div, div_le_iff₀ hsqw0]
    calc 9 * (2 ^ d + 2) * C' ≤ 9 * (2 ^ d + 2) * (C' + 1) := by
          have : (0 : ℝ) < 9 * (2 ^ d + 2) := by positivity
          nlinarith
      _ = (ε / 12) ^ 2 * T1 := by rw [hT1def]; field_simp
      _ ≤ (ε / 12) ^ 2 * Real.sqrt (w X) := mul_le_mul_of_nonneg_left hT1w (by positivity)
  have hB : δ * K0 ≤ ε / 12 := by
    have : δ ≤ ε / (12 * K0) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hC : Real.sqrt (e2 * C') ≤ ε / 12 := by
    rw [Real.sqrt_le_left (by positivity), he2def, hεPdef]
    have hQB : (0 : ℝ) ≤ Q * Bn := by positivity
    rw [show (Q : ℝ) * Bn * (σ ^ 2 * (ε / 12) ^ 2 / ((Q * Bn + 1) * (C' + 1))) / σ ^ 2 * C' =
        (ε / 12) ^ 2 * ((Q * Bn) / (Q * Bn + 1)) * (C' / (C' + 1)) by field_simp]
    have h1 : (Q : ℝ) * Bn / (Q * Bn + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have h2 : C' / (C' + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    calc (ε / 12) ^ 2 * ((Q * Bn) / (Q * Bn + 1)) * (C' / (C' + 1))
        ≤ (ε / 12) ^ 2 * 1 * 1 := by gcongr
      _ = (ε / 12) ^ 2 := by ring
  show C3.R5BU.Vbu d k (w X) X H b r ≤ ε
  calc C3.R5BU.Vbu d k (w X) X H b r ≤ 4 * RHS d k (w X) X H b r := hV
    _ = 4 * ((1 / X' ^ 2) * ∑ y ∈ Y, ∑ u ∈ U, Φ y u) := by rw [hRHS]
    _ ≤ 4 * (Real.sqrt (e1 * C') + δ * K0 + Real.sqrt (e2 * C')) := by linarith
    _ ≤ ε := by linarith

/-- **The child statements of R15 for all `k`** (with the parameter choices of l.508–532): under
`eq:all-center-L2` at level `θ`, for every `d ≥ 2` and `η ∈ (θ, 1/d]` there are `κ(d)` admissible
for R14's hierarchy and `w(X) → ∞` with `W(X) ≤ log X` such that every `k ∈ {1,…,d}` has the
child statements `NodeHyps`. -/
def R15Children : Prop :=
  ∀ θ : ℝ, 0 ≤ θ → θ < 1 / 3 → AllCenterL2 θ →
    ∀ d : ℕ, 2 ≤ d → ∀ η : ℝ, θ < η → η ≤ 1 / (d : ℝ) →
      ∃ K : KappaData, ∃ κ : ℝ, K.Admissible κ ∧ ∃ w : ℝ → ℕ, Tendsto w atTop atTop ∧
        (∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) ∧
        ∀ k ∈ Icc 1 d, NodeHyps K κ d k η w

/-- **Node R15: `D.VbuGoal` from the child statements.** -/
theorem vbuGoal_of_nodes (h : R15Children) : VbuGoal := by
  intro θ hθ0 hθ hL d hd η hθη hη
  obtain ⟨K, κ, hκ, w, hw, hW, hN⟩ := h θ hθ0 hθ hL d hd η hθη hη
  refine ⟨w, hw, hW, fun k hk => ?_⟩
  have hk' := mem_Icc.1 hk
  exact vbuSmall_k_of_nodes K κ hκ d k hd hk'.1 hk'.2 η (lt_of_le_of_lt hθ0 hθη) w hw hW
    (hN k hk)

/-- **R16 with R15 in place**: `thm:reduction` from the PUBLISHED Inputs and R15's children. -/
theorem reduction_of_R15Children (hsieve : ∀ d : ℕ, 2 ≤ d → C3.Inputs.SelbergUpperSieve d)
    (hSW : Inputs.SiegelWalfisz) (h : R15Children) : H4P.HL.C2.Stmt.Reduction :=
  reduction_of_VbuGoal hsieve hSW (vbuGoal_of_nodes h)

/-- **The headline from the open leaves.** -/
theorem headline_of_R15Children (hsieve : ∀ d : ℕ, 2 ≤ d → C3.Inputs.SelbergUpperSieve d)
    (hSW : Inputs.SiegelWalfisz) (h : R15Children)
    (h1 : H4P.SpecHL.Inputs.DirichletGRH → Case1) (h2 : H4P.SpecHL.Inputs.DirichletGRH → Case2) :
    H4P.HL.C2.Stmt.MainGRH ∧ H4P.HL.C2.Stmt.MainGRH_natural ∧ H4P.HL.C2.Stmt.MainGRH_ae ∧
      H4P.HL.C2.Stmt.SmallDegree ∧ H4P.HL.C2.Stmt.SmallDegree_natural :=
  headline_of_nodes hsieve hSW (vbuGoal_of_nodes h) h1 h2

end H4P.HL.D.R15
