import DigitSums.H4P.HL.E.R9f_Wire
import DigitSums.H4P.HL.E.T1CoreDensify
import DigitSums.H4P.HL.E.R9b_SizeOK
import DigitSums.H4P.HL.E.T1CoreHeadline

/-!
# T1Core: `ModelResidualD` reduced to three Tao–Ziegler nodes for the pair-product majorant

`R9f.ModelResidualD` (the open core of Paper 4 v7.6 `lem:transfer-T1`, Steps 1–4) asks, for every
`k`, for a test family `T` with `FamPseudo` (Step 3 input, [TZ18, Prop. 3.4]), `PelClose`
(Steps 2–4: [TZ18, Thm 4.4] + [TZ18, Prop. 3.7, Cor. 3.9]) and `U1In`.

This file takes `T_j = TU1 ∪ {E_h 𝒟_{P(h)}(G) : G 1-bounded}` on `ℤ/N_TZℤ` (`N_TZ` a prime in
`(8N_*, 16N_*]`, Bertrand), where `P` is the polynomial box family that the generalized von
Neumann theorem attaches to slot `j`, and proves

* `pelClose_of_nodes` : `PelClose` from the GVN node and the forms-condition node, using the
  densification theorem `T1Core.Densify.densify_box` (PROVED, abstract [TZ18, Prop 3.7/Cor 3.9]);
* `modelResidualD_of_nodes` : `ModelResidualD` from the three nodes

  - `GVNNode` ([TZ18, Thm 4.4] for `μ^{(y)}_{u,j}`: `|Λ(g)| ≤ K_g (E_h ‖g_j‖^{2^{D'}}_{□(P(h))})^c + o(1)`
    for `|g_i| ≤ C(μ_i + 1)`),
  - `DensInNode` (four instances of `lem:majorant-m4` for the doubled boxes of a polynomial family:
    `E μ ≤ 2`, `E_{h,h'} ‖μ+1‖^{2^{2D'}} ≤ 2^{2^{2D'}}+1`,
    `E (E_h 𝒟_h(μ+1))⁴ ≤ 2^{4(2^{D'}-1)}+1`, `E_{h,h'} |‖μ-1‖^{2^{2D'}}| → 0`),
  - `Prop34Node` ([TZ18, Prop 3.4] for `μ`, mixed with the `U¹` duals: `FamPseudo` for `T`).

None of the three nodes is a statement of Paper 4; each is the adaptation to `μ^{(y)}_{u,j}` of
one published statement of [TZ18] (Tao–Ziegler, Forum Math. Pi 6 (2018)).
-/

open Finset Filter Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8 H4P.HL.E.R9

namespace H4P.HL.E.T1Core

/-! ## The objects -/

/-- A prime `N_TZ ∈ (8N, 16N]` (Bertrand; `2` when `N = 0`). -/
noncomputable def ntz (N : ℕ) : ℕ :=
  if h : 8 * N ≠ 0 then Classical.choose (Nat.exists_prime_lt_and_le_two_mul (8 * N) h) else 2

theorem ntz_prime (N : ℕ) : (ntz N).Prime := by
  unfold ntz; split_ifs with h
  · exact (Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul (8 * N) h)).1
  · exact Nat.prime_two

theorem lt_ntz (N : ℕ) : N < ntz N := by
  unfold ntz; split_ifs with h
  · have := (Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul (8 * N) h)).2.1
    omega
  · omega

theorem eight_lt_ntz (N : ℕ) (hN : 1 ≤ N) : 8 * N < ntz N ∧ ntz N ≤ 16 * N := by
  unfold ntz; split_ifs with h
  · have := Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul (8 * N) h)
    exact ⟨this.2.1, by omega⟩
  · omega

instance ntz_neZero (N : ℕ) : NeZero (ntz N) := ⟨(ntz_prime N).ne_zero⟩

/-- A function on `ℤ` (supported on `[1, N]`, `N < N_t`) viewed on `ℤ/N_tℤ`. -/
noncomputable def emb (Nt : ℕ) (g : ℤ → ℝ) : ZMod Nt → ℝ := fun z => g (z.val : ℤ)

/-- `μ^{(y)}_{u,j}` on `ℤ/N_tℤ ≅ {1, …, N_t}` (the identification of `lem:majorant-m4`). -/
noncomputable def muT (χ : ℝ → ℝ) (κ : ℝ) (w H b r j : ℕ) (y u : ℤ) (Nt : ℕ) : ZMod Nt → ℝ :=
  fun z => mu χ κ w H b r j y u (wrapN Nt (z.val : ℤ))

/-- `M = A^{-1} H_*'` (the scale of the box norms in [TZ18, Thm 4.4]). -/
noncomputable def Mbox (κ : ℝ) (w H : ℕ) : ℕ := ⌊(Apar κ w)⁻¹ * (2 * (Hp w H : ℝ))⌋₊

/-- The `h`-range `[M]^{s_0}`. -/
def hBox (s0 M : ℕ) : Finset (Fin s0 → ℤ) := Fintype.piFinset fun _ => Icc (1 : ℤ) M

/-- The progression steps `P_1(h), …, P_{D'}(h)`. -/
noncomputable def aOf {s0 D' : ℕ} (P : Fin D' → MvPolynomial (Fin s0) ℤ) (h : Fin s0 → ℤ) :
    Fin D' → ℤ := fun i => MvPolynomial.eval h (P i)

/-- The windows `[-M, M]`. -/
def SOf (D' M : ℕ) : Fin D' → Finset ℤ := fun _ => Icc (-(M : ℤ)) M

/-- A polynomial box family as produced by [TZ18, Thm 4.4] at slot `j` (`d_0 = k`): nonzero
polynomials of degree between `k - 1` and `d - 1` with coefficients at most `A^{C_box}`. -/
def PolyFamOK {s0 D' : ℕ} (k d : ℕ) (AC : ℝ) (P : Fin D' → MvPolynomial (Fin s0) ℤ) : Prop :=
  (∀ i, P i ≠ 0) ∧ (∀ i, k - 1 ≤ (P i).totalDegree ∧ (P i).totalDegree ≤ d - 1) ∧
    ∀ i s, |((P i).coeff s : ℝ)| ≤ AC

/-- The `1`-bounded averaged box duals `x ↦ E_{h ∈ [M]^{s_0}} 𝒟^{D'}_{P(h)[-M,M]}(G)(x mod N_t)`. -/
def boxDualFam (Nt : ℕ) {s0 D' : ℕ} (P : Fin D' → MvPolynomial (Fin s0) ℤ) (M : ℕ) :
    Set (ℤ → ℝ) :=
  {φ | ∃ G : (Fin D' → Bool) → ZMod Nt → ℝ, (∀ ω, ω ≠ (fun _ => false) → ∀ x, |G ω x| ≤ 1) ∧
    φ = fun n : ℤ => Densify.AD (hBox s0 M) (aOf P) (SOf D' M) G ((n : ℤ) : ZMod Nt)}

/-- The `U¹_{q[L_3]}` duals of `TU1`, as a set. -/
def U1Set (K : KappaData) (κ : ℝ) (d k : ℕ) (w : ℝ → ℕ) (X : ℝ) (H : ℕ) : Set (ℤ → ℝ) :=
  {φ | ∃ q : ℕ, ∃ s : ℤ → ℝ, 1 ≤ q ∧ (q : ℝ) ≤ qMax K κ (w X) ∧
    (∀ x, |s x| ≤ 1) ∧ φ = u1Dual (Ns d (w X) H) q (L3 K κ 2 k (w X) H) s}

/-- The growth conditions on `w` used throughout (R14). -/
def WOK (w : ℝ → ℕ) : Prop :=
  Tendsto w atTop atTop ∧ (∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) ∧
    (∀ᶠ X : ℝ in atTop, (w X : ℝ) ≤ Real.log (Real.log X) / 2)

/-! ## The three nodes -/

/-- **Node GVN: [TZ18, Theorem 4.4 / Theorem 4.5] for the pair-product majorants.**
For `d ≥ 2` there are `s_0, D' ≥ 1, C_box, c > 0` (depending on `d`) such that for admissible
`κ` and `C ≥ 1` there are `K_g` and a growth bound `w_0` with: for every slowly growing `w ≤ w_0`
and `1 ≤ k ≤ d`, each slot `j ∈ J_k` has a polynomial box family `P_j` (eventually
`PolyFamOK`) with `|Λ(g)| ≤ K_g (E_{h ∈ [M]^{s_0}} ‖g_j‖^{2^{D'}}_{□(P_j(h)[-M,M])})^c + o(1)`
on `ℤ/N_TZℤ`, uniformly in the data, for all `g_i` supported on `[N_*]` with
`|g_i| ≤ C (μ^{(y)}_{u,i} + 1)`. -/
def GVNNode : Prop :=
  ∀ χ : ℝ → ℝ, ChiAdm χ → ∀ d : ℕ, 2 ≤ d → ∀ η : ℝ, 0 < η →
  ∃ (s0 D' Lthr : ℕ) (Cbox c : ℝ), 1 ≤ D' ∧ 0 < c ∧
  ∀ (K : KappaData) (κ : ℝ), Lthr ≤ K.LPET → K.Admissible κ → ∀ C : ℝ, 1 ≤ C →
  ∃ (Kg : ℝ) (w0 : ℝ → ℕ), 0 ≤ Kg ∧ Tendsto w0 atTop atTop ∧
  ∀ w : ℝ → ℕ, WOK w → (∀ᶠ X : ℝ in atTop, w X ≤ w0 X) →
  ∀ k : ℕ, 1 ≤ k → k ≤ d →
  ∃ Pf : ℝ → ℕ → ℕ → ℕ → ℕ → Fin D' → MvPolynomial (Fin s0) ℤ,
    (EvU d η w fun X H b r => ∀ j ∈ Jk d k,
      PolyFamOK k d (Apar κ (w X) ^ Cbox) (Pf X H b r j)) ∧
    ∀ ε : ℝ, 0 < ε → EvU d η w fun X H b r =>
      ∀ y ∈ yWin (Xp (w X) X) \ H4P.HL.D.R15.Ew (w X) X,
      ∀ u ∈ uWin (Xp (w X) X) (Ns d (w X) H), ∀ j ∈ Jk d k,
      ∀ g : ℕ → ℤ → ℝ,
        (∀ i ∈ Jk d k, ∀ n : ℤ, |g i n| ≤ C * (mu χ κ (w X) H b r i y u n + 1)) →
        (∀ i ∈ Jk d k, ∀ n : ℤ, n ∉ Icc (1 : ℤ) (Ns d (w X) H) → g i n = 0) →
        |pelG d k (w X) H r g| ≤
          Kg * R9f.CFZBox.avg (hBox s0 (Mbox κ (w X) H)) (fun h =>
            R9f.CFZBox.boxPow (aOf (Pf X H b r j) h) (SOf D' (Mbox κ (w X) H))
              (emb (ntz (Ns d (w X) H)) (g j))) ^ c + ε

/-- **Node DensIn: four instances of `lem:majorant-m4`** for the doubled boxes of any
`PolyFamOK` family of dimension `D' ≤ D_box` (the inputs of [TZ18, Prop. 3.7]: [TZ18, (3.3)]
`E ν = 1 + o(1)`, Prop. 3.3 third display, and Lemma 3.8), on `ℤ/N_TZℤ` with
`μ = μ^{(y)}_{u,j}`. Each item expands into at most `2^{2D'}` (resp. `4(2^{D'}-1)`) Tao–Ziegler
forms `x + Q(h, h', p)` with `Q` built from the nonzero `P_i` (degree `≤ d`, coefficients
`A^{O(1)}`, pairwise non-constant differences because `P_i ≠ 0`), so it is an instance of the
PROVED `R8c.majorantM4` at `L_max = K.Lmax ≥ 2^{D_* + 2D_box} ≥ max(2^{2D'}, 4(2^{D'}-1))`;
the transcription (polynomial systems, `ℤ/N_TZℤ ↔ [1, N_TZ]`, subset expansion) is not yet
written in Lean. -/
def DensInNode : Prop :=
  ∀ χ : ℝ → ℝ, ChiAdm χ → ∀ d : ℕ, 2 ≤ d → ∀ η : ℝ, 0 < η → ∀ (s0 D' : ℕ) (Cbox : ℝ),
  ∀ (K : KappaData) (κ : ℝ), D' ≤ K.Dbox → K.Admissible κ →
  ∃ w0 : ℝ → ℕ, Tendsto w0 atTop atTop ∧
  ∀ w : ℝ → ℕ, WOK w → (∀ᶠ X : ℝ in atTop, w X ≤ w0 X) →
  ∀ k : ℕ, 1 ≤ k → k ≤ d → ∀ δ : ℝ, 0 < δ → EvU d η w fun X H b r =>
    ∀ y ∈ yWin (Xp (w X) X) \ H4P.HL.D.R15.Ew (w X) X,
    ∀ u ∈ uWin (Xp (w X) X) (Ns d (w X) H), ∀ j ∈ Jk d k,
    ∀ P : Fin D' → MvPolynomial (Fin s0) ℤ, PolyFamOK k d (Apar κ (w X) ^ Cbox) P →
      let Nt := ntz (Ns d (w X) H)
      let M := Mbox κ (w X) H
      let m : ZMod Nt → ℝ := muT χ κ (w X) H b r j y u Nt
      R9f.CFZBox.avg univ m ≤ 2 ∧
      R9f.CFZBox.avg (hBox s0 M ×ˢ hBox s0 M) (fun hh =>
          R9f.CFZBox.boxPow (Fin.append (aOf P hh.1) (aOf P hh.2)) (Fin.append (SOf D' M) (SOf D' M))
            (fun x => m x + 1)) ≤ 2 ^ (2 ^ (D' + D')) + 1 ∧
      R9f.CFZBox.avg univ (fun x =>
          Densify.AD (hBox s0 M) (aOf P) (SOf D' M) (fun _ z => m z + 1) x ^ 4) ≤
        2 ^ (4 * (2 ^ D' - 1)) + 1 ∧
      R9f.CFZBox.avg (hBox s0 M ×ˢ hBox s0 M) (fun hh =>
          |R9f.CFZBox.boxPow (Fin.append (aOf P hh.1) (aOf P hh.2))
            (Fin.append (SOf D' M) (SOf D' M)) (fun x => m x - 1)|) ≤ δ

/-- **Node Prop34: [TZ18, Proposition 3.4] for the pair-product majorants**, mixed with the
`U¹_{q[L_3]}` duals: `μ^{(y)}_{u,j} - 1` is orthogonal to products of boundedly many functions
from `TU1 ∪ {E_h 𝒟_{P(h)}(G) : G 1-bounded}`, for every `PolyFamOK` family `P`. -/
def Prop34Node : Prop :=
  ∀ χ : ℝ → ℝ, ChiAdm χ → ∀ d : ℕ, 2 ≤ d → ∀ η : ℝ, 0 < η → ∀ (s0 D' : ℕ) (Cbox : ℝ),
  ∃ Dthr Lthr : ℕ, ∀ (K : KappaData) (κ : ℝ), Dthr ≤ K.Dstar → D' ≤ K.Dbox →
    Lthr ≤ K.LPET → K.Admissible κ →
  ∃ w0 : ℝ → ℕ, Tendsto w0 atTop atTop ∧
  ∀ w : ℝ → ℕ, WOK w → (∀ᶠ X : ℝ in atTop, w X ≤ w0 X) →
  ∀ k : ℕ, 1 ≤ k → k ≤ d → ∀ (Kp : ℕ) (ηp : ℝ), 0 < ηp → EvU d η w fun X H b r =>
    ∀ y ∈ yWin (Xp (w X) X) \ H4P.HL.D.R15.Ew (w X) X,
    ∀ u ∈ uWin (Xp (w X) X) (Ns d (w X) H), ∀ j ∈ Jk d k,
    ∀ P : Fin D' → MvPolynomial (Fin s0) ℤ, PolyFamOK k d (Apar κ (w X) ^ Cbox) P →
    ∀ k' ≤ Kp, ∀ c : Fin k' → ℤ → ℝ,
      (∀ l, c l ∈ U1Set K κ d k w X H ∪
        boxDualFam (ntz (Ns d (w X) H)) P (Mbox κ (w X) H)) →
      |EN (Ns d (w X) H) (fun n => (mu χ κ (w X) H b r j y u n - 1) * ∏ l, c l n)| ≤ ηp

/-! ## Bookkeeping lemmas -/

theorem abs_AD_le_one {N D : ℕ} {ι : Type*} (Hs : Finset ι) (a : ι → Fin D → ℤ)
    (S : Fin D → Finset ℤ) (G : (Fin D → Bool) → ZMod N → ℝ)
    (hG : ∀ ω, ω ≠ (fun _ => false) → ∀ x, |G ω x| ≤ 1) (x : ZMod N) :
    |Densify.AD Hs a S G x| ≤ 1 := by
  unfold Densify.AD
  refine (R9f.CFZBox.abs_avg_le _ _).trans ?_
  refine (R9f.CFZBox.avg_le_avg fun h _ => ?_).trans (R9f.CFZBox.avg_const_le_one _)
  refine (Densify.abs_boxDualGen_le (a h) S G (fun _ _ => 1) hG x).trans ?_
  unfold R9f.CFZBox.boxDualGen R9f.CFZBox.diffAvg
  simp only [Finset.prod_const_one]
  exact R9f.CFZBox.avg_const_le_one _

theorem wrapN_of_mem {Nt : ℕ} {n : ℤ} (h1 : 1 ≤ n) (h2 : n ≤ Nt) : wrapN Nt n = n := by
  unfold wrapN
  rw [Int.emod_eq_of_lt (by omega) (by omega)]; ring

/-- Transfer of a pairing on `ℤ/N_tℤ` to `[1, N]` for `g` supported on `[1, N]`, `N < N_t`. -/
theorem avg_emb_mul {Nt : ℕ} [NeZero Nt] (N : ℕ) (hN : N < Nt) (g : ℤ → ℝ)
    (hg : ∀ n, n ∉ Icc (1 : ℤ) N → g n = 0) (ψ : ZMod Nt → ℝ) :
    R9f.CFZBox.avg univ (fun z => emb Nt g z * ψ z) =
      (1 / (Nt : ℝ)) * ∑ n ∈ Icc (1 : ℤ) N, g n * ψ (n : ZMod Nt) := by
  unfold R9f.CFZBox.avg
  rw [Finset.card_univ, ZMod.card, one_div]
  congr 1
  have hval : ∀ n ∈ Icc (1 : ℤ) N, (((n : ZMod Nt).val : ℕ) : ℤ) = n := by
    intro n hn
    rw [mem_Icc] at hn
    rw [ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]
  have hinj : Set.InjOn (fun n : ℤ => (n : ZMod Nt)) (Icc (1 : ℤ) N) := by
    intro n hn m hm h
    have := hval n hn
    rw [show ((n : ZMod Nt)) = (m : ZMod Nt) from h, hval m hm] at this
    exact this.symm
  have h1 : ∑ n ∈ Icc (1 : ℤ) N, g n * ψ (n : ZMod Nt) =
      ∑ n ∈ Icc (1 : ℤ) N, emb Nt g (n : ZMod Nt) * ψ (n : ZMod Nt) := by
    refine sum_congr rfl fun n hn => ?_
    simp only [emb, hval n hn]
  rw [h1, ← Finset.sum_image (f := fun z => emb Nt g z * ψ z) (fun n hn m hm h => hinj hn hm h)]
  symm
  refine Finset.sum_subset (subset_univ _) fun z _ hz => ?_
  have : g (z.val : ℤ) = 0 := by
    refine hg _ fun hm => hz ?_
    refine mem_image.mpr ⟨(z.val : ℤ), hm, ?_⟩
    simp
  show emb Nt g z * ψ z = 0
  rw [emb, this, zero_mul]

/-! ## Slot telescoping for Peluse's operator -/

theorem prod_sub_prod_telescope_nat (J : Finset ℕ) (a b : ℕ → ℝ) :
    ∏ i ∈ J, a i - ∏ i ∈ J, b i =
      ∑ j ∈ J, ∏ i ∈ J, (if i < j then b i else if i = j then a i - b i else a i) := by
  induction J using Finset.induction_on_max with
  | empty => simp
  | insert m J hlt ih =>
    have hmJ : m ∉ J := fun h => lt_irrefl m (hlt m h)
    rw [Finset.sum_insert hmJ, Finset.prod_insert hmJ, Finset.prod_insert hmJ,
      Finset.prod_insert hmJ]
    have hm : (if m < m then b m else if m = m then a m - b m else a m) = a m - b m := by simp
    have hJm : ∏ i ∈ J, (if i < m then b i else if i = m then a i - b i else a i) =
        ∏ i ∈ J, b i := prod_congr rfl fun i hi => by simp [hlt i hi]
    have hrest : ∑ j ∈ J, ∏ i ∈ insert m J,
          (if i < j then b i else if i = j then a i - b i else a i) =
        a m * ∑ j ∈ J, ∏ i ∈ J, (if i < j then b i else if i = j then a i - b i else a i) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [Finset.prod_insert hmJ]
      have h1 : ¬ m < j := not_lt.mpr (hlt j hj).le
      have h2 : m ≠ j := (hlt j hj).ne'
      simp [h1, h2]
    rw [hm, hJm, hrest, ← ih]
    ring

/-- The hybrid tuples of the slot telescoping: `F` before slot `j`, `G - F` at `j`, `G` after. -/
def hyb (G F : ℕ → ℤ → ℝ) (j : ℕ) : ℕ → ℤ → ℝ :=
  fun i => if i < j then F i else if i = j then (fun n => G i n - F i n) else G i

theorem pelG_eq_sum (d k w H r : ℕ) (hk : 1 ≤ k) (G : ℕ → ℤ → ℝ)
    (hG0 : ∀ n, n ∉ Icc (1 : ℤ) (Ns d w H) → G 0 n = 0) :
    pelG d k w H r G = (1 / ((Ns d w H : ℝ) * (2 * Hp w H : ℕ))) *
      ∑ x ∈ Icc (1 : ℤ) (Ns d w H), ∑ y ∈ Icc 1 (2 * Hp w H),
        ∏ i ∈ Jk d k, G i (x + (if i = 0 then 0 else Ppoly (primorial w) r i y)) := by
  unfold pelG
  rw [pelOp_eq_sum _ _ _ _ _ _ hG0]
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have h0 : (0 : ℕ) ∉ Icc k d := by simp; omega
  show G 0 x * ∏ i ∈ Icc k d, G i (x + Ppoly (primorial w) r i y) =
    ∏ i ∈ insert 0 (Icc k d), G i (x + if i = 0 then 0 else Ppoly (primorial w) r i y)
  rw [Finset.prod_insert h0]
  simp only [↓reduceIte, add_zero]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  have : i ≠ 0 := by simp at hi; omega
  simp [this]

theorem pelG_sub_telescope (d k w H r : ℕ) (hk : 1 ≤ k) (G F : ℕ → ℤ → ℝ)
    (hG0 : ∀ n, n ∉ Icc (1 : ℤ) (Ns d w H) → G 0 n = 0)
    (hF0 : ∀ n, n ∉ Icc (1 : ℤ) (Ns d w H) → F 0 n = 0) :
    pelG d k w H r G - pelG d k w H r F = ∑ j ∈ Jk d k, pelG d k w H r (hyb G F j) := by
  have hh0 : ∀ j, ∀ n, n ∉ Icc (1 : ℤ) (Ns d w H) → hyb G F j 0 n = 0 := by
    intro j n hn
    unfold hyb
    split_ifs with h1 h2
    · exact hF0 n hn
    · simp [hG0 n hn, hF0 n hn]
    · omega
  rw [pelG_eq_sum d k w H r hk G hG0, pelG_eq_sum d k w H r hk F hF0]
  simp_rw [pelG_eq_sum d k w H r hk _ (hh0 _)]
  rw [← mul_sub, ← Finset.mul_sum, ← sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_sub_distrib, Finset.sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [prod_sub_prod_telescope_nat]
  refine sum_congr rfl fun j _ => prod_congr rfl fun i _ => ?_
  unfold hyb
  split_ifs <;> rfl

/-! ## `PelClose` from the GVN node and the forms-condition node -/

/-- The test family: `U¹_{q[L_3]}` duals and the `1`-bounded averaged box duals of `P_j`. -/
noncomputable def Tfam (K : KappaData) (κ : ℝ) (d k : ℕ) (w : ℝ → ℕ) (s0 D' : ℕ)
    (Pf : ℝ → ℕ → ℕ → ℕ → ℕ → Fin D' → MvPolynomial (Fin s0) ℤ) : TestFam :=
  fun X H b r _y _u j => U1Set K κ d k w X H ∪
    boxDualFam (ntz (Ns d (w X) H)) (Pf X H b r j) (Mbox κ (w X) H)

theorem mu_nonneg {χ : ℝ → ℝ} {κ : ℝ} {w H b r j : ℕ} {y u : ℤ} (hR : 1 ≤ Rpar κ w H) (n : ℤ) :
    0 ≤ mu χ κ w H b r j y u n := by
  have := muP_ge χ w (Rpar κ w H) hR (bJ b r j) y (u + n)
  unfold mu; linarith

/-- **`PelClose` from the GVN node data and the forms-condition data** (Steps 2–4 of
`lem:transfer-T1`; the densification step is `Densify.densify_box`, proved). -/
theorem pelClose_of_data (K : KappaData) (κ : ℝ) (hκ : 0 ≤ κ) (χ : ℝ → ℝ) (d k : ℕ) (hd : 2 ≤ d)
    (hk : 1 ≤ k) (η : ℝ) (hη : 0 < η) (w : ℝ → ℕ)
    (hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X)
    (s0 D' : ℕ) (hD' : 1 ≤ D') (Cbox c Kg : ℝ) (hc : 0 < c) (hKg : 0 ≤ Kg)
    (Pf : ℝ → ℕ → ℕ → ℕ → ℕ → Fin D' → MvPolynomial (Fin s0) ℤ)
    (hPfOK : EvU d η w fun X H b r => ∀ j ∈ Jk d k,
      PolyFamOK k d (Apar κ (w X) ^ Cbox) (Pf X H b r j))
    (hGVN : ∀ ε : ℝ, 0 < ε → EvU d η w fun X H b r =>
      ∀ y ∈ yWin (Xp (w X) X) \ H4P.HL.D.R15.Ew (w X) X,
      ∀ u ∈ uWin (Xp (w X) X) (Ns d (w X) H), ∀ j ∈ Jk d k,
      ∀ g : ℕ → ℤ → ℝ,
        (∀ i ∈ Jk d k, ∀ n : ℤ, |g i n| ≤ CdomR9 χ κ η * (mu χ κ (w X) H b r i y u n + 1)) →
        (∀ i ∈ Jk d k, ∀ n : ℤ, n ∉ Icc (1 : ℤ) (Ns d (w X) H) → g i n = 0) →
        |pelG d k (w X) H r g| ≤
          Kg * R9f.CFZBox.avg (hBox s0 (Mbox κ (w X) H)) (fun h =>
            R9f.CFZBox.boxPow (aOf (Pf X H b r j) h) (SOf D' (Mbox κ (w X) H))
              (emb (ntz (Ns d (w X) H)) (g j))) ^ c + ε)
    (hDens : ∀ δ : ℝ, 0 < δ → EvU d η w fun X H b r =>
      ∀ y ∈ yWin (Xp (w X) X) \ H4P.HL.D.R15.Ew (w X) X,
      ∀ u ∈ uWin (Xp (w X) X) (Ns d (w X) H), ∀ j ∈ Jk d k,
      ∀ P : Fin D' → MvPolynomial (Fin s0) ℤ, PolyFamOK k d (Apar κ (w X) ^ Cbox) P →
        let Nt := ntz (Ns d (w X) H)
        let M := Mbox κ (w X) H
        let m : ZMod Nt → ℝ := muT χ κ (w X) H b r j y u Nt
        R9f.CFZBox.avg univ m ≤ 2 ∧
        R9f.CFZBox.avg (hBox s0 M ×ˢ hBox s0 M) (fun hh =>
            R9f.CFZBox.boxPow (Fin.append (aOf P hh.1) (aOf P hh.2))
              (Fin.append (SOf D' M) (SOf D' M)) (fun x => m x + 1)) ≤
          2 ^ (2 ^ (D' + D')) + 1 ∧
        R9f.CFZBox.avg univ (fun x =>
            Densify.AD (hBox s0 M) (aOf P) (SOf D' M) (fun _ z => m z + 1) x ^ 4) ≤
          2 ^ (4 * (2 ^ D' - 1)) + 1 ∧
        R9f.CFZBox.avg (hBox s0 M ×ˢ hBox s0 M) (fun hh =>
            |R9f.CFZBox.boxPow (Fin.append (aOf P hh.1) (aOf P hh.2))
              (Fin.append (SOf D' M) (SOf D' M)) (fun x => m x - 1)|) ≤ δ) :
    PelClose χ κ d k η (CdomR9 χ κ η) w (Tfam K κ d k w s0 D' Pf) := by
  intro ε₂ hε₂
  set C := CdomR9 χ κ η with hCdef
  have hC1 : 1 ≤ C := one_le_CdomR9 χ κ η
  set nJ : ℕ := (Jk d k).card with hnJ
  have hnJ1 : 1 ≤ nJ := Finset.card_pos.mpr ⟨0, by simp [Jk]⟩
  have hnJ0 : (0 : ℝ) < nJ := by exact_mod_cast hnJ1
  set εg : ℝ := ε₂ / (2 * nJ) with hεg
  have hεg0 : 0 < εg := by positivity
  set β0 : ℝ := ε₂ / (2 * nJ * (Kg + 1)) with hβ0
  have hβ00 : 0 < β0 := by positivity
  set β : ℝ := β0 ^ c⁻¹ with hβ
  have hβpos : 0 < β := Real.rpow_pos_of_pos hβ00 _
  have hβc : β ^ c = β0 := Real.rpow_inv_rpow hβ00.le hc.ne'
  obtain ⟨η0, δ0, hη0, hδ0, Hd⟩ := Densify.densify_box D' hD' C 2 (2 ^ (2 ^ (D' + D')) + 1)
    (2 ^ (4 * (2 ^ D' - 1)) + 1) hC1 (by norm_num) (by positivity) (by positivity) β hβpos
  refine ⟨η0, hη0, ?_⟩
  have hSize := R9.sizeOK_of κ hκ d (by omega) η hη w hWlog
  unfold EvU at hPfOK hSize ⊢
  have hG' := hGVN εg hεg0
  have hD'' := hDens δ0 hδ0
  unfold EvU at hG' hD''
  filter_upwards [hPfOK, hG', hD'', hSize] with X h1 h2 h3 h4
  intro H b r hv y hy u hu G hG f' hf' hcl
  set N := Ns d (w X) H with hN
  set Nt := ntz N with hNt
  have hNNt : N < Nt := lt_ntz N
  have hR1 : 1 ≤ Rpar κ (w X) H := (h4 H b r hv).2.2.1
  set F : ℕ → ℤ → ℝ := fun j n => f' j n * indN N n with hF
  have hG0 : ∀ n, n ∉ Icc (1 : ℤ) N → G 0 n = 0 := hG.2 0 (by simp [Jk])
  have hF0 : ∀ j n, n ∉ Icc (1 : ℤ) N → F j n = 0 := by
    intro j n hn
    simp only [hF, indN]
    rw [ite_eq_right_iff.mpr (fun h => absurd (mem_Icc.mpr h) hn), mul_zero]
  have hFb : ∀ j n, |F j n| ≤ C := by
    intro j n
    simp only [hF, indN]
    split_ifs
    · rw [mul_one]; exact hf' j n
    · simp; linarith
  rw [pelG_sub_telescope d k (w X) H r hk G F hG0 (hF0 0)]
  -- each hybrid term
  have hterm : ∀ j ∈ Jk d k, |pelG d k (w X) H r (hyb G F j)| ≤ ε₂ / nJ := by
    intro j hj
    have hbd : ∀ i ∈ Jk d k, ∀ n : ℤ,
        |hyb G F j i n| ≤ C * (mu χ κ (w X) H b r i y u n + 1) := by
      intro i hi n
      have hm := mu_nonneg (χ := χ) (j := i) (b := b) (r := r) (y := y) (u := u) hR1 n
      have hGi := hG.1 i hi n
      unfold hyb
      split_ifs
      · have := hFb i n; nlinarith
      · calc |G i n - F i n| ≤ |G i n| + |F i n| := abs_sub _ _
          _ ≤ C * mu χ κ (w X) H b r i y u n + C := add_le_add hGi (hFb i n)
          _ = _ := by ring
      · nlinarith
    have hsupp : ∀ i ∈ Jk d k, ∀ n : ℤ, n ∉ Icc (1 : ℤ) N → hyb G F j i n = 0 := by
      intro i hi n hn
      unfold hyb
      split_ifs
      · exact hF0 i n hn
      · simp [hG.2 i hi n hn, hF0 i n hn]
      · exact hG.2 i hi n hn
    have hgv := h2 H b r hv y hy u hu j hj (hyb G F j) hbd hsupp
    have hjj : hyb G F j j = fun n => G j n - F j n := by simp [hyb]
    -- densification for f = emb (G_j - F_j)
    set P := Pf X H b r j with hP
    set M := Mbox κ (w X) H with hM
    set m : ZMod Nt → ℝ := muT χ κ (w X) H b r j y u Nt with hm
    obtain ⟨hB0, hB2, hB4, hδ⟩ := h3 H b r hv y hy u hu j hj P (h1 H b r hv j hj)
    have hm0 : ∀ x, 0 ≤ m x := fun x => mu_nonneg hR1 _
    have hfb : ∀ x, |emb Nt (hyb G F j j) x| ≤ C * (m x + 1) := by
      intro x
      rw [hjj]
      simp only [emb]
      by_cases hx : ((x.val : ℕ) : ℤ) ∈ Icc (1 : ℤ) N
      · have hw : wrapN Nt ((x.val : ℕ) : ℤ) = ((x.val : ℕ) : ℤ) := by
          rw [mem_Icc] at hx
          exact wrapN_of_mem hx.1 (by have : (N : ℤ) < Nt := by exact_mod_cast hNNt
                                      linarith [hx.2])
        have hmx : m x = mu χ κ (w X) H b r j y u ((x.val : ℕ) : ℤ) := by
          simp only [hm, muT, hw]
        rw [hmx]
        calc |G j _ - F j _| ≤ |G j _| + |F j _| := abs_sub _ _
          _ ≤ C * mu χ κ (w X) H b r j y u ((x.val : ℕ) : ℤ) + C :=
              add_le_add (hG.1 j hj _) (hFb j _)
          _ = _ := by ring
      · rw [hG.2 j hj _ hx, hF0 j _ hx, sub_zero, abs_zero]
        have := hm0 x; nlinarith
    have horth : ∀ G' : (Fin D' → Bool) → ZMod Nt → ℝ,
        (∀ ω, ω ≠ (fun _ => false) → ∀ x, |G' ω x| ≤ 1) →
        |Densify.pair (hBox s0 M) (aOf P) (SOf D' M) (emb Nt (hyb G F j j)) G'| ≤ η0 := by
      intro G' hG'
      set φ : ℤ → ℝ := fun n => Densify.AD (hBox s0 M) (aOf P) (SOf D' M) G' ((n : ℤ) : ZMod Nt)
        with hφ
      have hφT : φ ∈ Tfam K κ d k w s0 D' Pf X H b r y u j :=
        Or.inr ⟨G', hG', rfl⟩
      have hc1 := hcl j hj φ hφT
      have hsuppj : ∀ n, n ∉ Icc (1 : ℤ) N → hyb G F j j n = 0 := hsupp j hj
      unfold Densify.pair
      rw [avg_emb_mul N hNNt _ hsuppj]
      have hsum : ∑ n ∈ Icc (1 : ℤ) N, hyb G F j j n * Densify.AD (hBox s0 M) (aOf P)
            (SOf D' M) G' (n : ZMod Nt) =
          ∑ n ∈ Icc (1 : ℤ) N, (G j n - f' j n) * φ n := by
        refine sum_congr rfl fun n hn => ?_
        rw [hjj]
        have : indN N n = 1 := by
          simp only [indN]; rw [mem_Icc] at hn; exact ite_eq_left_iff.mpr (fun h => absurd hn h)
        simp [hF, this, hφ]
      rw [hsum]
      rcases Nat.eq_zero_or_pos N with hN0 | hNpos
      · rw [hN0]; simpa using hη0.le
      have hNt0 : (0 : ℝ) < Nt := by exact_mod_cast (ntz_prime N).pos
      have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
      have hEN : EN N (fun n => (G j n - f' j n) * φ n) =
          (1 / (N : ℝ)) * ∑ n ∈ Icc (1 : ℤ) N, (G j n - f' j n) * φ n := rfl
      rw [hEN] at hc1
      set S0 := ∑ n ∈ Icc (1 : ℤ) N, (G j n - f' j n) * φ n
      have hratio : (N : ℝ) / Nt ≤ 1 := by
        rw [div_le_one hNt0]; exact_mod_cast hNNt.le
      have : (1 / (Nt : ℝ)) * S0 = ((N : ℝ) / Nt) * ((1 / (N : ℝ)) * S0) := by
        field_simp
      rw [this, abs_mul, abs_of_nonneg (by positivity)]
      calc (N : ℝ) / Nt * |1 / (N : ℝ) * S0| ≤ 1 * η0 :=
            mul_le_mul hratio hc1 (abs_nonneg _) zero_le_one
        _ = η0 := one_mul _
    have hbox := Hd Nt (Fin s0 → ℤ) (hBox s0 M) (aOf P) (SOf D' M) m (emb Nt (hyb G F j j))
      hm0 hB0 hB2 hB4 hfb hδ horth
    have hnn : 0 ≤ R9f.CFZBox.avg (hBox s0 M) (fun h =>
        R9f.CFZBox.boxPow (aOf P h) (SOf D' M) (emb Nt (hyb G F j j))) :=
      R9f.CFZBox.avg_nonneg fun h _ => R9f.CFZBox.boxPow_nonneg hD' _ _ _
    have hpow : R9f.CFZBox.avg (hBox s0 M) (fun h =>
        R9f.CFZBox.boxPow (aOf P h) (SOf D' M) (emb Nt (hyb G F j j))) ^ c ≤ β0 := by
      rw [← hβc]; exact Real.rpow_le_rpow hnn hbox hc.le
    have hKgβ : Kg * β0 ≤ εg := by
      have hK1 : 0 < Kg + 1 := by linarith
      have e : Kg * β0 = εg * (Kg / (Kg + 1)) := by
        rw [hβ0, hεg]; field_simp
      rw [e]
      have hfrac : Kg / (Kg + 1) ≤ 1 := by rw [div_le_one hK1]; linarith
      nlinarith
    calc |pelG d k (w X) H r (hyb G F j)|
        ≤ Kg * R9f.CFZBox.avg (hBox s0 M) (fun h =>
            R9f.CFZBox.boxPow (aOf P h) (SOf D' M) (emb Nt (hyb G F j j))) ^ c + εg := hgv
      _ ≤ Kg * β0 + εg := by gcongr
      _ ≤ εg + εg := by linarith
      _ = ε₂ / nJ := by rw [hεg]; field_simp; ring
  calc |∑ j ∈ Jk d k, pelG d k (w X) H r (hyb G F j)|
      ≤ ∑ j ∈ Jk d k, |pelG d k (w X) H r (hyb G F j)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Jk d k, ε₂ / nJ := sum_le_sum hterm
    _ = ε₂ := by rw [sum_const, nsmul_eq_mul, ← hnJ]; field_simp

/-! ## `ModelResidualD` from the three nodes -/

/-- **`ModelResidualD` (the core of `lem:transfer-T1`) from the three Tao–Ziegler nodes.**
`(D_*, D_box, L_PET) = (max 2 D_thr, D', max L_thr^{GVN} L_thr^{Prop34})`; `w = min(wCap, w_0^{GVN}, w_0^{DensIn},
w_0^{Prop34})`; `T = Tfam` (the `U¹` duals and the `1`-bounded box duals of the GVN family). -/
theorem modelResidualD_of_nodes (hG : GVNNode) (hD : DensInNode) (hP : Prop34Node) :
    R9f.ModelResidualD := by
  intro χ hχ d hd η hη
  obtain ⟨s0, D', L1, Cbox, c, hD'1, hc, hGv⟩ := hG χ hχ d hd η hη
  obtain ⟨Dthr, L2, hPv⟩ := hP χ hχ d hd η hη s0 D' Cbox
  refine ⟨max 2 Dthr, D', max L1 L2, le_max_left _ _, ?_⟩
  intro K κ hDs hDb hLp hadm
  have hκ0 : 0 ≤ κ := hadm.pos.le
  obtain ⟨Kg, w1, hKg, hw1, hGw⟩ :=
    hGv K κ ((le_max_left _ _).trans hLp) hadm (CdomR9 χ κ η) (one_le_CdomR9 χ κ η)
  obtain ⟨w2, hw2, hDw⟩ := hD χ hχ d hd η hη s0 D' Cbox K κ hDb hadm
  obtain ⟨w3, hw3, hPw⟩ :=
    hPv K κ ((le_max_right _ _).trans hDs) hDb ((le_max_right _ _).trans hLp) hadm
  set w : ℝ → ℕ := fun X => min (wCap X) (min (w1 X) (min (w2 X) (w3 X))) with hwdef
  have hwT : Tendsto w atTop atTop := by
    refine tendsto_atTop.2 fun B => ?_
    filter_upwards [tendsto_wCap.eventually_ge_atTop B, hw1.eventually_ge_atTop B,
      hw2.eventually_ge_atTop B, hw3.eventually_ge_atTop B] with X h0 h1 h2 h3
    simp only [hwdef]
    exact le_min h0 (le_min h1 (le_min h2 h3))
  obtain ⟨-, hcap1, hcap2⟩ := wCap_props
  have hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X := by
    filter_upwards [hcap1] with X hX
    exact le_trans (by exact_mod_cast primorial_mono (min_le_left _ _)) hX
  have hwll : ∀ᶠ X : ℝ in atTop, (w X : ℝ) ≤ Real.log (Real.log X) / 2 := by
    filter_upwards [hcap2] with X hX
    exact le_trans (by exact_mod_cast (min_le_left _ _)) hX
  have hWOK : WOK w := ⟨hwT, hWlog, hwll⟩
  have hle1 : ∀ᶠ X : ℝ in atTop, w X ≤ w1 X :=
    Eventually.of_forall fun X => (min_le_right _ _).trans (min_le_left _ _)
  have hle2 : ∀ᶠ X : ℝ in atTop, w X ≤ w2 X :=
    Eventually.of_forall fun X =>
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle3 : ∀ᶠ X : ℝ in atTop, w X ≤ w3 X :=
    Eventually.of_forall fun X =>
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨w, hwT, hWlog, hwll, fun k hk hkd => ?_⟩
  obtain ⟨Pf, hPfOK, hGVNk⟩ := hGw w hWOK hle1 k hk hkd
  refine ⟨Tfam K κ d k w s0 D' Pf, ?_, ?_, ?_⟩
  · -- FamPseudo (TZ18 Prop 3.4 node)
    intro Kp ηp hηp
    have hp := hPw w hWOK hle3 k hk hkd Kp ηp hηp
    unfold EvU at hp hPfOK ⊢
    filter_upwards [hp, hPfOK] with X h1 h2
    intro H b r hv y hy u hu j hj
    refine ⟨fun φ hφ n _ => ?_, fun k' hk' cc hcc =>
      h1 H b r hv y hy u hu j hj (Pf X H b r j) (h2 H b r hv j hj) k' hk' cc hcc⟩
    rcases hφ with ⟨q, s, _, _, hs, rfl⟩ | ⟨G, hG1, rfl⟩
    · exact abs_u1Dual_le _ _ _ s hs n
    · exact abs_AD_le_one _ _ _ G hG1 _
  · -- PelClose (TZ18 Thm 4.4 node + forms-condition node + densification, proved)
    exact pelClose_of_data K κ hκ0 χ d k hd hk η hη w hWlog s0 D' hD'1 Cbox c Kg hc hKg Pf
      hPfOK hGVNk (fun δ hδ => hDw w hWOK hle2 k hk hkd δ hδ)
  · -- U1In
    intro X H b r y u q hq1 hqM s hs
    exact Or.inl ⟨q, s, hq1, hqM, hs, rfl⟩

/-- **`thm:main-grh` from literature inputs and the three Tao–Ziegler nodes.** -/
theorem mainGRH_of_TZnodes (hHR : H4P.HL.E.Sel.HR_Thm5_7)
    (hSW : H4P.HL.D.Inputs.SiegelWalfisz) (hP : H4P.HL.D.Inputs.PeluseThm33)
    (hRvM : H4P.HL.D.Case1.Inputs.RvM_LocalCount) (hMV : H4P.HL.D.Inputs.MV07.theorem_12_12)
    (hG : GVNNode) (hD : DensInNode) (h34 : Prop34Node) :
    (H4P.HL.C2.Stmt.MainGRH ∧ H4P.HL.C2.Stmt.MainGRH_natural ∧ H4P.HL.C2.Stmt.MainGRH_ae ∧
      H4P.HL.C2.Stmt.SmallDegree ∧ H4P.HL.C2.Stmt.SmallDegree_natural) ∧
      H4P.HL.C2.Stmt.MidDegree :=
  mainGRH_of_modelResidualD hHR hSW hP hRvM hMV (modelResidualD_of_nodes hG hD h34)

end H4P.HL.E.T1Core

#print axioms H4P.HL.E.T1Core.pelClose_of_data
#print axioms H4P.HL.E.T1Core.modelResidualD_of_nodes
#print axioms H4P.HL.E.T1Core.mainGRH_of_TZnodes
