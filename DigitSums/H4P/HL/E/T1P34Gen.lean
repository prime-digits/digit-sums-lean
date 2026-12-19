import DigitSums.H4P.HL.E.T1P34Term
import DigitSums.H4P.HL.E.R9f_Prop34

/-!
# T1P34 (general `K'` at one point): [TZ18, Prop. 3.4] from `K' = 0, 1, 2` and the dual
function approximation

Each factor `G_l` (`l < K''`) is `1`-bounded and comes with an approximant
`G̃_l = ∑_{i < n_l} c_{l,i} ∏_{j < k_{l,i}} F_{l,i,j}` (`|G̃_l| ≤ 2`, `‖G_l - G̃_l‖_{L²} ≤ ε_a`) built
from `Good` `U`-duals; either `G_l = G̃_l` (a `U`-type factor) or `G_l` is an averaged box dual of
the polynomial family `P`. Then (`point_gen`, via `R9f.Prop34.prop34_general_Kprime`, `termK0`,
`termK1`, `termK2`):
`|E (μ - 1) ∏_l G_l| ≤ δ₀ + (∑_l 2^l) √3 √(δ₁₂ + 2 ε_a²)`.
-/

open Finset MvPolynomial
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8

namespace H4P.HL.E.T1Dens

open H4P.HL.E.R9f.CFZBox
open T1Core (aOf SOf hBox)

/-- An approximant `∑_i c_i ∏_j F_{i,j}`. -/
structure Approx (N m : ℕ) where
  nt : ℕ
  cc : Fin nt → ℝ
  kk : Fin nt → ℕ
  D : (i : Fin nt) → Fin (kk i) → UD N m

noncomputable def Approx.ev {N m : ℕ} (A : Approx N m) (x : ZMod N) : ℝ :=
  ∑ i, A.cc i * ∏ j, (A.D i j).ev x

def Approx.Good {N m : ℕ} (A : Approx N m) (T Lmin qm Kt : ℕ) : Prop :=
  A.nt ≤ Kt ∧ (∀ i, |A.cc i| ≤ 1) ∧ (∀ i, A.kk i ≤ Kt) ∧
    ∀ i j, (A.D i j).Good T ∧ Lmin ≤ (A.D i j).L ∧ (A.D i j).q ≤ qm

/-- The single-dual approximant `1 · F`. -/
def Approx.single {N m : ℕ} (u : UD N m) : Approx N m := ⟨1, fun _ => 1, fun _ => 1, fun _ _ => u⟩

theorem Approx.single_ev {N m : ℕ} (u : UD N m) (x : ZMod N) : (Approx.single u).ev x = u.ev x := by
  unfold Approx.ev Approx.single
  simp only [Fin.sum_univ_one, Fin.prod_univ_one, one_mul]

theorem Approx.single_good {N m : ℕ} {u : UD N m} {T Lmin qm Kt : ℕ} (hu : u.Good T)
    (hL : Lmin ≤ u.L) (hq : u.q ≤ qm) (hKt : 1 ≤ Kt) : (Approx.single u).Good T Lmin qm Kt :=
  ⟨hKt, fun _ => by simp [Approx.single], fun _ => hKt, fun _ _ => ⟨hu, hL, hq⟩⟩

theorem avg_P34 {α : Type*} (S : Finset α) (f : α → ℝ) : R9f.Prop34.avg S f = avg S f := rfl

theorem qm_pow_le {qm : ℕ} (hqm : 1 ≤ qm) {a b : ℕ} (hab : a ≤ b) {Qb : ℝ}
    (h : ((qm ^ b : ℕ) : ℝ) ≤ Qb) : ((qm ^ a : ℕ) : ℝ) ≤ Qb :=
  le_trans (by exact_mod_cast Nat.pow_le_pow_right hqm hab) h

section Pt

variable {d : ℕ} {Lmax Cc : ℝ} {χ : ℝ → ℝ} {w : ℕ} {Rr : ℝ} {b r j : ℕ} {y u : ℤ}
    {Nt : ℕ} [NeZero Nt] {Hr AC ε : ℝ} {m s0 D' : ℕ} {P : Fin D' → MvPolynomial (Fin s0) ℤ}
    {T M : ℕ} {Qb B0 : ℝ}

/-- `K' = 0` for a product of approximants. -/
theorem hK0_bound (h : PtHyp d Lmax Cc χ w Rr b r j y u Nt Hr AC ε m s0 D' P T M Qb B0)
    {K'' : ℕ} (A : Fin K'' → Approx Nt m) {Lmin qm Kt : ℕ} (hA : ∀ l, (A l).Good T Lmin qm Kt)
    (hLmin : 1 ≤ Lmin) (hqm : 1 ≤ qm) (hQb : ((qm ^ ((K'' + 2) * Kt) : ℕ) : ℝ) ≤ Qb) :
    |avg univ (fun x => (mT χ w Rr (bJ b r j) y u Nt x - 1) * ∏ l, (A l).ev x)| ≤
      (Kt : ℝ) ^ K'' * ((K'' * Kt : ℕ) * (2 * m * Qb * T / Lmin) * 3 + betaB m D' ε) := by
  classical
  set ν := mT χ w Rr (bJ b r j) y u Nt
  set δ := 2 * (m : ℝ) * Qb * T / Lmin
  have hδ : 0 ≤ δ := by have := h.hQb1; positivity
  -- expansion
  have e : ∀ x, ∏ l, (A l).ev x = ∑ I : (l : Fin K'') → Fin (A l).nt,
      (∏ l, (A l).cc (I l)) * ∏ p : (Σ l, Fin ((A l).kk (I l))), ((A p.1).D (I p.1) p.2).ev x := by
    intro x
    unfold Approx.ev
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun I _ => ?_
    rw [prod_mul_distrib]
    congr 1
    exact (Fintype.prod_sigma' (fun (l : Fin K'') (jj : Fin ((A l).kk (I l))) =>
      ((A l).D (I l) jj).ev x)).symm
  simp_rw [e, mul_sum]
  rw [avg_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ I : (l : Fin K'') → Fin (A l).nt,
      |avg univ (fun x => ν x - 1 |> fun c => c * ((∏ l, (A l).cc (I l)) *
        ∏ p : (Σ l, Fin ((A l).kk (I l))), ((A p.1).D (I p.1) p.2).ev x))| ≤
        (K'' * Kt : ℕ) * δ * 3 + betaB m D' ε := by
    intro I
    have hc : |∏ l, (A l).cc (I l)| ≤ 1 := by
      rw [abs_prod]; exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun l _ => (hA l).2.1 _
    have e2 : (fun x => (ν x - 1) * ((∏ l, (A l).cc (I l)) *
        ∏ p : (Σ l, Fin ((A l).kk (I l))), ((A p.1).D (I p.1) p.2).ev x)) =
        (fun x => (∏ l, (A l).cc (I l)) * ((ν x - 1) *
          ∏ p : (Σ l, Fin ((A l).kk (I l))), ((A p.1).D (I p.1) p.2).ev x)) := by
      funext x; ring
    simp only [e2]
    rw [avg_const_mul, abs_mul]
    have hcard : Fintype.card (Σ l, Fin ((A l).kk (I l))) ≤ K'' * Kt := by
      rw [Fintype.card_sigma]
      calc ∑ l, Fintype.card (Fin ((A l).kk (I l))) ≤ ∑ _l : Fin K'', Kt :=
            sum_le_sum fun l _ => by simpa using (hA l).2.2.1 (I l)
        _ = K'' * Kt := by simp
    have hk := termK0 h (fun p : (Σ l, Fin ((A l).kk (I l))) => (A p.1).D (I p.1) p.2)
      (fun p => ((hA p.1).2.2.2 _ _).1) hLmin (fun p => ((hA p.1).2.2.2 _ _).2.1)
      (fun p => ((hA p.1).2.2.2 _ _).2.2)
      (qm_pow_le hqm (by nlinarith) hQb)
    refine (mul_le_of_le_one_left (abs_nonneg _) hc).trans (hk.trans ?_)
    have : (Fintype.card (Σ l, Fin ((A l).kk (I l))) : ℝ) ≤ (K'' * Kt : ℕ) := by
      exact_mod_cast hcard
    have := mul_le_mul_of_nonneg_right this hδ
    linarith
  refine (sum_le_sum fun I _ => hterm I).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_pi]
  have hcI : ((∏ l, Fintype.card (Fin (A l).nt) : ℕ) : ℝ) ≤ (Kt : ℝ) ^ K'' := by
    have : ∏ l, Fintype.card (Fin (A l).nt) ≤ Kt ^ K'' := by
      calc ∏ l, Fintype.card (Fin (A l).nt) ≤ ∏ _l : Fin K'', Kt :=
            prod_le_prod' fun l _ => by simpa using (hA l).1
        _ = Kt ^ K'' := by simp
    exact_mod_cast this
  exact mul_le_mul_of_nonneg_right hcI (by have := betaB_nonneg m D' h.hε; positivity)

/-- `δ₁₂`. -/
noncomputable def d12 (Kt : ℕ) (δ β : ℝ) : ℝ :=
  β + 2 * Kt * (Kt * δ * 3 + β) + Kt * Kt * ((2 * Kt : ℕ) * δ * 3 + β)

set_option maxHeartbeats 1000000 in
/-- `K' = 0, 1, 2` for `(μ - 1)(G - G̃)²`, `G` an averaged box dual. -/
theorem hK12_bound (h : PtHyp d Lmax Cc χ w Rr b r j y u Nt Hr AC ε m s0 D' P T M Qb B0)
    (g : (Fin D' → Bool) → ZMod Nt → ℝ) (hg : ∀ ω, ω ≠ (fun _ => false) → ∀ y, |g ω y| ≤ 1)
    (A : Approx Nt m) {Lmin qm Kt : ℕ} (hA : A.Good T Lmin qm Kt)
    (hLmin : 1 ≤ Lmin) (hqm : 1 ≤ qm) (hQb : ((qm ^ (2 * Kt) : ℕ) : ℝ) ≤ Qb) :
    |avg univ (fun x => (mT χ w Rr (bJ b r j) y u Nt x - 1) *
      (T1Core.Densify.AD (hBox s0 M) (aOf P) (SOf D' M) g x - A.ev x) ^ 2)| ≤
      d12 Kt (2 * m * Qb * T / Lmin) (betaB m D' ε) := by
  classical
  set ν := mT χ w Rr (bJ b r j) y u Nt
  set G := T1Core.Densify.AD (hBox s0 M) (aOf P) (SOf D' M) g
  set δ := 2 * (m : ℝ) * Qb * T / Lmin
  set β := betaB m D' ε
  have hδ : 0 ≤ δ := by have := h.hQb1; positivity
  have hβ : 0 ≤ β := betaB_nonneg m D' h.hε
  set X : (i : Fin A.nt) → ZMod Nt → ℝ := fun i x => ∏ jj, (A.D i jj).ev x
  set Y : (i i' : Fin A.nt) → ZMod Nt → ℝ := fun i i' x =>
    ∏ p : Fin (A.kk i) ⊕ Fin (A.kk i'), (Sum.elim (A.D i) (A.D i') p).ev x
  have hXY : ∀ i i' x, X i x * X i' x = Y i i' x := by
    intro i i' x
    simp only [X, Y, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
  have hpt : ∀ x, (ν x - 1) * (G x - A.ev x) ^ 2 =
      (ν x - 1) * (G x * G x) * ∏ p : Empty, (Empty.elim p : UD Nt m).ev x -
        2 * ∑ i, A.cc i * ((ν x - 1) * G x * X i x) +
        ∑ i, ∑ i', A.cc i * A.cc i' * ((ν x - 1) * Y i i' x) := by
    intro x
    have eA : A.ev x = ∑ i, A.cc i * X i x := rfl
    simp only [← hXY]
    have eE : ∏ p : Empty, (Empty.elim p : UD Nt m).ev x = 1 := by simp
    rw [eA, eE, mul_one]
    have e2 : (∑ i, A.cc i * X i x) ^ 2 = ∑ i, ∑ i', A.cc i * A.cc i' * (X i x * X i' x) := by
      rw [sq, sum_mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun i' _ => by ring
    have h2 : ∑ i, A.cc i * ((ν x - 1) * G x * X i x) =
        (ν x - 1) * G x * ∑ i, A.cc i * X i x := by
      rw [mul_sum]; exact sum_congr rfl (fun i _ => by ring)
    have h3 : ∑ i, ∑ i', A.cc i * A.cc i' * ((ν x - 1) * (X i x * X i' x)) =
        (ν x - 1) * (∑ i, A.cc i * X i x) ^ 2 := by
      rw [e2, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun i' _ => by ring
    rw [h2, h3]; ring
  simp_rw [hpt]
  rw [avg_add, avg_sub, avg_const_mul, avg_sum, avg_sum]
  simp_rw [avg_sum, avg_const_mul]
  -- the three bounds
  have hT1 : |avg univ (fun x => (ν x - 1) * (G x * G x) *
      ∏ p : Empty, (Empty.elim p : UD Nt m).ev x)| ≤ β := by
    have k := termK2 h g g hg hg (fun p : Empty => (Empty.elim p : UD Nt m)) (fun p => p.elim)
      hLmin (fun p => p.elim) (fun p => p.elim) (qm := qm)
      (by simpa using (qm_pow_le hqm (Nat.zero_le _) hQb))
    simpa using k
  have hT2 : ∀ i, |avg univ (fun x => (ν x - 1) * G x * X i x)| ≤ Kt * δ * 3 + β := by
    intro i
    have k := termK1 h g hg (A.D i) (fun jj => (hA.2.2.2 i jj).1) hLmin
      (fun jj => (hA.2.2.2 i jj).2.1) (fun jj => (hA.2.2.2 i jj).2.2)
      (qm_pow_le hqm (by have := hA.2.2.1 i; simp; omega) hQb)
    refine k.trans ?_
    have : (Fintype.card (Fin (A.kk i)) : ℝ) ≤ Kt := by simpa using (hA.2.2.1 i)
    have := mul_le_mul_of_nonneg_right this hδ
    linarith
  have hT3 : ∀ i i', |avg univ (fun x => (ν x - 1) * Y i i' x)| ≤ (2 * Kt : ℕ) * δ * 3 + β := by
    intro i i'
    have hc : Fintype.card (Fin (A.kk i) ⊕ Fin (A.kk i')) ≤ 2 * Kt := by
      simp; have := hA.2.2.1 i; have := hA.2.2.1 i'; omega
    have k := termK0 h (Sum.elim (A.D i) (A.D i'))
      (fun p => by rcases p with jj | jj; exact (hA.2.2.2 i jj).1; exact (hA.2.2.2 i' jj).1)
      hLmin
      (fun p => by rcases p with jj | jj; exact (hA.2.2.2 i jj).2.1; exact (hA.2.2.2 i' jj).2.1)
      (fun p => by rcases p with jj | jj; exact (hA.2.2.2 i jj).2.2; exact (hA.2.2.2 i' jj).2.2)
      (qm_pow_le hqm hc hQb)
    refine k.trans ?_
    have : (Fintype.card (Fin (A.kk i) ⊕ Fin (A.kk i')) : ℝ) ≤ (2 * Kt : ℕ) := by
      exact_mod_cast hc
    have := mul_le_mul_of_nonneg_right this hδ
    linarith
  have hS2 : |∑ i, A.cc i * avg univ (fun x => (ν x - 1) * G x * X i x)| ≤
      Kt * (Kt * δ * 3 + β) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |A.cc i * avg univ (fun x => (ν x - 1) * G x * X i x)|
        ≤ ∑ _i : Fin A.nt, (Kt * δ * 3 + β) := by
          refine sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hA.2.1 i)).trans (hT2 i)
      _ ≤ Kt * (Kt * δ * 3 + β) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (show (A.nt : ℝ) ≤ Kt by exact_mod_cast hA.1)
            (by positivity)
  have hS3 : |∑ i, ∑ i', A.cc i * A.cc i' * avg univ (fun x => (ν x - 1) * Y i i' x)| ≤
      Kt * Kt * ((2 * Kt : ℕ) * δ * 3 + β) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |∑ i', A.cc i * A.cc i' * avg univ (fun x => (ν x - 1) * Y i i' x)|
        ≤ ∑ _i : Fin A.nt, (Kt * ((2 * Kt : ℕ) * δ * 3 + β)) := by
          refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ i', |A.cc i * A.cc i' * avg univ (fun x => (ν x - 1) * Y i i' x)|
              ≤ ∑ _i' : Fin A.nt, ((2 * Kt : ℕ) * δ * 3 + β) := by
                refine sum_le_sum fun i' _ => ?_
                rw [abs_mul, abs_mul]
                have h1 := hA.2.1 i; have h2 := hA.2.1 i'
                have h12 : |A.cc i| * |A.cc i'| ≤ 1 := by
                  nlinarith [abs_nonneg (A.cc i), abs_nonneg (A.cc i')]
                exact (mul_le_of_le_one_left (abs_nonneg _) h12).trans (hT3 i i')
            _ ≤ Kt * ((2 * Kt : ℕ) * δ * 3 + β) := by
                rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right (show (A.nt : ℝ) ≤ Kt by exact_mod_cast hA.1)
                  (by positivity)
      _ ≤ Kt * Kt * ((2 * Kt : ℕ) * δ * 3 + β) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc (Kt : ℝ)]
          exact mul_le_mul_of_nonneg_right (show (A.nt : ℝ) ≤ Kt by exact_mod_cast hA.1)
            (by positivity)
  unfold d12
  calc _ ≤ |avg univ (fun x => (ν x - 1) * (G x * G x) *
          ∏ p : Empty, (Empty.elim p : UD Nt m).ev x)| +
        2 * |∑ i, A.cc i * avg univ (fun x => (ν x - 1) * G x * X i x)| +
        |∑ i, ∑ i', A.cc i * A.cc i' * avg univ (fun x => (ν x - 1) * Y i i' x)| := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_) le_rfl)
        rw [abs_mul, abs_two]
    _ ≤ _ := by linarith

theorem d12_nonneg (Kt : ℕ) {δ β : ℝ} (hδ : 0 ≤ δ) (hβ : 0 ≤ β) : 0 ≤ d12 Kt δ β := by
  unfold d12; positivity

/-- **[TZ18, Prop. 3.4] at one point, general `K'`.** -/
theorem point_gen (h : PtHyp d Lmax Cc χ w Rr b r j y u Nt Hr AC ε m s0 D' P T M Qb B0)
    {K'' : ℕ} (G : Fin K'' → ZMod Nt → ℝ) (A : Fin K'' → Approx Nt m) {Lmin qm Kt : ℕ}
    (hA : ∀ l, (A l).Good T Lmin qm Kt) (hLmin : 1 ≤ Lmin) (hqm : 1 ≤ qm)
    (hQb : ((qm ^ ((K'' + 2) * Kt) : ℕ) : ℝ) ≤ Qb)
    (hG1 : ∀ l x, |G l x| ≤ 1) (hGt : ∀ l x, |(A l).ev x| ≤ 2) {εa : ℝ}
    (hL2 : ∀ l, R9f.Prop34.L2 (fun x => G l x - (A l).ev x) ≤ εa)
    (hcase : ∀ l, (∀ x, G l x = (A l).ev x) ∨
      ∃ g : (Fin D' → Bool) → ZMod Nt → ℝ, (∀ ω, ω ≠ (fun _ => false) → ∀ y, |g ω y| ≤ 1) ∧
        ∀ x, G l x = T1Core.Densify.AD (hBox s0 M) (aOf P) (SOf D' M) g x) :
    |avg univ (fun x => (mT χ w Rr (bJ b r j) y u Nt x - 1) * ∏ l, G l x)| ≤
      (Kt : ℝ) ^ K'' * ((K'' * Kt : ℕ) * (2 * m * Qb * T / Lmin) * 3 + betaB m D' ε) +
        (∑ l : Fin K'', (2 : ℝ) ^ l.val) * Real.sqrt 3 *
          Real.sqrt (d12 Kt (2 * m * Qb * T / Lmin) (betaB m D' ε) + 2 * εa ^ 2) := by
  set ν := mT χ w Rr (bJ b r j) y u Nt
  have hδ : 0 ≤ 2 * (m : ℝ) * Qb * T / Lmin := by have := h.hQb1; positivity
  have hβ := betaB_nonneg m D' h.hε
  have key := R9f.Prop34.prop34_general_Kprime (μ := ν) h.hνpos (G := G)
    (Gt := fun l => (A l).ev) hG1 hGt (d12_nonneg Kt hδ hβ) hL2
    (hK0_bound h A hA hLmin hqm hQb)
    (fun l => by
      rcases hcase l with hU | ⟨g, hg, hGg⟩
      · have : (fun x => (ν x - 1) * (G l x - (A l).ev x) ^ 2) = fun _ => 0 := by
          funext x; rw [hU x]; ring
        show |avg univ (fun x => (ν x - 1) * (G l x - (A l).ev x) ^ 2)| ≤ _
        rw [this, avg_const univ_nonempty, abs_zero]
        exact d12_nonneg Kt hδ hβ
      · have : (fun x => (ν x - 1) * (G l x - (A l).ev x) ^ 2) =
            fun x => (ν x - 1) *
              (T1Core.Densify.AD (hBox s0 M) (aOf P) (SOf D' M) g x - (A l).ev x) ^ 2 := by
          funext x; rw [hGg x]
        show |avg univ (fun x => (ν x - 1) * (G l x - (A l).ev x) ^ 2)| ≤ _
        rw [this]
        exact hK12_bound h g hg (A l) (hA l) hLmin hqm
          (qm_pow_le hqm (by nlinarith) hQb))
  refine key.trans (add_le_add le_rfl ?_)
  have h3 : Real.sqrt (R9f.Prop34.avg univ (fun x => ν x + 1)) ≤ Real.sqrt 3 := by
    refine Real.sqrt_le_sqrt ?_
    rw [avg_P34, avg_add, avg_const univ_nonempty]
    linarith [h.hEν]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity))
    (Real.sqrt_nonneg _)

end Pt

end H4P.HL.E.T1Dens
