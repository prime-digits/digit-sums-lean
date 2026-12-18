import Mathlib
import DigitSums.H1A.Spec

namespace DigitSums.H1A.InternalSpecs

open Finset DigitSums.H1A.Spec
open scoped BigOperators Classical

noncomputable section

/-!
# Intermediate H1 Specifications (`DigitSums.H1A.InternalSpecs`)

Consolidates the internal intermediate definitions and propositions from
`notes/lean-exchange/Spec/D40c.lean` and `notes/lean-exchange/Spec/D40d.lean`
used in the proof of `thm:main` (`lem:mass`, `lem:walsh`, `lem:restriction`,
`prop:box`, `prop:sampler`, `prop:gap`). Pure statements only; zero proofs, zero `sorry`.
-/

/-! ## From `Spec.D40c` -/

/-- Uniform expectation of `e(P(x))` over `x ∈ Word n = F₂ⁿ`. -/
def phaseAvg {n : ℕ} (P : Phase n) : ℂ :=
  (∑ x : Word n, phaseVal P x) / (2 : ℂ) ^ n

/-- Centered binary prime weight `D_n(m) = Λ(m) - 2 · 1_{m odd}`. -/
def weightDn (m : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt m - (if m % 2 = 1 then 2 else 0)

/-- Cyclic Gowers `U^s(Z / 2^n Z)` norm of `f : ZMod (2^n) → ℂ`. -/
def cyclicGowersNorm (n s : ℕ) (f : ZMod (2 ^ n) → ℂ) : ℝ :=
  let avg : ℂ :=
    (∑ x : ZMod (2 ^ n), ∑ h : Fin s → ZMod (2 ^ n),
      ∏ ω : Fin s → Bool,
        conjBy (Finset.univ.filter (fun i : Fin s => ω i = true)).card
          (f (x + ∑ i : Fin s, if ω i then h i else 0))) /
    ((2 : ℂ) ^ (n * (s + 1)))
  (‖avg‖) ^ ((1 : ℝ) / (2 : ℝ) ^ s)

/-- Dot product `S · x` in `F₂`. -/
def dotF2 {n : ℕ} (S x : Word n) : ZMod 2 :=
  ∑ i : Fin n, S i * x i

/-- Binary Walsh character `(-1)^{S · x}` on `Word n`. -/
def walshChar {n : ℕ} (S x : Word n) : ℂ :=
  if dotF2 S x = 0 then 1 else -1

/-- Walsh-Fourier coefficient `f̂(S) = 2^{-n} ∑_{x ∈ V_n} f(x) (-1)^{S · x}`. -/
def walshHat {n : ℕ} (f : Word n → ℂ) (S : Word n) : ℂ :=
  (∑ x : Word n, f x * walshChar S x) / (2 : ℂ) ^ n

/-- Walsh `ℓ¹` (algebra) norm `‖f‖_A = ∑_{S ∈ V_n} |f̂(S)|`. -/
def walshL1 {n : ℕ} (f : Word n → ℂ) : ℝ :=
  ∑ S : Word n, ‖walshHat f S‖

/-- Lower-degree expansion cost `L_j(P) = -log sup_{deg A < j} |E_x e(P(x) - A(x))|`. -/
def Lcost {n : ℕ} (j : ℕ) (P : Phase n) : ℝ :=
  -Real.log (sSup {r : ℝ | ∃ A : Phase n, degreeLE (j - 1) A ∧ r = ‖phaseAvg (fun x => P x - A x)‖})

/-- Zero out all bits in `S ⊆ Fin n` inside a phase `P : Phase n`. -/
def zeroBits {n : ℕ} (S : Finset (Fin n)) (P : Phase n) : Phase n :=
  fun x => P (fun i => if i ∈ S then 0 else x i)

/-- Distance to the nearest integer `‖y‖ = |y - round y|`. -/
def distInt (y : ℝ) : ℝ :=
  |y - (round y : ℝ)|

/-- Middle Walsh character `w_{S'}(m) = (-1)^{∑_{i ∈ S'} x_i(m)}` for `S' ⊆ range n`. -/
def midWalsh (S' : Finset ℕ) (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ (S'.filter (fun i => m.testBit i)).card

/-- `lem:mass` (part 1): minimum `ℓ¹` expansion cost. -/
def lem_mass_part_min_l1 : Prop :=
  ∀ (n j : ℕ), 2 ≤ j → ∀ P : Phase n, degreeLE j P →
    (∀ (ι : Finset ℕ) (c : ℕ → ℂ) (A : ℕ → Phase n),
      (∀ α ∈ ι, degreeLE (j - 1) (A α)) →
      (∀ x : Word n, phaseVal P x = ∑ α ∈ ι, c α * phaseVal (A α) x) →
      Real.exp (Lcost j P) ≤ ∑ α ∈ ι, ‖c α‖) ∧
    (∃ (ι : Finset ℕ) (c : ℕ → ℂ) (A : ℕ → Phase n),
      (∀ α ∈ ι, degreeLE (j - 1) (A α)) ∧
      (∀ x : Word n, phaseVal P x = ∑ α ∈ ι, c α * phaseVal (A α) x) ∧
      ∑ α ∈ ι, ‖c α‖ = Real.exp (Lcost j P))

/-- `lem:mass` (part 2): five structural properties of `Lcost`. -/
def lem_mass_part_props : Prop :=
  ∀ (n j : ℕ), 2 ≤ j →
    (∀ P Q : Phase n, degreeLE j P → degreeLE j Q →
      Lcost j (fun x => P x + Q x) ≤ Lcost j P + Lcost j Q) ∧
    (∀ P : Phase n, degreeLE j P →
      Lcost j (fun x => -P x) = Lcost j P) ∧
    (∀ P R : Phase n, degreeLE j P → degreeLE (j - 1) R →
      Lcost j (fun x => P x + R x) = Lcost j P) ∧
    (∀ (m : ℕ) (P : Phase n) (T : Word m →ₗ[ZMod 2] Word n) (v : Word n),
      degreeLE j P → Lcost j (fun y => P (T y + v)) ≤ Lcost j P) ∧
    (∀ (P : Phase n) (S : Finset (Fin n)),
      degreeLE j P → Lcost j P - Lcost j (zeroBits S P) ≤ (S.card : ℝ) * Real.log 2)

/-- `lem:mass` (Paper 1 v2 ll. 222-228). -/
def lem_mass : Prop :=
  lem_mass_part_min_l1 ∧ lem_mass_part_props

/-- `lem:walsh` (Paper 1 v2 ll. 304-307). -/
def lem_walsh : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ n : ℕ, 1 ≤ n → ∀ S : Word n,
      let w : ℕ := (Finset.univ.filter (fun i : Fin n => S i ≠ 0)).card
      cyclicGowersNorm n s (fun z => walshChar S (bits n (ZMod.val z))) ≤
        C * Real.exp (-c * (w : ℝ))

/-! ## From `Spec.D40d` -/

/-- Product retention probability of subset `R ⊆ Fin r` under independent unit
retention probabilities `q : Fin r → ℝ`. -/
def prodProb (r : ℕ) (q : Fin r → ℝ) (R : Finset (Fin r)) : ℝ :=
  (∏ u ∈ R, q u) * (∏ u ∈ (Finset.univ : Finset (Fin r)) \ R, (1 - q u))

/-- Restriction of a phase `P : Phase n` to the bits whose unit lies in `R`,
setting all other bits to zero. -/
def restrictUnits {n r : ℕ} (unitOf : Fin n → Fin r) (R : Finset (Fin r))
    (P : Phase n) : Phase n :=
  zeroBits (Finset.univ.filter (fun i : Fin n => unitOf i ∉ R)) P

/-- Starting bit offset of word `b : Fin t` in a concatenation of words of lengths `m`. -/
def blockOffset {t : ℕ} (m : Fin t → ℕ) (b : Fin t) : ℕ :=
  ∑ c ∈ Finset.univ.filter (fun c : Fin t => c.val < b.val), m c

/-- Total bit length of `t` consecutive words of lengths `m : Fin t → ℕ`. -/
def totalLen {t : ℕ} (m : Fin t → ℕ) : ℕ :=
  ∑ b : Fin t, m b

/-- Map a tuple of cyclic words `x : ∀ b, ZMod (2 ^ m b)` to a flat binary word
of length `totalLen m`. -/
def concatCyclic {t : ℕ} (m : Fin t → ℕ)
    (x : ∀ b : Fin t, ZMod (2 ^ m b)) : Word (totalLen m) :=
  fun i =>
    ∑ b : Fin t,
      if blockOffset m b ≤ i.val ∧ i.val < blockOffset m b + m b then
        if (ZMod.val (x b)).testBit (i.val - blockOffset m b) then (1 : ZMod 2) else 0
      else 0

/-- Keep only the coordinates lying in blocks `b ∈ V`, zeroing all other blocks. -/
def keepBlocks {t : ℕ} (m : Fin t → ℕ) (V : Finset (Fin t))
    (w : Word (totalLen m)) : Word (totalLen m) :=
  fun i =>
    if ∃ b ∈ V, blockOffset m b ≤ i.val ∧ i.val < blockOffset m b + m b then w i else 0

/-- Anchored interaction `P°` of a phase `P` on `t` words: the alternating sum
over subsets `V ⊆ Fin t` of `P` restricted to `V` with omitted words set to zero. -/
def anchoredPhase {t : ℕ} (m : Fin t → ℕ) (P : Phase (totalLen m)) : Phase (totalLen m) :=
  fun w => ∑ V : Finset (Fin t),
    (((-1 : ℤ) ^ (t - V.card) : ℤ) • P (keepBlocks m V w))

/-- Cartesian cyclic box norm `‖F‖_{□(s)}` on `∏_b (Z / 2^{m_b} Z)` with orders `s_b`. -/
def cartesianBoxNorm {t : ℕ} (m s : Fin t → ℕ)
    (F : (∀ b : Fin t, ZMod (2 ^ m b)) → ℂ) : ℝ :=
  let avg : ℂ :=
    (∑ x : (∀ b : Fin t, ZMod (2 ^ m b)),
      ∑ h : (∀ b : Fin t, Fin (s b) → ZMod (2 ^ m b)),
        ∏ ω : (∀ b : Fin t, Fin (s b) → Bool),
          conjBy
            (∑ b : Fin t, (Finset.univ.filter (fun l : Fin (s b) => ω b l = true)).card)
            (F (fun b => x b + ∑ l : Fin (s b), if ω b l then h b l else 0))) /
    ((2 : ℂ) ^ (∑ b : Fin t, m b * (s b + 1)))
  (‖avg‖) ^ ((1 : ℝ) / (2 : ℝ) ^ (∑ b : Fin t, s b))

/-- Extract the cyclic word of `m : ℕ` on the bit interval `[lo j, hi j)`. -/
def blockWord {b : ℕ} (lo hi : Fin b → ℕ) (j : Fin b) (m : ℕ) :
    ZMod (2 ^ (hi j - lo j)) :=
  (((m / 2 ^ lo j) % 2 ^ (hi j - lo j) : ℕ) : ZMod (2 ^ (hi j - lo j)))

/-- A table supported on `t` named blocks of a partition `(lo, hi)`, of modulus at most 1. -/
structure BlockTable {b : ℕ} (lo hi : Fin b → ℕ) where
  t : ℕ
  idx : Fin t → Fin b
  val : (∀ r : Fin t, ZMod (2 ^ (hi (idx r) - lo (idx r)))) → ℂ

/-- Evaluate a `BlockTable` on an integer `m : ℕ`. -/
def evalBlockTable {b : ℕ} {lo hi : Fin b → ℕ}
    (T : BlockTable lo hi) (m : ℕ) : ℂ :=
  T.val (fun r => blockWord lo hi (T.idx r) m)

/-- A `BlockTable` is bounded by 1 and has distinct blocks (at most `D` of them). -/
def BlockTableValid {b : ℕ} {lo hi : Fin b → ℕ} (D : ℕ) (T : BlockTable lo hi) : Prop :=
  T.t ≤ D ∧ Function.Injective T.idx ∧ ∀ x, ‖T.val x‖ ≤ 1

/-- Harmonic gap exponent `Y(n) = n^{1/4} / (log (2n))^{3/4}` from H1 Appendix C. -/
def gapY (n : ℕ) : ℝ :=
  (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log (2 * (n : ℝ))) ^ (3 / 4 : ℝ)

/-- Body of `lem_restriction` for `k`. -/
def lem_restriction_at (k : ℕ → ℕ) : Prop :=
  ∀ (j b mp : ℕ), 2 ≤ j → 1 ≤ b →
    let p : ℝ := 1 / ((mp : ℝ) + 1)
    let c : ℝ := 1 / ((k (Nat.pair j (Nat.pair b mp)) : ℝ) + 1)
    ∀ (n r : ℕ) (unitOf : Fin n → Fin r) (q : Fin r → ℝ),
      (∀ u : Fin r, (Finset.univ.filter (fun i : Fin n => unitOf i = u)).card ≤ b) →
      (∀ u : Fin r, p ≤ q u ∧ q u ≤ 1) →
      ∀ P : Phase n, degreeLE j P →
        ∑ R : Finset (Fin r),
            prodProb r q R * Real.exp (-Lcost j (restrictUnits unitOf R P)) ≤
          2 * Real.exp (-c * Lcost j P)

/-- Body of `prop_box` for `K`. -/
def prop_box_at (K : ℕ → ℕ) : Prop :=
  ∀ (j t smax : ℕ), 2 ≤ j → 1 ≤ t → t ≤ j → 2 ≤ smax →
    let M : ℝ := (K (Nat.pair j (Nat.pair t smax)) : ℝ) + 1
    ∀ (m s : Fin t → ℕ), (∀ b, 1 ≤ m b) → (∀ b, 2 ≤ s b ∧ s b ≤ smax) →
      ∀ P : Phase (totalLen m), degreeLE j P →
        cartesianBoxNorm m s (fun x => phaseVal P (concatCyclic m x)) ≤
          M * Real.exp (-(Lcost j (anchoredPhase m P) / M))

/-- Body of `prop_sampler` for `W`, `K`. -/
def prop_sampler_at (W K : ℕ → ℕ) : Prop :=
  ∀ (D mκ b₀ S : ℕ), 2 ≤ D →
    let κ : ℝ := 1 / ((mκ : ℝ) + 5)
    let w : ℝ := 1 / ((W (Nat.pair D mκ) : ℝ) + 1)
    let M_const : ℝ := (K (Nat.pair D (Nat.pair mκ (Nat.pair b₀ S))) : ℝ) + 1
    ∀ (n b l : ℕ) (lo hi : Fin b → ℕ),
      1 ≤ n → b ≤ b₀ → 1 ≤ l → (l : ℝ) ≤ w * (n : ℝ) + 1 → 2 * l ≤ n →
      (∀ j : Fin b, lo j ≤ hi j ∧ hi j ≤ n ∧ ((hi j - lo j : ℕ) : ℝ) ≤ w * (n : ℝ) + 1) →
      (∀ i : Fin n, ∃! j : Fin b, lo j ≤ i.val ∧ i.val < hi j) →
      ∀ (E : ℕ → ℂ) (M₀ M u : ℝ),
        0 ≤ M₀ → 0 ≤ M → 0 ≤ u → u ≤ 1 →
        (∀ m ∈ range (2 ^ n), m % 2 = 1 → ‖E m‖ ≤ M₀) →
        (∀ z ∈ cells n l,
          ∃ (ι : Finset ℕ) (coeff : ℕ → ℂ)
            (distT : ℕ → BlockTable lo hi)
            (numOther : ℕ → ℕ)
            (otherT : ∀ α : ℕ, Fin (numOther α) → BlockTable lo hi),
            (∑ α ∈ ι, ‖coeff α‖ ≤ M) ∧
            (∀ α ∈ ι,
              1 ≤ (distT α).t ∧
              BlockTableValid D (distT α) ∧
              (1 + numOther α ≤ S / 2) ∧
              (∀ r : Fin (distT α).t,
                let j := (distT α).idx r
                lo j < hi j ∧
                κ * (n : ℝ) ≤ (lo j : ℝ) ∧
                (hi j : ℝ) ≤ (1 - κ) * (n : ℝ)) ∧
              (∀ q : Fin (numOther α),
                BlockTableValid D (otherT α q) ∧
                ∃ r : Fin (distT α).t,
                  ∀ r' : Fin (otherT α q).t, (otherT α q).idx r' ≠ (distT α).idx r) ∧
              (∀ s : Fin (distT α).t → ℕ,
                (∀ r, 2 ≤ s r ∧ s r ≤ S + 2 * D) →
                cartesianBoxNorm (fun r => hi ((distT α).idx r) - lo ((distT α).idx r))
                  s (distT α).val ≤ u)) ∧
            (∀ m ∈ range (2 ^ n), m % 2 = 1 → label n l m = z →
              E m = ∑ α ∈ ι, coeff α * evalBlockTable (distT α) m *
                ∏ q : Fin (numOther α), evalBlockTable (otherT α q) m)) →
        ∀ (L U : ℕ), 1 ≤ L → L ≤ U → U ≤ 2 ^ n →
          ∀ (W_fn : ℕ → ℝ),
            (W_fn = ArithmeticFunction.vonMangoldt ∨ W_fn = fun _ => (1 : ℝ)) →
            ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
                ((W_fn m : ℝ) : ℂ) * E m) / (2 : ℂ) ^ n‖ ≤
              M_const * (n : ℝ) ^ M_const *
                (M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-(n : ℝ) / M_const))

/-- `lem:restriction` (Paper 1 v2 ll. 243-249). -/
def lem_restriction : Prop :=
  ∃ k : ℕ → ℕ, Computable k ∧ lem_restriction_at k

/-- `prop:box` (Paper 1 v2 ll. 291-299). -/
def prop_box : Prop :=
  ∃ K : ℕ → ℕ, Computable K ∧ prop_box_at K

/-- `prop:sampler` (Paper 1 v2 ll. 336-343). -/
def prop_sampler : Prop :=
  ∃ (W K : ℕ → ℕ), Computable W ∧ Computable K ∧ prop_sampler_at W K

/-- `prop:gap` (Paper 1 v2 Appendix C; `D40` l. 1119-1129). -/
def prop_gap : Prop :=
  ∃ a c C : ℝ, 0 < a ∧ 0 < c ∧ 0 < C ∧
    ∀ n : ℕ, 1 ≤ n →
      let k := 8 * n / 25
      let u := 17 * n / 25
      let H : ℝ := (2 : ℝ) ^ u
      ∀ l : ℕ, (l : ℝ) ≤ a * (n : ℝ) → 2 * l ≤ n →
        ∀ (sc : Label → ℂ) (mask : Label → Word n),
          (∀ z ∈ cells n l, ‖sc z‖ ≤ 1) →
          (∀ z ∈ cells n l, ∀ i : Fin n, k ≤ i.val → i.val < u → mask z i = 0) →
          ∀ (L U : ℕ) (j : ℤ), 2 ^ (n - 1) ≤ L → L ≤ U → U ≤ 2 ^ n →
            ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
                ((weightDn m : ℝ) : ℂ) *
                  (sc (label n l m) * walshChar (mask (label n l m)) (bits n m)) *
                  eC (((j : ℝ) * (m : ℝ)) / H)) / (2 : ℂ) ^ n‖ ≤
              C * Real.exp (-c * gapY n)

end

end DigitSums.H1A.InternalSpecs
