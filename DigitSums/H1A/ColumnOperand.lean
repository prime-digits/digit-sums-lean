import Mathlib
import DigitSums.H1A.ColumnEquid

/-!
# One operand's assigned block word given its other observed bits (`ColumnOperand`)
-/

namespace ColumnCS

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler
open scoped BigOperators ComplexConjugate

noncomputable section

/-! ## Bit ranges inside a natural number -/

/-- The bits `[lo, lo+b)` of `n`. -/
def bget (lo b n : ℕ) : ℕ := n / 2 ^ lo % 2 ^ b

/-- `n` with the bits `[lo, lo+b)` cleared. -/
def bclr (lo b n : ℕ) : ℕ := n - 2 ^ lo * bget lo b n

lemma bit_decomp (lo b n : ℕ) :
    n = 2 ^ lo * 2 ^ b * (n / 2 ^ lo / 2 ^ b) + 2 ^ lo * bget lo b n + n % 2 ^ lo ∧
      n % 2 ^ lo < 2 ^ lo ∧ bget lo b n < 2 ^ b := by
  refine ⟨?_, Nat.mod_lt _ (by positivity), Nat.mod_lt _ (by positivity)⟩
  unfold bget
  have h1 := Nat.div_add_mod n (2 ^ lo)
  have h2 := Nat.div_add_mod (n / 2 ^ lo) (2 ^ b)
  have : 2 ^ lo * (n / 2 ^ lo) = 2 ^ lo * 2 ^ b * (n / 2 ^ lo / 2 ^ b) +
      2 ^ lo * (n / 2 ^ lo % 2 ^ b) := by
    conv_lhs => rw [← h2]
    ring
  omega

lemma bclr_eq (lo b n : ℕ) :
    bclr lo b n = 2 ^ lo * 2 ^ b * (n / 2 ^ lo / 2 ^ b) + n % 2 ^ lo := by
  have := (bit_decomp lo b n).1
  unfold bclr; omega

lemma bclr_add_bget (lo b n : ℕ) : bclr lo b n + 2 ^ lo * bget lo b n = n := by
  have := (bit_decomp lo b n).1
  rw [bclr_eq]; omega

lemma set_eq (lo b n x : ℕ) :
    bclr lo b n + 2 ^ lo * x = 2 ^ lo * (2 ^ b * (n / 2 ^ lo / 2 ^ b) + x) + n % 2 ^ lo := by
  rw [bclr_eq]; ring

lemma bget_set (lo b n x : ℕ) (hx : x < 2 ^ b) : bget lo b (bclr lo b n + 2 ^ lo * x) = x := by
  rw [set_eq]
  unfold bget
  rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)), add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hx]

lemma bclr_set (lo b n x : ℕ) (hx : x < 2 ^ b) :
    bclr lo b (bclr lo b n + 2 ^ lo * x) = bclr lo b n := by
  have h := bget_set lo b n x hx
  have e : bclr lo b (bclr lo b n + 2 ^ lo * x) =
      (bclr lo b n + 2 ^ lo * x) - 2 ^ lo * bget lo b (bclr lo b n + 2 ^ lo * x) := rfl
  rw [e, h]; omega

lemma set_lt (lo b W n x : ℕ) (hW : lo + b ≤ W) (hn : n < 2 ^ W) (hx : x < 2 ^ b) :
    bclr lo b n + 2 ^ lo * x < 2 ^ W := by
  rw [set_eq]
  obtain ⟨hdec, hr, -⟩ := bit_decomp lo b n
  have hW' : 2 ^ W = 2 ^ lo * 2 ^ b * 2 ^ (W - lo - b) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  generalize n / 2 ^ lo / 2 ^ b = A at hdec ⊢
  generalize n % 2 ^ lo = r at hdec hr ⊢
  generalize bget lo b n = G at hdec
  have hA : A < 2 ^ (W - lo - b) := by
    by_contra h; push Not at h
    have : 2 ^ lo * 2 ^ b * 2 ^ (W - lo - b) ≤ 2 ^ lo * 2 ^ b * A :=
      Nat.mul_le_mul_left _ h
    omega
  calc 2 ^ lo * (2 ^ b * A + x) + r < 2 ^ lo * (2 ^ b * A + x) + 2 ^ lo := by omega
    _ = 2 ^ lo * (2 ^ b * A + x + 1) := by ring
    _ ≤ 2 ^ lo * (2 ^ b * A + 2 ^ b) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 ^ lo * 2 ^ b * (A + 1) := by ring
    _ ≤ 2 ^ lo * 2 ^ b * 2 ^ (W - lo - b) := Nat.mul_le_mul_left _ hA
    _ = 2 ^ W := hW'.symm

lemma bclr_idem (lo b n : ℕ) : bclr lo b (bclr lo b n) = bclr lo b n := by
  have h := bclr_set lo b n 0 (by positivity)
  simpa using h

/-! ## The encoding of the other observed bits -/

variable {m : ℕ}

/-- Assigned coordinate: bits `[lo, lo+b)` of component `j₀`. -/
def encX (j₀ : Fin m) (lo b : ℕ) (v : Fin m → ℕ) : ZMod (2 ^ b) := ((bget lo b (v j₀) : ℕ) : ZMod (2 ^ b))

/-- Conditioning label: all other observed bits, encoded injectively in `ℕ`. -/
def encZ (j₀ : Fin m) (lo b : ℕ) (v : Fin m → ℕ) : ℕ :=
  Encodable.encode (Function.update v j₀ (bclr lo b (v j₀)))

/-- Re-insert `x` into the label `z`. -/
def encW (j₀ : Fin m) (lo b : ℕ) (z : ℕ) (x : ZMod (2 ^ b)) : Fin m → ℕ :=
  let u := (Encodable.decode (α := Fin m → ℕ) z).getD 0
  Function.update u j₀ (bclr lo b (u j₀) + 2 ^ lo * x.val)

lemma encW_encZ (j₀ : Fin m) (lo b : ℕ) (v : Fin m → ℕ) (x : ZMod (2 ^ b)) :
    encW j₀ lo b (encZ j₀ lo b v) x = Function.update v j₀ (bclr lo b (v j₀) + 2 ^ lo * x.val) := by
  unfold encW encZ
  simp only [Encodable.encodek, Option.getD_some, Function.update_self, Function.update_idem,
    bclr_idem]

lemma encoding_ok (W : Fin m → ℕ) (j₀ : Fin m) (lo b : ℕ) (hlb : lo + b ≤ W j₀) :
    (∀ v ∈ Fintype.piFinset (fun j => range (2 ^ W j)), ∀ x,
      encW j₀ lo b (encZ j₀ lo b v) x ∈ Fintype.piFinset (fun j => range (2 ^ W j)) ∧
        encZ j₀ lo b (encW j₀ lo b (encZ j₀ lo b v) x) = encZ j₀ lo b v ∧
        encX j₀ lo b (encW j₀ lo b (encZ j₀ lo b v) x) = x) ∧
    (∀ v ∈ Fintype.piFinset (fun j => range (2 ^ W j)),
      encW j₀ lo b (encZ j₀ lo b v) (encX j₀ lo b v) = v) := by
  have hb : 0 < 2 ^ b := by positivity
  have : NeZero (2 ^ b) := ⟨hb.ne'⟩
  constructor
  · intro v hv x
    have hxv : x.val < 2 ^ b := ZMod.val_lt x
    rw [encW_encZ]
    refine ⟨?_, ?_, ?_⟩
    · refine Fintype.mem_piFinset.2 fun j => ?_
      by_cases hj : j = j₀
      · subst hj; rw [Function.update_self]
        exact mem_range.2 (set_lt lo b _ _ _ hlb (mem_range.1 (Fintype.mem_piFinset.1 hv _)) hxv)
      · rw [Function.update_of_ne hj]; exact Fintype.mem_piFinset.1 hv j
    · unfold encZ
      rw [Function.update_self, Function.update_idem, bclr_set lo b _ _ hxv]
    · unfold encX
      rw [Function.update_self, bget_set lo b _ _ hxv, ZMod.natCast_zmod_val]
  · intro v _
    rw [encW_encZ]
    unfold encX
    have hg : bget lo b (v j₀) < 2 ^ b := (bit_decomp lo b (v j₀)).2.2
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hg, bclr_add_bget, Function.update_eq_self]

/-! ## The operand theorem -/

lemma encX_binVec {p q : Fin m → ℕ} (j₀ : Fin m) {lo' hi' : ℕ} (hp : p j₀ ≤ lo') (hlh : lo' ≤ hi')
    (hq : hi' ≤ q j₀) (n : ℕ) :
    encX j₀ (lo' - p j₀) (hi' - lo') (binVec (fun j => 2 ^ q j) (fun j => 2 ^ p j) (fun _ => n)) =
      (((n / 2 ^ lo') % 2 ^ (hi' - lo') : ℕ) : ZMod (2 ^ (hi' - lo'))) := by
  unfold encX binVec binOf bget
  congr 1
  show n % 2 ^ q j₀ / 2 ^ p j₀ / 2 ^ (lo' - p j₀) % 2 ^ (hi' - lo') = n / 2 ^ lo' % 2 ^ (hi' - lo')
  rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' hp]
  have e : 2 ^ q j₀ = 2 ^ lo' * 2 ^ (q j₀ - lo') := by rw [← pow_add]; congr 1; omega
  rw [e, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))

/-- **Assigned block word of one operand on a good slope.**  Components `[p_j, q_j)`; the
assigned block `[lo', hi')` lies in component `j₀`; the conditioning label `encZ` records all
the other observed bits.  On the progression piece `{t₀ + s k : k < L}` and for a slope `a`
good for the frequency box, the mean conditional total variation of the block word of `a·gg·t`
given the label is at most `2 · tvBound(…, 1/(2Lε₀))`. -/
theorem operand_condTV_le (p q H H' ρ : Fin m → ℕ) (hpq : ∀ j, p j ≤ q j)
    (hH : ∀ j, 0 < H j) (hHQ : ∀ j, H j < 2 ^ q j)
    (hH' : ∀ j, 0 < H' j) (hH'R : ∀ j, H' j * 2 ^ (q j - p j) ≤ H j)
    (hρ : ∀ j, 0 < ρ j) (hρ7 : ∀ j, 7 * H' j * ρ j ≤ 2 ^ p j)
    {t₀ s L : ℕ} (hs : 0 < s) (hL : 0 < L) (a gg : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (hgood : ∀ d : Fin m → ℤ, d ≠ 0 → (∀ j, |d j| < H j) →
      ε₀ ≤ distInt ((a : ℝ) * ((gg : ℝ) * s * ∑ j, (d j : ℝ) / 2 ^ q j)))
    (j₀ : Fin m) {lo' hi' : ℕ} (hp : p j₀ ≤ lo') (hlh : lo' ≤ hi') (hq : hi' ≤ q j₀) :
    condTV (progPiece t₀ s L)
        (fun t => encZ j₀ (lo' - p j₀) (hi' - lo')
          (binVec (fun j => 2 ^ q j) (fun j => 2 ^ p j) (fun _ => a * gg * t)))
        (fun t => ((((a * gg * t) / 2 ^ lo') % 2 ^ (hi' - lo') : ℕ) : ZMod (2 ^ (hi' - lo')))) ≤
      2 * tvBound (fun j => 2 ^ q j) H H' ρ (1 / (2 * L * ε₀)) := by
  have : NeZero (2 ^ (hi' - lo')) := ⟨by positivity⟩
  have henc := encoding_ok (fun j => q j - p j) j₀ (lo' - p j₀) (hi' - lo') (by omega)
  have h := prog_condTV_le p q H H' ρ hpq hH hHQ hH' hH'R hρ hρ7 hs hL (t₀ := t₀) a gg ε₀ hε₀
    hgood (encX j₀ (lo' - p j₀) (hi' - lo')) (encZ j₀ (lo' - p j₀) (hi' - lo'))
    (encW j₀ (lo' - p j₀) (hi' - lo')) henc.1 henc.2
  refine le_of_eq_of_le ?_ h
  congr 1
  funext t
  exact (encX_binVec j₀ hp hlh hq _).symm

end

end ColumnCS
