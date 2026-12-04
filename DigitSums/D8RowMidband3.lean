import Mathlib
import DigitSums.D8RowMidband
import DigitSums.D8Exhaustive

/-!
# D8 Row 4, continuation (D8-MB2): the exhaustive computation of Lemma `pvmb-lem:parity_cancel`
at `k = 1`, by kernel evaluation

Paper: `notes/round4-2026-11-25/papers-staging/D8-central-without-note/central_without_the_note.tex`
(md5 `98ff95ca…`), Subsection `pv-sec-midband`, remark "Extended borrow range" after Lemma
`pvmb-lem:parity_cancel`: "the existence of the pair is verified by an exhaustive computation over
all `2048` blocks `N_I` with the transition, all `c ∈ {0,…,3}^{2^k}` and all `d ∈ {0,…,4}^{2^k}`,
with no failure in the `819,200` cases at `k = 1` …".

`parityCancelExhaustive_one : D8RowMidband.ParityCancelExhaustive 1` is proved by a Boolean
checker (`caseOK`) whose soundness is proved (`caseOK_sound`), evaluated by the kernel
(`decide +kernel`, no `native_decide`) in 16 chunks of 256 blocks. The checker searches for a
pair (`srch`, `fst`), and only the final test `good` (the pair's carries, borrows and parity) is
used in the soundness proof, so the search itself needs no correctness proof.
-/

set_option autoImplicit false

namespace DigitSums.D8RowMidband3

open Finset DigitSums.D8RowMidband

/-- `s(z mod 2^12)`, computed through two 8-bit digit sums. -/
def S12 (z : ℕ) : ℕ := D8Exhaustive.s8 z + D8Exhaustive.s8 (z % 4096 / 256)

theorem S12_eq (z : ℕ) : S12 z = s (z % 4096) := by
  unfold S12
  rw [D8Exhaustive.s8_eq, D8Exhaustive.s8_eq]
  have h1 : z % 4096 / 256 % 256 = z % 4096 / 256 := Nat.mod_eq_of_lt (by omega)
  have h2 : z % 4096 = z % 256 + 2 ^ 8 * (z % 4096 / 256) := by omega
  rw [h1, h2, D8Exhaustive.s_add_two_pow_mul 8 _ _ (by norm_num; omega)]
  congr 2; omega

/-- The four points at `k = 1`: carries side `a_ε = Y + 16|ε| + c_ε`, borrow side shifted by
`2·2^12`: `b_ε = N_I + 8192 - Y - 16|ε| - d_ε`. -/
def a0 (c0 Y : ℕ) : ℕ := Y + c0
def a1 (c1 Y : ℕ) : ℕ := Y + 16 + c1
def b0 (NI d0 Y : ℕ) : ℕ := NI + 8192 - Y - d0
def b1 (NI d1 Y : ℕ) : ℕ := NI + 8192 - Y - 16 - d1

/-- Parity of `s_{12}` over the four points. -/
def par (NI c0 c1 d0 d1 Y : ℕ) : ℕ :=
  (S12 (a0 c0 Y) + S12 (a1 c1 Y) + S12 (b0 NI d0 Y) + S12 (b1 NI d1 Y)) % 2

/-- The search key: the outgoing carries and borrows. -/
def key (NI c0 c1 d0 d1 Y : ℕ) : ℕ :=
  a0 c0 Y / 4096 + 2 * (a1 c1 Y / 4096) + 4 * (b0 NI d0 Y / 4096) + 16 * (b1 NI d1 Y / 4096)

/-- Search for a second point of a pair (a key already seen with the other parity). -/
def srch (NI c0 c1 d0 d1 : ℕ) : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _, _ => none
  | fuel + 1, Y, m0, m1 =>
    let k := key NI c0 c1 d0 d1 Y
    let bk := 1 <<< k
    if par NI c0 c1 d0 d1 Y = 0 then
      if m1 &&& bk = 0 then srch NI c0 c1 d0 d1 fuel (Y + 1) (m0 ||| bk) m1 else some Y
    else
      if m0 &&& bk = 0 then srch NI c0 c1 d0 d1 fuel (Y + 1) m0 (m1 ||| bk) else some Y

/-- The first point with the given key and parity. -/
def fst (NI c0 c1 d0 d1 k p : ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | fuel + 1, Y =>
    if key NI c0 c1 d0 d1 Y = k ∧ par NI c0 c1 d0 d1 Y = p then some Y
    else fst NI c0 c1 d0 d1 k p fuel (Y + 1)

/-- The test of a pair: in range, distinct, same carries and borrows, different parity. -/
def good (NI c0 c1 d0 d1 Y₁ Y₂ : ℕ) : Bool :=
  decide (Y₁ < 4096) && decide (Y₂ < 4096) && decide (Y₁ ≠ Y₂) &&
  decide (a0 c0 Y₁ / 4096 = a0 c0 Y₂ / 4096) && decide (a1 c1 Y₁ / 4096 = a1 c1 Y₂ / 4096) &&
  decide (b0 NI d0 Y₁ / 4096 = b0 NI d0 Y₂ / 4096) &&
  decide (b1 NI d1 Y₁ / 4096 = b1 NI d1 Y₂ / 4096) &&
  decide (par NI c0 c1 d0 d1 Y₁ ≠ par NI c0 c1 d0 d1 Y₂)

def caseOK (NI c0 c1 d0 d1 : ℕ) : Bool :=
  match srch NI c0 c1 d0 d1 4096 0 0 0 with
  | none => false
  | some Y₂ =>
    match fst NI c0 c1 d0 d1 (key NI c0 c1 d0 d1 Y₂) (1 - par NI c0 c1 d0 d1 Y₂) 4096 0 with
    | none => false
    | some Y₁ => good NI c0 c1 d0 d1 Y₁ Y₂

theorem caseOK_good {NI c0 c1 d0 d1 : ℕ} (h : caseOK NI c0 c1 d0 d1 = true) :
    ∃ Y₁ Y₂ : ℕ, good NI c0 c1 d0 d1 Y₁ Y₂ = true := by
  unfold caseOK at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact absurd h (by simp)
    · exact ⟨_, _, h⟩

/-- Transition hypothesis, as in `ParityCancelExhaustive`. -/
def trans (NI : ℕ) : Bool := decide (NI / 64 % 8 ∈ ({2, 3, 4, 5} : Finset ℕ))

def blockOK (NI : ℕ) : Bool :=
  (List.range 4).all fun c0 => (List.range 4).all fun c1 =>
  (List.range 5).all fun d0 => (List.range 5).all fun d1 => caseOK NI c0 c1 d0 d1

def chk (lo : ℕ) : Bool := (List.range 256).all fun i => !trans (lo + i) || blockOK (lo + i)

-- Kernel evaluation (`decide +kernel`), 16 chunks of 256 blocks.
theorem chk0 : chk (256 * 0) = true := by decide +kernel
theorem chk1 : chk (256 * 1) = true := by decide +kernel
theorem chk2 : chk (256 * 2) = true := by decide +kernel
theorem chk3 : chk (256 * 3) = true := by decide +kernel
theorem chk4 : chk (256 * 4) = true := by decide +kernel
theorem chk5 : chk (256 * 5) = true := by decide +kernel
theorem chk6 : chk (256 * 6) = true := by decide +kernel
theorem chk7 : chk (256 * 7) = true := by decide +kernel
theorem chk8 : chk (256 * 8) = true := by decide +kernel
theorem chk9 : chk (256 * 9) = true := by decide +kernel
theorem chk10 : chk (256 * 10) = true := by decide +kernel
theorem chk11 : chk (256 * 11) = true := by decide +kernel
theorem chk12 : chk (256 * 12) = true := by decide +kernel
theorem chk13 : chk (256 * 13) = true := by decide +kernel
theorem chk14 : chk (256 * 14) = true := by decide +kernel
theorem chk15 : chk (256 * 15) = true := by decide +kernel

/-! ## Soundness -/

/-- The two elements of `{0,1}^1`. -/
def ε0 : Fin 1 → Bool := fun _ => false
def ε1 : Fin 1 → Bool := fun _ => true

theorem eps_cases (ε : Fin 1 → Bool) : ε = ε0 ∨ ε = ε1 := by
  rcases h : ε 0 with _ | _
  · left; funext i; rw [Subsingleton.elim i 0, h]; rfl
  · right; funext i; rw [Subsingleton.elim i 0, h]; rfl

theorem wt0 : wt ε0 = 0 := by decide
theorem wt1 : wt ε1 = 1 := by decide

theorem Psi_one (NI : ℤ) (c d : (Fin 1 → Bool) → ℤ) (Y : ℤ) :
    Psi 1 NI c d Y = -((s12 (Y + c ε0) : ℤ) - s12 (NI - Y - d ε0)) +
      ((s12 (Y + 16 + c ε1) : ℤ) - s12 (NI - Y - 16 - d ε1)) := by
  unfold Psi
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
  have e1 : (Equiv.funUnique (Fin 1) Bool).symm true = ε1 := rfl
  have e0 : (Equiv.funUnique (Fin 1) Bool).symm false = ε0 := rfl
  rw [e1, e0, wt0, wt1]
  push_cast; ring_nf

theorem s12_a (Y c : ℕ) : s12 ((Y : ℤ) + c) = S12 (Y + c) := by
  unfold s12; rw [S12_eq]; congr 1

theorem s12_a' (Y c : ℕ) : s12 ((Y : ℤ) + 16 + c) = S12 (Y + 16 + c) := by
  unfold s12; rw [S12_eq]; congr 1

theorem s12_b {NI Y d : ℕ} (hY : Y < 4096) (hd : d ≤ 4) :
    s12 ((NI : ℤ) - Y - d) = S12 (NI + 8192 - Y - d) := by
  unfold s12; rw [S12_eq]; congr 1; omega

theorem s12_b' {NI Y d : ℕ} (hY : Y < 4096) (hd : d ≤ 4) :
    s12 ((NI : ℤ) - Y - 16 - d) = S12 (NI + 8192 - Y - 16 - d) := by
  unfold s12; rw [S12_eq]; congr 1; omega

/-- **Soundness of `good`**: a pair passing `good` is a pair as in `ParityCancelExhaustive 1`. -/
theorem good_sound {NI c0 c1 d0 d1 Y₁ Y₂ : ℕ} (h : good NI c0 c1 d0 d1 Y₁ Y₂ = true)
    (hd0 : d0 ≤ 4) (hd1 : d1 ≤ 4) (c d : (Fin 1 → Bool) → ℤ)
    (hc0 : c ε0 = c0) (hc1 : c ε1 = c1) (hdd0 : d ε0 = d0) (hdd1 : d ε1 = d1) :
    ∃ Y₁ Y₂ : ℤ, 0 ≤ Y₁ ∧ Y₁ < 4096 ∧ 0 ≤ Y₂ ∧ Y₂ < 4096 ∧ Y₁ ≠ Y₂ ∧
        (∀ ε, (Y₁ + 16 * wt ε + c ε) / 4096 = (Y₂ + 16 * wt ε + c ε) / 4096 ∧
          ((NI : ℤ) - Y₁ - 16 * wt ε - d ε) / 4096 = ((NI : ℤ) - Y₂ - 16 * wt ε - d ε) / 4096) ∧
        Odd (Psi 1 NI c d Y₂ - Psi 1 NI c d Y₁) := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  simp only [a0, a1, b0, b1] at h4 h5 h6 h7
  refine ⟨Y₁, Y₂, by positivity, by exact_mod_cast h1, by positivity, by exact_mod_cast h2,
    by exact_mod_cast h3, ?_, ?_⟩
  · intro ε
    rcases eps_cases ε with rfl | rfl
    · rw [wt0, hc0, hdd0]; push_cast; constructor <;> omega
    · rw [wt1, hc1, hdd1]; push_cast; constructor <;> omega
  · rw [Psi_one, Psi_one, hc0, hc1, hdd0, hdd1, s12_a, s12_a, s12_a', s12_a', s12_b h1 hd0,
      s12_b h2 hd0, s12_b' h1 hd1, s12_b' h2 hd1]
    unfold par a0 a1 b0 b1 at h8
    rw [Int.odd_iff]
    omega

theorem chk_all {NI : ℕ} (hNI : NI < 4096) (ht : trans NI = true) : blockOK NI = true := by
  have hq : NI / 256 < 16 := by omega
  have hc : chk (256 * (NI / 256)) = true := by
    generalize NI / 256 = q at hq
    interval_cases q
    · exact chk0
    · exact chk1
    · exact chk2
    · exact chk3
    · exact chk4
    · exact chk5
    · exact chk6
    · exact chk7
    · exact chk8
    · exact chk9
    · exact chk10
    · exact chk11
    · exact chk12
    · exact chk13
    · exact chk14
    · exact chk15
  unfold chk at hc
  rw [List.all_eq_true] at hc
  have := hc (NI % 256) (List.mem_range.2 (Nat.mod_lt _ (by norm_num)))
  rw [show 256 * (NI / 256) + NI % 256 = NI by omega, ht] at this
  simpa using this

/-- **The exhaustive computation of the remark after Lemma `pvmb-lem:parity_cancel`, `k = 1`.**
Paper: D8 Subsection 6.3, remark "Extended borrow range" (`819,200` cases at `k = 1`, no failure).
Lean-checked by kernel evaluation of a checker with proved soundness. -/
theorem parityCancelExhaustive_one : ParityCancelExhaustive 1 := by
  intro NI hNI htr c d hc hd
  have ht : trans NI = true := by unfold trans; simpa using htr
  have hb := chk_all hNI ht
  obtain ⟨hc0, hc0'⟩ := hc ε0
  obtain ⟨hc1, hc1'⟩ := hc ε1
  obtain ⟨hd0, hd0'⟩ := hd ε0
  obtain ⟨hd1, hd1'⟩ := hd ε1
  have hcase : caseOK NI (c ε0).toNat (c ε1).toNat (d ε0).toNat (d ε1).toNat = true := by
    unfold blockOK at hb
    simp only [List.all_eq_true, List.mem_range] at hb
    exact hb _ (by omega) _ (by omega) _ (by omega) _ (by omega)
  obtain ⟨Y₁, Y₂, hg⟩ := caseOK_good hcase
  exact good_sound hg (by omega) (by omega) c d (by omega) (by omega) (by omega) (by omega)

end DigitSums.D8RowMidband3

#print axioms DigitSums.D8RowMidband3.parityCancelExhaustive_one
