import Mathlib
import DigitSums.Obstructions

/-!
# D8: the exhaustive pairing computations (Lemma P) and the digit identities (Dilation, Truncation)

Paper: `papers/D8-central-without-note/central_without_the_note.tex`, §3.1.1-3.1.2 (fragment WG12)
and §5.1 (fragment WG15). These are the non-analytic inputs of Theorems N and N' (`thm:wgN`,
`thm:wgNp`), which D5 `thm:pcell-fm` also uses.

* `lem_wgP_typeI`, `lem_wgP_typeII`, `lem_wgP_free`: Lemma P (`lem:wgP`) in the finite model of the
  paper's proof (8-bit window, shift digits `2^3`, incoming carries `≤ (0,1)` resp. `≤ (0,1,1,3)`,
  borrows in `{0,1}`), checked exhaustively by kernel evaluation (`decide +kernel`) of a Boolean
  checker proved sound (`anyPair_sound`, `noPair_sound`). No `native_decide`.
* `lem_wg15P_typeI`, `lem_wg15P_typeII`: Lemma P of §5 (`lem:wg15-P`), both sentences: a `±1` pair
  from every tuple iff the lowest six window digits of `n` are not all equal.
* `s8_eq`, `window_point`, `window_borrow`, `point_model`: the finite model is exact for integers
  (window digits, outgoing carries and borrows, carry bounds `c ≤ #shifts`).
* `lem_wgP_typeII_int`: Lemma P, type II, stated and proved for actual integers `n, Y, h_1, h_2, e`.
* `lem_wgD_phase`, `lem_wgD`, `lem_wgD_digits`: Lemma Dilation (`lem:wgD`), both sentences.
* `lem_wgT_phase`, `lem_wgT`: Lemma Truncation (`lem:wgT`; also `lem:wg15-T` with `Q = L`).

Not covered: Lemmas `lem:wgW` (transfer-matrix column norms), `lem:wgAv`, `lem:wgG`, and Theorems N,
N'. The integer form of Lemma P is given for type II only (type I is the model lemma
`lem_wgP_typeI` with the same exactness lemmas).
-/

namespace DigitSums
namespace D8Exhaustive

/-! ## The window model -/

/-- Binary digit sum of the 8-bit value `z mod 256` (equals `s (z % 256)`, see `s8_eq`). -/
def s8 (z : ℕ) : ℕ :=
  z % 2 + z / 2 % 2 + z / 4 % 2 + z / 8 % 2 + z / 16 % 2 + z / 32 % 2 + z / 64 % 2 + z / 128 % 2

/-- Digits on the window of the point with window addend `A` and incoming carry `c`. -/
def winP (A c x : ℕ) : ℕ := (x + A + c) % 256
/-- Outgoing carry of that point. -/
def outC (A c x : ℕ) : ℕ := (x + A + c) / 256
/-- Outgoing borrow of `n - P` on the window: `[n_I - P_I - b < 0]`. -/
def outB (nI b P : ℕ) : ℕ := if nI < P + b then 1 else 0
/-- Digits on the window of `n - P`: `(n_I - P_I - b) mod 256`. -/
def winN (nI b P : ℕ) : ℕ := nI + 256 * outB nI b P - P - b

/-- Window phase `s(P_I) - s((n_I - P_I - b) mod 256)` of one point. -/
def ph (nI A c b x : ℕ) : ℤ := (s8 (winP A c x) : ℤ) - s8 (winN nI b (winP A c x))
/-- Outgoing (carry, borrow) of one point. -/
def st (nI A c b x : ℕ) : ℕ × ℕ := (outC A c x, outB nI b (winP A c x))

/-- Type I (`H = (0,h)`, `σ = (-1,1)`, window addends `A = (0,8)`): window phase. -/
def phI (nI c1 b0 b1 x : ℕ) : ℤ := -ph nI 0 0 b0 x + ph nI 8 c1 b1 x
/-- Type I outgoing tuple. -/
def stI (nI c1 b0 b1 x : ℕ) : List (ℕ × ℕ) := [st nI 0 0 b0 x, st nI 8 c1 b1 x]

/-- Type II (`H = (0,h_1,h_2,h_1+h_2+e)`, `σ = (1,-1,-1,1)`, `A = (0,8,8,16)`): window phase. -/
def phII (nI c1 c2 c3 b0 b1 b2 b3 x : ℕ) : ℤ :=
  ph nI 0 0 b0 x - ph nI 8 c1 b1 x - ph nI 8 c2 b2 x + ph nI 16 c3 b3 x
/-- Type II outgoing tuple. -/
def stII (nI c1 c2 c3 b0 b1 b2 b3 x : ℕ) : List (ℕ × ℕ) :=
  [st nI 0 0 b0 x, st nI 8 c1 b1 x, st nI 8 c2 b2 x, st nI 16 c3 b3 x]

/-- `n`-free window, type I: phase `Σ σ_ε s(P_I)` (no borrows). -/
def phFI (c1 x : ℕ) : ℤ := -(s8 (winP 0 0 x) : ℤ) + s8 (winP 8 c1 x)
/-- `n`-free window, type I: outgoing carries. -/
def stFI (c1 x : ℕ) : List ℕ := [outC 0 0 x, outC 8 c1 x]
/-- `n`-free window, type II: phase. -/
def phFII (c1 c2 c3 x : ℕ) : ℤ :=
  (s8 (winP 0 0 x) : ℤ) - s8 (winP 8 c1 x) - s8 (winP 8 c2 x) + s8 (winP 16 c3 x)
/-- `n`-free window, type II: outgoing carries. -/
def stFII (c1 c2 c3 x : ℕ) : List ℕ := [outC 0 0 x, outC 8 c1 x, outC 8 c2 x, outC 16 c3 x]

/-- Two digit strings `x_1 ≠ x_2` of `Y` on the window, with the same outgoing tuple, whose window
phases differ by an amount `d = φ(x_2) - φ(x_1)` satisfying `D`. -/
def HasPair {α : Type} (κ : ℕ → α) (φ : ℕ → ℤ) (D : ℤ → Prop) : Prop :=
  ∃ x1 < 256, ∃ x2 < 256, x1 ≠ x2 ∧ κ x1 = κ x2 ∧ D (φ x2 - φ x1)

/-- Difference `±1`. -/
def D1 (d : ℤ) : Prop := d = 1 ∨ d = -1
/-- Difference `±1` or `±2`. -/
def D12 (d : ℤ) : Prop := d = 1 ∨ d = -1 ∨ d = 2 ∨ d = -2

/-- The lowest six digits of the window pattern `n_I` are all equal. -/
def LowSixConst (nI : ℕ) : Prop := nI % 64 = 0 ∨ nI % 64 = 63

instance (nI : ℕ) : Decidable (LowSixConst nI) := by unfold LowSixConst; infer_instance
instance (d : ℤ) : Decidable (D1 d) := by unfold D1; infer_instance
instance (d : ℤ) : Decidable (D12 d) := by unfold D12; infer_instance

/-! ## The checkers -/

/-- The candidate pairs (found by a greedy search; ten fixed pairs cover every case). -/
def cands : List (ℕ × ℕ) :=
  [(49,113),(191,223),(0,32),(64,96),(0,16),(25,57),(127,191),(33,45),(14,16),(13,15)]

theorem cands_lt : ∀ p ∈ cands, p.1 < 256 ∧ p.2 < 256 := by decide

/-- Is one of the candidate pairs a witness? -/
def anyPair {α : Type} [DecidableEq α] (κ : ℕ → α) (φ : ℕ → ℤ) (D : ℤ → Bool) : Bool :=
  cands.any fun p => decide (p.1 ≠ p.2) && decide (κ p.1 = κ p.2) && D (φ p.2 - φ p.1)

theorem anyPair_sound {α : Type} [DecidableEq α] {κ : ℕ → α} {φ : ℕ → ℤ} {D : ℤ → Bool}
    (h : anyPair κ φ D = true) : HasPair κ φ (fun d => D d = true) := by
  simp only [anyPair, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨p, hp, ⟨h1, h2⟩, h3⟩ := h
  exact ⟨p.1, (cands_lt p hp).1, p.2, (cands_lt p hp).2, h1, h2, h3⟩

/-- `D1 d`, or `D12 d` when `two` holds. -/
def okD (two : Bool) (d : ℤ) : Bool := decide (D1 d ∨ (two = true ∧ D12 d))

/-- Positive check, type I (every pattern, every tuple). -/
def chkI : Bool :=
  (List.range 256).all fun nI => (List.range 2).all fun c1 => (List.range 2).all fun b0 =>
   (List.range 2).all fun b1 =>
     anyPair (stI nI c1 b0 b1) (phI nI c1 b0 b1) (okD (decide (LowSixConst nI)))

/-- Positive check, type II, for the patterns `lo ≤ n_I < hi`. -/
def chkII (lo hi : ℕ) : Bool :=
  (List.range' lo (hi - lo)).all fun nI => (List.range 2).all fun c1 =>
   (List.range 2).all fun c2 => (List.range 4).all fun c3 => (List.range 2).all fun b0 =>
   (List.range 2).all fun b1 => (List.range 2).all fun b2 => (List.range 2).all fun b3 =>
     anyPair (stII nI c1 c2 c3 b0 b1 b2 b3) (phII nI c1 c2 c3 b0 b1 b2 b3)
       (okD (decide (LowSixConst nI)))

/-- Positive check, `n`-free windows. -/
def chkF : Bool :=
  ((List.range 2).all fun c1 => anyPair (stFI c1) (phFI c1) (okD false)) &&
  ((List.range 2).all fun c1 => (List.range 2).all fun c2 => (List.range 4).all fun c3 =>
     anyPair (stFII c1 c2 c3) (phFII c1 c2 c3) (okD false))

-- Kernel evaluation (`decide +kernel`, no `native_decide`); about 1 s.
theorem chkI_eq : chkI = true := by decide +kernel
theorem chkF_eq : chkF = true := by decide +kernel
-- Kernel evaluation of the 65 536 type II cases, split in four parts (about 5 s each).
theorem chkII_eq0 : chkII 0 64 = true := by decide +kernel
theorem chkII_eq1 : chkII 64 128 = true := by decide +kernel
theorem chkII_eq2 : chkII 128 192 = true := by decide +kernel
theorem chkII_eq3 : chkII 192 256 = true := by decide +kernel


/-- Negative check: no two strings with the same outgoing tuple have phases differing by `±1`. -/
def noPair {α : Type} [DecidableEq α] (κ : ℕ → α) (φ : ℕ → ℤ) : Bool :=
  let S := ((List.range 256).map fun x => (κ x, φ x)).dedup
  S.all fun a => S.all fun b => !(decide (a.1 = b.1 ∧ D1 (b.2 - a.2)))

theorem noPair_sound {α : Type} [DecidableEq α] {κ : ℕ → α} {φ : ℕ → ℤ}
    (h : noPair κ φ = true) : ¬ HasPair κ φ D1 := by
  rintro ⟨x1, h1, x2, h2, -, hk, hd⟩
  simp only [noPair, List.all_eq_true, List.mem_dedup, List.mem_map, List.mem_range,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact h _ ⟨x1, h1, rfl⟩ _ ⟨x2, h2, rfl⟩ ⟨hk, hd⟩

/-- Negative check at the eight patterns with constant lowest six digits, at one tuple each. -/
def chkExc : Bool :=
  ([0, 64, 128, 192].all fun nI => noPair (stI nI 0 1 1) (phI nI 0 1 1)) &&
  ([63, 127, 191, 255].all fun nI => noPair (stI nI 0 0 0) (phI nI 0 0 0)) &&
  ([0, 128].all fun nI => noPair (stII nI 0 0 0 1 0 0 1) (phII nI 0 0 0 1 0 0 1)) &&
  ([64, 192].all fun nI => noPair (stII nI 0 0 0 1 1 1 1) (phII nI 0 0 0 1 1 1 1)) &&
  ([63, 127, 191, 255].all fun nI => noPair (stII nI 0 0 0 0 0 0 0) (phII nI 0 0 0 0 0 0 0))

theorem chkExc_eq : chkExc = true := by decide +kernel

/-! ## Soundness of the checkers -/

theorem HasPair.mono {α : Type} {κ : ℕ → α} {φ : ℕ → ℤ} {D D' : ℤ → Prop}
    (h : HasPair κ φ D) (hD : ∀ d, D d → D' d) : HasPair κ φ D' := by
  obtain ⟨x1, h1, x2, h2, hne, hk, hd⟩ := h
  exact ⟨x1, h1, x2, h2, hne, hk, hD _ hd⟩

theorem okD_iff (two : Bool) (d : ℤ) : okD two d = true ↔ D1 d ∨ (two = true ∧ D12 d) := by
  simp [okD]

theorem chkII_sound {lo hi : ℕ} (h : chkII lo hi = true) (nI : ℕ) (h1 : lo ≤ nI) (h2 : nI < hi)
    (c1 c2 c3 b0 b1 b2 b3 : ℕ) (hc1 : c1 ≤ 1) (hc2 : c2 ≤ 1) (hc3 : c3 ≤ 3) (hb0 : b0 ≤ 1)
    (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hb3 : b3 ≤ 1) :
    anyPair (stII nI c1 c2 c3 b0 b1 b2 b3) (phII nI c1 c2 c3 b0 b1 b2 b3)
       (okD (decide (LowSixConst nI))) = true := by
  simp only [chkII, List.all_eq_true, List.mem_range, List.mem_range'_1] at h
  exact h nI ⟨h1, by omega⟩ c1 (by omega) c2 (by omega) c3 (by omega) b0 (by omega) b1 (by omega)
    b2 (by omega) b3 (by omega)

/-! ## Lemma P (`lem:wgP`) -/

/-- **Lemma P, type I** (`lem:wgP`, D8 §3.1.2, windows with `n` present).
Paper: D8 §3.1.2, Lemma \ref{lem:wgP} (label lem:wgP), type I part.
For every pattern `n_I ∈ [0,256)` of `n` on the window, every incoming carry `c_1 ≤ 1` of `Y+h`
(the carry of `Y` is `0`) and all incoming borrows `b_0, b_1 ∈ {0,1}`, there are `x_1 ≠ x_2` in
`[0,256)` with the same outgoing (carry, borrow) tuple whose window phases differ by `±1`, or by
`±1` or `±2` if the lowest six digits of `n_I` are all equal. This is the model statement exactly as
in the paper's proof (window addends `A = (0,8)`, i.e. shift pattern `2^3`, signs `σ = (-1,1)`);
the reduction from integers to the model is `window_point`/`window_borrow` below. -/
theorem lem_wgP_typeI (nI : ℕ) (hn : nI < 256) (c1 b0 b1 : ℕ) (hc1 : c1 ≤ 1) (hb0 : b0 ≤ 1)
    (hb1 : b1 ≤ 1) :
    HasPair (stI nI c1 b0 b1) (phI nI c1 b0 b1) (fun d => D1 d ∨ (LowSixConst nI ∧ D12 d)) := by
  have h := chkI_eq
  simp only [chkI, List.all_eq_true, List.mem_range] at h
  refine (anyPair_sound (h nI hn c1 (by omega) b0 (by omega) b1 (by omega))).mono ?_
  intro d hd
  simpa [okD_iff] using hd

/-- **Lemma P, type II** (`lem:wgP`, D8 §3.1.2, windows with `n` present).
Paper: D8 §3.1.2, Lemma \ref{lem:wgP} (label lem:wgP), type II part.
Same as `lem_wgP_typeI` for `H = (0,h_1,h_2,h_1+h_2+e)`, `σ = (1,-1,-1,1)`, window addends
`A = (0,8,8,16)`, incoming carries `(0,c_1,c_2,c_3) ≤ (0,1,1,3)` and borrows in `{0,1}^4`. -/
theorem lem_wgP_typeII (nI : ℕ) (hn : nI < 256) (c1 c2 c3 b0 b1 b2 b3 : ℕ) (hc1 : c1 ≤ 1)
    (hc2 : c2 ≤ 1) (hc3 : c3 ≤ 3) (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hb3 : b3 ≤ 1) :
    HasPair (stII nI c1 c2 c3 b0 b1 b2 b3) (phII nI c1 c2 c3 b0 b1 b2 b3)
      (fun d => D1 d ∨ (LowSixConst nI ∧ D12 d)) := by
  have h : anyPair (stII nI c1 c2 c3 b0 b1 b2 b3) (phII nI c1 c2 c3 b0 b1 b2 b3)
      (okD (decide (LowSixConst nI))) = true := by
    rcases (show nI < 64 ∨ (64 ≤ nI ∧ nI < 128) ∨ (128 ≤ nI ∧ nI < 192) ∨ 192 ≤ nI by omega)
      with h0 | ⟨h0, h0'⟩ | ⟨h0, h0'⟩ | h0
    · exact chkII_sound chkII_eq0 nI (by omega) h0 c1 c2 c3 b0 b1 b2 b3 hc1 hc2 hc3 hb0 hb1 hb2 hb3
    · exact chkII_sound chkII_eq1 nI h0 h0' c1 c2 c3 b0 b1 b2 b3 hc1 hc2 hc3 hb0 hb1 hb2 hb3
    · exact chkII_sound chkII_eq2 nI h0 h0' c1 c2 c3 b0 b1 b2 b3 hc1 hc2 hc3 hb0 hb1 hb2 hb3
    · exact chkII_sound chkII_eq3 nI h0 hn c1 c2 c3 b0 b1 b2 b3 hc1 hc2 hc3 hb0 hb1 hb2 hb3
  refine (anyPair_sound h).mono ?_
  intro d hd
  simpa [okD_iff] using hd

/-- **Lemma P, `n`-free windows** (`lem:wgP`, last sentence).
Paper: D8 §3.1.2, Lemma \ref{lem:wgP} (label lem:wgP): "In `n`-free windows a pair with
difference `±1` exists from every carry tuple." Both types; the phase is `Σ σ_ε s(P_I)`. -/
theorem lem_wgP_free :
    (∀ c1 ≤ 1, HasPair (stFI c1) (phFI c1) D1) ∧
    (∀ c1 ≤ 1, ∀ c2 ≤ 1, ∀ c3 ≤ 3, HasPair (stFII c1 c2 c3) (phFII c1 c2 c3) D1) := by
  have h := chkF_eq
  simp only [chkF, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  refine ⟨fun c1 hc1 => ?_, fun c1 hc1 c2 hc2 c3 hc3 => ?_⟩
  · exact (anyPair_sound (h.1 c1 (by omega))).mono fun d hd => by simpa [okD_iff] using hd
  · exact (anyPair_sound (h.2 c1 (by omega) c2 (by omega) c3 (by omega))).mono
      fun d hd => by simpa [okD_iff] using hd

theorem lowSixConst_cases {nI : ℕ} (hn : nI < 256) (h : LowSixConst nI) :
    nI = 0 ∨ nI = 64 ∨ nI = 128 ∨ nI = 192 ∨ nI = 63 ∨ nI = 127 ∨ nI = 191 ∨ nI = 255 := by
  unfold LowSixConst at h; omega

/-! ## Lemma P of §5 (`lem:wg15-P`) -/

/-- **Lemma P of §5, type I** (`lem:wg15-P`).
Paper: D8 §5.1, Lemma \ref{lem:wg15-P} (label lem:wg15-P), type I part, both sentences: a pattern
`n_I` admits a `±1` pair from every incoming tuple (carry `≤ 1`, borrows in `{0,1}`) if and only if
its lowest six digits are not all equal. -/
theorem lem_wg15P_typeI (nI : ℕ) (hn : nI < 256) :
    (∀ c1 ≤ 1, ∀ b0 ≤ 1, ∀ b1 ≤ 1, HasPair (stI nI c1 b0 b1) (phI nI c1 b0 b1) D1) ↔
      ¬ LowSixConst nI := by
  constructor
  · intro h hl
    have he := chkExc_eq
    simp only [chkExc, Bool.and_eq_true, List.all_eq_true, List.mem_cons, List.mem_nil_iff,
      or_false, forall_eq_or_imp, forall_eq] at he
    rcases lowSixConst_cases hn hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact noPair_sound he.1.1.1.1.1 (h 0 (by omega) 1 (by omega) 1 (by omega))
      | exact noPair_sound he.1.1.1.1.2.1 (h 0 (by omega) 1 (by omega) 1 (by omega))
      | exact noPair_sound he.1.1.1.1.2.2.1 (h 0 (by omega) 1 (by omega) 1 (by omega))
      | exact noPair_sound he.1.1.1.1.2.2.2 (h 0 (by omega) 1 (by omega) 1 (by omega))
      | exact noPair_sound he.1.1.1.2.1 (h 0 (by omega) 0 (by omega) 0 (by omega))
      | exact noPair_sound he.1.1.1.2.2.1 (h 0 (by omega) 0 (by omega) 0 (by omega))
      | exact noPair_sound he.1.1.1.2.2.2.1 (h 0 (by omega) 0 (by omega) 0 (by omega))
      | exact noPair_sound he.1.1.1.2.2.2.2 (h 0 (by omega) 0 (by omega) 0 (by omega))
  · intro hl c1 hc1 b0 hb0 b1 hb1
    exact (lem_wgP_typeI nI hn c1 b0 b1 hc1 hb0 hb1).mono fun d hd => hd.resolve_right
      (fun h => hl h.1)


/-- **Lemma P of §5, type II** (`lem:wg15-P`).
Paper: D8 §5.1, Lemma \ref{lem:wg15-P} (label lem:wg15-P), type II part, both sentences: a pattern
`n_I` admits a `±1` pair from every incoming tuple (carries `≤ (0,1,1,3)`, borrows in `{0,1}^4`)
if and only if its lowest six digits are not all equal. -/
theorem lem_wg15P_typeII (nI : ℕ) (hn : nI < 256) :
    (∀ c1 ≤ 1, ∀ c2 ≤ 1, ∀ c3 ≤ 3, ∀ b0 ≤ 1, ∀ b1 ≤ 1, ∀ b2 ≤ 1, ∀ b3 ≤ 1,
      HasPair (stII nI c1 c2 c3 b0 b1 b2 b3) (phII nI c1 c2 c3 b0 b1 b2 b3) D1) ↔
      ¬ LowSixConst nI := by
  constructor
  · intro h hl
    have he := chkExc_eq
    simp only [chkExc, Bool.and_eq_true, List.all_eq_true, List.mem_cons, List.mem_nil_iff,
      or_false, forall_eq_or_imp, forall_eq] at he
    have k1 := h 0 (by omega) 0 (by omega) 0 (by omega) 1 (by omega) 0 (by omega) 0 (by omega)
      1 (by omega)
    have k2 := h 0 (by omega) 0 (by omega) 0 (by omega) 1 (by omega) 1 (by omega) 1 (by omega)
      1 (by omega)
    have k3 := h 0 (by omega) 0 (by omega) 0 (by omega) 0 (by omega) 0 (by omega) 0 (by omega)
      0 (by omega)
    rcases lowSixConst_cases hn hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact noPair_sound he.1.1.2.1 k1
      | exact noPair_sound he.1.1.2.2 k1
      | exact noPair_sound he.1.2.1 k2
      | exact noPair_sound he.1.2.2 k2
      | exact noPair_sound he.2.1 k3
      | exact noPair_sound he.2.2.1 k3
      | exact noPair_sound he.2.2.2.1 k3
      | exact noPair_sound he.2.2.2.2 k3
  · intro hl c1 hc1 c2 hc2 c3 hc3 b0 hb0 b1 hb1 b2 hb2 b3 hb3
    exact (lem_wgP_typeII nI hn c1 c2 c3 b0 b1 b2 b3 hc1 hc2 hc3 hb0 hb1 hb2 hb3).mono
      fun d hd => hd.resolve_right (fun h => hl h.1)

/-! ## Digit sums -/

theorem s_lt_two (r : ℕ) (hr : r < 2) : s r = r := by
  interval_cases r
  · simp
  · simpa using s_two_mul_add_one 0

theorem s_two_mul_add (m r : ℕ) (hr : r < 2) : s (2 * m + r) = s m + r := by
  interval_cases r
  · simpa using s_two_mul m
  · exact s_two_mul_add_one m

theorem s_eq_mod_add_div (y : ℕ) : s y = y % 2 + s (y / 2) := by
  have h := s_two_mul_add (y / 2) (y % 2) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod] at h
  omega

/-- `s(a + 2^v b) = s(a) + s(b)` for `a < 2^v`. -/
theorem s_add_two_pow_mul (v : ℕ) : ∀ a b : ℕ, a < 2 ^ v → s (a + 2 ^ v * b) = s a + s b := by
  induction v with
  | zero => intro a b ha; simp at ha; subst ha; simp
  | succ v ih =>
    intro a b ha
    have ht : 2 ^ (v + 1) * b = 2 * (2 ^ v * b) := by ring
    have h1 : a + 2 ^ (v + 1) * b = 2 * (a / 2 + 2 ^ v * b) + a % 2 := by rw [ht]; omega
    have ha2 : a / 2 < 2 ^ v := by rw [pow_succ] at ha; omega
    rw [h1, s_two_mul_add _ _ (Nat.mod_lt _ (by norm_num)), ih _ _ ha2, s_eq_mod_add_div a]
    ring

theorem s_two_pow_mul (v u : ℕ) : s (2 ^ v * u) = s u := by
  simpa using s_add_two_pow_mul v 0 u (by positivity)

/-- The 8-bit digit sum used by the checkers is the binary digit sum of `z mod 256`. -/
theorem s8_eq (z : ℕ) : s8 z = s (z % 256) := by
  set y := z % 256 with hy
  have hy' : y < 256 := Nat.mod_lt _ (by norm_num)
  rw [s_eq_mod_add_div y, s_eq_mod_add_div (y / 2), s_eq_mod_add_div (y / 2 / 2),
    s_eq_mod_add_div (y / 2 / 2 / 2), s_eq_mod_add_div (y / 2 / 2 / 2 / 2),
    s_eq_mod_add_div (y / 2 / 2 / 2 / 2 / 2), s_eq_mod_add_div (y / 2 / 2 / 2 / 2 / 2 / 2),
    s_eq_mod_add_div (y / 2 / 2 / 2 / 2 / 2 / 2 / 2),
    show y / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 = 0 by omega, s_zero]
  unfold s8
  omega

/-! ## The paired function -/

/-- `s_Q(z) = s(z mod 2^Q)` for an integer `z`. -/
def sQ (Q : ℕ) (z : ℤ) : ℕ := s (z % 2 ^ Q).toNat

/-- The phase of the paired function: `f_{n,Q,α}(u) = e(α · phase n Q u)`,
`phase n Q u = s(u) - s_Q(n - u)`. For `Q = 0` this is `s(u)` (as `s_0 = 0`). -/
def phase (n Q u : ℕ) : ℤ := (s u : ℤ) - sQ Q ((n : ℤ) - u)

/-- `e(t) = exp(2πit)`. -/
noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

/-- The paired function `f_{n,Q,α}(u) = e(α[s(u) - s_Q(n-u)])`. -/
noncomputable def f (n Q : ℕ) (α : ℝ) (u : ℕ) : ℂ := e (α * phase n Q u)

theorem e_add (a b : ℝ) : e (a + b) = e a * e b := by
  unfold e; rw [← Complex.exp_add]; push_cast; ring_nf

theorem sQ_zero (z : ℤ) : sQ 0 z = 0 := by simp [sQ]

theorem sQ_dilate (n Q v u : ℕ) (hv : v < Q) :
    sQ Q ((n : ℤ) - ((2 ^ v * u : ℕ) : ℤ)) = s (n % 2 ^ v) + sQ (Q - v) (((n / 2 ^ v : ℕ) : ℤ) - u) := by
  have hQ : 2 ^ Q = 2 ^ v * 2 ^ (Q - v) := by rw [← pow_add]; congr 1; omega
  set q := 2 ^ v with hq
  set n' := n / q with hn'
  set t := ((n' : ℤ) - u) % 2 ^ (Q - v) with ht
  have hqpos : (0 : ℤ) < q := by positivity
  have hRpos : (0 : ℤ) < 2 ^ (Q - v) := by positivity
  have ht0 : 0 ≤ t := Int.emod_nonneg _ hRpos.ne'
  have ht1 : t < 2 ^ (Q - v) := Int.emod_lt_of_pos _ hRpos
  have hnd : (n : ℤ) = ((n % q : ℕ) : ℤ) + q * n' := by
    have := Nat.mod_add_div n q; exact_mod_cast this.symm
  have hed := Int.emod_add_mul_ediv ((n' : ℤ) - u) (2 ^ (Q - v))
  have hmq : ((n % q : ℕ) : ℤ) < q := by exact_mod_cast Nat.mod_lt _ (by positivity)
  have hm0 : (0 : ℤ) ≤ ((n % q : ℕ) : ℤ) := by positivity
  have hsplit : (n : ℤ) - ((q * u : ℕ) : ℤ) =
      (((n % q : ℕ) : ℤ) + q * t) + (2 : ℤ) ^ Q * (((n' : ℤ) - u) / 2 ^ (Q - v)) := by
    have hQ' : (2 : ℤ) ^ Q = (q : ℤ) * 2 ^ (Q - v) := by exact_mod_cast hQ
    rw [hQ', Nat.cast_mul]; rw [← ht] at hed; linear_combination hnd - (q : ℤ) * hed
  have hlt : ((n % q : ℕ) : ℤ) + q * t < 2 ^ Q := by
    have hQ' : (2 : ℤ) ^ Q = (q : ℤ) * 2 ^ (Q - v) := by exact_mod_cast hQ
    rw [hQ']; nlinarith
  have hmod : ((n : ℤ) - ((q * u : ℕ) : ℤ)) % 2 ^ Q = ((n % q : ℕ) : ℤ) + q * t := by
    rw [hsplit, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by positivity) hlt
  unfold sQ
  rw [hmod, ← ht]
  obtain ⟨T, hT⟩ : ∃ T : ℕ, t = T := ⟨t.toNat, (Int.toNat_of_nonneg ht0).symm⟩
  rw [hT, ← Nat.cast_mul, ← Nat.cast_add, Int.toNat_natCast, Int.toNat_natCast,
    s_add_two_pow_mul v _ _ (Nat.mod_lt _ (by positivity))]

/-- **Dilation, phase form** (`lem:wgD`, first sentence).
Paper: D8 §3.1.1, Lemma \ref{lem:wgD} (label lem:wgD). For `0 ≤ n < 2^Q`, `v ≥ 0`,
`n' = ⌊n/2^v⌋`, `Q' = max(Q-v,0)` (natural subtraction): `s(2^v u) - s_Q(n - 2^v u) =
-s(n_{(v)}) + s(u) - s_{Q'}(n' - u)`, with `n_{(v)} = n mod 2^v` if `v < Q` and `n` otherwise. -/
theorem lem_wgD_phase (n Q v u : ℕ) (hn : n < 2 ^ Q) :
    phase n Q (2 ^ v * u) =
      -(s (if v < Q then n % 2 ^ v else n) : ℤ) + phase (n / 2 ^ v) (Q - v) u := by
  unfold phase
  rw [s_two_pow_mul]
  split_ifs with hv
  · rw [sQ_dilate n Q v u hv]; push_cast; ring
  · have hQv : Q - v = 0 := by omega
    rw [hQv, sQ_zero]
    have hdvd : (2 : ℤ) ^ Q ∣ ((2 ^ v * u : ℕ) : ℤ) := by
      push_cast
      exact Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) _
    have : ((n : ℤ) - ((2 ^ v * u : ℕ) : ℤ)) % 2 ^ Q = n := by
      rw [Int.sub_emod, Int.emod_eq_zero_of_dvd hdvd, sub_zero, Int.emod_emod_of_dvd _ dvd_rfl]
      exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hn)
    unfold sQ; rw [this]; simp; ring

/-- **Dilation** (`lem:wgD`, first sentence, as stated): `f_{n,Q,α}(2^v u) =
e(-α s(n_{(v)})) f_{n',Q',α}(u)`.
Paper: D8 §3.1.1, Lemma \ref{lem:wgD} (label lem:wgD). -/
theorem lem_wgD (n Q v u : ℕ) (α : ℝ) (hn : n < 2 ^ Q) :
    f n Q α (2 ^ v * u) =
      e (-α * (s (if v < Q then n % 2 ^ v else n) : ℝ)) * f (n / 2 ^ v) (Q - v) α u := by
  unfold f
  rw [← e_add, lem_wgD_phase n Q v u hn]
  congr 1; push_cast; ring

/-- **Dilation, second sentence** (`lem:wgD`): if `n` has exactly `Q` digits and `v < Q`, then
`n' = ⌊n/2^v⌋` has exactly `Q - v` digits, and its digits are those of `n` shifted by `v`, so a
block of equal digits of `n'` at positions `[a,b]` is a block of equal digits of `n` at
`[a+v,b+v]`; hence each run (maximal block) of `n'` is contained in a run of `n`.
Paper: D8 §3.1.1, Lemma \ref{lem:wgD} (label lem:wgD). -/
theorem lem_wgD_digits (n Q v : ℕ) (hlo : 2 ^ (Q - 1) ≤ n) (hhi : n < 2 ^ Q) (hv : v < Q) :
    (2 ^ (Q - v - 1) ≤ n / 2 ^ v ∧ n / 2 ^ v < 2 ^ (Q - v)) ∧
    (∀ i, (n / 2 ^ v).testBit i = n.testBit (i + v)) ∧
    (∀ a b, (∀ i, a ≤ i → i ≤ b → (n / 2 ^ v).testBit i = (n / 2 ^ v).testBit a) →
      ∀ i, a + v ≤ i → i ≤ b + v → n.testBit i = n.testBit (a + v)) := by
  have hbit : ∀ i, (n / 2 ^ v).testBit i = n.testBit (i + v) := fun i => Nat.testBit_div_two_pow ..
  refine ⟨⟨?_, ?_⟩, hbit, ?_⟩
  · rw [Nat.le_div_iff_mul_le (by positivity), ← pow_add]
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hlo
  · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    exact lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by norm_num) (by omega))
  · intro a b h i hi1 hi2
    have := h (i - v) (by omega) (by omega)
    rw [hbit, hbit, Nat.sub_add_cancel (by omega)] at this
    exact this


/-- `s_λ(y) = s(y mod 2^λ)`, and the phase of the truncated function
`G_λ(y) = e(α[s_λ(y) - s_{min(λ,Q)}(n-y)])`. -/
def Gphase (n Q lam y : ℕ) : ℤ := (s (y % 2 ^ lam) : ℤ) - sQ (min lam Q) ((n : ℤ) - y)

/-- `G_λ(y) = e(α[s_λ(y) - s_{min(λ,Q)}(n-y)])`. -/
noncomputable def G (n Q lam : ℕ) (α : ℝ) (y : ℕ) : ℂ := e (α * Gphase n Q lam y)

theorem s_int_split (lam : ℕ) {a W : ℤ} (ha0 : 0 ≤ a) (ha1 : a < 2 ^ lam) (hW : 0 ≤ W) :
    s (a + 2 ^ lam * W).toNat = s a.toNat + s W.toNat := by
  obtain ⟨A, rfl⟩ : ∃ A : ℕ, a = A := ⟨a.toNat, (Int.toNat_of_nonneg ha0).symm⟩
  obtain ⟨V, rfl⟩ : ∃ V : ℕ, W = V := ⟨W.toNat, (Int.toNat_of_nonneg hW).symm⟩
  have : (A : ℤ) + 2 ^ lam * V = ((A + 2 ^ lam * V : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.toNat_natCast, Int.toNat_natCast, Int.toNat_natCast,
    s_add_two_pow_mul lam _ _ (by exact_mod_cast ha1)]

/-- **Truncation, phase form** (`lem:wgT`). If `y_0 mod 2^λ < 2^λ - B` and either `λ ≥ Q` or
`(n - y_0) mod 2^λ ≥ B`, then `phase(y_0 + b) - Gphase_λ(y_0 + b)` is the same for all `0 ≤ b < B`.
Paper: D8 §3.1.1, Lemma \ref{lem:wgT} (label lem:wgT), the identity behind the proof. -/
theorem lem_wgT_phase (n Q lam y0 B : ℕ) (hy : y0 % 2 ^ lam < 2 ^ lam - B)
    (hn : lam ≥ Q ∨ (B : ℤ) ≤ ((n : ℤ) - y0) % 2 ^ lam) :
    ∃ K : ℤ, ∀ b < B, phase n Q (y0 + b) = Gphase n Q lam (y0 + b) + K := by
  have hpos : 0 < 2 ^ lam := by positivity
  set r := y0 % 2 ^ lam with hr
  set H := y0 / 2 ^ lam with hH
  have hy0 : y0 = r + 2 ^ lam * H := (Nat.mod_add_div y0 _).symm
  -- the `Y`-part
  have hYs : ∀ b < B, s (y0 + b) = s ((y0 + b) % 2 ^ lam) + s H := by
    intro b hb
    have h1 : y0 + b = (r + b) + 2 ^ lam * H := by omega
    have h2 : r + b < 2 ^ lam := by omega
    have h3 : (y0 + b) % 2 ^ lam = r + b := by
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
    rw [h3, h1, s_add_two_pow_mul lam _ _ h2]
  rcases le_or_gt Q lam with hQl | hlQ
  · refine ⟨s H, fun b hb => ?_⟩
    unfold phase Gphase
    rw [min_eq_right hQl, hYs b hb]; push_cast; ring
  · have hB := hn.resolve_left (by omega)
    set P := ((n : ℤ) - y0) % 2 ^ lam with hP
    set Z := ((n : ℤ) - y0) % 2 ^ Q with hZ
    set W := Z / 2 ^ lam with hW
    have hl0 : (0 : ℤ) < 2 ^ lam := by positivity
    have hQ0 : (0 : ℤ) < 2 ^ Q := by positivity
    have hdvd : (2 : ℤ) ^ lam ∣ 2 ^ Q := pow_dvd_pow 2 hlQ.le
    have hZP : Z % 2 ^ lam = P := by rw [hZ, Int.emod_emod_of_dvd _ hdvd]
    have hZsplit : Z = P + 2 ^ lam * W := by rw [← hZP]; exact (Int.emod_add_mul_ediv Z _).symm
    have hZ0 : 0 ≤ Z := Int.emod_nonneg _ hQ0.ne'
    have hZ1 : Z < 2 ^ Q := Int.emod_lt_of_pos _ hQ0
    have hP1 : P < 2 ^ lam := Int.emod_lt_of_pos _ hl0
    have hW0 : 0 ≤ W := Int.ediv_nonneg hZ0 hl0.le
    have hPZ : P ≤ Z := by rw [hZsplit]; nlinarith
    refine ⟨(s H : ℤ) - s W.toNat, fun b hb => ?_⟩
    have hbB : (b : ℤ) < B := by exact_mod_cast hb
    have hmodQ : ((n : ℤ) - ((y0 + b : ℕ) : ℤ)) % 2 ^ Q = Z - b := by
      have : ((n : ℤ) - ((y0 + b : ℕ) : ℤ)) = (Z - b) + 2 ^ Q * (((n : ℤ) - y0) / 2 ^ Q) := by
        have := Int.emod_add_mul_ediv ((n : ℤ) - y0) (2 ^ Q)
        rw [← hZ] at this; push_cast; linarith
      rw [this, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by linarith) (by linarith)
    have hmodl : ((n : ℤ) - ((y0 + b : ℕ) : ℤ)) % 2 ^ lam = P - b := by
      rw [← Int.emod_emod_of_dvd _ hdvd, hmodQ,
        show Z - b = (P - b) + 2 ^ lam * W by rw [hZsplit]; ring, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by linarith) (by linarith)
    unfold phase Gphase sQ
    rw [min_eq_left hlQ.le, hmodQ, hmodl, hYs b hb,
      show Z - b = (P - b) + 2 ^ lam * W by rw [hZsplit]; ring,
      s_int_split lam (by linarith) (by linarith) hW0]
    push_cast; ring

/-- `z^{[σ]}`: `z` if `σ = 1`, `z̄` otherwise. -/
noncomputable def sgnPow (z : ℂ) (σ : ℤ) : ℂ := if σ = 1 then z else (starRingEnd ℂ) z

theorem sgnPow_e (t : ℝ) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) : sgnPow (e t) σ = e (σ * t) := by
  unfold sgnPow e
  rcases hσ with rfl | rfl
  · simp
  · simp only [show ((-1 : ℤ) = 1) = False by decide, ite_false]
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring

/-- **Truncation** (`lem:wgT`, as stated). Let `y_0 ≥ 0`, `0 ≤ B_ω < B` and signs `σ_ω ∈ {±1}`
with `Σ σ_ω = 0`. If `y_0 mod 2^λ < 2^λ - B`, and either `λ ≥ Q` or `(n - y_0) mod 2^λ ≥ B`, then
`∏_ω f(y_0 + B_ω)^{[σ_ω]} = ∏_ω G_λ(y_0 + B_ω)^{[σ_ω]}`.
Paper: D8 §3.1.1, Lemma \ref{lem:wgT} (label lem:wgT); with `Q = L` this is also Lemma
\ref{lem:wg15-T} of §5. (No hypothesis `n < 2^Q` is needed.) -/
theorem lem_wgT {ι : Type*} (I : Finset ι) (Bω : ι → ℕ) (σ : ι → ℤ) (n Q lam y0 B : ℕ)
    (α : ℝ) (hBω : ∀ ω ∈ I, Bω ω < B) (hσ : ∀ ω ∈ I, σ ω = 1 ∨ σ ω = -1)
    (hsum : ∑ ω ∈ I, σ ω = 0) (hy : y0 % 2 ^ lam < 2 ^ lam - B)
    (hn : lam ≥ Q ∨ (B : ℤ) ≤ ((n : ℤ) - y0) % 2 ^ lam) :
    ∏ ω ∈ I, sgnPow (f n Q α (y0 + Bω ω)) (σ ω) =
      ∏ ω ∈ I, sgnPow (G n Q lam α (y0 + Bω ω)) (σ ω) := by
  obtain ⟨K, hK⟩ := lem_wgT_phase n Q lam y0 B hy hn
  have h1 : ∀ ω ∈ I, sgnPow (f n Q α (y0 + Bω ω)) (σ ω) =
      sgnPow (G n Q lam α (y0 + Bω ω)) (σ ω) * e (σ ω * (α * K)) := by
    intro ω hω
    unfold f G
    rw [sgnPow_e _ (hσ ω hω), sgnPow_e _ (hσ ω hω), ← e_add, hK _ (hBω ω hω)]
    congr 1; push_cast; ring
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib]
  have h2 : ∏ ω ∈ I, e (σ ω * (α * K)) = 1 := by
    unfold e
    rw [← Complex.exp_sum]
    have : ∑ ω ∈ I, 2 * Real.pi * Complex.I * (((σ ω : ℝ) * (α * K) : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * (((∑ ω ∈ I, (σ ω : ℝ)) * (α * K) : ℝ) : ℂ) := by
      push_cast
      rw [Finset.sum_mul, Finset.mul_sum]
    rw [this]
    have hs : (∑ ω ∈ I, (σ ω : ℝ)) = 0 := by exact_mod_cast hsum
    simp [hs]
  rw [h2, mul_one]


/-! ## The window model is exact (reduction from integers to the finite check) -/

/-- Digits of `z` on the window `W = [j, j+8)`, as a number in `[0,256)`. -/
def winDig (j z : ℕ) : ℕ := z / 2 ^ j % 256

/-- Incoming carry into position `j` of `Y + Σ hs`. -/
def carryIn (j Y : ℕ) (hs : List ℕ) : ℕ := (Y % 2 ^ j + (hs.map (· % 2 ^ j)).sum) / 2 ^ j

theorem three_parts (q z : ℕ) : z = z % q + q * (z / q % 256) + q * 256 * (z / (q * 256)) := by
  have h1 := Nat.mod_add_div z q
  have h2 := Nat.mod_add_div (z / q) 256
  rw [Nat.div_div_eq_div_mul] at h2
  calc z = z % q + q * (z / q) := h1.symm
    _ = z % q + q * (z / q % 256 + 256 * (z / (q * 256))) := by rw [h2]
    _ = _ := by ring

theorem list_three_parts (q : ℕ) (hs : List ℕ) :
    hs.sum = (hs.map (· % q)).sum + q * (hs.map (· / q % 256)).sum +
      q * 256 * (hs.map (· / (q * 256))).sum := by
  induction hs with
  | nil => simp
  | cons h t ih =>
    simp only [List.sum_cons, List.map_cons]
    rw [ih]; conv_lhs => rw [three_parts q h]
    ring

theorem list_mod_sum_le (q : ℕ) (hq : 0 < q) (hs : List ℕ) :
    (hs.map (· % q)).sum + hs.length ≤ hs.length * q := by
  induction hs with
  | nil => simp
  | cons h t ih =>
    simp only [List.sum_cons, List.map_cons, List.length_cons]
    have := Nat.mod_lt h hq
    nlinarith

/-- **The point model is exact.** For a point `P = Y + Σ hs` (the shifts `hs`), with
`x = winDig j Y` the digits of `Y` on `W = [j,j+8)`, `A = Σ winDig j h` the window addend and
`c = carryIn j Y hs` the incoming carry: the digits of `P` on `W` are `winP A c x`, the part of `P`
above `W` is the sum of the parts above `W` plus the outgoing carry `outC A c x`, and
`c ≤ #hs` (so `c ≤ 1` for `Y+h` and `c ≤ 3` for `Y+h_1+h_2+e`).
Paper: D8 §3.1.2, proof of Lemma \ref{lem:wgP} ("The point `P_ε` has digits ... on `W` and
outgoing carry ..."). -/
theorem window_point (j Y : ℕ) (hs : List ℕ) :
    winDig j (Y + hs.sum) = winP (hs.map (winDig j)).sum (carryIn j Y hs) (winDig j Y) ∧
    (Y + hs.sum) / (2 ^ j * 256) = Y / (2 ^ j * 256) + (hs.map (· / (2 ^ j * 256))).sum +
      outC (hs.map (winDig j)).sum (carryIn j Y hs) (winDig j Y) ∧
    carryIn j Y hs ≤ hs.length := by
  set q := 2 ^ j with hq
  have hq0 : 0 < q := by positivity
  set R := Y % q + (hs.map (· % q)).sum with hR
  set c := carryIn j Y hs with hc
  have hcR : c = R / q := rfl
  set m := winDig j Y + (hs.map (winDig j)).sum + c with hm
  set Hi := Y / (q * 256) + (hs.map (· / (q * 256))).sum with hHi
  have hP : Y + hs.sum = R % q + q * (m + 256 * Hi) := by
    have h1 := three_parts q Y
    have h2 := list_three_parts q hs
    have h3 := Nat.mod_add_div R q
    have hw : (hs.map (winDig j)).sum = (hs.map (· / q % 256)).sum := rfl
    rw [hm, hHi, hw, hcR, winDig, ← hq]
    calc Y + hs.sum = R + q * (Y / q % 256) + q * (hs.map (· / q % 256)).sum +
          q * 256 * (Y / (q * 256) + (hs.map (· / (q * 256))).sum) := by
            rw [hR]; nth_rewrite 1 [h1]; rw [h2]; ring
      _ = _ := by nth_rewrite 1 [← h3]; ring
  have hRq : R % q < q := Nat.mod_lt _ hq0
  have hdiv : (Y + hs.sum) / q = m + 256 * Hi := by
    rw [hP, Nat.add_mul_div_left _ _ hq0, Nat.div_eq_of_lt hRq, zero_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [winDig, ← hq, hdiv, Nat.add_mul_mod_self_left, winP, hm]
  · rw [← Nat.div_div_eq_div_mul, hdiv, outC]
    rw [← hm, Nat.add_mul_div_left _ _ (by norm_num)]; ring
  · rw [hcR, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hq0]
    have h1 := list_mod_sum_le q hq0 hs
    have h2 := Nat.mod_lt Y hq0
    rw [hR, Nat.succ_mul]
    omega


/-- Incoming borrow into position `j` of `n - P`: `[n mod 2^j < P mod 2^j]`. -/
def borrowIn (j n P : ℕ) : ℕ := if n % 2 ^ j < P % 2 ^ j then 1 else 0

theorem mod_two_parts (q z : ℕ) (hq : 0 < q) : z % (q * 256) = z % q + q * (z / q % 256) := by
  have h := three_parts q z
  have hlt : z % q + q * (z / q % 256) < q * 256 := by
    have := Nat.mod_lt z hq; have := Nat.mod_lt (z / q) (show 0 < 256 by norm_num); nlinarith
  conv_lhs => rw [h]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

theorem borrow_iff {q nlo Plo nI PI : ℕ} (hn : nlo < q) (hP : Plo < q) :
    nlo + q * nI < Plo + q * PI ↔ nI < PI + (if nlo < Plo then 1 else 0) := by
  rcases lt_trichotomy nI PI with h | rfl | h
  · have : q * (nI + 1) ≤ q * PI := Nat.mul_le_mul_left _ h
    constructor
    · intro; split_ifs <;> omega
    · intro; nlinarith
  · split_ifs with hl <;> constructor <;> intro <;> omega
  · have : q * (PI + 1) ≤ q * nI := Nat.mul_le_mul_left _ h
    constructor <;> intro h' <;> [nlinarith; skip]
    split_ifs at h' <;> omega

/-- **The borrow model is exact.** For `j + 8 ≤ Q`, with `b = borrowIn j n P ∈ {0,1}` the incoming
borrow of `n - P` at position `j`, `n_I = winDig j n` and `P_I = winDig j P`: the digits of
`(n - P) mod 2^Q` on `W = [j,j+8)` are `winN n_I b P_I = (n_I - P_I - b) mod 256`, and the outgoing
borrow `borrowIn (j+8) n P` is `outB n_I b P_I = [n_I - P_I - b < 0]`.
Paper: D8 §3.1.2, proof of Lemma \ref{lem:wgP} ("the number `n - P_ε` has digits ... on `W` and
outgoing borrow ..."). -/
theorem window_borrow (j n P Q : ℕ) (hQ : j + 8 ≤ Q) :
    winDig j (((n : ℤ) - P) % 2 ^ Q).toNat =
      winN (winDig j n) (borrowIn j n P) (winDig j P) ∧
    borrowIn (j + 8) n P = outB (winDig j n) (borrowIn j n P) (winDig j P) ∧
    borrowIn j n P ≤ 1 := by
  set q := 2 ^ j with hq
  have hq0 : 0 < q := by positivity
  have hq8 : 2 ^ (j + 8) = q * 256 := by rw [pow_add, hq]; norm_num
  set nI := winDig j n with hnI
  set PI := winDig j P with hPI
  set b := borrowIn j n P with hb
  set ob := outB nI b PI with hob
  set w := winN nI b PI with hw
  have hnlo := Nat.mod_lt n hq0
  have hPlo := Nat.mod_lt P hq0
  have hnI8 : nI < 256 := Nat.mod_lt _ (by norm_num)
  have hPI' : PI < 256 := Nat.mod_lt _ (by norm_num)
  have hb1 : b ≤ 1 := by rw [hb, borrowIn]; split_ifs <;> omega
  -- the window digits of `n - P`
  have hF1 : PI + b ≤ nI + 256 * ob ∧ w + PI + b = nI + 256 * ob ∧ w < 256 := by
    rw [hw, hob, winN, outB]; split_ifs <;> omega
  have hF2 : P % q ≤ n % q + q * b ∧ n % q + q * b - P % q < q := by
    rw [hb, borrowIn, ← hq]; split_ifs <;> omega
  set r := n % q + q * b - P % q with hr
  have hint : (n : ℤ) - P = ((r + q * w : ℕ) : ℤ) + (q * 256 : ℤ) *
      ((n / (q * 256) : ℕ) - (P / (q * 256) : ℕ) - ob) := by
    have h1 := three_parts q n
    have h2 := three_parts q P
    have e1 : ((n : ℕ) : ℤ) = (n % q : ℕ) + q * nI + q * 256 * (n / (q * 256) : ℕ) := by
      rw [hnI, winDig, ← hq]; exact_mod_cast h1
    have e2 : ((P : ℕ) : ℤ) = (P % q : ℕ) + q * PI + q * 256 * (P / (q * 256) : ℕ) := by
      rw [hPI, winDig, ← hq]; exact_mod_cast h2
    have e3 : ((r : ℕ) : ℤ) = (n % q : ℕ) + q * b - (P % q : ℕ) := by
      rw [hr]; push_cast [Nat.cast_sub hF2.1]; ring
    have e4 : ((w : ℕ) : ℤ) = nI + 256 * ob - PI - b := by
      have := hF1.2.1; zify at this; linarith
    have e5 : ((r + q * w : ℕ) : ℤ) = (r : ℤ) + q * w := by push_cast; ring
    rw [e5, e3, e4, e1, e2]; ring
  have hrw : r + q * w < q * 256 := by nlinarith [hF2.2, hF1.2.2]
  have hdvd : ((q * 256 : ℕ) : ℤ) ∣ 2 ^ Q := by
    rw [← hq8]; push_cast; exact pow_dvd_pow 2 hQ
  have hZ0 : (0 : ℤ) ≤ ((n : ℤ) - P) % 2 ^ Q := Int.emod_nonneg _ (by positivity)
  have hmod : (((n : ℤ) - P) % 2 ^ Q).toNat % (q * 256) = r + q * w := by
    have : ((((n : ℤ) - P) % 2 ^ Q).toNat : ℤ) % ((q * 256 : ℕ) : ℤ) = ((r + q * w : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hZ0, Int.emod_emod_of_dvd _ hdvd, hint]
      push_cast
      rw [Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hrw)
    exact_mod_cast this
  refine ⟨?_, ?_, hb1⟩
  · rw [winDig, ← hq, ← Nat.mod_mul_right_div_self, hmod, Nat.add_mul_div_left _ _ hq0,
      Nat.div_eq_of_lt hF2.2, zero_add]
  · have key := borrow_iff (nI := nI) (PI := PI) hnlo hPlo
    have hb' : b = if n % q < P % q then 1 else 0 := rfl
    rw [← hb'] at key
    rw [borrowIn, hq8, mod_two_parts q n hq0, mod_two_parts q P hq0, hob, outB]
    exact if_congr key rfl rfl


/-! ## Lemma P for integers (assembly of the finite check with the exact model) -/

/-- Window phase of an actual point `P`: `s(digits of P on W) - s(digits of (n-P) mod 2^Q on W)`. -/
def winPh (n Q j P : ℕ) : ℤ := (s (winDig j P) : ℤ) - s (winDig j (((n : ℤ) - P) % 2 ^ Q).toNat)

/-- Outgoing state of an actual point `P` at the top of `W = [j,j+8)`: the part of `P` above `W`
(which records the outgoing carry) and the outgoing borrow of `n - P`. -/
def winSt (n j P : ℕ) : ℕ × ℕ := (P / (2 ^ j * 256), borrowIn (j + 8) n P)

theorem s_eq_s8 {z : ℕ} (hz : z < 256) : s z = s8 z := by rw [s8_eq, Nat.mod_eq_of_lt hz]

theorem winN_lt (nI b P : ℕ) (hn : nI < 256) (hP : P < 256) (hb : b ≤ 1) : winN nI b P < 256 := by
  unfold winN outB; split_ifs <;> omega

/-- One point `P = Y + Σ hs` with `Y = Y_lo + 2^j (x + 256 Y_hi)`, `Y_lo < 2^j`: its window phase
and outgoing state are the model values at `x`, with an incoming carry and borrow that do not
depend on `x`. -/
theorem point_model (n Q j Ylo Yhi x : ℕ) (hs : List ℕ) (hQ : j + 8 ≤ Q) (hYlo : Ylo < 2 ^ j)
    (hx : x < 256) :
    winPh n Q j (Ylo + 2 ^ j * (x + 256 * Yhi) + hs.sum) =
      ph (winDig j n) (hs.map (winDig j)).sum (carryIn j Ylo hs) (borrowIn j n (Ylo + hs.sum)) x ∧
    winSt n j (Ylo + 2 ^ j * (x + 256 * Yhi) + hs.sum) =
      (Yhi + (hs.map (· / (2 ^ j * 256))).sum +
        (st (winDig j n) (hs.map (winDig j)).sum (carryIn j Ylo hs)
          (borrowIn j n (Ylo + hs.sum)) x).1,
       (st (winDig j n) (hs.map (winDig j)).sum (carryIn j Ylo hs)
          (borrowIn j n (Ylo + hs.sum)) x).2) := by
  set q := 2 ^ j with hq
  have hq0 : 0 < q := by positivity
  set Y := Ylo + q * (x + 256 * Yhi) with hY
  have hYq : Y / q = x + 256 * Yhi := by
    rw [hY, Nat.add_mul_div_left _ _ hq0, Nat.div_eq_of_lt hYlo, zero_add]
  have hx' : winDig j Y = x := by
    rw [winDig, ← hq, hYq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have hYmod : Y % q = Ylo := by
    rw [hY, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hYlo]
  have hc : carryIn j Y hs = carryIn j Ylo hs := by
    simp only [carryIn, ← hq, hYmod, Nat.mod_eq_of_lt hYlo]
  have hYhi : Y / (q * 256) = Yhi := by
    rw [← Nat.div_div_eq_div_mul, hYq, Nat.add_mul_div_left _ _ (by norm_num),
      Nat.div_eq_of_lt hx, zero_add]
  have hb : borrowIn j n (Y + hs.sum) = borrowIn j n (Ylo + hs.sum) := by
    simp only [borrowIn, ← hq]
    rw [Nat.add_mod Y, hYmod]
    conv_rhs => rw [Nat.add_mod, Nat.mod_eq_of_lt hYlo]
  obtain ⟨hp1, hp2, -⟩ := window_point j Y hs
  obtain ⟨hb1, hb2, hb3⟩ := window_borrow j n (Y + hs.sum) Q hQ
  rw [hx', hc] at hp1 hp2
  rw [hYhi] at hp2
  rw [hb] at hb1 hb2 hb3
  have hPI : winDig j (Y + hs.sum) < 256 := Nat.mod_lt _ (by norm_num)
  refine ⟨?_, ?_⟩
  · unfold winPh ph
    rw [hb1, s_eq_s8 (winN_lt _ _ _ (show winDig j n < 256 from Nat.mod_lt _ (by norm_num)) hPI hb3), s_eq_s8 hPI, hp1]
  · unfold winSt st
    rw [hp2, hb2, hp1]


/-- **Lemma P for integers, type II** (`lem:wgP` with the reduction of its proof).
Paper: D8 §3.1.2, Lemma \ref{lem:wgP} (label lem:wgP), type II, stated for actual integers.
Let `W = [j,j+8) ⊂ [0,Q)` (`j + 8 ≤ Q`: the window lies below `Q* = Q`, the case with `n`
present), `h_1, h_2` with digits `00001000` (value `8`) on `W`, and `0 ≤ e < 2^j` (an isolated
window). Fix the digits of `Y` below `W` (`Y_lo < 2^j`) and above `W` (`Y_hi`), and let
`Y(x) = Y_lo + 2^j (x + 256 Y_hi)`. Then there are window digit strings `x_1 ≠ x_2` of `Y` such
that the four points `Y, Y+h_1, Y+h_2, Y+h_1+h_2+e` have the same outgoing state (part above `W`,
hence outgoing carry, and outgoing borrow of `n - P`) for `x_1` and `x_2`, and the window phases
`Σ σ_ε [s(P_ε on W) - s((n - P_ε) mod 2^Q on W)]`, `σ = (1,-1,-1,1)`, differ by `±1`, or by `±1`
or `±2` if the lowest six digits of `n` on `W` are all equal. -/
theorem lem_wgP_typeII_int (n Q j h1 h2 e Ylo Yhi : ℕ) (hQ : j + 8 ≤ Q) (hYlo : Ylo < 2 ^ j)
    (hh1 : winDig j h1 = 8) (hh2 : winDig j h2 = 8) (he : e < 2 ^ j) :
    ∃ x1 < 256, ∃ x2 < 256, x1 ≠ x2 ∧
      (∀ P ∈ [0, h1, h2, h1 + h2 + e],
        winSt n j (Ylo + 2 ^ j * (x1 + 256 * Yhi) + P) =
          winSt n j (Ylo + 2 ^ j * (x2 + 256 * Yhi) + P)) ∧
      (let Φ := fun x => winPh n Q j (Ylo + 2 ^ j * (x + 256 * Yhi) + 0) -
          winPh n Q j (Ylo + 2 ^ j * (x + 256 * Yhi) + h1) -
          winPh n Q j (Ylo + 2 ^ j * (x + 256 * Yhi) + h2) +
          winPh n Q j (Ylo + 2 ^ j * (x + 256 * Yhi) + (h1 + h2 + e))
       D1 (Φ x2 - Φ x1) ∨ (LowSixConst (winDig j n) ∧ D12 (Φ x2 - Φ x1))) := by
  have hwe : winDig j e = 0 := by simp [winDig, Nat.div_eq_of_lt he]
  have hc0 : carryIn j Ylo [] = 0 := by simp [carryIn, Nat.mod_eq_of_lt hYlo, Nat.div_eq_of_lt hYlo]
  have hcb : ∀ hs : List ℕ, carryIn j Ylo hs ≤ hs.length := fun hs => (window_point j Ylo hs).2.2
  have ble : ∀ P, borrowIn j n P ≤ 1 := fun P => by unfold borrowIn; split_ifs <;> omega
  set nI := winDig j n
  set c1 := carryIn j Ylo [h1]
  set c2 := carryIn j Ylo [h2]
  set c3 := carryIn j Ylo [h1, h2, e]
  set b0 := borrowIn j n (Ylo + 0)
  set b1 := borrowIn j n (Ylo + h1)
  set b2 := borrowIn j n (Ylo + h2)
  set b3 := borrowIn j n (Ylo + (h1 + h2 + e))
  obtain ⟨x1, hx1, x2, hx2, hne, hst, hph⟩ := lem_wgP_typeII nI (Nat.mod_lt _ (by norm_num))
    c1 c2 c3 b0 b1 b2 b3 (hcb _) (hcb _) (hcb _) (ble _) (ble _) (ble _) (ble _)
  have pm := fun x (hx : x < 256) (hs : List ℕ) => point_model n Q j Ylo Yhi x hs hQ hYlo hx
  have hA1 : ([h1].map (winDig j)).sum = 8 := by simp [hh1]
  have hA2 : ([h2].map (winDig j)).sum = 8 := by simp [hh2]
  have hA3 : ([h1, h2, e].map (winDig j)).sum = 16 := by simp [hh1, hh2, hwe]
  have hA0 : (([] : List ℕ).map (winDig j)).sum = 0 := by simp
  have s0 : ([] : List ℕ).sum = 0 := rfl
  have s1 : [h1].sum = h1 := by simp
  have s2 : [h2].sum = h2 := by simp
  have s3 : [h1, h2, e].sum = h1 + h2 + e := by simp [add_assoc]
  refine ⟨x1, hx1, x2, hx2, hne, ?_, ?_⟩
  · simp only [stII, List.cons.injEq, and_true] at hst
    obtain ⟨e0, e1, e2, e3⟩ := hst
    intro P hP
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
    rcases hP with hP | hP | hP | hP <;> rw [hP]
    · have k1 := (pm x1 hx1 []).2; have k2 := (pm x2 hx2 []).2
      rw [s0, hA0, hc0] at k1 k2; rw [k1, k2]
      exact congrArg (fun z : ℕ × ℕ =>
        (Yhi + ((List.map (fun x => x / (2 ^ j * 256)) _).sum) + z.1, z.2)) e0
    · have k1 := (pm x1 hx1 [h1]).2; have k2 := (pm x2 hx2 [h1]).2
      rw [s1, hA1] at k1 k2; rw [k1, k2]
      exact congrArg (fun z : ℕ × ℕ =>
        (Yhi + ((List.map (fun x => x / (2 ^ j * 256)) _).sum) + z.1, z.2)) e1
    · have k1 := (pm x1 hx1 [h2]).2; have k2 := (pm x2 hx2 [h2]).2
      rw [s2, hA2] at k1 k2; rw [k1, k2]
      exact congrArg (fun z : ℕ × ℕ =>
        (Yhi + ((List.map (fun x => x / (2 ^ j * 256)) _).sum) + z.1, z.2)) e2
    · have k1 := (pm x1 hx1 [h1, h2, e]).2; have k2 := (pm x2 hx2 [h1, h2, e]).2
      rw [s3, hA3] at k1 k2; rw [k1, k2]
      exact congrArg (fun z : ℕ × ℕ =>
        (Yhi + ((List.map (fun x => x / (2 ^ j * 256)) _).sum) + z.1, z.2)) e3
  · have hΦ : ∀ x < 256, winPh n Q j (Ylo + 2 ^ j * (x + 256 * Yhi) + 0) -
          winPh n Q j (Ylo + 2 ^ j * (x + 256 * Yhi) + h1) -
          winPh n Q j (Ylo + 2 ^ j * (x + 256 * Yhi) + h2) +
          winPh n Q j (Ylo + 2 ^ j * (x + 256 * Yhi) + (h1 + h2 + e)) =
          phII nI c1 c2 c3 b0 b1 b2 b3 x := by
      intro x hx
      have k0 := (pm x hx []).1; have k1 := (pm x hx [h1]).1
      have k2 := (pm x hx [h2]).1; have k3 := (pm x hx [h1, h2, e]).1
      rw [s0, hA0, hc0] at k0; rw [s1, hA1] at k1; rw [s2, hA2] at k2; rw [s3, hA3] at k3
      rw [k0, k1, k2, k3]; rfl
    simp only
    rw [hΦ x1 hx1, hΦ x2 hx2]
    exact hph

end D8Exhaustive
end DigitSums

#print axioms DigitSums.D8Exhaustive.lem_wgP_typeI
#print axioms DigitSums.D8Exhaustive.lem_wgP_typeII
#print axioms DigitSums.D8Exhaustive.lem_wgP_free
#print axioms DigitSums.D8Exhaustive.lem_wg15P_typeI
#print axioms DigitSums.D8Exhaustive.lem_wg15P_typeII
#print axioms DigitSums.D8Exhaustive.s8_eq
#print axioms DigitSums.D8Exhaustive.window_point
#print axioms DigitSums.D8Exhaustive.window_borrow
#print axioms DigitSums.D8Exhaustive.point_model
#print axioms DigitSums.D8Exhaustive.lem_wgP_typeII_int
#print axioms DigitSums.D8Exhaustive.lem_wgD_phase
#print axioms DigitSums.D8Exhaustive.lem_wgD
#print axioms DigitSums.D8Exhaustive.lem_wgD_digits
#print axioms DigitSums.D8Exhaustive.lem_wgT_phase
#print axioms DigitSums.D8Exhaustive.lem_wgT
