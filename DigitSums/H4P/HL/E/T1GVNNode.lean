import DigitSums.H4P.HL.E.T1GVNScale
import DigitSums.H4P.HL.E.T1DensNode

/-!
# T1GVN (node): `GVNNode` from the PET descent node

`gvnNode_of_PET : PETNode → T1Core.GVNNode`. All analysis (van der Corput steps with majorant
weights, the forms condition from `R8c.majorantM4`, weight removal, the passage from Peluse's
operator on `ℤ` to `ℤ/N_tℤ`, the identification of the terminal functional with the averaged box
norm, padding and uniformity of constants) is proved. `PETNode` is pure polynomial algebra: the
existence, for each `d ≥ 2`, `1 ≤ k ≤ d`, `j ∈ J_k`, of a van der Corput derivation of the
initial system `S0 d k` (nodes `z^i`, `i ∈ {0} ∪ [k, d]`) ending in a box-shaped system for slot
`j` (TZ18 §4: PET induction + "parallelopipedization").
-/

open Finset Filter MvPolynomial
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8 H4P.HL.E.R9
open H4P.HL.E.R9f.CFZBox H4P.HL.E.T1Dens

namespace H4P.HL.E.T1GVN

/-- **The PET descent node (polynomial algebra only).** For `d ≥ 2` there is `D ≥ 1` such that for
every `1 ≤ k ≤ d` and `j ∈ J_k` the initial system `S0 d k` has a derivation (van der Corput steps
with references of degree `≤ d`) ending in a system `T` whose active nodes are exactly the nodes
in the class of a polynomial `β`, and are the `2^D` vertices `β + ∑_i P_i(h) X_{ω_i ? v_i : u_i}`
at slot `j` (`BoxShape`), with `P_i ≠ 0` of degree between `k - 1` and `d - 1` in the direction
variables. -/
def PETNode : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ D : ℕ, 1 ≤ D ∧ ∀ k : ℕ, 1 ≤ k → k ≤ d → ∀ j ∈ Jk d k,
    ∃ (T : Sys) (β : Pol T.s) (s1 : ℕ) (P : Fin D → MvPolynomial (Fin s1) ℤ),
      ReachD d (S0 d k) T ∧ β.totalDegree ≤ d ∧
      (∀ n ∈ T.nodes, n.act = true ↔ ZFree (n.pos - β)) ∧ BoxShape T β j s1 D P ∧
      ∀ i, P i ≠ 0 ∧ k - 1 ≤ (P i).totalDegree ∧ (P i).totalDegree ≤ d - 1

/-- Lowering the exponent with an a priori bound. -/
theorem unif_exp {A Kb B Q c c1 ε : ℝ} (hQ : 0 ≤ Q) (hc : 0 < c) (hcc : c ≤ c1) (hKb : 0 ≤ Kb)
    (hε : 0 ≤ ε) (h1 : A ≤ Kb * Q ^ c1 + ε) (h2 : A ≤ B) : A ≤ max Kb B * Q ^ c + ε := by
  have hm0 : 0 ≤ max Kb B := le_trans hKb (le_max_left _ _)
  have hq0 : 0 ≤ Q ^ c := Real.rpow_nonneg hQ c
  rcases eq_or_lt_of_le hQ with h0 | hpos
  · subst h0
    rw [Real.zero_rpow (by linarith)] at h1
    nlinarith
  rcases le_or_gt Q 1 with hQ1 | hQ1
  · have : Q ^ c1 ≤ Q ^ c := Real.rpow_le_rpow_of_exponent_ge hpos hQ1 hcc
    have hm : Kb ≤ max Kb B := le_max_left _ _
    nlinarith [Real.rpow_nonneg hQ c1]
  · have hq : 1 ≤ Q ^ c := Real.one_le_rpow hQ1.le hc.le
    have hm : B ≤ max Kb B := le_max_right _ _
    nlinarith

theorem EvP_all_finset {d : ℕ} {η : ℝ} {w : ℝ → ℕ} {ι : Type*} (J : Finset ι)
    {P : ι → ℝ → ℕ → ℕ → ℕ → ℤ → ℤ → Prop} (h : ∀ j ∈ J, EvP d η w (P j)) :
    EvP d η w fun X H b r y u => ∀ j ∈ J, P j X H b r y u := by
  unfold EvP EvU at *
  have := (Filter.eventually_all_finset J).2 h
  filter_upwards [this] with X hX
  intro H b r hv y hy u hu j hj
  exact hX j hj H b r hv y hy u hu

theorem wunit_ev (d : ℕ) (hd : 2 ≤ d) (η : ℝ) (hη : 0 < η) (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (w : ℝ → ℕ) (hW : T1Core.WOK w) :
    EvU d η w fun X H _ _ =>
      (WP w X : ZMod (NtP d w X H)) * (WP w X : ZMod (NtP d w X H))⁻¹ = 1 ∧
        1 ≤ MP κ w X H := by
  refine (sizeFacts_ev κ hκ hκ1 d (by omega) η hη w hW.1 hW.2.1).mono fun X hX H b r hv => ?_
  obtain ⟨-, hN1, -, hHrM, hHr1, -⟩ := hX H b r hv
  set N := Ns d (w X) H
  have hNt8 : 8 * N < NtP d w X H ∧ NtP d w X H ≤ 16 * N := T1Core.eight_lt_ntz N hN1
  have hW1 : 1 ≤ WP w X := _root_.primorial_pos _
  have hM01 : 1 ≤ M0P w X H := by
    rcases Nat.eq_zero_or_pos (M0P w X H) with h | h
    · exfalso
      have h' : 2 * Hp (w X) H = 0 := h
      have : N = primorial (w X) ^ (d - 1) * (2 * Hp (w X) H) ^ d := rfl
      rw [this, h', zero_pow (by omega), mul_zero] at hN1
      omega
    · exact h
  have hWN : WP w X ≤ N := by
    have h1 : WP w X ≤ WP w X ^ (d - 1) := Nat.le_self_pow (by omega) _
    have h2 : 1 ≤ M0P w X H ^ d := Nat.one_le_pow _ _ hM01
    have : N = WP w X ^ (d - 1) * M0P w X H ^ d := rfl
    rw [this]; nlinarith
  refine ⟨?_, ?_⟩
  · have : Fact (NtP d w X H).Prime := ⟨T1Core.ntz_prime N⟩
    apply mul_inv_cancel₀
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    have := hNt8.1
    omega
  · have : (1 : ℝ) ≤ (MP κ w X H : ℝ) := hHr1.trans hHrM
    exact_mod_cast this

/-- **`GVNNode` follows from the PET descent node.** -/
theorem gvnNode_of_PET (hPET : PETNode) : T1Core.GVNNode := by
  classical
  intro χ hχ d hd η hη
  obtain ⟨D, hD1, hP⟩ := hPET d hd
  have : Nonempty Sys := ⟨S0 d 1⟩
  have hP' : ∀ k j : ℕ, (1 ≤ k ∧ k ≤ d ∧ j ∈ Jk d k) →
      ∃ (T : Sys) (β : Pol T.s) (s1 : ℕ) (P : Fin D → MvPolynomial (Fin s1) ℤ),
        ReachD d (S0 d k) T ∧ β.totalDegree ≤ d ∧
        (∀ n ∈ T.nodes, n.act = true ↔ ZFree (n.pos - β)) ∧ BoxShape T β j s1 D P ∧
        ∀ i, P i ≠ 0 ∧ k - 1 ≤ (P i).totalDegree ∧ (P i).totalDegree ≤ d - 1 :=
    fun k j h => hP k h.1 h.2.1 j h.2.2
  choose! Tf βf s1f Pf hR hβ hact hB hPd using hP'
  set pairs : Finset (ℕ × ℕ) := Icc 1 d ×ˢ Icc 0 d
  have hmem : ∀ k j, (1 ≤ k ∧ k ≤ d ∧ j ∈ Jk d k) → (k, j) ∈ pairs := by
    intro k j ⟨h1, h2, h3⟩
    simp only [pairs, mem_product, mem_Icc]
    refine ⟨⟨h1, h2⟩, Nat.zero_le _, ?_⟩
    simp only [Jk, mem_insert, mem_Icc] at h3; omega
  set nf : ℕ → ℕ → ℕ := fun k j => (Tf k j).s / 2
  set s0 : ℕ := pairs.sup fun p => s1f p.1 p.2
  set nmax : ℕ := pairs.sup fun p => nf p.1 p.2
  set Lthr : ℕ := pairs.sup fun p => 2 * (Tf p.1 p.2).nodes.length
  have hs0 : ∀ k j, (1 ≤ k ∧ k ≤ d ∧ j ∈ Jk d k) → s1f k j ≤ s0 := fun k j h =>
    Finset.le_sup (f := fun p : ℕ × ℕ => s1f p.1 p.2) (hmem k j h)
  have hnmax : ∀ k j, (1 ≤ k ∧ k ≤ d ∧ j ∈ Jk d k) → nf k j ≤ nmax := fun k j h =>
    Finset.le_sup (f := fun p : ℕ × ℕ => nf p.1 p.2) (hmem k j h)
  have hLthr : ∀ k j, (1 ≤ k ∧ k ≤ d ∧ j ∈ Jk d k) → 2 * (Tf k j).nodes.length ≤ Lthr :=
    fun k j h => Finset.le_sup (f := fun p : ℕ × ℕ => 2 * (Tf p.1 p.2).nodes.length) (hmem k j h)
  refine ⟨s0, D, Lthr, (d : ℝ), 1 / 2 ^ nmax, hD1, by positivity, ?_⟩
  intro K κ hLK hadm C hC
  have hκ := hadm.pos
  have hκ1 := kappa_le_one hadm
  set term : ℕ × ℕ → ℝ := fun p =>
    16 * Kit C (Tf p.1 p.2).nodes.length ((2 * C) ^ (A1 (Tf p.1 p.2) (βf p.1 p.2)).length)
      (nf p.1 p.2) + 32 * (2 * C) ^ (S0 d p.1).nodes.length
  have hKit : ∀ (L : ℕ) (K0 : ℝ), 0 ≤ K0 → ∀ n, 0 ≤ Kit C L K0 n := by
    intro L K0 hK0 n; cases n with
    | zero => exact hK0
    | succ n => exact Real.sqrt_nonneg _
  have hterm0 : ∀ p, 0 ≤ term p := fun p => by
    have := hKit (Tf p.1 p.2).nodes.length ((2 * C) ^ (A1 (Tf p.1 p.2) (βf p.1 p.2)).length)
      (by positivity) (nf p.1 p.2)
    simp only [term]; positivity
  set Kg : ℝ := ∑ p ∈ pairs, term p
  refine ⟨Kg, fun X => ⌊X⌋₊, sum_nonneg fun p _ => hterm0 p, tendsto_nat_floor_atTop, ?_⟩
  intro w hW _ k hk1 hkd
  have hok : ∀ j ∈ Jk d k, 1 ≤ k ∧ k ≤ d ∧ j ∈ Jk d k := fun j hj => ⟨hk1, hkd, hj⟩
  refine ⟨fun X H b r j => if hj : (1 ≤ k ∧ k ≤ d ∧ j ∈ Jk d k) then
      (fun i => padP (hs0 k j hj) (scaleW (primorial (w X)) (Pf k j i))) else fun _ => 0, ?_, ?_⟩
  · -- the box families are `PolyFamOK`
    set Bc : ℕ := ∑ j ∈ Jk d k, ∑ i, cmax (Pf k j i)
    unfold EvU
    filter_upwards [hW.1.eventually_ge_atTop Bc] with X hX
    intro H b r _ j hj
    rw [dif_pos (hok j hj)]
    have hW1 : 1 ≤ primorial (w X) := _root_.primorial_pos _
    have hWA : (primorial (w X) : ℝ) ≤ Apar κ (w X) := W_le_A hκ hκ1 (w X)
    refine polyFamOK_pad (hs0 k j (hok j hj)) k d _ (by omega) hW1 _ hWA _ (hPd k j (hok j hj))
      fun i => ?_
    have h1 : cmax (Pf k j i) ≤ Bc :=
      (Finset.single_le_sum (f := fun i => cmax (Pf k j i)) (fun _ _ => Nat.zero_le _)
        (mem_univ i)).trans
        (Finset.single_le_sum (f := fun j => ∑ i, cmax (Pf k j i)) (fun _ _ => Nat.zero_le _) hj)
    have h2 : (w X : ℝ) ≤ primorial (w X) := by exact_mod_cast le_primorial_self
    have h3 : (Bc : ℝ) ≤ w X := by exact_mod_cast hX
    have h4 : (cmax (Pf k j i) : ℝ) ≤ Bc := by exact_mod_cast h1
    linarith
  · intro ε hε
    -- the bound for each slot
    have hslot : ∀ j ∈ Jk d k, EvP d η w fun X H b r y u =>
        ∀ g : ℕ → ℤ → ℝ,
          (∀ i ∈ Jk d k, ∀ n : ℤ, |g i n| ≤ C * (mu χ κ (w X) H b r i y u n + 1)) →
          (∀ i ∈ Jk d k, ∀ n : ℤ, n ∉ Icc (1 : ℤ) (Ns d (w X) H) → g i n = 0) →
          |pelG d k (w X) H r g| ≤
            Kg * avg (T1Core.hBox s0 (T1Core.Mbox κ (w X) H)) (fun h =>
              boxPow (T1Core.aOf ((fun X H b r j =>
                if hj : (1 ≤ k ∧ k ≤ d ∧ j ∈ Jk d k) then
                  (fun i => padP (hs0 k j hj) (scaleW (primorial (w X)) (Pf k j i)))
                else fun _ => 0) X H b r j) h) (T1Core.SOf D (T1Core.Mbox κ (w X) H))
                (T1Core.emb (T1Core.ntz (Ns d (w X) H)) (g j))) ^ (1 / 2 ^ nmax : ℝ) + ε := by
      intro j hj
      have hj' := hok j hj
      have hL : (2 * (Tf k j).nodes.length : ℝ) ≤ K.Lmax := by
        have h1 := hLthr k j hj'
        have h2 : Lthr ≤ K.Lmax := hLK.trans K.Lmax_ge.2.2.2.1
        exact_mod_cast h1.trans h2
      obtain ⟨n, hn, hb⟩ := pelG_sysBound χ hχ d hd η hη K κ hadm w hW C hC k hk1 hkd
        (hR k j hj') (βf k j) (hβ k j hj') (hact k j hj') hL
      have hnf : n = nf k j := by simp only [nf]; omega
      refine (((hb ε hε).and (EvP.of_evU (wunit_ev d hd η hη κ hκ hκ1 w hW)))).mono ?_
      rintro X H b r y u ⟨hX, hWu, hM1⟩ g hgb hgs
      obtain ⟨h1, h2⟩ := hX g hgb hgs
      beta_reduce
      rw [dif_pos hj']
      -- the terminal functional is the box average
      have hQ := Qterm_eq_box κ d w (Tf k j) (βf k j) j (s1f k j) D (Pf k j) hD1 (hB k j hj')
        (hact k j hj') X H b r hWu (gT d k (NtP d w X H) g)
      have hgj : gT d k (NtP d w X H) g j = T1Core.emb (T1Core.ntz (Ns d (w X) H)) (g j) := by
        funext z; simp [gT, hj, T1Core.emb, NtP]
      have hbox : avg (T1Core.hBox s0 (T1Core.Mbox κ (w X) H)) (fun h =>
          boxPow (T1Core.aOf (fun i => padP (hs0 k j hj') (scaleW (primorial (w X)) (Pf k j i))) h)
            (T1Core.SOf D (T1Core.Mbox κ (w X) H))
            (T1Core.emb (T1Core.ntz (Ns d (w X) H)) (g j))) =
          Qterm κ d w (Tf k j) (βf k j) X H b r (gT d k (NtP d w X H) g) := by
        rw [hQ, hgj]
        unfold T1Core.hBox
        have hI : (Icc (1 : ℤ) (MP κ w X H)).Nonempty := ⟨1, by simp; exact_mod_cast hM1⟩
        rw [← avg_pad (hs0 k j hj') _ hI]
        refine avg_congr' fun h _ => ?_
        congr 1
        funext i
        unfold T1Core.aOf aW
        rw [eval_padP, eval_scaleW _ (_root_.primorial_pos _)]
        rfl
      rw [hbox]
      have hQ0 := Qterm_nonneg κ d w (Tf k j) (βf k j) X H b r (gT d k (NtP d w X H) g)
      have hcc : (1 / 2 ^ nmax : ℝ) ≤ 1 / 2 ^ n := by
        rw [hnf]
        apply one_div_le_one_div_of_le (by positivity)
        exact pow_le_pow_right₀ (by norm_num) (hnmax k j hj')
      have hK0 : 0 ≤ 16 * Kit C (Tf k j).nodes.length ((2 * C) ^ (A1 (Tf k j) (βf k j)).length) n :=
        by have := hKit (Tf k j).nodes.length ((2 * C) ^ (A1 (Tf k j) (βf k j)).length)
              (by positivity) n
           positivity
      have hu := unif_exp hQ0 (by positivity) hcc hK0 hε.le h1 h2
      have hterm : term (k, j) ≤ Kg :=
        Finset.single_le_sum (f := term) (fun p _ => hterm0 p) (hmem k j hj')
      have hle : max (16 * Kit C (Tf k j).nodes.length
          ((2 * C) ^ (A1 (Tf k j) (βf k j)).length) n) (32 * (2 * C) ^ (S0 d k).nodes.length) ≤
          term (k, j) := by
        have h32 : (0 : ℝ) ≤ 32 * (2 * C) ^ (S0 d k).nodes.length := by positivity
        simp only [term, ← hnf]
        exact max_le (by linarith) (by linarith)
      have hmax := hle.trans hterm
      have hq := Real.rpow_nonneg hQ0 (1 / 2 ^ nmax : ℝ)
      refine hu.trans ?_
      nlinarith
    have hall := EvP_all_finset (Jk d k) hslot
    unfold EvP at hall
    refine hall.mono fun X hX H b r hv y hy u hu j hj g hgb hgs => ?_
    exact hX H b r hv y hy u hu j hj g hgb hgs

/-- **The headline with `GVNNode` replaced by the PET descent node.** -/
theorem mainGRH_of_PET_Prop34 (hHR : H4P.HL.E.Sel.HR_Thm5_7)
    (hSW : H4P.HL.D.Inputs.SiegelWalfisz) (hPel : H4P.HL.D.Inputs.PeluseThm33)
    (hRvM : H4P.HL.D.Case1.Inputs.RvM_LocalCount) (hMV : H4P.HL.D.Inputs.MV07.theorem_12_12)
    (hPET : PETNode) (h34 : T1Core.Prop34Node) :
    (H4P.HL.C2.Stmt.MainGRH ∧ H4P.HL.C2.Stmt.MainGRH_natural ∧ H4P.HL.C2.Stmt.MainGRH_ae ∧
      H4P.HL.C2.Stmt.SmallDegree ∧ H4P.HL.C2.Stmt.SmallDegree_natural) ∧
      H4P.HL.C2.Stmt.MidDegree :=
  T1Dens.mainGRH_of_GVN_Prop34 hHR hSW hPel hRvM hMV (gvnNode_of_PET hPET) h34

end H4P.HL.E.T1GVN

#print axioms H4P.HL.E.T1GVN.gvnNode_of_PET
#print axioms H4P.HL.E.T1GVN.mainGRH_of_PET_Prop34
