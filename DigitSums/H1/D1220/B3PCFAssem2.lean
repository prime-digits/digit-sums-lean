import DigitSums.H1.D1220.B3PCFAssem

/-!
# D1220 / (b3): PCF-7a, `pcf_approx` (see B3PCFAssem)
-/

namespace D1220.B3

open SpecB1B5
open scoped BigOperators Classical
open Finset

theorem pcf_approx (b n l N Dth : ℕ) (hb : 2 ≤ b) (f : TwCyl) (hr : 1 ≤ f.r0) (hrz : f.rz < b ^ l)
    (hN : 1 ≤ N) (h2N : 2 * N ≤ b ^ l) (hDN : Dth ≤ N) (δ : ℝ) (hδ : 0 < δ)
    (hpres : ∀ i ∈ f.pres, l ≤ i ∧ i < n - l)
    (hruns : ∀ x ∈ f.runs, l ≤ x.1 ∧ x.1 < x.2.1 ∧ x.2.1 ≤ n - l) :
    ∃ (L : List (ℕ × List (ℂ × ℝ))) (fs : List (Prof2 × ℕ)),
      L.length ≤ f.pres.card + 3 * f.runs.length ∧
      fs.length ≤ f.pres.card + 2 * f.runs.length ∧
      (∀ p ∈ fs, l ≤ p.2 ∧ p.2 ≤ n - l) ∧
      (∀ q ∈ L, l ≤ q.1 ∧ q.1 ≤ n - l) ∧
      (∀ q ∈ L, ∀ p ∈ q.2, ∃ c : ℤ, |(c : ℝ)| ≤ f.r0 * N ∧
        p.2 = (c : ℝ) / ((f.r0 : ℝ) * (b : ℝ) ^ q.1)) ∧
      massT (prodList (L.map Prod.snd)) ≤
        ((f.r0 : ℝ) * (3 + 2 * Real.log N)) ^ (f.pres.card + 2 * f.runs.length) ∧
      ∀ m : ℕ, ‖f.eval b n l m -
          (((prodList (L.map Prod.snd)).map fun p => p.1 * expCell b n l f p.2 m).sum)‖ ≤
        if m / b ^ (n - l) = f.top ∧ m % b ^ l = f.rz then
          (fs.map fun p => if f.r0 * b ^ (p.2 - l) ≤ Dth then 0 else
            (if FarJ b f.r0 p.2 δ m then 2 * Real.pi * δ + 2 / (N * δ) else 2)).sum
        else 0 := by
  have hb0 : 0 < b := by omega
  obtain ⟨fs, hjs, hlen, hsaw, hdig, heval⟩ := eval_struct2 b n l hb0 f hr hpres hruns
  set M1 : ℝ := (f.r0 : ℝ) * (3 + 2 * Real.log N) with hM1
  set ε : ℝ := 2 * Real.pi * δ + 2 / (N * δ) with hε
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hNR
  have hr1 : (1 : ℝ) ≤ f.r0 := by exact_mod_cast hr
  have hM1one : 1 ≤ M1 := by rw [hM1]; nlinarith
  have H : ∀ p ∈ fs, ∃ Θ : List (ℂ × ℝ),
      (∀ m : ℕ, m % b ^ l = f.rz → ‖evalT Θ m‖ ≤ 1) ∧ massT Θ ≤ M1 ∧
      (∀ q ∈ Θ, ∃ c : ℤ, |(c : ℝ)| ≤ f.r0 * N ∧ q.2 = (c : ℝ) / ((f.r0 : ℝ) * (b : ℝ) ^ p.2)) ∧
      (∀ m : ℕ, m % b ^ l = f.rz →
        ‖facFn2 b f.r0 p.1 ((m : ℝ) / ((f.r0 : ℝ) * (b : ℝ) ^ p.2)) - evalT Θ m‖ ≤
          if f.r0 * b ^ (p.2 - l) ≤ Dth then 0 else (if FarJ b f.r0 p.2 δ m then ε else 2)) := by
    intro p hp
    have hp' := hjs p hp
    have hs := hsaw p hp
    have hd := hdig p hp
    by_cases hD : f.r0 * b ^ (p.2 - l) ≤ Dth
    · obtain ⟨Θ, he, hm, hf⟩ := fac_exact b f.r0 l f.rz p.2 hb hr hrz hp'.1 p.1 hs hd
      have hpos : 0 < f.r0 * b ^ (p.2 - l) := Nat.mul_pos hr (pow_pos hb0 _)
      refine ⟨Θ, ?_, ?_, ?_, ?_⟩
      · intro m hm'
        rw [he m hm']; exact facFn2_norm_le _ _ _ _
      · refine hm.trans ?_
        have hlog : Real.log ((f.r0 * b ^ (p.2 - l) : ℕ) : ℝ) ≤ Real.log N :=
          Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hD.trans hDN)
        rw [hM1]; nlinarith
      · intro q hq
        obtain ⟨c, hc, hq2⟩ := hf q hq
        refine ⟨(c : ℤ), ?_, by rw [hq2]; push_cast; rfl⟩
        have hcN : (c : ℝ) ≤ N := by exact_mod_cast (by omega : c ≤ N)
        push_cast
        rw [abs_of_nonneg (Nat.cast_nonneg c)]
        nlinarith
      · intro m hm'
        rw [if_pos hD, he m hm', sub_self, norm_zero]
    · have h2' : 2 * N ≤ b ^ p.2 := h2N.trans (Nat.pow_le_pow_right hb0 hp'.1)
      obtain ⟨Θ, h1, h2, h3, h4⟩ := fej_factor b f.r0 p.2 N hb hr hN h2' p.1 hs
        (fun c hc => by have := hd c hc; omega)
      refine ⟨Θ, fun m _ => h1 m, h2, h3, ?_⟩
      intro m hm'
      rw [if_neg hD]
      split_ifs with hf
      · exact h4 δ hδ m hf
      · calc _ ≤ ‖facFn2 b f.r0 p.1 ((m : ℝ) / ((f.r0 : ℝ) * (b : ℝ) ^ p.2))‖ + ‖evalT Θ m‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (facFn2_norm_le _ _ _ _) (h1 m)
          _ = 2 := by norm_num
  choose! Θof hΘ using H
  have hL : ((f.runs.map fun x => (x.1, phaseList b f.r0 x)) ++ fs.map (fun p => (p.2, Θof p))).map Prod.snd =
      f.runs.map (phaseList b f.r0) ++ fs.map Θof := by
    simp only [List.map_append, List.map_map]; rfl
  refine ⟨(f.runs.map fun x => (x.1, phaseList b f.r0 x)) ++ fs.map (fun p => (p.2, Θof p)), fs, ?_, hlen, hjs, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_map]; omega
  · intro q hq
    rcases List.mem_append.mp hq with h | h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      have := hruns x hx
      simp only; omega
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      exact hjs p hp
  · intro q hq p hp
    rcases List.mem_append.mp hq with h | h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      simp only [phaseList, List.mem_singleton] at hp
      subst hp
      refine ⟨((x.2.2 % (f.r0 : ℤ) : ℤ)), ?_, rfl⟩
      have h0 : (0 : ℤ) ≤ x.2.2 % (f.r0 : ℤ) := Int.emod_nonneg _ (by exact_mod_cast (by omega : f.r0 ≠ 0))
      have h1 : x.2.2 % (f.r0 : ℤ) < f.r0 := Int.emod_lt_of_pos _ (by exact_mod_cast hr)
      have h0' : (0 : ℝ) ≤ ((x.2.2 % (f.r0 : ℤ) : ℤ) : ℝ) := by exact_mod_cast h0
      have h1' : ((x.2.2 % (f.r0 : ℤ) : ℤ) : ℝ) < f.r0 := by exact_mod_cast h1
      rw [abs_of_nonneg h0']
      nlinarith
    · obtain ⟨p', hp', rfl⟩ := List.mem_map.mp h
      exact (hΘ p' hp').2.2.1 p hp
  · rw [hL, massT_prodList, List.map_append, List.prod_append]
    have e1 : ((f.runs.map (phaseList b f.r0)).map massT).prod = 1 := by
      rw [List.map_map]
      have : ∀ x ∈ f.runs, (massT ∘ phaseList b f.r0) x = 1 := by
        intro x _; simp [massT, phaseList]
      rw [List.map_congr_left this]; simp
    have e2 : ((fs.map Θof).map massT).prod ≤ M1 ^ fs.length := by
      rw [List.map_map]
      exact list_prod_le_pow fs (massT ∘ Θof) M1
        (fun p hp => by
          show 0 ≤ massT (Θof p)
          unfold massT; exact List.sum_nonneg (by
            intro x hx; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact norm_nonneg _))
        (fun p hp => (hΘ p hp).2.1)
    rw [e1, one_mul]
    exact e2.trans (pow_le_pow_right₀ hM1one hlen)
  · intro m
    by_cases hcell : m / b ^ (n - l) = f.top ∧ m % b ^ l = f.rz
    · rw [if_pos hcell]
      have hsum : (((prodList (((f.runs.map fun x => (x.1, phaseList b f.r0 x)) ++
          fs.map (fun p => (p.2, Θof p))).map Prod.snd)).map fun p => p.1 * expCell b n l f p.2 m).sum) =
          evalT (prodList (f.runs.map (phaseList b f.r0) ++ fs.map Θof)) (m : ℝ) := by
        rw [← hL]
        unfold evalT
        congr 1
        refine List.map_congr_left fun p _ => ?_
        simp only [expCell, if_pos hcell, ePhase_eq_ep]
      rw [hsum, evalT_prodList, List.map_append, List.prod_append, phase_prod b f.r0 m f.runs,
        heval m hcell.1 hcell.2, ← mul_sub, norm_mul, norm_ep, one_mul, List.map_map]
      refine (prod_telescope fs (fun p => facFn2 b f.r0 p.1 ((m : ℝ) / ((f.r0 : ℝ) * (b : ℝ) ^ p.2)))
        (fun p => evalT (Θof p) (m : ℝ)) (fun p hp => ⟨facFn2_norm_le _ _ _ _, (hΘ p hp).1 m hcell.2⟩)).trans ?_
      exact List.sum_le_sum (fun p hp => (hΘ p hp).2.2.2 m hcell.2)
    · rw [if_neg hcell]
      have h0 : f.eval b n l m = 0 := by
        unfold TwCyl.eval
        rw [if_neg (fun h => hcell ⟨h.1, h.2.1⟩)]
      have h1 : (((prodList (((f.runs.map fun x => (x.1, phaseList b f.r0 x)) ++
          fs.map (fun p => (p.2, Θof p))).map Prod.snd)).map fun p => p.1 * expCell b n l f p.2 m).sum) = 0 := by
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
        simp [expCell, hcell]
      rw [h0, h1]; simp

end D1220.B3
