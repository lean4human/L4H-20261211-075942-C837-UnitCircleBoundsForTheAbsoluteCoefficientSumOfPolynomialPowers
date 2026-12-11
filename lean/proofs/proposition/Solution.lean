import Target
import Mathlib.Analysis.Polynomial.Fourier
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Polynomial Filter Topology

private lemma coefficient_square_bound (P : Polynomial ℂ) {C : ℝ}
    (h : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖P.eval z‖ ≤ C) :
    ∑ i ∈ P.support, ‖P.coeff i‖ ^ 2 ≤ C ^ 2 := by
  rw [Polynomial.sum_sq_norm_coeff_eq_circleAverage]
  apply Real.circleAverage_mono_on_of_le_circle
  · exact (show Continuous (fun z : ℂ => ‖P.eval z‖ ^ 2) by fun_prop).continuousOn.circleIntegrable
      zero_le_one
  · intro z hz
    exact pow_le_pow_left₀ (norm_nonneg _) (h z (by simpa using hz)) 2

private lemma positive_sup_of_eval (Q : Polynomial ℂ) (hQ : Q ≠ 0)
    {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖Q.eval z‖ ≤ M) : 0 < M := by
  by_contra! hle
  have hzero : M = 0 := le_antisymm hle hM
  have hbound := coefficient_square_bound Q h
  rw [hzero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hbound
  have hmem := Polynomial.natDegree_mem_support_of_nonzero hQ
  have hcoeff : Q.coeff Q.natDegree ≠ 0 := Polynomial.mem_support_iff.mp hmem
  have hsingle := Finset.single_le_sum (f := fun i => ‖Q.coeff i‖ ^ 2)
    (fun i _ => sq_nonneg ‖Q.coeff i‖) hmem
  have hp : 0 < ‖Q.coeff Q.natDegree‖ ^ 2 := pow_pos (norm_pos_iff.mpr hcoeff) _
  linarith

theorem wishpool_solution : wishpool_target_prop := by
  intro Q hQ
  dsimp only
  let d := Q.natDegree
  let S := Metric.sphere (0 : ℂ) 1
  let M := sSup ((fun z : ℂ => ‖Q.eval z‖) '' S)
  let L := fun n : ℕ => ∑ i ∈ Finset.range (d * n + 1), ‖(Q ^ n).coeff i‖
  change 0 < M ∧ (∀ n : ℕ, M ^ n ≤ L n ∧
    L n ≤ Real.sqrt ((d : ℝ) * n + 1) * M ^ n) ∧
    Tendsto (fun n : ℕ => L n ^ (1 / (n : ℝ))) atTop (𝓝 M)
  have hS : S.Nonempty := ⟨1, by simp [S]⟩
  have hcompact : IsCompact ((fun z : ℂ => ‖Q.eval z‖) '' S) :=
    (isCompact_sphere _ _).image (by fun_prop)
  have hmax (z : ℂ) (hz : z ∈ S) : ‖Q.eval z‖ ≤ M :=
    le_csSup hcompact.bddAbove ⟨z, hz, rfl⟩
  obtain ⟨z₀, hz₀, hzval⟩ := hcompact.sSup_mem (hS.image _)
  change ‖Q.eval z₀‖ = M at hzval
  have hM0 : 0 ≤ M := hzval ▸ norm_nonneg _
  have hM : 0 < M := positive_sup_of_eval Q hQ hM0 hmax
  have hb (n : ℕ) : M ^ n ≤ L n ∧ L n ≤ Real.sqrt ((d : ℝ) * n + 1) * M ^ n := by
    let P := Q ^ n
    have hdeg : P.natDegree < d * n + 1 := by
      apply Nat.lt_succ_of_le
      simp [P, d, mul_comm]
    have hz (z : ℂ) (h : z ∈ S) : ‖z‖ = 1 := by
      simpa [S, Metric.mem_sphere, dist_eq_norm] using h
    have hlower : M ^ n ≤ L n := by
      calc
        _ = ‖P.eval z₀‖ := by simp [P, hzval, norm_pow]
        _ ≤ L n := by
          rw [Polynomial.eval_eq_sum_range' hdeg]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
            simp [P, norm_pow, hz z₀ hz₀])
    have hsq := coefficient_square_bound P (C := M ^ n)
      (fun z hz => by simpa [P, norm_pow] using pow_le_pow_left₀ (norm_nonneg _) (hmax z hz) n)
    have hsum : ∑ i ∈ Finset.range (d * n + 1), ‖P.coeff i‖ ^ 2 =
        ∑ i ∈ P.support, ‖P.coeff i‖ ^ 2 := by
      symm
      apply Finset.sum_subset
      · intro i hi
        exact Finset.mem_range.mpr ((Polynomial.le_natDegree_of_mem_supp i hi).trans_lt hdeg)
      · intro i _ hi
        simp [Polynomial.notMem_support_iff.mp hi]
    have hcs : (L n) ^ 2 ≤ ((d : ℝ) * n + 1) * (M ^ n) ^ 2 := by
      calc
        _ ≤ ((d : ℝ) * n + 1) * ∑ i ∈ Finset.range (d * n + 1), ‖P.coeff i‖ ^ 2 := by
          simpa [L, P] using
            (sq_sum_le_card_mul_sum_sq (s := Finset.range (d * n + 1)) (f := fun i => ‖P.coeff i‖))
        _ ≤ _ := by rw [hsum]; gcongr
    have hsqrt : (Real.sqrt ((d : ℝ) * n + 1) * M ^ n) ^ 2 =
        ((d : ℝ) * n + 1) * (M ^ n) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact ⟨hlower, le_of_sq_le_sq (hcs.trans_eq hsqrt.symm) (by positivity)⟩
  refine ⟨hM, hb, ?_⟩
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hfirst : Tendsto (fun n : ℕ => ((d : ℝ) + 1) ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    have hc : Tendsto (fun t : ℝ => ((d : ℝ) + 1) ^ t) (𝓝 0) (𝓝 1) :=
      (Real.continuous_const_rpow (by positivity : (d : ℝ) + 1 ≠ 0)).tendsto' 0 1
        (Real.rpow_zero _)
    exact hc.comp hinv
  have hsecond : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 1) :=
    tendsto_rpow_div.comp hnat
  have hupper : Tendsto (fun n : ℕ => ((d : ℝ) + 1) ^ (1 / (n : ℝ)) *
      (n : ℝ) ^ (1 / (n : ℝ)) * M) atTop (𝓝 M) := by
    simpa using (hfirst.mul hsecond).mul_const M
  have hroot (n : ℕ) (hn : 0 < (n : ℝ)) : (M ^ n) ^ (1 / (n : ℝ)) = M := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM0, mul_one_div_cancel hn.ne', Real.rpow_one]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    exact hroot n hnR ▸ Real.rpow_le_rpow (pow_nonneg hM0 n) (hb n).1 (by positivity)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hs : Real.sqrt ((d : ℝ) * n + 1) ≤ ((d : ℝ) + 1) * n := by
      have hnonneg : (0 : ℝ) ≤ (d : ℝ) * n := by positivity
      have hbase : (1 : ℝ) ≤ (d : ℝ) * n + 1 := by linarith
      calc
        _ ≤ (d : ℝ) * n + 1 := Real.sqrt_le_self_iff.mpr (Or.inr hbase)
        _ ≤ _ := by nlinarith
    calc
      _ ≤ ((((d : ℝ) + 1) * n) * M ^ n) ^ (1 / (n : ℝ)) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => norm_nonneg _) ((hb n).2.trans
          (mul_le_mul_of_nonneg_right hs (pow_nonneg hM0 _))) (by positivity)
      _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) hnR.le, hroot n hnR]
