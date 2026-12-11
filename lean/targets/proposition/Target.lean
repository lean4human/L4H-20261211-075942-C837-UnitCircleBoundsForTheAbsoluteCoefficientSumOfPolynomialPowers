import Mathlib

open Polynomial Filter Topology

def wishpool_target_prop : Prop :=
  ∀ Q : Polynomial ℂ, Q ≠ 0 →
    let d : ℕ := Q.natDegree
    -- Source: $M=\max_{|z|=1}|Q(z)|$ (the maximum exists by compactness, so it equals the supremum)
    let M : ℝ := sSup ((fun z : ℂ => ‖Q.eval z‖) '' Metric.sphere (0 : ℂ) 1)
    -- Source: $L_n=\sum_{k=0}^{dn}|[x^k]Q(x)^n|$
    let L : ℕ → ℝ := fun n => ∑ k ∈ Finset.range (d * n + 1), ‖(Q ^ n).coeff k‖
    0 < M ∧
    (∀ n : ℕ, M ^ n ≤ L n ∧ L n ≤ Real.sqrt ((d : ℝ) * n + 1) * M ^ n) ∧
    Tendsto (fun n : ℕ => L n ^ (1 / (n : ℝ))) atTop (𝓝 M)
