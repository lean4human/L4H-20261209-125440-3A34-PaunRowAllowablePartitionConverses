-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.LinearAlgebra.Matrix.PaunPartitionConverseRefutation

open D5.S3.LinearAlgebra.Matrix

/-- The target's recursive product agrees with the upstream product of the same factors. -/
theorem PaunPartitionConverses.product_eq_upstream :
    ∀ {t : ℕ} (d : Fin (t + 1) → ℕ) (M : PaunPartitionConverses.Factors d),
      PaunPartitionConverses.product d M = PaunFixedEndpointConverseRefutation.product d M
  | 0, _, _ => rfl
  | t + 1, d, M => by
      rw [PaunPartitionConverses.product, PaunFixedEndpointConverseRefutation.product,
        PaunPartitionConverses.product_eq_upstream]

/-- Two row-stochastic factors refute the fixed-endpoint converse of Remark 1.22. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  rintro ⟨-, h⟩
  apply PaunFixedEndpointConverseRefutation.result
  intro t ht d hd M hM hpos
  refine h t ht d hd M hM (fun i j => ?_)
  rw [PaunPartitionConverses.product_eq_upstream]
  exact hpos i j
