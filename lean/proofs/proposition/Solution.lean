-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.LinearAlgebra.Matrix.PaunPartitionConverseRefutation

open D5.S3.LinearAlgebra.Matrix

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  change ¬ (PaunPartitionConverseRefutation.claim ∧ PaunFixedEndpointConverseRefutation.claim)
  exact fun h => PaunFixedEndpointConverseRefutation.result h.2
