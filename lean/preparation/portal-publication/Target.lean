import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Order.Partition.Finpartition

open Finset Matrix
open scoped BigOperators

/-- Partitions into nonempty disjoint blocks covering the entire index set. -/
abbrev PaunPartitionConverses.Partition (m : ℕ) := Finpartition (univ : Finset (Fin m))

/-- The row endpoint of Theorem 1.21. -/
noncomputable def PaunPartitionConverses.oneBlock {m : ℕ} (hm : 0 < m) :
    PaunPartitionConverses.Partition m :=
  Finpartition.indiscrete (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩).ne_empty

/-- Definition 1.2 on the paper's domain of nonnegative matrices. -/
def PaunPartitionConverses.RowAllowable {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ M i j) ∧ ∀ i, ∃ j, 0 < M i j

/-- Definition 1.18, with sum-positivity over the chosen row and column blocks. -/
def PaunPartitionConverses.BracketedPositive {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (rows : PaunPartitionConverses.Partition m)
    (cols : PaunPartitionConverses.Partition n) : Prop :=
  ∀ V ∈ cols.parts, ∃ U ∈ rows.parts, ∀ i ∈ U, 0 < ∑ j ∈ V, M i j

/-- Adjacent dimensions give the row and column sizes of each factor. -/
abbrev PaunPartitionConverses.Factors {t : ℕ} (d : Fin (t + 1) → ℕ) :=
  (i : Fin t) → Matrix (Fin (d i.castSucc)) (Fin (d i.succ)) ℝ

/-- The factors multiply in their given order, with the identity for the empty chain. -/
noncomputable def PaunPartitionConverses.product : {t : ℕ} → (d : Fin (t + 1) → ℕ) → PaunPartitionConverses.Factors d →
    Matrix (Fin (d 0)) (Fin (d (Fin.last t))) ℝ
  | 0, d, _ => by
      change Matrix (Fin (d 0)) (Fin (d 0)) ℝ
      exact 1
  | t + 1, d, M =>
      M 0 * PaunPartitionConverses.product (fun i => d i.succ) (fun i => M i.succ)

/-- The partitions at the two ends must equal the prescribed endpoints. -/
def PaunPartitionConverses.HasPartitionChain {t : ℕ} {d : Fin (t + 1) → ℕ}
    (M : PaunPartitionConverses.Factors d) (first : PaunPartitionConverses.Partition (d 0))
    (last : PaunPartitionConverses.Partition (d (Fin.last t))) : Prop :=
  ∃ Δ : (i : Fin (t + 1)) → PaunPartitionConverses.Partition (d i),
    Δ 0 = first ∧ Δ (Fin.last t) = last ∧
      ∀ i : Fin t, PaunPartitionConverses.BracketedPositive (M i) (Δ i.castSucc) (Δ i.succ)

/-- The proposed row-allowable necessity of the factor conditions in Theorem 1.20. -/
def PaunPartitionConverses.GeneralConverse : Prop :=
  ∀ (t : ℕ), 2 ≤ t → ∀ (d : Fin (t + 1) → ℕ), (∀ i, 0 < d i) →
    ∀ (M : PaunPartitionConverses.Factors d) (first : PaunPartitionConverses.Partition (d 0))
      (last : PaunPartitionConverses.Partition (d (Fin.last t))),
      (∀ i, PaunPartitionConverses.RowAllowable (M i)) →
      PaunPartitionConverses.BracketedPositive (PaunPartitionConverses.product d M) first last →
      PaunPartitionConverses.HasPartitionChain M first last

/-- The proposed row-allowable necessity of the factor conditions in Theorem 1.21. -/
def PaunPartitionConverses.FixedEndpointConverse : Prop :=
  ∀ (t : ℕ), 2 ≤ t → ∀ (d : Fin (t + 1) → ℕ) (hd : ∀ i, 0 < d i)
    (M : PaunPartitionConverses.Factors d),
    (∀ i, PaunPartitionConverses.RowAllowable (M i)) →
    (∀ i j, 0 < PaunPartitionConverses.product d M i j) →
    PaunPartitionConverses.HasPartitionChain M (PaunPartitionConverses.oneBlock (hd 0)) ⊥

/-- The two proposed converses of Remark 1.22 in arXiv:2611.41266v1. -/
def wishpool_target_prop : Prop :=
  PaunPartitionConverses.GeneralConverse ∧ PaunPartitionConverses.FixedEndpointConverse
