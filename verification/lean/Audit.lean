import ComplexInterval
import RowMax
import SparseRank
import WeightedRank
import LocalDiscriminant
import FiniteTails

-- Display the six audited bounds and the assumptions of every public theorem.
#print Progression.Covers
#print Progression.legalTriples
#check Progression.complex_interval_bound
#check Progression.row_max_bound
#check Progression.sparse_rank_bound
#check Progression.weighted_rank_bound
#check Progression.local_discriminant_bound
#check Progression.finite_row_tail

#print axioms Progression.primeCoordinate_mul
#print axioms Progression.primeCoordinate_prime
#print axioms Progression.cube_bound
#print axioms Progression.complex_interval_bound
#print axioms Progression.row_max_bound
#print axioms Progression.Rows.score_zero
#print axioms Progression.Rows.param_nonneg
#print axioms Progression.Rows.drop_nonneg
#print axioms Progression.Rows.loss_one
#print axioms Progression.Rows.score_mono
#print axioms Progression.Rows.balance
#print axioms Progression.Rows.cutoff_le_score
#print axioms Progression.Rows.pick_row
#print axioms Progression.sparse_rank_bound
#print axioms Progression.weighted_rank_bound
#print axioms Progression.local_discriminant_bound
#print axioms Progression.finite_row_tail
