import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSampleExchange
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSampleRaw

/-! Eliminate the quotient from the two moment denominators.
One is the number of ordered pairs of isometric sample ranks.
The other counts all isometries between those pairs. -/

set_option autoImplicit false
set_option maxHeartbeats 145000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis.WeightedCauchySchwarz (inst2_mul)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open SpreadMassFibers (count)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p l : PTm n}
variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
include hp

theorem isometry_column (hl : Γ ⊢[PRAAx] lt l (sampleSize s e)) :
    Γ ⊢[PRAAx] inst2 (pB rawIso) l (pairT (sampleSize s e) (data s e p)) ≐
      inst2 (orderTable*sizes) (classIndex s e p l) (data s e p) := by
  rw [inst2_mul orderTable sizes]
  refine (pB_at _ _ _ _).eqTrans (Prf.eqTrans ?_
    (congrMul (.eqRefl _) (sizes_at s e p (classIndex s e p l)).eqSymm))
  unfold frequency count
  apply sum_scale_bounded
  ipra_enter [hk] with [hp,hl] using [subst_sampleSize,subst_data,subst_classIndex,subst_inst2,subst_prime]
  exact (isometry_cell _ _ hp (Common.le_of_lt_succ hk) (Common.le_of_lt_succ hl)).eqTrans
    (congrMul (.eqRefl _) (fiber_cell _ _ _ _ _).eqSymm)

theorem collision_column (hl : Γ ⊢[PRAAx] lt l (sampleSize s e)) :
    Γ ⊢[PRAAx] inst2 (pB rawHit) l (pairT (sampleSize s e) (data s e p)) ≐
      inst2 (one*sizes) (classIndex s e p l) (data s e p) := by
  rw [inst2_mul one sizes,show ∀ i x : PTm n, inst2 (one : PTm 2) i x = one by simp [inst2]]
  refine (pB_at _ _ _ _).eqTrans (Prf.eqTrans ?_
    ((one_mul _).eqTrans (sizes_at s e p (classIndex s e p l))).eqSymm)
  unfold frequency count
  apply sum_congr_bounded
  ipra_enter [hk] with [hp,hl] using [subst_sampleSize,subst_data,subst_classIndex,subst_prime]
  exact (collision_cell _ _ hp (Common.le_of_lt_succ hk) (Common.le_of_lt_succ hl)).eqTrans
    (fiber_cell _ _ _ _ _).eqSymm

theorem isometry_sum :
    Γ ⊢[PRAAx] pairSum rawIso s e p ≐ squareTotal orderTable s e p := by
  unfold pairSum
  refine (fubini _ _ _ _).eqTrans (Prf.eqTrans ?_ (square_exchange _ _ _ _).eqSymm)
  apply sum_congr_bounded
  ipra_enter [hl] with [hp] using [subst_sampleSize,subst_classCount,subst_data,subst_prime]
  exact (isometry_column _ _ hp hl).eqTrans (moment_col orderTable _ _ hp hl).eqSymm

theorem collision_sum :
    Γ ⊢[PRAAx] pairSum rawHit s e p ≐ squareTotal one s e p := by
  unfold pairSum
  refine (fubini _ _ _ _).eqTrans (Prf.eqTrans ?_ (square_exchange _ _ _ _).eqSymm)
  apply sum_congr_bounded
  ipra_enter [hl] with [hp] using [subst_sampleSize,subst_classCount,subst_data,subst_prime]
  exact (collision_column _ _ hp hl).eqTrans (moment_col one _ _ hp hl).eqSymm

theorem sample_mass :
    Γ ⊢[PRAAx] le (sampleSize s e * sampleSize s e * common s e p)
      (mass s e p * pairSum rawIso s e p) :=
  le_congr (.eqRefl _) (congrMul (.eqRefl _) (isometry_sum s e hp).eqSymm) (frequency_mass s e hp)

theorem sample_count :
    Γ ⊢[PRAAx] le (sampleSize s e * sampleSize s e)
      (classCount s e p * pairSum rawHit s e p) :=
  le_congr (.eqRefl _) (congrMul (.eqRefl _) (collision_sum s e hp).eqSymm) (frequency_count s e hp)

#print axioms isometry_column
#print axioms collision_column
#print axioms isometry_sum
#print axioms collision_sum
#print axioms sample_mass
#print axioms sample_count

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
