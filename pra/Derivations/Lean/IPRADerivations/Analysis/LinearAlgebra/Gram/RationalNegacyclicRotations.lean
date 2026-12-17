import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNegacyclicPeriod
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNegacyclicIsometry
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSharedSubframe
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

/-! # Every signed cyclic shift preserves the phase metric

Use the residue modulo the full period. In its upper half the
matrix changes sign and the Gram matrix stays the same. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Analysis.RationalNegacyclic

open_ipra
open RationalLiftChainExchange (metricGram_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram gram_neg_columns subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h i : PTm n}

private theorem residue_isometry (hh : Γ ⊢[PRAAx] le one h) (hi : Γ ⊢[PRAAx] lt i (h+h)) :
    Γ ⊢[PRAAx] matEq (metricGram (phaseMetric h) (shiftMatrix h i) h h) (phaseMetric h) h h := by
  ipra_rcases lt_or_le i h as low | high with [hh,hi]
  · exact shift_isometry low
  have v := split_high high hi
  ipra_rw [v.andE₁] using [subst_matEq,subst_metricGram,subst_shiftMatrix]
  exact matEq_trans (metricGram_congr_matEq (matEq_refl _ _ _) (shift_wrap _ hh))
    (matEq_trans (gram_neg_columns _ _ _ _) (shift_isometry v.andE₂))

theorem rotation_isometry (i : PTm n) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] matEq (metricGram (phaseMetric h) (shiftMatrix h i) h h) (phaseMetric h) h h := by
  have pos : Γ ⊢[PRAAx] le one (h+h) := by ipra_le! with [hh]
  exact matEq_trans (metricGram_congr_matEq (matEq_refl _ _ _) (shift_reduce i hh))
    (residue_isometry hh (div_mod_at (Common.pos_of_one_le pos)).andE₂)

#print axioms rotation_isometry

end LeanProofs.IPRA.Analysis.RationalNegacyclic
