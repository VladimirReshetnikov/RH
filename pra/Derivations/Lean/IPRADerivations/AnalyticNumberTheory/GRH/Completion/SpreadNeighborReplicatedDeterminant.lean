import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTailTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborBasisVolume

/-! Compute the determinant of the direct sum of r trace forms
from the determinant of a single summand. This extends to any
basis obtained by a certified sequence of unitriangular changes. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRepeatedTrace

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open SourceCoefficientReductionSignedScalar (signed subst_signed signed_congr_parts signed_one)
open SpreadNeighborBasisVolume (chain matrix subst_chain subst_matrix preserves)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadMatrixTrace (same subst_same)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X C D N m k e : PTm n}

theorem prefixes (hm : Γ ⊢[PRAAx] le one m)
    (hc : Γ ⊢[PRAAx] scalarDet C m ≐ signed D zero) (h : Γ ⊢[PRAAx] le (m*k) N) :
    Γ ⊢[PRAAx] scalarDet (tiles C m N) (m*k) ≐ signed (pw D k) zero := by
  ipra_induct_upto k (trivial) using [subst_tiles,subst_scalarDet,subst_signed]
  · ipra_rw [mul_zero,pw_zero] using [subst_scalarDet,subst_signed]
    exact (SpreadNeighborTriangularBasis.empty _).eqTrans signed_one.eqSymm
  · ipra_step [ih,hj] with [hm,hc,h] using [subst_scalarDet,subst_tiles,subst_signed]
    have a := le_trans (mul_le_mul_left _ hj) h
    have b := prefix_block (Syn.shift C) hm a
    refine (SpreadNeighborBlockDeterminant.direct_sum (mul_le_mul_left _ (le_succ_self _)) b).eqTrans ?_
    exact (qmul_congr ih ((tiles_tail _ hm a).eqTrans hc)).eqTrans
      ((SpreadNeighborDeterminantScaling.natural_mul _ _).eqTrans
        (signed_congr_parts (pw_succ _ _).eqSymm (.eqRefl _)))

def presented (X C e m k N : PTm n) :=
  (N ≐ m*k) ⋏ chain e N ⋏ same X (pull (tiles C m N) (matrix e) N) N N

ipra_subst presented [subst_chain,subst_same,subst_pull,subst_tiles,subst_matrix]

theorem determinant (hm : Γ ⊢[PRAAx] le one m)
    (hc : Γ ⊢[PRAAx] scalarDet C m ≐ signed D zero) (h : Γ ⊢[PRAAx] presented X C e m k N) :
    Γ ⊢[PRAAx] scalarDet X N ≐ signed (pw D k) zero := by
  ipra_obtain ⟨size,u,s⟩ := h
  exact (SpreadNeighborDeterminantPull.congr s).eqTrans ((preserves _ u).eqTrans
    ((SpreadNeighborBlockDeterminant.at_size _ size).eqTrans
      (prefixes hm hc (le_congr size (.eqRefl _) (le_refl _)))))

#print axioms determinant

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRepeatedTrace
