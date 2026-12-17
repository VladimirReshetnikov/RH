import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProductKernel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDifferenceCongr
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLeadingPairing
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceRetainedWeight
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTailOrthogonality

/-! # A kernel of the leading product minor kills the initial pairings

Restrict both column lists twice, first dropping the last summand
and then cutting at a whole number of trace blocks. Only the leading
weight acts on the retained entries. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis

open_ipra
open PairedDiscriminants (pairing_congr)
open RationalBlockMatrices (blockDiagMat subst_blockDiagMat)
open RationalBlockTriangular (zeroMat matNeg subst_matNeg)
open RationalBorderMetric (cross)
open RationalBorderedColumns (leading_pairing minorBlock first_columns)
open RationalMatrixAlgebra
open RationalMetricPairing (pairing subst_pairing)
open RationalStarAlgebraTraceForm (blockMetric)
open private matEq_subMat_zero_id from IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalDefect

variable {n : ℕ} {Γ : List (Fm PTm n)} {G F B A D M W d j k h s t T V m : PTm n}

namespace RationalBorderedColumns

theorem prefix_pairing
    (split : Γ ⊢[PRAAx] matEq W (blockDiagMat A D j k) (j+k) (j+k))
    (eq : Γ ⊢[PRAAx] matEq (pairing G F B d (j+k))
      (matNeg (matMul W M (j+k) (j+k) (j+k)) (j+k) (j+k)) (j+k) (j+k)) :
    Γ ⊢[PRAAx] matEq (pairing G F B d j) (matNeg (matMul A (leading M j k) j j j) j j) j j := by
  have cols (X : PTm n) := matEq_trans (first_columns (Γ := Γ) X d j k) (matEq_subMat_zero_id X d j)
  exact matEq_trans (matEq_symm (pairing_congr (matEq_refl G d d) (cols F) (cols B)))
    (leading_pairing split eq)

#print axioms prefix_pairing

end RationalBorderedColumns

namespace RationalMetricGraph.Coordinates

open RationalBorderedColumns (prefix_pairing weighted_perp)

theorem minor_perp (hh : Γ ⊢[PRAAx] le one h)
    (width : Γ ⊢[PRAAx] j+k ≐ s*h) (cols : Γ ⊢[PRAAx] j ≐ t*h)
    (eq : let w := s*h+h
          Γ ⊢[PRAAx] matEq (pairing G F B d w)
            (matNeg (matMul (pairingWeight T s h) M w w w) w w) w w)
    (ker : Γ ⊢[PRAAx] matEq (matMul (minorBlock M j k h) V j j m) (zeroMat j m) j m) :
    Γ ⊢[PRAAx] matEq (cross G F (matMul B V d j m) d j m) (zeroMat j m) j m := by
  dsimp only [pairingWeight] at eq
  ipra_rw [← width] at eq using [subst_matEq,subst_pairing,subst_matNeg,subst_matMul,subst_blockDiagMat]
  have pair := prefix_pairing (matEq_refl _ _ _) eq
  exact weighted_perp (prefix_pairing (trace_weight_split T hh width cols) pair) ker

#print axioms minor_perp

end RationalMetricGraph.Coordinates
end LeanProofs.IPRA.Analysis
