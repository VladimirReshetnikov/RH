import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselResidual

/-! The squared Frobenius norm is invariant under adjoint.
Twice conjugating an arbitrary coded entry recodes it. This
disappears in the scalar product, even for noncanonical inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 230000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left)
open GaussianRationalConjugation (point_congr)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadMatrixCompression renaming energy → massSq
open SpreadMatrixTrace (cyclic same trace_eq)
open SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint involution)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem double_product (A B M N K : PTm n) :
    Γ ⊢[PRAAx] same (rightMap (adjoint (adjoint A M N) N M) B M N K)
      (rightMap A B M N K) M K := by
  unfold same
  ipra_enter [hi] using [subst_rightMap,subst_adjoint]
  unfold SpreadMatrixTrace.row
  ipra_enter [hj] with [hi] using [subst_rightMap,subst_adjoint]
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans
    (Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ht] with [hi] using [subst_scalarData,subst_adjoint]
  let X := Syn.shift (Syn.shift (Syn.shift A))
  have e := (adjoint_at (adjoint X _ _) _ _ _ _ ht hi).eqTrans
    ((point_congr (adjoint_at _ _ _ _ _ hi ht)).eqTrans (involution _))
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr e (.eqRefl _)).eqTrans
    ((qmul_recode_left _ _).eqTrans (scalar_body_at _ _ _ _ _).eqSymm))

theorem adjoint_energy (A M N : PTm n) :
    Γ ⊢[PRAAx] massSq (adjoint A M N) N M ≐ massSq A M N :=
  (trace_eq (double_product A (adjoint A M N) M N M)).eqTrans (cyclic A _ M N)

#print axioms double_product
#print axioms adjoint_energy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
