import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadColumnPairing
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalConjugationFiniteOperations

/-! For a principal trace that is real after summation, it suffices
to identify just one orientation of the coefficient pairing. -/

set_option autoImplicit false
set_option maxHeartbeats 280000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassPairing

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalConjugation (point point_congr point_mul)
open GaussianRationalConjugationFiniteOperations (point_body_at point_sum)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open SpreadGramError (inner mixed_at)
open SpreadOrthogonalProjector (involution)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem reverse (X Y : PTm 2) (N x y : PTm n) :
    Γ ⊢[PRAAx] point (inner X Y N x y) ≐ inner Y X N y x := by
  refine (point_sum _ _ _).eqTrans (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [hi]
  rw [point_body_at]
  refine (point_congr (mixed_at X Y _ _ _)).eqTrans ((point_mul _ _).eqTrans ?_)
  exact (qmul_congr (involution _) (.eqRefl _)).eqTrans ((qmul_recode_left _ _).eqTrans
    ((qmul_commutative _ _).eqTrans (mixed_at Y X _ _ _).eqSymm))

#print axioms reverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassPairing
