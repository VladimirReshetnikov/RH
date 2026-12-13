import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectedOrbitMoment

/-! Use an undilated second moment as in the unfolding calculation. The residual table is in source units and may include the reciprocal covolume. Only its entrywise identification after multiplication by the squared packet height is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianPositiveRealArithmetic (positive positive_congr positive_multiply)
open SpreadGramError (sub_congr)
open SpreadMatrixCompression (energy)
open SpreadRamifiedBudget (accuracy)
open SpreadLinkYoung (deviation_test)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unscaled (E J L d b : PTm n) :=
  positive (qsub (naturalPoint (J*d))
    (qmul (naturalPoint (sixth b*sixth b)) (energy E (J+L) (d*d))))

private theorem pay (k t u x : PTm n)
    (h : Γ ⊢[PRAAx] positive (qsub (naturalPoint u) (qmul (naturalPoint t) x))) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint (k*u))
      (qmul (naturalPoint t) (qmul (naturalPoint k) x))) := by
  refine positive_congr (sub_congr (natural_point_mul k u) (.eqRefl _)) ?_
  refine positive_congr ?_ (positive_multiply _ _ (GaussianPositiveRealArithmetic.positive_natural k) h)
  ipra_gauss_eq

theorem moment_of_unscaled (A U : PTm 2) (E J L d b a z : PTm n)
    (e : Γ ⊢[PRAAx] dilation (remainders A U (J+L) d (accuracy b*accuracy b) one a z)
      E (J+L) (d*d) (accuracy b*accuracy b))
    (h : Γ ⊢[PRAAx] unscaled E J L d b) :
    Γ ⊢[PRAAx] moment A U J L d b a z := by
  have f := dilation_energy _ _ _ _ _ e
  refine positive_congr (sub_congr (.eqRefl _) (qmul_congr (.eqRefl _) f.eqSymm)) ?_
  exact pay _ _ _ _ h

theorem arithmetic_of_unscaled (S : PTm 3) (index V : PTm 2) (M J L d y b z E : PTm n)
    (e : Γ ⊢[PRAAx] dilation
      (remainders (amplitudes S index) (principal V) (J+L) d (accuracy b*accuracy b)
        one (packet M d y) (pairT d z)) E (J+L) (d*d) (accuracy b*accuracy b))
    (h : Γ ⊢[PRAAx] unscaled E J L d b) :
    Γ ⊢[PRAAx] arithmetic S index V M J L d y b z :=
  moment_of_unscaled _ _ _ _ _ _ _ _ _ e h

#print axioms moment_of_unscaled
#print axioms arithmetic_of_unscaled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit
