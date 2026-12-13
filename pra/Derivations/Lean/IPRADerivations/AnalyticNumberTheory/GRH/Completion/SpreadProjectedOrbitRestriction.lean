import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectedOrbitPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectedOrbitCovariance

/-! The arithmetic estimate may run over a larger set of residues. Enumerate the subgroup first, then the other residues. The latter cost no extra term in the identity bound, and need no intertwining hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (qsub subst_qsub)
open GaussianPositiveRealArithmetic (positive subst_positive)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open SpreadMatrixCompression (energy subst_energy)
open SpreadMatrixTrace (same)
open SpreadLevelScale (halfError)
open SpreadRamifiedBudget (accuracy)
open SpreadLinkYoung (deviation_test)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem restrict_remainders (A U : PTm 2) (J L d b t a z : PTm n) :
    Γ ⊢[PRAAx] same (remainders A U (J+L) d b t a z) (remainders A U J d b t a z) J (d*d) := by
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi,hj] using [subst_remainders,GaussianPolynomialDeterminantTerms.subst_cell]
  exact (errors_at A U _ _ _ _ _ _ _ _ (le_trans hi (le_add_right _ _)) hj).eqTrans
    (errors_at A U _ _ _ _ _ _ _ _ hi hj).eqSymm

def region (A U : PTm 2) (J L d b t a z : PTm n) :=
  positive (qsub (naturalPoint (J*d)) (energy (remainders A U (J+L) d b t a z) (J+L) (d*d)))
ipra_subst region

theorem average_of_region (A U : PTm 2) (J L d b t a z : PTm n)
    (cap : Γ ⊢[PRAAx] region A U J L d b t a z) :
    Γ ⊢[PRAAx] average A U J d b t a z :=
  prefix_bound _ _ _ _ _ _ (restrict_remainders A U J L d b t a z) cap

def bessel (S : PTm 3) (index V : PTm 2) (M J L d y b z : PTm n) :=
  region (amplitudes S index) (principal V) J L d (accuracy b*accuracy b)
    (halfError b+halfError b) (packet M d y) (pairT d z)
ipra_subst bessel [accuracy,halfError]

theorem identity_of_bessel (S : PTm 3) (index V : PTm 2) (M J L d y b z : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hj : Γ ⊢[PRAAx] le one J)
    (h : Γ ⊢[PRAAx] subgroup S index V M J d y z)
    (cap : Γ ⊢[PRAAx] bessel S index V M J L d y b z) :
    Γ ⊢[PRAAx] deviation_test S M d y b :=
  identity_of_second S (amplitudes S index) (principal V) M J d y b _ _ hd hj
    (blocks_of_subgroup S index V _ _ _ _ _ h)
    (average_of_region (amplitudes S index) (principal V) J L d _ _ _ _ cap)

#print axioms restrict_remainders
#print axioms average_of_region
#print axioms identity_of_bessel

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit
