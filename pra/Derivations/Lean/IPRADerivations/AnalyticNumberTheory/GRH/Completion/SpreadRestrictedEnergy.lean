import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRepeatedEnergy

/-! The projection acts on the group index of the error table.
Restrict to J orthonormal rows on which the result has the same
squared norm. Only the original error budget is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRepeatedEnergy

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalMetric (qsub)
open GaussianPositiveRealArithmetic (positive positive_congr positive_add)
open SpreadInducedAction (coisometry projection)
open SpreadGramError (projection_saving orthogonal_columns sub_congr)
open SpreadMatrixCompression (energy expansion)
open SpreadProjectionPairing (pairing orthogonal left)
open SpreadMatrixTrace (trace_eq same)
open SpreadOrthogonalProjector (gram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem restrict_rows (R Z A J M N : PTm n) (hr : Γ ⊢[PRAAx] coisometry R J M)
    (rows : Γ ⊢[PRAAx] same Z (rightMap R A J M N) J N) :
    Γ ⊢[PRAAx] positive (qsub (energy A M N) (energy Z J N)) := by
  let P := gram R J M
  let B := rightMap P A M M N
  have hp := projection R J M hr
  have e : Γ ⊢[PRAAx] energy B M N ≐ pairing B A M N :=
    trace_eq (orthogonal_columns P A M N hp)
  have f : Γ ⊢[PRAAx] energy Z J N ≐ pairing A B M N := trace_eq (expansion _ _ _ _ _ _ rows)
  exact positive_congr (sub_congr (.eqRefl _) (e.eqTrans ((left P A A M N hp).eqTrans f.eqSymm)))
    (projection_saving P A M N hp)

private theorem chain (x y z : PTm n) (h : Γ ⊢[PRAAx] positive (qsub x y))
    (e : Γ ⊢[PRAAx] positive (qsub y z)) :
    Γ ⊢[PRAAx] positive (qsub x z) := by
  refine positive_congr ?_ (positive_add _ _ h e)
  ipra_gauss_eq

theorem contracted (P R F Z G J N d x : PTm n)
    (hj : Γ ⊢[PRAAx] le one J)
    (hp : Γ ⊢[PRAAx] orthogonal P G)
    (hr : Γ ⊢[PRAAx] coisometry R J G)
    (link : Γ ⊢[PRAAx] same Z (rightMap R (rightMap P F G G N) J G N) J N)
    (reps : Γ ⊢[PRAAx] copies Z J N x)
    (budget : Γ ⊢[PRAAx] positive (qsub (naturalPoint (J*d)) (energy F G N))) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint d) x) :=
  cancel Z J N x d hj reps (chain _ _ _ budget (chain _ _ _ (projection_saving P F G N hp)
    (restrict_rows _ _ _ _ _ _ hr link)))

#print axioms restrict_rows
#print axioms contracted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRepeatedEnergy
