import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectionEnergy
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectionResidual

/-! Projecting a table cannot increase its energy. The saving
is the exact squared norm of the discarded part. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (canonical qadd)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr)
open GaussianRationalRightMapRank (rightMap)
open GaussianPositiveRealArithmetic (positive positive_congr)
open GaussianRationalFiniteSum (sum_canonical)
open SpreadMatrixTrace (trace_eq)
open SpreadMatrixCompression (energy)
open SpreadProjectionPairing (orthogonal pairing left difference gap gap_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sub_congr {x y z w : PTm n}
    (a : Γ ⊢[PRAAx] x ≐ y) (b : Γ ⊢[PRAAx] z ≐ w) :
    Γ ⊢[PRAAx] qsub x z ≐ qsub y w :=
  qsub_congr a b

private theorem subtract_part (x y z : PTm n)
    (e : Γ ⊢[PRAAx] qadd x y ≐ z) (h : Γ ⊢[PRAAx] canonical y) :
    Γ ⊢[PRAAx] y ≐ qsub z x := by
  refine Prf.eqTrans ?_ (sub_congr e (.eqRefl _))
  ipra_gauss_eq with [h]

theorem removed_energy (P Y M d : PTm n) (hp : Γ ⊢[PRAAx] orthogonal P M) :
    Γ ⊢[PRAAx] energy (removed P Y M d) M d ≐
      qsub (energy Y M d) (energy (rightMap P Y M M d) M d) :=
  subtract_part _ _ _ (energy_split P Y M d hp) (sum_canonical _ _ _)

theorem projection_saving (P Y M d : PTm n) (hp : Γ ⊢[PRAAx] orthogonal P M) :
    Γ ⊢[PRAAx] positive (qsub (energy Y M d) (energy (rightMap P Y M M d) M d)) := by
  let A := rightMap P Y M M d
  have e : Γ ⊢[PRAAx] pairing A A M d ≐ pairing A Y M d :=
    trace_eq (orthogonal_columns _ _ _ _ hp)
  have f : Γ ⊢[PRAAx] pairing A A M d ≐ pairing Y A M d :=
    e.eqTrans (left P Y Y M d hp)
  refine positive_congr (Prf.eqTrans ?_ (gap_cancel (pairing Y Y M d) (pairing A A M d)))
    (difference Y A M d)
  unfold gap
  exact qsub_congr (.eqRefl _) (qadd_congr f.eqSymm e.eqSymm)

#print axioms removed_energy
#print axioms projection_saving

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError
