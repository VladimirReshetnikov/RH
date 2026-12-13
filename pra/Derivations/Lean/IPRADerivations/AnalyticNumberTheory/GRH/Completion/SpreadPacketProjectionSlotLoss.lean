import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionSlotEnergy
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionDiscard

/-! The discarded energy of a reflected compression equals the sum over omitted slots of the reflected packet. No estimate on any retained component enters this identity. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd canonical)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalRightMapRank (rightMap)
open SpreadMatrixTrace (assoc chain post)
open SpreadOrthogonalProjector (adjoint)
open SpreadInducedAction (same_self identity_of_same)
open SpreadProjectionPairing (orthogonal)
open SpreadGramError (trace_sum pythagoras lost sub_congr)
open SpreadCodedMatrixAlgebra (matId_identityCells rightMap_canonical)
open SpreadMatrixCompression (energy energy_eq)
open SpreadIsometryPairing (energy_isometry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subtract {x y z : PTm n} (e : Γ ⊢[PRAAx] qadd x y ≐ z)
    (hy : Γ ⊢[PRAAx] canonical y) : Γ ⊢[PRAAx] y ≐ qsub z x := by
  refine Prf.eqTrans ?_ (sub_congr e (.eqRefl _))
  ipra_gauss_eq with [hy]

theorem reflection_energy (P Y M d : PTm n) (o : Γ ⊢[PRAAx] orthogonal P M) :
    Γ ⊢[PRAAx] energy (rightMap (reflection P M) Y M M d) M d ≐ energy Y M d :=
  energy_isometry _ _ _ _ _
    (identity_of_same (chain (post _ M (reflection_star P M o)) (involutive P M o))
      (matId_identityCells M))

theorem slot_loss (P Y D K C d : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] le D K) (o : Γ ⊢[PRAAx] orthogonal P (K*C)) :
    let R := reflection P (K*C)
    let Q := slice R D K C
    let Z := rightMap R Y (K*C) (K*C) d
    Γ ⊢[PRAAx] energy (lost Q Y (D*C) (K*C) d) (K*C) d ≐ tailEnergy Z D K C d := by
  intro R Q Z
  have c := slice_rows P D K C hd h o
  let X := rightMap Q Y (D*C) (K*C) d
  have u := trace_sum _ _ _ d (pythagoras Q X Y _ _ _ c (same_self _ _ _))
  have v := split_energy Z D K C d hd h (rightMap_canonical _ _ _ _ _)
  have r := energy_eq (assoc (Γ := Γ)
    (SpreadRestriction.select scatter (D*C) (K*C) (pairT D K)) R Y (D*C) (K*C) (K*C) d)
  have e := (qadd_congr r (.eqRefl _)).eqTrans (v.eqTrans (reflection_energy _ _ _ _ o))
  exact (subtract u (sum_canonical _ _ _)).eqTrans (subtract e (sum_canonical _ _ _)).eqSymm

#print axioms reflection_energy
#print axioms slot_loss

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection
