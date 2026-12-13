import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionSeed
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCoisometryComposition

/-! An orthogonal packet projector gives a rational reflection I − 2P. The reflection is self-adjoint and preserves the entire row metric without any square-root operation. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalMetric (qsub)
open GaussianRationalHorner (canonical)
open SpreadMatrixTrace (same chain pre row)
open SpreadOrthogonalProjector (adjoint)
open SpreadProjectionPairing (orthogonal)
open SpreadInducedAction (coisometry identity_of_same)
open SpreadGramError (sub_congr)
open SpreadCodedMatrixAlgebra (matId matSub subst_matSub subst_matId matSub_at matSub_congr
  canonical_at canonical_of_self_adjoint matId_canonical matId_identityCells matSub_canonical
  self_adjoint_sub adjoint_id rightMap_sub_left rightMap_sub_right rightMap_id_left rightMap_id_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reflection (P M : PTm n) := matSub (matSub (matId M) P M M) P M M
ipra_subst reflection

def negative (P M : PTm n) := matSub (matSub P P M M) P M M
ipra_subst negative

theorem reflection_star (P M : PTm n) (h : Γ ⊢[PRAAx] orthogonal P M) :
    Γ ⊢[PRAAx] same (adjoint (reflection P M) M M) (reflection P M) M M :=
  self_adjoint_sub (self_adjoint_sub (adjoint_id M) h.andE₁) h.andE₁

theorem reflection_negative (P M : PTm n) (h : Γ ⊢[PRAAx] orthogonal P M) :
    Γ ⊢[PRAAx] same (rightMap (reflection P M) P M M M) (negative P M) M M :=
  chain (rightMap_sub_left _ _ _ _ _ _) (matSub_congr
    (chain (rightMap_sub_left _ _ _ _ _ _) (matSub_congr
      (rightMap_id_left P M M (canonical_of_self_adjoint h.andE₁)) h.andE₂)) h.andE₂)

private theorem twice (x p : PTm n) (hx : Γ ⊢[PRAAx] canonical x) :
    Γ ⊢[PRAAx] qsub (qsub (qsub (qsub x p) p) (qsub (qsub p p) p)) (qsub (qsub p p) p) ≐ x := by
  ipra_gauss_eq with [hx]

private theorem reduce (P M : PTm n) :
    Γ ⊢[PRAAx] same (matSub (matSub (reflection P M) (negative P M) M M)
      (negative P M) M M) (matId M) M M := by
  unfold same row
  ipra_enter [hi,hj] using [subst_matSub,subst_reflection,subst_negative,subst_matId]
  refine (matSub_at _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_ (twice _ (GaussianPolynomialDeterminantTerms.cell (Syn.shift (Syn.shift P)) (var 1) (var 0))
    (canonical_at (matId_canonical _) hi hj)))
  refine sub_congr ((matSub_at _ _ _ _ _ _ hi hj).eqTrans (sub_congr ?_ ?_)) ?_
  all_goals
    exact (matSub_at _ _ _ _ _ _ hi hj).eqTrans
      (sub_congr (matSub_at _ _ _ _ _ _ hi hj) (.eqRefl _))

theorem involutive (P M : PTm n) (h : Γ ⊢[PRAAx] orthogonal P M) :
    Γ ⊢[PRAAx] same (rightMap (reflection P M) (reflection P M) M M M) (matId M) M M := by
  have r := reflection_negative P M h
  have u := rightMap_id_right (reflection P M) M M (canonical_of_self_adjoint (reflection_star P M h))
  exact chain (rightMap_sub_right _ _ _ _ _ _) (chain
    (matSub_congr (chain (rightMap_sub_right _ _ _ _ _ _) (matSub_congr u r)) r) (reduce P M))

theorem reflection_rows (P M : PTm n) (h : Γ ⊢[PRAAx] orthogonal P M) :
    Γ ⊢[PRAAx] coisometry (reflection P M) M M :=
  identity_of_same (chain (pre _ M (reflection_star P M h)) (involutive P M h)) (matId_identityCells M)

#print axioms reflection_star
#print axioms reflection_negative
#print axioms involutive
#print axioms reflection_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection
