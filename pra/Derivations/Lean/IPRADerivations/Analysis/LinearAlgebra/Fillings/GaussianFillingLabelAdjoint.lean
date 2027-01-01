import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingLabelPairing
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingAdjoint
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianPullbackAdjoint

/-! # Adjoint of the simultaneous label substitution

For each group, the substitution is left multiplication by its matrix.
Transferring this matrix to the first argument of the Frobenius pairing
gives the adjoint on all independent label coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianMultinomial (pairsBody)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalFiniteSum (sum)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadMatrixTrace (same row subst_same chain flip pre post assoc reverse_product star trace_eq)
open SpreadNeighborPullAdjoint (absorb)
open SpreadOrthogonalProjector (adjoint)
open SpreadProjectionPairing (pairing)
open TerminalFillingProductAction (dimension subst_dimension)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E M p : PTm n}

theorem groupEvaluations_update (A w : PTm n) (hp : Γ ⊢[PRAAx] lt p M) :
    let m := dimension (entry E p)
    Γ ⊢[PRAAx] same (entry (groupEvaluations E (updateLabels E A w M) M) p)
      (rightMap (entry A p) (entry (groupEvaluations E w M) p) m m m) m m := by
  dsimp only [same,row]
  ipra_enter [hi,hj] with [hp] using [subst_groupEvaluations,subst_updateLabels,subst_rightMap,
    subst_entry,subst_dimension,subst_cell]
  exact ipra_chain [groupEvaluations_cell _ hp hi hj,updateLabels_at _ _ hp hi hj,
    ← right_map_cell _ _ _ _ _ _ _ hi hj]

private theorem group_update_adjoint (E A X Y : PTm n) (hp : Γ ⊢[PRAAx] lt p M) :
    let m := dimension (entry E p)
    let U := entry (groupEvaluations E X M) p
    let V := entry (groupEvaluations E Y M) p
    let U' := entry (groupEvaluations E (updateLabels E (adjoints E A M) X M) M) p
    let V' := entry (groupEvaluations E (updateLabels E A Y M) M) p
    Γ ⊢[PRAAx] pairing U V' m m ≐ pairing U' V m m := by
  intro m U V U' V'
  have x := groupEvaluations_update (E := E) (adjoints E A M) X hp
  ipra_rw [adjoints_at E A hp] at x using [subst_same,subst_rightMap]
  have y := groupEvaluations_update (E := E) A Y hp
  refine trace_eq ?_
  exact ipra_chain chain with flip [pre (adjoint U m m) m y,
    ← assoc (adjoint U m m) (entry A p) V m m m m,
    ← post V m (absorb (adjoint U m m) (entry A p) m m m),
    ← post V m (reverse_product (adjoint (entry A p) m m) U m m m),
    ← post V m (star x)]

theorem updateLabels_adjoint (E A X Y M : PTm n) :
    Γ ⊢[PRAAx] sum pairsBody (coordinateCount E M) (pairT X (updateLabels E A Y M)) ≐
      sum pairsBody (coordinateCount E M) (pairT (updateLabels E (adjoints E A M) X M) Y) := by
  refine (label_pairing _ _ _ _).eqSymm.eqTrans (Prf.eqTrans ?_ (label_pairing _ _ _ _))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hp] using [subst_groupEvaluations,subst_updateLabels,subst_adjoints]
  exact ipra_chain [groupPairingBody_at _ _ _ _,group_update_adjoint _ _ _ _ hp,
    ← groupPairingBody_at _ _ _ _]

#print axioms groupEvaluations_update
#print axioms updateLabels_adjoint

end LeanProofs.IPRA.Analysis.GaussianFillingAction
