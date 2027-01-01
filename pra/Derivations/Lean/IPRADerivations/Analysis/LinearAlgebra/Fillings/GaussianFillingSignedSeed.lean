import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchAdjoint
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingRestriction
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSeed
import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadTranslatedUnitary
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianSignedGramLift

/-! # Recognizing the signed image of a filling seed

The pairing against a second seed is the product of the selected minors.
If the operator preserves lengths and this product is a sign, that single
pairing determines the entire output column. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMetric (qnegative)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalSyntheticDivision (qone)
open GaussianRightMapCode (right_map_congr)
open GaussianScalarColumnSelection (cell_congr)
open SpreadCodedMatrixAlgebra (matScale same_refl rightMap_canonical)
open SpreadMatrixTrace (same right_map_code)
open SpreadOrthogonalProjector (adjoint)
open SpreadTranslatedUnitary (moved_gram)
open TerminalFillingDiagramGrid (markedRowsValid marked_rows_at)
open TerminalFillingDiagramRows (diagramRowValid subst_diagramRowValid increasingFilling)
open TerminalFillingProductAction (fillingValid retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D U d P Q s : PTm n}

theorem singleton_marked (hp : Γ ⊢[PRAAx] diagramRowValid D P d) :
    Γ ⊢[PRAAx] markedRowsValid D (sequence (var 1) one P) d one := by
  unfold markedRowsValid
  ipra_enter [hj] with [hp] using [subst_sequence,subst_diagramRowValid,subst_entry]
  have read : _ ⊢[PRAAx] entry (sequence (var 1) one (Syn.shift P)) (var 0) ≐ Syn.shift P :=
    sequence_decode (var 1) hj
  ipra_rw [read] using [subst_diagramRowValid]
  exact hp

theorem seedAt_pair (U : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hp : Γ ⊢[PRAAx] diagramRowValid D P d) (hq : Γ ⊢[PRAAx] diagramRowValid D Q d) :
    let m := retainedFillingCount D d
    let V := rightMap (operator D U d) (seedAt D d Q) m m one
    Γ ⊢[PRAAx] cell (rightMap (adjoint (seedAt D d P) m one) V one m one) zero zero ≐
      value D U P Q d := by
  let X := sequence (var 1) one P
  let Y := sequence (var 1) one Q
  have hz : Γ ⊢[PRAAx] lt zero one := le_refl one
  have p : Γ ⊢[PRAAx] entry X zero ≐ P := sequence_decode (var 1) hz
  have q : Γ ⊢[PRAAx] entry Y zero ≐ Q := sequence_decode (var 1) hz
  have a := marked_rows_at _ _ _ _ _ (singleton_marked hp) hz
  have b := marked_rows_at _ _ _ _ _ (singleton_marked hq) hz
  have e := operator_restriction U hd (singleton_marked hq)
  refine ipra_chain [cell_congr (right_map_congr _ _ _ (.eqRefl _) e) (.eqRefl _) (.eqRefl _),
    ← matrix_cross_gram_at D (identityInputs D d) U d X Y hd hz hz a b,
    matrix_at _ _ _ _ _ hz hz,value_equal (adjoint_identityInputs_composition D U d) a b,?_]
  dsimp only [X,Y] at p q
  ipra_rw [p,q] using [subst_value]

theorem signed_seed (hd : Γ ⊢[PRAAx] fillingValid D d) (u : Γ ⊢[PRAAx] unitaryInputs D U d)
    (hp : Γ ⊢[PRAAx] diagramRowValid D P d) (ip : Γ ⊢[PRAAx] increasingFilling D P d)
    (hq : Γ ⊢[PRAAx] diagramRowValid D Q d) (iq : Γ ⊢[PRAAx] increasingFilling D Q d)
    (v : Γ ⊢[PRAAx] value D U P Q d ≐ s) (sign : Γ ⊢[PRAAx] (s ≐ qone) ⋎ (s ≐ qnegative qone)) :
    let m := retainedFillingCount D d
    Γ ⊢[PRAAx] same (rightMap (operator D U d) (seedAt D d Q) m m one)
      (matScale s (seedAt D d P) m one) m one := by
  intro m
  have preserved := moved_gram (operator D U d) _ (seedAt D d Q) m one
    (operator_unitary_cells hd u) (same_refl _ _ _)
  exact GaussianSignedGramLift.of_sign (seedAt_gram hd hp ip)
    ((right_map_code preserved).eqTrans (seedAt_gram hd hq iq)) (rightMap_canonical _ _ _ _ _)
    ((seedAt_pair U hd hp hq).eqTrans v) sign

#print axioms singleton_marked
#print axioms seedAt_pair
#print axioms signed_seed

end LeanProofs.IPRA.Analysis.GaussianFillingAction
