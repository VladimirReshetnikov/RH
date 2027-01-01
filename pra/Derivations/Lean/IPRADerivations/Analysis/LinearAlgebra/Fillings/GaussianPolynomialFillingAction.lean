import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianPolynomialMinorProduct
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingMatrix

/-! # Polynomial matrices acting on increasing fillings

Use the same row and column selections before and after evaluation.
The degree bound is independent of the two fillings. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.GaussianPolynomialFilling

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.SequenceComposition (subst_length)
open GaussianFillingAction (operator subst_operator operator_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialMatrixColumn
  (integralTable integralRow evaluatedTable subst_evaluatedTable evaluated_lookup)
open GaussianRationalFiberVandermonde (table subst_table)
open GaussianRationalMonicReduction (evaluate_congr)
open SourceCoefficientReductionIntegralCoefficients (subst_prefixIntegral)
open SpreadMatrixTrace (same row)
open TerminalFillingProductAction
  (fillingValid subst_fillingValid retainedFillingCount subst_retainedFillingCount)
open TerminalFillingDiagramRows (decodedFilling subst_decodedFilling decoded_valid)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D Y A d L z i j : PTm n}

private def body : PTm 3 :=
  let x := fstT (var 2)
  let y := sndT (var 2)
  let D := fstT x
  let d := sndT x
  minorProduct D (fstT y) (decodedFilling D d (var 0)) (decodedFilling D d (var 1)) d (sndT y)

def action (D Y d L : PTm n) :=
  let m := retainedFillingCount D d
  table body m m (pairT (pairT D d) (pairT Y L))

ipra_subst action [subst_table,subst_retainedFillingCount]

theorem action_at (Y L : PTm n) (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (hj : Γ ⊢[PRAAx] lt j (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] cell (action D Y d L) i j ≐
      minorProduct D Y (decodedFilling D d i) (decodedFilling D d j) d L := by
  ipra_table hi hj [body,subst_minorProduct,subst_decodedFilling]

theorem action_integral (hd : Γ ⊢[PRAAx] fillingValid D d) (h : Γ ⊢[PRAAx] integralInputs D Y d L) :
    let m := retainedFillingCount D d
    Γ ⊢[PRAAx] integralTable (action D Y d L) m m (bound D d L) := by
  dsimp only [integralTable,integralRow]
  ipra_enter [hi,hj] with [hd,h] using [subst_integralInputs,subst_fillingValid,subst_length,
    subst_prefixIntegral,subst_cell,subst_action,subst_bound,subst_retainedFillingCount]
  ipra_rw [action_at _ _ hi hj] using [subst_length,subst_prefixIntegral]
  exact .andI (product_length _ _ _ _ _ _)
    (product_integral h (decoded_valid _ _ _ hd) (decoded_valid _ _ _ hd))

theorem action_value (hd : Γ ⊢[PRAAx] fillingValid D d) (h : Γ ⊢[PRAAx] integralInputs D Y d L)
    (e : Γ ⊢[PRAAx] inputValues D Y A d z) :
    let m := retainedFillingCount D d
    Γ ⊢[PRAAx] same (evaluatedTable (action D Y d L) m m z) (operator D A d) m m := by
  dsimp only [same,row]
  ipra_enter [hi,hj] with [hd,h,e] using [subst_integralInputs,subst_inputValues,subst_fillingValid,
    subst_cell,subst_evaluatedTable,subst_action,subst_operator,subst_retainedFillingCount]
  exact ipra_chain [evaluated_lookup _ _ hi hj,evaluate_congr (action_at _ _ hi hj) (.eqRefl _),
    product_value h e (decoded_valid _ _ _ hd) (decoded_valid _ _ _ hd),← operator_at _ _ _ hi hj]

#print axioms subst_action
#print axioms action_at
#print axioms action_integral
#print axioms action_value

end LeanProofs.IPRA.Analysis.GaussianPolynomialFilling
