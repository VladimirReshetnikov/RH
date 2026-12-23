import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicActionDot
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRowsIntegerCompanion
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianIntegerCell
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianIntegralResidue

/-! # Residue readings for a monic action with integer input rows

The action weights follow the stored row order. The first column of the
action reads those same coefficients in ascending order of degree. -/

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.RationalMonicAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open CyclotomicRowsIntegerCompanion (integerRows integer_row_at)
open CyclotomicRowsIntegerScalars (integer_entry_at)
open GaussianIntegerCell (integral_of_isIntCell isIntCell_embed)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialMultiplicationMatrix (slot subst_slot slot_range slot_complement)
open RationalGaussianEmbedding (embed subst_embed)
open SpreadNeighborIntegralResidue (holds subst_holds)
open SpreadNeighborScalar (residue subst_residue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowResidue : PTm 2 :=
  residue (embed (cell (sndT (var 1)) (var 0) zero)) (fstT (var 1))

def rowCoefficient : PTm 2 :=
  let p := sndT (var 1)
  inst2 rowResidue (slot (fstT p) (var 0)) (pairT (fstT (var 1)) (sndT p))

theorem row_residue_at (q G b : PTm n) :
    Γ ⊢[PRAAx] inst2 rowResidue b (pairT q G) ≐ residue (embed (cell G b zero)) q := by
  ipra_eval [rowResidue,subst_residue,subst_embed,subst_cell]

theorem row_coefficient_at (q m G i : PTm n) :
    Γ ⊢[PRAAx] inst2 rowCoefficient i (pairT q (pairT m G)) ≐
      inst2 rowResidue (slot m i) (pairT q G) := by
  ipra_rw [row_residue_at]
  ipra_eval! [rowCoefficient,subst_inst2,subst_slot,subst_pairT]

theorem row_holds (q G m b : PTm n)
    (hG : Γ ⊢[PRAAx] integerRows G m zero) (hb : Γ ⊢[PRAAx] lt b m) :
    Γ ⊢[PRAAx] holds (embed (cell G b zero)) q (inst2 rowResidue b (pairT q G)) := by
  have h := integer_entry_at _ _ zero (integer_row_at G m zero b hG hb) (le_refl one)
  exact .andI (integral_of_isIntCell (isIntCell_embed h))
    (congrAp2 remF (row_residue_at q G b).eqSymm (.eqRefl _))

theorem weight_holds (q G m b : PTm n)
    (hG : Γ ⊢[PRAAx] integerRows G m zero) (hb : Γ ⊢[PRAAx] lt b m) :
    Γ ⊢[PRAAx] holds (cell (actionWeights G m) b zero) q (inst2 rowResidue b (pairT q G)) := by
  ipra_rw [action_weights_at _ _ _ hb] using [subst_holds]
  exact row_holds q G m b hG hb

theorem first_holds (q Z G m i : PTm n)
    (hG : Γ ⊢[PRAAx] integerRows G m zero) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] holds (cell (action Z G m) i zero) q (inst2 rowCoefficient i (pairT q (pairT m G))) := by
  ipra_rw [action_first _ _ _ _ hi,row_coefficient_at] using [subst_holds]
  exact row_holds q G m _ hG (slot_range _ _ hi)

theorem weight_reversed (q G m b : PTm n) (hb : Γ ⊢[PRAAx] lt b m) :
    Γ ⊢[PRAAx] inst2 rowResidue b (pairT q G) ≐
      inst2 rowCoefficient (slot m b) (pairT q (pairT m G)) :=
  (congrInst2 rowResidue (slot_complement m b hb).eqSymm (.eqRefl _)).eqTrans
    (row_coefficient_at q m G (slot m b)).eqSymm

#print axioms row_residue_at
#print axioms row_coefficient_at
#print axioms row_holds
#print axioms weight_holds
#print axioms first_holds
#print axioms weight_reversed

end LeanProofs.IPRA.Analysis.RationalMonicAction
