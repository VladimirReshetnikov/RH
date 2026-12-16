import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowSampling

/-! # Row reversal commutes with right multiplication -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalRowSpanGaussianEmbedding (combination_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def reverseBody : PTm 2 :=
  entry (fstT (var 1)) (monus (sndT (var 1)) (var 0))

def reverseRows (A t : PTm n) := sequence reverseBody (succ t) (pairT A t)

ipra_subst reverseRows

theorem reverse_row (A t i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ t)) :
    Γ ⊢[PRAAx] entry (reverseRows A t) i ≐ entry A (monus t i) := by
  refine (sequence_decode _ hi).eqTrans ?_
  ipra_eval [reverseBody,subst_entry,PTm.subst_monus]

theorem reverseRows_at (A t i j : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ t))
    (_hj : Γ ⊢[PRAAx] lt j (succ t)) :
    Γ ⊢[PRAAx] cell (reverseRows A t) i j ≐ cell A (monus t i) j :=
  entry_congr (reverse_row A t i hi) (.eqRefl j)

theorem reverse_mul (A B t : PTm n) :
    let h := succ t
    Γ ⊢[PRAAx] matEq (matMul (reverseRows A t) B h h h)
      (reverseRows (matMul A B h h h) t) h h := by
  dsimp only
  unfold matEq matEqRow
  ipra_enter [hi,hj] using [subst_rationalEq,subst_cell,subst_matMul,subst_reverseRows]
  apply rationalEq_of_eq
  refine (matMul_cell _ _ _ _ _ _ _ hi hj).eqTrans ?_
  refine Prf.eqTrans (combination_congr (.eqRefl _) (.eqRefl _) (reverse_row _ _ _ hi) (.eqRefl _)) ?_
  exact ((reverseRows_at _ _ _ _ hi hj).eqTrans
    (matMul_cell _ _ _ _ _ _ _ (Order.lt_succ_of_le (Order.monus_le_of_le_add (by ipra_le!))) hj)).eqSymm

#print axioms reverseRows_at
#print axioms reverse_mul

end LeanProofs.IPRA.Analysis.RationalMetricGraph
