import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixProduct
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicResidueRepack
import IPRADerivations.Core.BinderTactics

/-! A left matrix action depends only on the exact compared columns,
which can be at different live addresses and different ambient widths. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithColumnAction

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthCarryCoefficientSum (dotData subst_dotData dotBody dot_body_at carryDotSum)
open HeckeColengthMonicResidueRepack (product_vector_congr_residues)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect residue_matrix_product_rect_at)
open TerminalJetResidueProducts (equalResidues subst_equalResidues)

set_option autoImplicit false
set_option maxHeartbeats 760000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The two literal columns agree at every residue coordinate of
every live row. The columns use separate addresses. -/
def smithColumnAgreement (Q d A B n j t : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift n) ⟶
    equalResidues (Syn.shift Q) (Syn.shift d)
      (cell (Syn.shift A) (var 0) (Syn.shift j)) (cell (Syn.shift B) (var 0) (Syn.shift t)))
ipra_subst smithColumnAgreement [subst_equalResidues, subst_cell, subst_lt, Syn.subst_shift, Syn.shift_subst]

theorem smith_column_agreement_at (Q d A B n j t i : PTm k)
    (agree : Γ ⊢[PRAAx] smithColumnAgreement Q d A B n j t)
    (hi : Γ ⊢[PRAAx] lt i n) :
    Γ ⊢[PRAAx] equalResidues Q d (cell A i j) (cell B i t) := by
  ipra_elim agree at i with [hi] using [smithColumnAgreement]

/-- Multiplication by the same original row coefficients preserves
column agreement, including when the right operands have different widths. -/
theorem smith_column_action_at (P C L A B n a b i j t l : PTm k)
    (hQ : Γ ⊢[PRAAx] le one (modulus P)) (hi : Γ ⊢[PRAAx] lt i n)
    (hj : Γ ⊢[PRAAx] lt j a) (ht : Γ ⊢[PRAAx] lt t b) (hl : Γ ⊢[PRAAx] lt l (width P))
    (agree : Γ ⊢[PRAAx] smithColumnAgreement (modulus P) (width P) A B n j t) :
    Γ ⊢[PRAAx] entry (cell (residueMatrixProductRect P C L A n a) i j) l ≐
      entry (cell (residueMatrixProductRect P C L B n b) i t) l := by
  refine (residue_matrix_product_rect_at P C L A n a i j l hi hj hl).eqTrans
    (Prf.eqTrans ?_ (residue_matrix_product_rect_at P C L B n b i t l hi ht hl).eqSymm)
  refine rem_sum_congr dotBody dotBody (dotData P C L A i j l) (dotData P C L B i t l) n
    (Common.pos_of_one_le hQ) ?_
  ipra_enter [hs] with [hQ, agree] using [modulus, width]
  exact congrAp2 remF ((dot_body_at _ _ _ _ _ _ (var 0) _).eqTrans
    ((entry_congr (product_vector_congr_residues _ _ _ _ _ _ _ hQ (.allI (.impI (.eqRefl _)))
      (smith_column_agreement_at _ _ _ _ _ _ _ _ agree hs)) (.eqRefl _)).eqTrans
      (dot_body_at _ _ _ _ _ _ (var 0) _).eqSymm)) (.eqRefl _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithColumnAction
