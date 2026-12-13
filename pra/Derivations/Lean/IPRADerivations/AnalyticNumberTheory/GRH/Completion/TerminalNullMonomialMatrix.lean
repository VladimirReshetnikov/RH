import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMonomialLabels

/-! Substitute the generator powers at the original determinant cells.
Every retained lifted Leibniz term is exactly the product along the
corresponding selected-label word, before imposing a degree bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode subst_wordCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table table_lookup)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit digit_bound)
open HeckeColengthResidueAlgebra (product_fold_congr_bounded)
open HeckeColengthResidueDeterminant (factorBody factorData subst_factorData factor_body_at)
open HeckeColengthResidueUnitSearch (coordinateVector subst_coordinateVector)
open TerminalFillingPolynomialMinor (selectedLabelWord subst_selectedLabelWord selected_label_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def monomialCell : PTm 3 :=
  let q := fstT (var 2)
  let z := fstT (sndT (var 2))
  let E := sndT (sndT (var 2))
  coordinateVector (sndT q) (kroneckerWeight (fstT q) (fstT z) (sndT z) (cell E (var 0) (var 1)))

def monomialMatrix (p F J b E m : PTm n) :=
  table monomialCell m m (pairT (pairT p F) (pairT (pairT J b) E))
ipra_subst monomialMatrix

theorem monomial_matrix_at (p F J b E m i k : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] cell (monomialMatrix p F J b E m) i k ≐
      coordinateVector F (kroneckerWeight p J b (cell E i k)) := by
  refine (table_lookup monomialCell m m _ i k hi hk).eqTrans ?_
  ipra_eval [monomialCell,subst_coordinateVector,subst_kroneckerWeight,subst_cell]

theorem monomial_lift_term (p F S H J b E m s : PTm n) :
    Γ ⊢[PRAAx] liftTerm p F S H (monomialMatrix p F J b E m) m s ≐
      labelProduct kroneckerBody p F S H (selectedLabelWord E m (wordCode m s) m)
        (pairT (pw p J) b) m := by
  apply product_fold_congr_bounded factorBody (labelCellBody kroneckerBody)
  ipra_enter [hk] using [subst_factorData,subst_monomialMatrix,subst_selectedLabelWord,subst_wordCode]
  ipra_scope k sh Δ shifting [p,F,J,b,E,m,s]
  let W := wordCode m' s'
  let Z := monomialMatrix p' F' J' b' E' m'
  refine (factor_body_at Z m' W k).eqTrans ?_
  refine .eqTrans ?_ (kronecker_cell_body p' F' J' b' _ k).eqSymm
  refine (monomial_matrix_at p' F' J' b' E' m' (digit m' W k) k (digit_bound _ W _ hk) hk).eqTrans ?_
  ipra_rw [selected_label_at E' m' W m' k hk] using [subst_coordinateVector,subst_kroneckerWeight]

#print axioms monomial_matrix_at
#print axioms monomial_lift_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
