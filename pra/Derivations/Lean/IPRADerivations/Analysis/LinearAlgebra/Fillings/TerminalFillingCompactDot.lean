import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingCompactProduct

/-! Read the Cauchy–Binet expansion as a dot product of two
rectangular tables indexed only by the retained filling words. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingProductAction

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalTupleExpansion (choiceProduct subst_choiceProduct)
open TerminalNullFrame.MinorSubst (compactBody compactSum compact_read compact_action)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def compactLeft (F d u : PTm n) :=
  choiceProduct leftFillingTerm (fillingRadix F d) d (retainedFillingWord F d u) F

def compactRight (F d u : PTm n) :=
  choiceProduct rightFillingTerm (fillingRadix F d) d (retainedFillingWord F d u) F

ipra_subst compactLeft [subst_choiceProduct,subst_fillingRadix,subst_retainedFillingWord]
ipra_subst compactRight [subst_choiceProduct,subst_fillingRadix,subst_retainedFillingWord]

def compactFactors (F d A B R i j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift R) ⟶
    (compactLeft (Syn.shift F) (Syn.shift d) (var 0) ≐ cell (Syn.shift A) (Syn.shift i) (var 0)) ⋏
    (compactRight (Syn.shift F) (Syn.shift d) (var 0) ≐ cell (Syn.shift B) (var 0) (Syn.shift j)))

ipra_subst compactFactors [Syn.shift_subst,Syn.subst_shift,subst_compactLeft,subst_compactRight,subst_cell]

theorem compact_factors_at {F d A B R i j u : PTm n}
    (h : Γ ⊢[PRAAx] compactFactors F d A B R i j) (hu : Γ ⊢[PRAAx] lt u R) :
    Γ ⊢[PRAAx] (compactLeft F d u ≐ cell A i u) ⋏ (compactRight F d u ≐ cell B u j) := by
  ipra_elim h at u with [hu] using [compactFactors,subst_compactLeft,subst_compactRight,subst_cell]

theorem compact_dot (F d A B R i j : PTm n) (hv : Γ ⊢[PRAAx] fillingValid F d)
    (hr : Γ ⊢[PRAAx] retainedFillingCount F d ≐ R)
    (h : Γ ⊢[PRAAx] compactFactors F d A B R i j) :
    Γ ⊢[PRAAx] fillingProduct F d ≐ scalarDot A B R i j := by
  refine (compact_action _ _ hv).eqTrans ?_
  unfold compactSum scalarDot
  refine (sum_index_congr compactBody hr (.eqRefl _)).eqTrans
    (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [hu] with [h] using [subst_compactFactors,subst_compactActionData,subst_scalarData]
  have e := compact_factors_at h hu
  exact (compact_read _ _ _).eqTrans ((qmul_congr e.andE₁ e.andE₂).eqTrans
    (scalar_body_at _ _ _ _ _).eqSymm)

#print axioms compact_dot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingProductAction
