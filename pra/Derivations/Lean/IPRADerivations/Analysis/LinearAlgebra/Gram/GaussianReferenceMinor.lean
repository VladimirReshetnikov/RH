import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianReferenceInverse
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantDeficiency
import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingMinorAction

/-! A nonzero square row minor detects full column rank. A
computed null vector of a deficient table still annihilates
every selected row, including the recoding in the minor. -/

set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalHorner (qzero)
open GaussianRationalRowElimination (shape rowDot nullRows null_at subst_nullRows dot_body_at subst_dotData)
open GaussianRationalRankNullityCriterion (rank rank_bound)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarDeterminant (scalarDet)
open GaussianScalarDeterminantDeficiency (zero_of_null)
open TerminalFillingMinorAction (selectionIn subst_selectionIn)
open TerminalRowMinor (rowMinor row_minor_at subst_rowMinor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem minor_dot (Y P m x i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] rowDot (rowMinor Y P m) m x i ≐ rowDot Y m x (entry P i) := by
  unfold rowDot
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [hi] using [subst_dotData,subst_rowMinor,subst_entry]
  exact (dot_body_at _ _ _ _).eqTrans
    ((qmul_congr (row_minor_at _ _ hi hj) (.eqRefl _)).eqTrans
      ((qmul_recode_left _ _).eqTrans (dot_body_at _ _ _ _).eqSymm))

theorem minor_null (Y P b m x : PTm n) (p : Γ ⊢[PRAAx] selectionIn P m b)
    (h : Γ ⊢[PRAAx] nullRows Y b m x) :
    Γ ⊢[PRAAx] nullRows (rowMinor Y P m) m m x := by
  unfold nullRows
  ipra_enter [hi] with [h] using [subst_rowMinor,subst_nullRows]
  exact (minor_dot _ _ _ _ _ hi).eqTrans (null_at _ _ _ _ _ h (p.allOpen.wk.impE hi))

theorem rank_of_minor (Y P b m : PTm n) (s : Γ ⊢[PRAAx] shape Y b m)
    (p : Γ ⊢[PRAAx] selectionIn P m b)
    (h : Γ ⊢[PRAAx] neg (scalarDet (rowMinor Y P m) m ≐ qzero)) :
    Γ ⊢[PRAAx] rank Y b m ≐ m := by
  ipra_cases (lt_or_eq_of_le (rank_bound Y b m)) as [lt,eq] with [s,p,h]
  · have defic : _ ⊢[PRAAx] GaussianRationalAnnihilatorVector.input Y b m := .andI s lt
    have free := GaussianRationalAnnihilatorVector.free_correct _ _ _ defic
    have pick := GaussianRationalAnnihilatorVector.selected_one _ _ _ defic
    have nul := GaussianRationalAnnihilatorVector.original_null_rows _ _ _ defic
    exact .botE _ (h.impE (zero_of_null _ _ _ _ free.andE₁ pick (minor_null _ _ _ _ _ p nul)))
  · exact eq

#print axioms minor_dot
#print axioms minor_null
#print axioms rank_of_minor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram

namespace LeanProofs.IPRA.Analysis.GaussianReferenceGram

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram
  (minor_dot minor_null rank_of_minor)

end LeanProofs.IPRA.Analysis.GaussianReferenceGram
