import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramEmptyTable
import IPRADerivations.Analysis.RationalArithmetic.Fibers.GaussianRationalCurveFibers

/-! A verified spanning table must contain a marked row whenever a source cell is nonzero.
Apply this to the constant term of the empty product, where the row bound is also one. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRightMapRank (rightMap right_map_cell)
open GaussianRationalHorner (qzero)
open GaussianRationalSyntheticDivision (qone qone_canonical qzero_canonical)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData)
open GaussianTranslatedNonconstant (recode recode_eq recode_congr)
open GaussianRationalCurveFibers (gaussian_one_nonzero)
open TerminalFillingProductAction (fillingValid retainedFillingCount)
open TerminalIntegralCoefficientCertificate (certificateBit certificate_reflect diagramCertificateBit integerTable)
open TerminalWeylCoefficientSplit (agreement_at)
open SourceCoefficientReductionSearch (searchResult)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem certificate_positive (U Z M B R N L i j : PTm n)
    (test : Γ ⊢[PRAAx] certificateBit U Z M B R N L ≐ one)
    (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j L)
    (live : Γ ⊢[PRAAx] neg (recode (cell M i j) ≐ qzero)) :
    Γ ⊢[PRAAx] le one N := by
  let A := integerTable Z R N
  have e := agreement_at _ _ _ _ i j ((certificate_reflect _ _ _ _ _ _ _).iffMp test).andE₂ hi hj
  have dot := right_map_cell A B R N L i j hi hj
  refine .orE (zero_or_succ N) (.botE _ (live.wk.impE ?_))
    (le_congr (.eqRefl _) Prf.hyp0.eqSymm (Common.one_le_succ _))
  have z := GaussianRationalFiniteSum.sum_index_congr scalarBody
    (Prf.hyp0 : (N ≐ zero) :: Γ ⊢[PRAAx] N ≐ zero) (.eqRefl (scalarData A B i j))
  exact e.wk.eqSymm.eqTrans ((recode_congr (dot.wk.eqTrans
    (z.eqTrans (GaussianRationalFiniteSum.sum_zero _ _)))).eqTrans (recode_eq qzero qzero_canonical))

theorem empty_positive (D P b N U Z : PTm n)
    (test : Γ ⊢[PRAAx] diagramCertificateBit D P b zero N U Z ≐ one) :
    Γ ⊢[PRAAx] le one N := by
  have pos : Γ ⊢[PRAAx] le one (retainedFillingCount D zero) :=
    le_congr (.eqRefl _) (empty_rows D).eqSymm (le_refl _)
  unfold diagramCertificateBit at test
  refine certificate_positive _ _ _ _ _ _ _ zero zero test pos (Common.one_le_succ _) ?_
  refine .impI (gaussian_one_nonzero.impE ?_)
  exact ((recode_congr (empty_coefficient _ _ _ _ pos.wk)).eqTrans
    (recode_eq qone qone_canonical)).eqSymm.eqTrans Prf.hyp0

theorem empty_count (D : PTm n) (hv : Γ ⊢[PRAAx] fillingValid D zero)
    (hs : Γ ⊢[PRAAx] searchResult D zero) :
    Γ ⊢[PRAAx] count D zero ≐ one := by
  have max := (full_of_search D zero hv hs).andE₁
  exact le_antisymm (le_congr (.eqRefl _) (empty_rows D) max)
    (empty_positive _ _ _ _ _ _ hs.andE₂.andE₂)

#print axioms certificate_positive
#print axioms empty_positive
#print axioms empty_count

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram
