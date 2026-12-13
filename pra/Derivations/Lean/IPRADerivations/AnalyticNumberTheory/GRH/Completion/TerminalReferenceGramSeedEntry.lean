import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramSeed

/-! Recover a coordinate of any one-dimensional integral marking from a column
where both polynomials have coefficient one. This computes the signed value
of the actual expansion chosen by the diagram search. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalSyntheticDivision (qone qone_canonical qmul_congr)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at)
open GaussianTranslatedNonconstant (recode_eq recode_congr)
open GaussianReciprocalHorner (qmul_one_right)
open RationalGaussianEmbedding (embed_canonical)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix)
open TerminalFillingProductAction (fillingValid retainedFillingCount subst_retainedFillingCount)
open TerminalIntegralCoefficientCertificate
  (certificateBit certificate_reflect diagramCertificateBit integerTable integer_at integerScalar)
open TerminalWeylCoefficientSplit (agreement_at)
open SourceCoefficientReductionSearch (searchResult)
open TerminalSourceFamilyTable (columns)
open SourceCoefficientReductionCellDiagram (cellDiagram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem coordinate_one (U Z M B R N L i j : PTm n)
    (test : Γ ⊢[PRAAx] certificateBit U Z M B R N L ≐ one)
    (dim : Γ ⊢[PRAAx] N ≐ one)
    (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j L)
    (source : Γ ⊢[PRAAx] cell M i j ≐ qone)
    (marked : Γ ⊢[PRAAx] cell B zero j ≐ qone) :
    Γ ⊢[PRAAx] cell (matrix (literal Z R N) R N) i zero ≐ qone := by
  let A := integerTable Z R N
  let x := integerScalar (cell Z i zero)
  have hk := le_congr (.eqRefl _) dim.eqSymm (le_refl one)
  have e := agreement_at _ _ _ _ i j ((certificate_reflect _ _ _ _ _ _ _).iffMp test).andE₂ hi hj
  have canon : Γ ⊢[PRAAx] GaussianRationalHorner.canonical x := embed_canonical _
  have read := (scalar_body_at A B i j zero).eqTrans
    ((qmul_congr (integer_at Z R N i zero hi hk) marked).eqTrans (qmul_one_right x canon))
  have single := GaussianRationalFiniteSum.sum_singleton scalarBody _ read canon
  have dot := (right_map_cell A B R N L i j hi hj).eqTrans
    ((GaussianRationalFiniteSum.sum_index_congr scalarBody dim (.eqRefl (scalarData A B i j))).eqTrans single)
  exact (literal_at Z R N i zero hi hk).eqTrans
    (((recode_congr dot).eqTrans (recode_eq x canon)).eqSymm.eqTrans
      (e.eqTrans ((recode_congr source).eqTrans (recode_eq qone qone_canonical))))

theorem empty_entry (D : PTm n) (hv : Γ ⊢[PRAAx] fillingValid D zero)
    (hs : Γ ⊢[PRAAx] searchResult D zero) :
    Γ ⊢[PRAAx] cell (matrix (selected D zero) (retainedFillingCount D zero)
      (count D zero)) zero zero ≐ qone := by
  have dim := empty_count D hv hs
  have rows := le_congr (.eqRefl _) (empty_rows D).eqSymm (le_refl (one : PTm n) (Γ := Γ))
  have cols := le_congr (.eqRefl _) dim.eqSymm (le_refl one)
  have pass := hs.andE₂.andE₂
  unfold diagramCertificateBit at pass
  exact coordinate_one _ _ _ _ _ _ _ zero zero pass dim rows (Common.one_le_succ _)
    (empty_coefficient _ _ _ _ rows) (empty_coefficient _ _ _ _ cols)

theorem seed_entry (S : PTm n) (width : Γ ⊢[PRAAx] columns S ≐ zero) :
    let D := cellDiagram S zero zero
    let d := columns S
    Γ ⊢[PRAAx] cell (matrix (selected D d) (retainedFillingCount D d) (count D d))
      zero zero ≐ qone := by
  intro D d
  have h := seed_search S width
  unfold d
  ipra_rw [width] using [subst_selected,subst_retainedFillingCount,subst_count,subst_matrix,subst_cell]
  exact empty_entry D h.andE₁ h.andE₂

#print axioms coordinate_one
#print axioms empty_entry
#print axioms seed_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram
