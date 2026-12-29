import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowSection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMeanRetraction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameChartClasses

/-! # Descent from the line chart to the coarse coordinates

Pull back a function by the class map q. Average over the chart and
read at the representatives a to descend. The two composites are
the identity on classes and the line mean on vertices. -/

set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalAlgebra (multiply_congr)
open RationalArgmin (subst_rationalEq)
open RationalCoordinateProjection (rows subst_rows rows_indicator rows_section pullback_section_at)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_at subst_scaleMat)
open RationalSignedInteger (natCode subst_natCode natCode_congr natCode_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)} {g D E q a : PTm 2} {p t m d y w j k : PTm n}

def coarseMean (g a : PTm 2) (p t m d y w : PTm n) :=
  matMul (rows a d m w) (lineMean g p t m y) d m m

ipra_subst coarseMean [subst_matMul,subst_rows,subst_lineMean]

theorem class_constant (data : Γ ⊢[PRAAx] chartFibers g q a p t m d y w)
    (hj : Γ ⊢[PRAAx] lt j m) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] constantOnRow (chartRow g) (rows q m d w) m k
      (chartData p t (pairT j y)) (eqb (inst2 q j w) k) := by
  have cl := (chartFibers_at data hj).andE₂.andE₁
  unfold constantOnRow
  ipra_enter [hl,hit] with [data,cl,hk] using [subst_chartFibers,subst_chartClass,subst_chartData,subst_rows,
    subst_eqb,subst_inst2,subst_cell,subst_natCode]
  exact (rows_indicator q hl hk (chartFibers_at data hl).andE₁).eqTrans
    (natCode_congr (Common.congrEqb (chartClass_support cl hit) (.eqRefl _)))

theorem chartMatrix_pullback (hp : Γ ⊢[PRAAx] le two p)
    (charts : Γ ⊢[PRAAx] lineCharts g D E p t m y) (data : Γ ⊢[PRAAx] chartFibers g q a p t m d y w) :
    Γ ⊢[PRAAx] matEq (matMul (chartMatrix g p t m y) (rows q m d w) m m d)
      (scaleMat (natCode (pred (pw p t))) (rows q m d w) m d) m d := by
  unfold matEq matEqRow
  ipra_enter [hj,hk] with [hp,charts,data] using [subst_chartFibers,subst_lineCharts,subst_chartMatrix,
    subst_rows,subst_scaleMat,subst_natCode,subst_matMul,subst_rationalEq,subst_cell]
  have h := naturalRow_average hj hk (chartMatrix_row _ _ _ _ hj)
    (chart_mass hp (lineCharts_at charts hj).andE₁) (class_constant data hj hk)
  have r := rows_indicator q hj hk (chartFibers_at data hj).andE₁
  exact rationalEq_of_eq (h.eqTrans ((scaleMat_at _ _ _ _ _ _ hj hk).eqTrans
    ((multiply_congr (.eqRefl _) r).eqTrans (natCode_multiply _ _))).eqSymm)

theorem chartMatrix_representatives (hp : Γ ⊢[PRAAx] le two p)
    (charts : Γ ⊢[PRAAx] lineCharts g D E p t m y) (data : Γ ⊢[PRAAx] chartFibers g q a p t m d y w) :
    let C := chartMatrix g p t m y
    Γ ⊢[PRAAx] matEq (matMul (rows q m d w) (matMul (rows a d m w) C d m m) m d m) C m m := by
  intro C
  unfold C matEq matEqRow
  ipra_enter [hj,hk] with [hp,charts,data] using [subst_chartFibers,subst_lineCharts,subst_chartMatrix,
    subst_rows,subst_matMul,subst_rationalEq,subst_cell]
  have b := (chartFibers_at data hj).andE₁
  have rep := (embeds_at data.andE₁ b).andE₁
  refine rationalEq_trans (pullback_section_at _ data.andE₁ hj hk b) (rationalEq_of_eq ?_)
  exact ipra_chain [chartMatrix_at _ _ _ _ rep hk, natCode_congr (chart_representative_count _ hp charts data hj),
    ← chartMatrix_at _ _ _ _ hj hk]

theorem coarseMean_pullback (hp : Γ ⊢[PRAAx] le two p) (ht : Γ ⊢[PRAAx] le two t)
    (charts : Γ ⊢[PRAAx] lineCharts g D E p t m y) (data : Γ ⊢[PRAAx] chartFibers g q a p t m d y w) :
    Γ ⊢[PRAAx] matEq (matMul (coarseMean g a p t m d y w) (rows q m d w) d m d) (identityMat d) d d :=
  mean_retract (line_mass_pos hp ht) (rows_section data.andE₁) (chartMatrix_pullback hp charts data)

theorem pullback_coarseMean (hp : Γ ⊢[PRAAx] le two p)
    (charts : Γ ⊢[PRAAx] lineCharts g D E p t m y) (data : Γ ⊢[PRAAx] chartFibers g q a p t m d y w) :
    Γ ⊢[PRAAx] matEq (matMul (rows q m d w) (coarseMean g a p t m d y w) m d m)
      (lineMean g p t m y) m m :=
  mean_project _ (chartMatrix_representatives hp charts data)

#print axioms class_constant
#print axioms chartMatrix_pullback
#print axioms chartMatrix_representatives
#print axioms coarseMean_pullback
#print axioms pullback_coarseMean

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
