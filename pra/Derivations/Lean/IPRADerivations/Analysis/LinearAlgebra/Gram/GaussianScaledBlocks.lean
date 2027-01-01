import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianAuxiliaryColumns
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianStackedNorm
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianScaledColumn
import IPRADerivations.Foundations.GeneratedModels.EnterTactic

/-! # Stacking scaled columns from a common matrix

For each block and auxiliary column, both the scalar and the chosen
column may vary. A bound on the image of the common matrix suffices
even when the matrix acting on the left has large entries. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.GaussianScaledColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceShortNorm (stackedRows stacked_row_at)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory mem_imp_iff)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianColumnEnergy (auxiliaryRadius)
open GaussianMatrixEnergy (columnRadius subst_columnRadius)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open GaussianRationalRightMapRank (rightMap)
open GaussianScalarColumnSelection (cell_congr)

def blocks (M : PRAModel) (z : M.V) (X Y c k n w r H : PTm 1) :=
  ∀ h j, lt h c ∈ theory M z → lt j n ∈ theory M z → le r j ∈ theory M z →
    ∃ p v, lt p w ∈ theory M z ∧ bounded v H one ∈ theory M z ∧
      scaled (entry X h) Y k j p v ∈ theory M z

theorem stacked_radius {M : PRAModel} {z : M.V} (gen : Generated M z)
    {A X Y c m k n w r H R E : PTm 1}
    (hm : le one m ∈ theory M z) (cap : le (H*R) E ∈ theory M z)
    (image : ∀ i p, lt i m ∈ theory M z → lt p w ∈ theory M z →
      bounded (cell (rightMap A Y m k w) i p) R one ∈ theory M z)
    (cols : blocks M z X Y c k n w r H) :
    auxiliaryRadius (stackedRows A X c m k n) (m*c) n r E ∈ theory M z := by
  unfold auxiliaryRadius
  ipra_model_enter gen [j,hj] using [Fm.subst_imp,subst_le,subst_columnRadius,mem_imp_iff,
    one,PTm.subst_succ,PTm.subst_zero]
  intro hr
  unfold columnRadius
  ipra_model_enter gen [t,ht] using [subst_bounded,subst_cell]
  have hh := ipra_fact [hm,ht] => Division.quo_lt_of_lt_mul (Common.pos_of_one_le hm) ht
  have hi := ipra_fact [hm] => (div_mod_at (x := t) (Common.pos_of_one_le hm)).andE₂
  obtain ⟨p,v,hp,hv,scaledCol⟩ := cols _ _ hh hj hr
  ipra_derive [hm,cap,hj,hh,hi,hp,hv,scaledCol,small := image _ _ hi hp]
  have qr := div_mod_at (x := t) (Common.pos_of_one_le hm)
  have read := (cell_congr (.eqRefl (stackedRows A X c m k n)) qr.andE₁ (.eqRefl j)).eqTrans
    (stacked_row_at A X c m k n _ _ j hm hh hi hj)
  have e := read.eqTrans (rightMap_at A scaledCol hi hj hp)
  exact bound_congr e.eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono_one cap (bounded_product_one hv small))

#print axioms stacked_radius

end LeanProofs.IPRA.Analysis.GaussianScaledColumn
