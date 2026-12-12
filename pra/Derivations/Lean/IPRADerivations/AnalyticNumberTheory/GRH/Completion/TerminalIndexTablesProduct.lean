import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexProduct
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantMultiplication

/-! The determinant of a product of two polynomial tables gives
the product of their two reduced field actions. It suffices to
multiply the tables at a single arbitrary scalar argument. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminant (determinant determinant_length subst_determinant)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMatrixFiniteSums (matrixProduct subst_matrixProduct)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarDeterminant (evaluatedTable subst_evaluatedTable scalarCellsEqual subst_scalarCellsEqual
  scalarDet scalar_det_congr determinant_evaluation_specialization)
open GaussianScalarDeterminantMultiplication (scalar_det_multiply)
open RationalPolynomialDeterminantTermsGaussianEmbedding (embeddedTable embedded_shape subst_embeddedTable)
open TerminalCrossScalar (rows reduced)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tableAt (A k d z : PTm n) := evaluatedTable (embeddedTable A k d) k z

def raw (A k d : PTm n) := determinant (embeddedTable A k d) k d

ipra_subst tableAt [subst_evaluatedTable,subst_embeddedTable]
ipra_subst raw [subst_determinant,subst_embeddedTable]

def tables (k A d B e C f : PTm n) : Fm PTm n := .all
  (scalarCellsEqual (matrixProduct (tableAt (Syn.shift A) (Syn.shift k) (Syn.shift d) (var 0))
    (tableAt (Syn.shift B) (Syn.shift k) (Syn.shift e) (var 0)) (Syn.shift k))
    (tableAt (Syn.shift C) (Syn.shift k) (Syn.shift f) (var 0)) (Syn.shift k))

ipra_subst tables [Syn.subst_shift,Syn.shift_subst,subst_tableAt,subst_scalarCellsEqual,subst_matrixProduct]

theorem raw_at (A k d z : PTm n) : Γ ⊢[PRAAx] evaluate (raw A k d) z ≐ scalarDet (tableAt A k d z) k :=
  determinant_evaluation_specialization _ _ _ _ (embedded_shape _ _ _)

theorem table_determinants (k A d B e C f : PTm n) (h : Γ ⊢[PRAAx] tables k A d B e C f) :
    Γ ⊢[PRAAx] multiplies (raw A k d) (raw B k e) (raw C k f) := by
  unfold multiplies
  ipra_enter using [subst_raw]
  ipra_scope z sh Δ shifting [k,A,d,B,e,C,f]
  have a := qmul_congr (raw_at (Γ := Δ) A' k' d' z) (raw_at B' k' e' z)
  have b := scalar_det_multiply (Γ := Δ) (tableAt A' k' d' z) (tableAt B' k' e' z) k'
  have c := scalar_det_congr _ _ _ h.allOpen
  exact a.eqTrans (b.eqSymm.eqTrans (c.eqTrans (raw_at C' k' f' z).eqSymm))

theorem paired_of_tables (F m k A d B e C f : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] tables k A d B e C f) :
    Γ ⊢[PRAAx] paired (rows F m) (TerminalCrossScalar.scalar F m C k f) (TerminalCrossScalar.scalar F m A k d) (TerminalCrossScalar.scalar F m B k e) m := by
  have a : Γ ⊢[PRAAx] represents (rows F m) m (TerminalCrossScalar.scalar F m A k d) (raw A k d) (k*d) := reduced F m A k d hm
  have b : Γ ⊢[PRAAx] represents (rows F m) m (TerminalCrossScalar.scalar F m B k e) (raw B k e) (k*e) := reduced F m B k e hm
  have c : Γ ⊢[PRAAx] represents (rows F m) m (TerminalCrossScalar.scalar F m C k f) (raw C k f) (k*f) := reduced F m C k f hm
  exact paired_of_product _ _ _ _ _ _ _ _ _ _ _ hm (determinant_length _ _ _) (determinant_length _ _ _)
    (determinant_length _ _ _) a b c (table_determinants _ _ _ _ _ _ _ h)

#print axioms table_determinants
#print axioms paired_of_tables

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
