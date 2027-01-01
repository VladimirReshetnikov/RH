import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBlocks
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchWeight
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFullMinors
import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramChange
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianNonzeroProduct
import IPRADerivations.Foundations.SignedRowMajor

/-! # The determinant factors of the inserted columns

Each new full column uses all the rows of its group matrix. The
product over these slots respects Gram matrices and is nonzero if
every group matrix is nonsingular. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.GaussianFillingExtension

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence)
open LeanProofs.IPRA.Foundations.IntervalBranch (below subst_below of_lt of_le)
open GaussianFillingAction (determinantProduct determinantProduct_nonzero_at subst_determinantProduct)
open GaussianFillingBlocks (groups groups_at subst_groups)
open GaussianRationalConjugation (point point_congr)
open GaussianRationalConjugationFiniteOperations (point_product point_body_at)
open GaussianRationalCurveFibers (gaussian_one_nonzero)
open GaussianRationalFiniteProduct (qprod subst_qprod product_canonical product_nonzero)
open GaussianRationalHorner (canonical canonical_congr qmul qzero subst_qzero)
open GaussianRationalSyntheticDivision (qone subst_qone qone_canonical qmul_congr)
open GaussianRightMapDeterminant (scalarDet_rightMap)
open GaussianScalarDeterminant (scalarDet scalar_det_canonical subst_scalarDet)
open SpreadOrthogonalProjector (adjoint gram subst_gram)
open TerminalNullFrame.MonomialValue (paired_product)
open TerminalRowGramChange (adjoint_determinant)
open private weight_square from IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchWeight

variable {n : ℕ} {Γ : List (Fm PTm n)} {X r M p : PTm n}

def weightBody : PTm 2 :=
  let t := var 0
  let X := fstT (var 1)
  let r := fstT (sndT (var 1))
  let W := fstT (sndT (sndT (var 1)))
  let B := sndT (sndT (sndT (var 1)))
  below (rem t W) B (scalarDet (entry X (quo t W)) r) qone

def weight (X r M W B : PTm n) :=
  qprod weightBody (M*W) (pairT X (pairT r (pairT W B)))

private def gramBody : PTm 2 :=
  let r := sndT (var 1)
  gram (entry (fstT (var 1)) (var 0)) r r

def gramInputs (X r M : PTm n) := sequence gramBody M (pairT X r)

def nonsingularInputs (X r M : PTm n) := Fm.all (lt (var 0) (Syn.shift M) ⟶
  neg (scalarDet (entry (Syn.shift X) (var 0)) (Syn.shift r) ≐ qzero))

ipra_subst [weight,gramInputs]
ipra_subst nonsingularInputs [Syn.shift_subst,Syn.subst_shift,subst_scalarDet,subst_entry,subst_qzero]

theorem weight_at (X r W B t : PTm n) :
    Γ ⊢[PRAAx] inst2 weightBody t (pairT X (pairT r (pairT W B))) ≐
      below (rem t W) B (scalarDet (entry X (quo t W)) r) qone := by
  ipra_eval [weightBody,subst_below,subst_scalarDet,subst_entry,subst_qone,quo,rem]

theorem weight_canonical (X r M W B : PTm n) :
    Γ ⊢[PRAAx] canonical (weight X r M W B) :=
  product_canonical _ _ _

theorem gramInputs_at (X r : PTm n) (hp : Γ ⊢[PRAAx] lt p M) :
    Γ ⊢[PRAAx] entry (gramInputs X r M) p ≐ gram (entry X p) r r := by
  ipra_seq hp [gramBody,subst_gram,subst_entry]

theorem scalarDet_gram (A r : PTm n) :
    Γ ⊢[PRAAx] scalarDet (gram A r r) r ≐ qmul (point (scalarDet A r)) (scalarDet A r) :=
  (scalarDet_rightMap (adjoint A r r) A r).eqTrans (qmul_congr (adjoint_determinant A r) (.eqRefl _))

theorem weight_gram (X r M W B : PTm n) :
    let a := weight X r M W B
    Γ ⊢[PRAAx] weight (gramInputs X r M) r M W B ≐ qmul (point a) a := by
  refine Prf.eqTrans ?_ (qmul_congr (point_product _ _ _) (.eqRefl _)).eqSymm
  refine paired_product _ _ _ _ _ _ _ ?_
  ipra_enter [ht] using [subst_gramInputs]
  ipra_scope t sh Δ shifting [X,r,M,W]
  rw [point_body_at]
  refine ipra_chain [weight_at _ _ _ _ _,?_,
    ← qmul_congr (point_congr (weight_at _ _ _ _ _)) (weight_at _ _ _ _ _)]
  ipra_rw [gramInputs_at X' r' (ZB.rowMajor_index M' W' t ht).andE₁,scalarDet_gram]
    using [subst_below,subst_scalarDet]
  exact weight_square _ _ _

theorem nonsingular_at (nz : Γ ⊢[PRAAx] nonsingularInputs X r M) (hp : Γ ⊢[PRAAx] lt p M) :
    Γ ⊢[PRAAx] neg (scalarDet (entry X p) r ≐ qzero) := by
  ipra_elim nz at p with [hp] using [nonsingularInputs,subst_scalarDet,subst_entry,subst_qzero]

private theorem nonzero_of_eq {u v : PTm n} (e : Γ ⊢[PRAAx] u ≐ v)
    (c : Γ ⊢[PRAAx] canonical v) (h : Γ ⊢[PRAAx] neg (v ≐ qzero)) :
    Γ ⊢[PRAAx] canonical u ⋏ neg (u ≐ qzero) :=
  .andI (canonical_congr e c) (.impI (h.wk.impE (e.wk.eqSymm.eqTrans Prf.hyp0)))

theorem weight_nonzero (W B : PTm n) (nz : Γ ⊢[PRAAx] nonsingularInputs X r M) :
    Γ ⊢[PRAAx] neg (weight X r M W B ≐ qzero) := by
  refine product_nonzero _ _ _ ?_
  ipra_enter [ht] with [nz] using [subst_nonsingularInputs]
  ipra_scope t sh Δ shifting [M,W,B]
  have ne := nonsingular_at nz (ZB.rowMajor_index M' W' t ht).andE₁
  ipra_cases lt_or_le (rem t W') B' as [front,other] with [ne]
  · exact nonzero_of_eq ((weight_at _ _ _ _ _).eqTrans (of_lt _ _ front)) (scalar_det_canonical _ _) ne
  · exact nonzero_of_eq ((weight_at _ _ _ _ _).eqTrans (of_le _ _ other)) qone_canonical gaussian_one_nonzero

theorem weight_nonzero_of_product (W B : PTm n)
    (nz : Γ ⊢[PRAAx] neg (determinantProduct (groups M r) X M ≐ qzero)) :
    Γ ⊢[PRAAx] neg (weight X r M W B ≐ qzero) := by
  apply weight_nonzero W B
  unfold nonsingularInputs
  ipra_enter [hp] with [nz] using [subst_groups,subst_determinantProduct,subst_scalarDet,subst_entry,subst_qzero]
  have ne := determinantProduct_nonzero_at nz hp
  ipra_rw [groups_at _ hp] at ne using [subst_scalarDet]
  exact ne

#print axioms subst_weight
#print axioms subst_gramInputs
#print axioms subst_nonsingularInputs
#print axioms weight_at
#print axioms weight_canonical
#print axioms gramInputs_at
#print axioms scalarDet_gram
#print axioms weight_gram
#print axioms nonsingular_at
#print axioms nonzero_of_eq
#print axioms weight_nonzero
#print axioms weight_nonzero_of_product

end LeanProofs.IPRA.Analysis.GaussianFillingExtension
