import IPRADerivations.Analysis.LinearAlgebra.Fillings.RationalFillingAction
import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingSelectedSpecialization
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixAlgebra

/-! # Local integrality of the action on increasing fillings

The rational determinant program applied to the raw subtable gives the
same minor as selecting after embedding. This computes every entry of
the action as a normalized product of rational determinants. Only the
original matrices need to pass the prime-denominator test. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingMinorAction (selectionIn subst_selectionIn selection_in_at minorTable
  subst_minorTable minor_at)
open TerminalFillingSelectedSpecialization (selectLabels subst_selectLabels selected_label_at)
open TerminalFillingProductAction (height subst_height fillingValid subst_fillingValid
  retainedFillingCount subst_retainedFillingCount)
open TerminalFillingDiagramRows (diagramRowValid subst_diagramRowValid diagram_row_at
  decodedFilling decoded_valid)
open GaussianFillingAction (factor factor_at value operator_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiniteProduct (product_congr_bounded)
open GaussianRationalValueEquality (value_equal_of_code subst_valueEqual)
open GaussianScalarDeterminant (scalarDet scalar_det_congr scalarCellsEqual scalarRowEqual)
open GaussianTranslatedNonconstant (recode_congr recode_eq)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix matrix_lookup)
open RationalGaussianEmbedding (embed embed_canonical embed_congr subst_embed)
open RationalGaussianProduct (project_at)
open RationalGaussianRealPart (embedBody)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant
  determinant_embedding product_embedding subst_product)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_normalize integral_product
  determinant_integral)
open RationalMatrixAlgebra (integralRect integralRectRow subst_integralRect integralRect_at
  integral_congr integralMatrix_of_integralRect)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def integralInputs (p D A d : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶
    integralRect (Syn.shift p) (entry (Syn.shift A) (var 0))
      (size (Syn.shift D) (var 0)) (size (Syn.shift D) (var 0)))

ipra_subst integralInputs [Syn.shift_subst,Syn.subst_shift,subst_integralRect,subst_entry,subst_size]

theorem integral_input_at {p D A d k : PTm n} (h : Γ ⊢[PRAAx] integralInputs p D A d)
    (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] integralRect p (entry A k) (size D k) (size D k) := by
  ipra_elim h at k with [hk] using [integralInputs,subst_integralRect,subst_entry,subst_size]

theorem selected_integral {p A P Q b h : PTm n} (ha : Γ ⊢[PRAAx] integralRect p A b b)
    (hp : Γ ⊢[PRAAx] selectionIn P h b) (hq : Γ ⊢[PRAAx] selectionIn Q h b) :
    Γ ⊢[PRAAx] integralRect p (selectLabels A P Q h) h h := by
  unfold integralRect integralRectRow
  ipra_enter [hi,hj] with [ha,hp,hq] using [subst_integralRect,subst_selectionIn,
    subst_integral,subst_cell,subst_selectLabels]
  exact integral_congr (.eqRefl _) (selected_label_at _ _ _ _ _ _ hi hj).eqSymm
    (integralRect_at ha (selection_in_at hp hi) (selection_in_at hq hj))

theorem selected_embedding (A P Q b h : PTm n) (hp : Γ ⊢[PRAAx] selectionIn P h b)
    (hq : Γ ⊢[PRAAx] selectionIn Q h b) :
    Γ ⊢[PRAAx] embed (determinant (selectLabels A P Q h) h) ≐
      scalarDet (minorTable (matrix A b b) P Q b h) h := by
  refine (determinant_embedding _ _).eqTrans (scalar_det_congr _ _ _ ?_)
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi,hj] with [hp,hq] using [subst_valueEqual,subst_cell,subst_matrix,
    subst_selectLabels,subst_minorTable,subst_selectionIn]
  ipra_scope [i,j] sh Δ shifting [A,P,Q,b,h]
  have a := selection_in_at hp hi
  have e := matrix_lookup A' b' b' _ _ a (selection_in_at hq hj)
  refine value_equal_of_code ((matrix_lookup _ _ _ _ _ hi hj).eqTrans ?_)
  refine (embed_congr (selected_label_at _ _ _ _ _ _ hi hj)).eqTrans ?_
  exact ((minor_at _ _ _ _ _ _ _ hi hj a).eqTrans
    ((recode_congr e).eqTrans (recode_eq _ (embed_canonical _)))).eqSymm

def minorFactor (D A P Q k : PTm n) :=
  let h := height (entry D k)
  determinant (selectLabels (entry A k) (entry P k) (entry Q k) h) h

ipra_subst minorFactor

private def minorBody : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  minorFactor (fstT x) (sndT x) (fstT y) (sndT y) (var 0)

def minorProduct (D A P Q d : PTm n) :=
  RationalScalarDeterminantGaussianEmbedding.product minorBody d (pairT (pairT D A) (pairT P Q))

ipra_subst minorProduct

private theorem minor_body_at (D A P Q k : PTm n) :
    Γ ⊢[PRAAx] inst2 minorBody k (pairT (pairT D A) (pairT P Q)) ≐ minorFactor D A P Q k := by
  ipra_eval [minorBody,subst_minorFactor]

theorem minor_product_integral {p D A P Q d : PTm n} (hl : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] integralInputs p D A d)
    (hp : Γ ⊢[PRAAx] diagramRowValid D P d) (hq : Γ ⊢[PRAAx] diagramRowValid D Q d) :
    Γ ⊢[PRAAx] integral p (minorProduct D A P Q d) := by
  refine integral_product _ _ _ _ hl ?_
  ipra_enter [hk] with [hl,ha,hp,hq] using [subst_prime,subst_integralInputs,subst_diagramRowValid,
    subst_pairT]
  refine integral_congr (.eqRefl _) (minor_body_at _ _ _ _ _).eqSymm ?_
  exact determinant_integral _ _ _ hl (integralMatrix_of_integralRect
    (selected_integral (integral_input_at ha hk) (diagram_row_at _ _ _ _ hp hk)
      (diagram_row_at _ _ _ _ hq hk)))

theorem minor_product_embedding (D A P Q d : PTm n)
    (hp : Γ ⊢[PRAAx] diagramRowValid D P d) (hq : Γ ⊢[PRAAx] diagramRowValid D Q d) :
    Γ ⊢[PRAAx] embed (minorProduct D A P Q d) ≐ value D (lift D A d) P Q d := by
  refine (product_embedding _ _ _).eqTrans (product_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [hk] with [hp,hq] using [subst_diagramRowValid,subst_pairT,subst_lift]
  simp only [embedBody,inst2,subst_embed]
  refine (embed_congr (minor_body_at _ _ _ _ _)).eqTrans (Prf.eqTrans ?_ (factor_at _ _ _ _ _).eqSymm)
  dsimp only [factor]
  ipra_rw [lift_at (Syn.shift D) (Syn.shift A) hk] using [GaussianScalarDeterminant.subst_scalarDet,subst_minorTable]
  exact selected_embedding _ _ _ _ _ (diagram_row_at _ _ _ _ hp hk) (diagram_row_at _ _ _ _ hq hk)

theorem action_at (D A d : PTm n) {i j : PTm n} (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (hj : Γ ⊢[PRAAx] lt j (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] cell (action D A d) i j ≐ RationalArithmetic.recode
      (minorProduct D A (decodedFilling D d i) (decodedFilling D d j) d) := by
  have e := minor_product_embedding D A _ _ d (decoded_valid D d i hd) (decoded_valid D d j hd)
  exact (project_at _ hi hj).eqTrans ((congrFst ((operator_at _ _ _ hi hj).eqTrans e.eqSymm)).eqTrans
    (fst_pair _ _))

theorem action_integral (p D A d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (h : Γ ⊢[PRAAx] integralInputs p D A d) :
    let b := retainedFillingCount D d
    Γ ⊢[PRAAx] integralRect p (action D A d) b b := by
  dsimp only
  unfold integralRect integralRectRow
  ipra_enter [hi,hj] with [hp,hd,h] using [subst_prime,subst_fillingValid,subst_integralInputs,
    subst_action,subst_retainedFillingCount,subst_cell,subst_integral]
  ipra_scope [i,j] sh Δ shifting [D,A,d]
  have e := minor_product_integral hp h (decoded_valid D' d' i hd) (decoded_valid D' d' j hd)
  exact integral_congr (.eqRefl _) (action_at D' A' d' hd hi hj).eqSymm
    (integral_normalize _ _ _ hp (RationalNormalForm.denominator_positive _) e)

#print axioms minor_product_embedding
#print axioms action_at
#print axioms action_integral

end LeanProofs.IPRA.Analysis.RationalFillingAction
