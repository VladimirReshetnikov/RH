import IPRADerivations.Analysis.LinearAlgebra.Matrices.TableLookupTactic
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicProductList
import IPRADerivations.Core.RectangularSums

/-! # Matrix-vector products in a monic quotient

Store the contribution of each input column as one row of the
resulting table. A single bound on the monic residual controls
the precision of every term at the chosen approximate root. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMonicMatrixTerms

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.Table (table subst_table cell subst_cell scalarShape table_scalar_shape)
open LeanProofs.IPRA.RectangularSums (boxSum subst_boxSum)
open GaussianCoefficientNameBounds (bounded_radius_mono_den)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (bounded distanceBounded subst_distanceBounded)
open RationalConstantEvaluation (value subst_value)
open RationalMonicEulerQuotient (original)
open RationalMonicProductList (productList subst_productList productDemand subst_productDemand
  productDemand_positive product_precision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def termBody : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  productList (fstT a) (cell (fstT b) (var 1) (var 0)) (entry (sndT b) (var 0)) (sndT a)

def terms (F m A r k H : PTm n) :=
  table termBody k r (pairT (pairT F m) (pairT A H))

ipra_subst terms [subst_table,subst_pairT]

theorem terms_shape (F m A r k H : PTm n) : Γ ⊢[PRAAx] scalarShape (terms F m A r k H) k r :=
  table_scalar_shape _ _ _ _

theorem terms_at (F m A r k H i p : PTm n) (hi : Γ ⊢[PRAAx] lt i r) (hp : Γ ⊢[PRAAx] lt p k) :
    Γ ⊢[PRAAx] entry (entry (terms F m A r k H) p) i ≐ productList F (cell A i p) (entry H p) m := by
  ipra_table hp hi [termBody,subst_productList,subst_cell,subst_entry]

private def demandBody : PTm 3 :=
  let a := fstT (fstT (var 2))
  let b := sndT (fstT (var 2))
  let c := sndT (var 2)
  productDemand (fstT a) (cell (fstT b) (var 1) (var 0)) (entry (sndT b) (var 0))
    (sndT a) (fstT c) (sndT c)

def termsDemand (F m A r k H R D : PTm n) :=
  boxSum demandBody k r (pairT (pairT (pairT F m) (pairT A H)) (pairT R D))

ipra_subst termsDemand [subst_boxSum,subst_pairT]

theorem demand_at (F m A r k H R D i p : PTm n)
    (hi : Γ ⊢[PRAAx] lt i r) (hp : Γ ⊢[PRAAx] lt p k) :
    Γ ⊢[PRAAx] le (productDemand F (cell A i p) (entry H p) m R D) (termsDemand F m A r k H R D) := by
  let x := pairT (pairT (pairT F m) (pairT A H)) (pairT R D)
  have e : Γ ⊢[PRAAx] inst3 demandBody p i x ≐ productDemand F (cell A i p) (entry H p) m R D := by
    dsimp only [x]
    ipra_eval! [demandBody,subst_productDemand,subst_cell,subst_entry]
  have row := le_congr ((Fubini.row_pt demandBody p i x).eqTrans e)
    (oB_at demandBody p r x).eqSymm (sum_term_le (rowB demandBody) hi)
  exact le_trans row (sum_term_le (oB demandBody) hp)

theorem precision_at (F m A r k H R z D U i p : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le one D)
    (hi : Γ ⊢[PRAAx] lt i r) (hp : Γ ⊢[PRAAx] lt p k)
    (hu : Γ ⊢[PRAAx] le (termsDemand F m A r k H R D) U)
    (hz : Γ ⊢[PRAAx] bounded z R one)
    (root : Γ ⊢[PRAAx] bounded (evaluate (original F m) z) one U) :
    Γ ⊢[PRAAx] distanceBounded (value (entry (entry (terms F m A r k H) p) i) m z)
      (qmul (value (cell A i p) m z) (value (entry H p) m z)) one D := by
  ipra_rw [terms_at F m A r k H i p hi hp] using [subst_distanceBounded,subst_value]
  exact product_precision _ _ _ _ _ _ _ hm hd hz (bounded_radius_mono_den
    (productDemand_positive _ _ _ _ _ _ hd) (le_trans (demand_at _ _ _ _ _ _ _ _ _ _ hi hp) hu) root)

#print axioms subst_terms
#print axioms terms_shape
#print axioms terms_at
#print axioms subst_termsDemand
#print axioms demand_at
#print axioms precision_at

end LeanProofs.IPRA.Analysis.RationalMonicMatrixTerms
