import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.RationalAnnihilatorShift
import IPRADerivations.Core.SpecializeTactic

/-! The selected column in the transformed wide matrix is the
product of the unshifted square matrix and the computed shifted
coefficient vector whenever the indicated columns agree. -/

set_option autoImplicit false
set_option maxHeartbeats 280000

namespace LeanProofs.IPRA.Analysis.RationalAnnihilatorProduct

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianInverseBinomialRows (negative_congr negative_product)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalHorner (qzero qmul)
open GaussianRationalMatrixFiniteSums (scalarDot scalarBody scalarData scalar_body_at negativeBody
  sum_negative sum_zero_of_terms zeroTerms)
open GaussianRationalMetric (qnegative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRowElimination (dotBody dot_body_at)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right qadd_congr qzero_add)
open RationalAnnihilatorColumn (transform data selected)
open RationalAnnihilatorImage (degree)
open RationalAnnihilatorShift (offset list offset_bound before embedded in_range)
open RationalGaussianEmbedding (embed embed_zero embed_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coefficients (A m V : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift m) ⟶
  cell (Syn.shift V) (var 0) zero ≐ embed (entry (list (Syn.shift A) (Syn.shift m)) (var 0)))

def matching (A B m Y i : PTm n) : Fm PTm n := .all (lt (var 0) (degree (Syn.shift A) (Syn.shift m)) ⟶
  cell (Syn.shift Y) (Syn.shift i) (offset (Syn.shift A) (Syn.shift m)+var 0) ≐
    cell (transform (Syn.shift A) (Syn.shift B) (Syn.shift m)) (Syn.shift i) (var 0))

ipra_subst coefficients [Syn.subst_shift,Syn.shift_subst]
ipra_subst matching [Syn.subst_shift,Syn.shift_subst]

private theorem opposite (x y : PTm n) :
    Γ ⊢[PRAAx] qmul x (qnegative y) ≐ qnegative (qmul x y) :=
  (qmul_commutative _ _).eqTrans
    ((negative_product _ _).eqSymm.eqTrans (negative_congr (qmul_commutative _ _)))

private theorem empty (A m Y V i : PTm n) (h : Γ ⊢[PRAAx] coefficients A m V) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum scalarBody (offset A m) (scalarData Y V i zero) ≐ qzero := by
  apply sum_zero_of_terms
  unfold zeroTerms
  ipra_enter [hj] with [h]
  ipra_scope j sh Δ shifting [A,m,Y,V,i]
  have bound := le_trans hj (offset_bound _ _)
  ipra_specialize h at j as entryV with [bound] using [coefficients]
  have e := entryV.eqTrans ((embed_congr (before A' m' j hj)).eqTrans embed_zero)
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) e).eqTrans (qmul_zero_right _))

private theorem terms (A B m Y V i j : PTm n) (h : Γ ⊢[PRAAx] coefficients A m V)
    (eq : Γ ⊢[PRAAx] matching A B m Y i) (hj : Γ ⊢[PRAAx] lt j (degree A m)) :
    Γ ⊢[PRAAx] inst2 (offB scalarBody) j (pairT (offset A m) (scalarData Y V i zero)) ≐
      qnegative (inst2 dotBody j (data A B m i)) := by
  ipra_specialize h at (offset A m+j) as entryV with [in_range A m j hj] using [coefficients]
  ipra_specialize eq at j as entryY with [hj] using [matching]
  have r := entryV.eqTrans (embedded _ _ _ hj)
  exact (offset_at _ _ _ _).eqTrans ((scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr entryY r).eqTrans ((opposite _ _).eqTrans (negative_congr (dot_body_at _ _ _ _).eqSymm))))

theorem product (A B m Y V i : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (h : Γ ⊢[PRAAx] coefficients A m V) (eq : Γ ⊢[PRAAx] matching A B m Y i) :
    Γ ⊢[PRAAx] scalarDot Y V m i zero ≐ cell (transform A B m) i (degree A m) := by
  let x := scalarData Y V i zero
  let y := data A B m i
  let t := offset A m
  let d := degree A m
  have tail := (GaussianRationalFiniteSum.sum_congr_bounded (Γ := Γ) (offB scalarBody) (negativeBody dotBody)
    d (pairT t x) y (by
      unfold d t x y
      ipra_enter [hj] with [h,eq]
      exact terms _ _ _ _ _ _ _ h eq hj)).eqTrans (sum_negative dotBody d y)
  refine (sum_index_congr scalarBody (RationalAnnihilatorShift.split A m) (.eqRefl x)).eqTrans
    ((GaussianRationalMatrixFiniteSums.sum_split _ t d x).eqTrans ?_)
  exact (qadd_congr (empty _ _ _ _ _ h) tail).eqTrans
    ((qzero_add _ (GaussianRationalMetric.qnegative_canonical _)).eqTrans (selected A B m i hi).eqSymm)

#print axioms product

end LeanProofs.IPRA.Analysis.RationalAnnihilatorProduct
