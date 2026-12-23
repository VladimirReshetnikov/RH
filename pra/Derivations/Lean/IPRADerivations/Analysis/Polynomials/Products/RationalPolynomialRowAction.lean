import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialSystem
import IPRADerivations.Analysis.Polynomials.Products.RationalProductEvaluation

/-! # A rational row action before taking residue coordinates

Use a transposed column change for each partial sum. Its degree bound
stays fixed, so all prefixes can use the same multiplier basis. -/

set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalPolynomialSystem

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalHorner (qmul qzero qadd subst_qzero)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarDot)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_right)
open GaussianReciprocalHorner (qmul_associative qadd_zero_right)
open RationalGaussianEmbedding (embed subst_embed embed_congr embed_canonical)
open RationalGraphColumns (changeTable subst_changeTable change_evaluation_transpose value_zero value_succ)
open RationalPolynomialDot (value subst_value)
open RationalPolynomialMatrix (sample subst_sample sample_at)
open RationalPolynomialProductGaussianEmbedding (product subst_product)
open RationalResidueCoordinates (coord subst_coord linear vanishes)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix matrix_lookup)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m i d j v r b s t k : PTm n}

def rowPrefix (A V b k v d r j t : PTm n) :=
  cell (changeTable (transpose V k v) (transpose A b k) v t b d) j r

def slot (F m d s i P : PTm n) :=
  embed (coord F m (product (basis d s) P d d) (d+d) i)

ipra_subst rowPrefix [subst_cell,subst_changeTable,subst_transpose]
ipra_subst slot [subst_embed,subst_coord,subst_product,subst_basis]

theorem rowPrefix_value (A V k d z : PTm n)
    (hr : Γ ⊢[PRAAx] lt r b) (hj : Γ ⊢[PRAAx] lt j v) :
    Γ ⊢[PRAAx] value (rowPrefix A V b k v d r j k) d z ≐
      scalarDot (matrix A b k) (sample V d k v z) k r j := by
  refine change_evaluation_transpose (transpose V k v) (transpose A b k) v k b d z j r
    (matrix A b k) (sample V d k v z) hj hr ?_
  ipra_enter [ht] with [hr,hj] using [subst_matrix,subst_sample,subst_transpose,subst_cell,subst_value]
  exact .andI ((matrix_lookup _ _ _ _ _ hr ht).eqTrans
    (embed_congr (transpose_lookup _ _ _ _ _ ht hr).eqSymm))
    ((sample_at _ _ _ ht hj).eqTrans (RationalPolynomialDot.congr (transpose_lookup _ _ _ _ _ hj ht).eqSymm))

theorem slot_of_values (F s : PTm n) {P Q : PTm n}
    (hm : Γ ⊢[PRAAx] le one m) (hi : Γ ⊢[PRAAx] lt i m)
    (eq : Γ ⊢[PRAAx] .all (value (Syn.shift P) (Syn.shift d) (var 0) ≐
      value (Syn.shift Q) (Syn.shift d) (var 0))) :
    Γ ⊢[PRAAx] slot F m d s i P ≐ slot F m d s i Q := by
  unfold slot
  refine Prf.eqTrans (linear (s := qzero) (A := product (basis d s) Q d d)
    (B := product (basis d s) Q d d) F hm hi ?_) ?_
  · ipra_enter using [subst_basis,subst_product,subst_qzero]
    refine (RationalPolynomialDot.mul _ _ _ _ _).eqTrans
      ((qmul_congr (.eqRefl _) eq.allOpen).eqTrans (Prf.eqSymm ?_))
    exact (qadd_congr (RationalPolynomialDot.mul _ _ _ _ _) (qmul_zero_right _)).eqTrans
      (qadd_zero_right _ (GaussianRationalHorner.qmul_canonical _ _))
  · exact (qadd_congr (.eqRefl _) (GaussianRationalSyntheticDivision.qmul_zero_left _)).eqTrans
      (qadd_zero_right _ (embed_canonical _))

theorem row_slot_zero (F A V k d s : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hi : Γ ⊢[PRAAx] lt i m)
    (hr : Γ ⊢[PRAAx] lt r b) (hj : Γ ⊢[PRAAx] lt j v) :
    Γ ⊢[PRAAx] slot F m d s i (rowPrefix A V b k v d r j zero) ≐ qzero := by
  unfold slot rowPrefix
  refine vanishes F hm hi ?_
  ipra_enter with [hr,hj] using [subst_product,subst_basis,subst_cell,subst_changeTable,subst_transpose]
  exact (RationalPolynomialDot.mul _ _ _ _ _).eqTrans
    ((qmul_congr (.eqRefl _) (value_zero _ _ _ _ hj hr)).eqTrans (qmul_zero_right _))

theorem row_slot_step (F A V d s : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hi : Γ ⊢[PRAAx] lt i m)
    (hr : Γ ⊢[PRAAx] lt r b) (hj : Γ ⊢[PRAAx] lt j v) (ht : Γ ⊢[PRAAx] lt t k) :
    Γ ⊢[PRAAx] slot F m d s i (rowPrefix A V b k v d r j (succ t)) ≐
      qadd (slot F m d s i (rowPrefix A V b k v d r j t))
        (qmul (embed (cell A r t)) (embed (response F m V d t s j i))) := by
  unfold slot rowPrefix response
  refine linear F hm hi ?_
  ipra_enter with [hr,hj,ht] using
    [subst_product,subst_basis,subst_cell,subst_changeTable,subst_transpose,subst_embed]
  refine (RationalPolynomialDot.mul _ _ _ _ _).eqTrans
    ((qmul_congr (.eqRefl _) (value_succ _ _ _ _ _ hj hr)).eqTrans
      ((qmul_add _ _ _).eqTrans (qadd_congr (RationalPolynomialDot.mul _ _ _ _ _).eqSymm ?_)))
  refine (qmul_associative _ _ _).eqSymm.eqTrans (qmul_congr ?_ (embed_congr (transpose_lookup _ _ _ _ _ ht hr)))
  exact (qmul_congr (.eqRefl _) (RationalPolynomialDot.congr
    (transpose_lookup _ _ _ _ _ hj ht))).eqTrans (RationalPolynomialDot.mul _ _ _ _ _).eqSymm

#print axioms rowPrefix_value
#print axioms slot_of_values
#print axioms row_slot_zero
#print axioms row_slot_step

end LeanProofs.IPRA.Analysis.RationalPolynomialSystem
