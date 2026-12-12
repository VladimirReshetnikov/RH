import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.RationalAnnihilatorImage
import IPRADerivations.Analysis.Polynomials.Horner.GaussianReciprocalHorner
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.PolynomialFactors.GaussianRationalLinearProduct

/-! Isolate the leading column after an arbitrary linear map.
The computation works also for the empty sum when the first column
of the original matrix is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.Analysis.RationalAnnihilatorColumn

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalFiniteSum (sum_index_congr sum_canonical)
open GaussianRationalHorner (canonical qadd qzero)
open GaussianRationalLinearProduct (qadd_zero_right)
open GaussianRationalMatrixFiniteSums (scalar_dot_canonical sum_zero_of_terms zeroTerms sum_split)
open GaussianRationalMetric (qnegative qnegative_canonical)
open GaussianRationalRightMapRank (rightMap right_map_cell)
open GaussianRationalRowElimination (dotData dotBody dot_body_at null_at)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_right qadd_sub_cancel
  qsub_congr qzero_add)
open GaussianReciprocalHorner (qmul_one_right)
open RationalAnnihilatorImage (degree degree_bound weights trailing leading image)
open RationalRowSpanGaussianEmbedding (matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def transform (A B m : PTm n) := rightMap B (matrix A m (succ m)) m m (succ m)
def data (A B m i : PTm n) := dotData (transform A B m) (weights A m) i

ipra_subst transform
ipra_subst data

theorem truncate (A B m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum dotBody (succ (degree A m)) (data A B m i) ≐ qzero := by
  let d := degree A m
  let x := data A B m i
  have e := eq_add_of_le (Γ := Γ) (succ_monus_succ d m |>.eqTrans (degree_bound A m))
  have tail : Γ ⊢[PRAAx] zeroTerms (offB dotBody) (monus (succ m) (succ d)) (pairT (succ d) x) := by
    unfold zeroTerms d x data
    unfold d at e
    ipra_enter [hj] with [e]
    ipra_scope j sh Δ shifting [A,B,m,i]
    let t := succ (degree A' m')
    have hd : Δ ⊢[PRAAx] lt (degree A' m') (t+j) := le_add_right t j
    have bound : Δ ⊢[PRAAx] lt (t+j) (succ m') := by
      apply lt_congr (.eqRefl _) e.eqSymm
      unfold t
      exact le_congr (add_succ _ _) (.eqRefl _) (add_le_add_left _ hj)
    exact (offset_at _ _ _ _).eqTrans ((dot_body_at _ _ _ _).eqTrans
      ((qmul_congr (.eqRefl _) (trailing _ _ _ hd bound)).eqTrans (qmul_zero_right _)))
  have full := null_at _ _ _ _ i (image A B m m) hi
  have cut := (sum_index_congr dotBody e (.eqRefl x)).eqTrans
    ((GaussianRationalMatrixFiniteSums.sum_split _ _ _ _).eqTrans ((qadd_congr (.eqRefl _) (sum_zero_of_terms _ _ _ tail)).eqTrans
      (qadd_zero_right _ (sum_canonical _ _ _))))
  exact cut.eqSymm.eqTrans full

private theorem solve (L Y : PTm n) (hy : Γ ⊢[PRAAx] canonical Y)
    (hz : Γ ⊢[PRAAx] qadd L Y ≐ qzero) :
    Γ ⊢[PRAAx] Y ≐ qnegative L :=
  (qadd_sub_cancel L Y hy).eqSymm.eqTrans ((qsub_congr hz (.eqRefl _)).eqTrans
    (qzero_add _ (qnegative_canonical L)))

theorem selected (A B m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (transform A B m) i (degree A m) ≐
      qnegative (GaussianRationalFiniteSum.sum dotBody (degree A m) (data A B m i)) := by
  let d := degree A m
  have hd : Γ ⊢[PRAAx] lt d (succ m) := (succ_monus_succ d m).eqTrans (degree_bound A m)
  have hy := GaussianRationalHorner.canonical_congr (right_map_cell _ _ _ _ _ _ _ hi hd)
    (scalar_dot_canonical B (matrix A m (succ m)) m i d)
  have term := (dot_body_at (transform A B m) (weights A m) i d).eqTrans
    ((qmul_congr (.eqRefl _) (leading A m)).eqTrans (qmul_one_right _ hy))
  exact solve _ _ hy ((qadd_congr (.eqRefl _) term.eqSymm).eqTrans
    ((GaussianRationalFiniteSum.sum_succ dotBody d (data A B m i)).eqSymm.eqTrans (truncate A B m i hi)))

#print axioms selected

end LeanProofs.IPRA.Analysis.RationalAnnihilatorColumn
