import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScheduledRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSynthesisBound

/-! # The operator attached to a list position

With unit weights the operator at position t is the transpose
of the t-th matrix in the list. Equality is taken over rational
values because multiplication by one can normalize an entry. -/

set_option autoImplicit false
set_option maxHeartbeats 2370000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalRowProducts

open_ipra

open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open RationalAlgebra (multiply_congr)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_multiply_one_left)
open RationalGramPullback (metricGram_congr_matEq)
open RationalLoewnerAndFischer (loewnerLe_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalPositiveDefiniteEquivalence (loewnerLe subst_loewnerLe)
open RationalSumOperator (eachBound eachBelow)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E : PTm 2} {N M y t s m G H a : PTm n}

theorem scheduled_piece (E : PTm 2) (s y : PTm n) (hm : Γ ⊢[PRAAx] le m M)
    (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] matEq (inst2 (pieces count units (slices E)) t (params m s (schedule N M y)))
      (transpose (inst2 E t y) s m) m s := by
  unfold matEq matEqRow
  ipra_enter [hj,hi] with [ht,hm] using
    [subst_transpose,subst_inst2,subst_params,subst_schedule,subst_cell,subst_rationalEq]
  ipra_scope [j,i] sh Δ shifting [t,N,M,y]
  have atPos := lt_congr (.eqRefl _) (count_at i N' M' y').eqSymm ht
  have e := (piece_at count units (slices E) t' (schedule N' M' y') hj hi).eqTrans
    ((condVal_one (isLt_of_lt atPos)).eqTrans
      (multiply_congr (units_at i M' y' ht) (slices_at E i y' ht (lt_of_lt_of_le hj hm))))
  exact rationalEq_trans (rationalEq_of_eq e)
    (rationalEq_trans (rationalEq_multiply_one_left _)
      (rationalEq_of_eq (transpose_lookup _ _ _ _ _ hj hi).eqSymm))

def termBounds (E : PTm 2) (N s m y G H a : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    loewnerLe (metricGram (Syn.shift G)
      (transpose (inst2 E (var 0) (Syn.shift y)) (Syn.shift s) (Syn.shift m))
      (Syn.shift m) (Syn.shift s))
      (scaleMat (Syn.shift a) (Syn.shift H) (Syn.shift s) (Syn.shift s)) (Syn.shift s))

ipra_subst termBounds [Syn.subst_shift,Syn.shift_subst,subst_inst2,subst_transpose,
  subst_loewnerLe,subst_metricGram,subst_scaleMat]

theorem scheduled_bound (hm : Γ ⊢[PRAAx] le m M)
    (a₀ : Γ ⊢[PRAAx] termBounds E N s m y G H a) :
    Γ ⊢[PRAAx] pieceBounds count units (slices E) s m (schedule N M y) N G H a := by
  refine .andI (scheduled_lengths _ _ _ _) ?_
  unfold eachBound eachBelow
  ipra_enter [ht] with [hm] using [subst_loewnerLe,subst_metricGram,subst_inst2,subst_params,
    subst_schedule,subst_scaleMat]
  exact loewnerLe_congr_matEq (metricGram_congr_matEq (matEq_refl _ _ _)
    (matEq_symm (scheduled_piece E _ _ hm ht))) (matEq_refl _ _ _) (a₀.allOpen.wk.impE ht)

#print axioms scheduled_piece
#print axioms scheduled_bound

end LeanProofs.IPRA.Analysis.RationalRowProducts
