import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectorImage

/-! A column cancelling a known combination of old columns is fixed
by their projector. All equalities concern the normalized product. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCancellingColumn

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (canonical qzero qadd qmul)
open GaussianRationalMetric (qnegative qnegative_canonical)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr qadd_sub_cancel qzero_add)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianInverseBinomialRows (negative_product negative_congr)
open GaussianRationalRowElimination (shape rowDot dotBody dotData subst_dotData dot_body_at)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData sum_negative)
open GaussianRationalRightMapRank (rightMap right_map_cell pullback subst_pullback pullback_at)
open SpreadProjectorSize (onto subst_onto)
open SpreadProjectorImage (fixed_image)
open SpreadOrthogonalProjector (product_canonical)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem negation (a b : PTm n) (hb : Γ ⊢[PRAAx] canonical b)
    (e : Γ ⊢[PRAAx] qadd a b ≐ qzero) : Γ ⊢[PRAAx] b ≐ qnegative a :=
  (qadd_sub_cancel a b hb).eqSymm.eqTrans ((qsub_congr e (.eqRefl _)).eqTrans
    (qzero_add _ (qnegative_canonical _)))

private theorem negate_right (a b : PTm n) :
    Γ ⊢[PRAAx] qmul a (qnegative b) ≐ qnegative (qmul a b) :=
  (qmul_commutative _ _).eqTrans ((negative_product _ _).eqSymm.eqTrans
    (negative_congr (qmul_commutative _ _)))

def negativeColumn (B M j w : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift M) ⟶
    cell (Syn.shift B) (var 0) (Syn.shift j) ≐ qnegative (entry (Syn.shift w) (var 0)))

theorem negative_at (B M j w i : PTm n) (h : Γ ⊢[PRAAx] negativeColumn B M j w)
    (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] cell B i j ≐ qnegative (entry w i) := by
  ipra_elim h at i with [hi] using [negativeColumn]

theorem negative_of_cancellation (A Y F M N d k j u i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j k)
    (e : Γ ⊢[PRAAx] qadd (rowDot A N u i) (scalarDot Y F d i j) ≐ qzero) :
    Γ ⊢[PRAAx] cell (rightMap Y F M d k) i j ≐ qnegative (entry (pullback A M N u) i) :=
  (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans
    ((negation _ _ (GaussianRationalMatrixFiniteSums.scalar_dot_canonical _ _ _ _ _) e).eqTrans
      (negative_congr (pullback_at _ _ _ _ _ hi).eqSymm))

theorem multiply (P B M j w i : PTm n) (h : Γ ⊢[PRAAx] negativeColumn B M j w) :
    Γ ⊢[PRAAx] scalarDot P B M i j ≐ qnegative (rowDot P M w i) := by
  refine Prf.eqTrans ?_ (sum_negative dotBody M (dotData P w i))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ht] using [subst_dotData,subst_scalarData]
  have e := h.allOpen.wk.impE ht
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) e).eqTrans
    ((negate_right _ _).eqTrans (negative_congr (dot_body_at _ _ _ _).eqSymm)))

theorem fixed (A B M N k j u i : PTm n)
    (hA : Γ ⊢[PRAAx] shape A M N) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j k)
    (h : Γ ⊢[PRAAx] negativeColumn B M j (pullback A M N u)) :
    Γ ⊢[PRAAx] cell (rightMap (onto A M N) B M M k) i j ≐ cell B i j :=
  (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans ((multiply _ _ _ _ _ _ h).eqTrans
    ((negative_congr ((fixed_image _ _ _ _ _ hA hi).eqTrans (pullback_at _ _ _ _ _ hi).eqSymm)).eqTrans
      (negative_at _ _ _ _ _ h hi).eqSymm))

#print axioms fixed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCancellingColumn
