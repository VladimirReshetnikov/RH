import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianSignedScalar
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianPullbackScale
import IPRADerivations.Analysis.Polynomials.Elimination.Vandermonde.GaussianVandermondeCompletionElimination
import IPRADerivations.Analysis.Polynomials.Elimination.Vandermonde.GaussianRationalFiberVandermonde
import IPRADerivations.Analysis.Polynomials.Coefficients.GaussianRationalCoefficientScaling

/-! Matrix Bézout identity for clearing an inverse denominator.
If A + D E = I and Z = D X, then A X + E Z = X. The equality
of entries on the right is read with recoding, so no normalization
condition is imposed on X. -/

set_option autoImplicit false
set_option maxHeartbeats 185000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBezout

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul subst_qadd subst_qmul)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianVandermondeCompletionElimination (paired_add_at paired_sum_add pairedAddBody)
open GaussianRationalMatrixFiniteSums (scalarBody scalar_body_at subst_scalarData deltaBody
  delta_body_at sum_delta)
open GaussianTranslatedNonconstant (recode recode_congr)
open SourceCoefficientReductionSignedScalar (signed subst_signed)
open SpreadNeighborTraceScale (scaled subst_scaled entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def row (A E D N i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    qadd (cell (Syn.shift A) (Syn.shift i) (var 0))
      (qmul (signed (Syn.shift D) zero) (cell (Syn.shift E) (Syn.shift i) (var 0))) ≐
      delta (Syn.shift i) (var 0))

def unit (A E D N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ row (Syn.shift A) (Syn.shift E)
    (Syn.shift D) (Syn.shift N) (var 0))

ipra_subst row [Syn.subst_shift,Syn.shift_subst,subst_cell,subst_qadd,subst_qmul,subst_delta,subst_signed]
ipra_subst unit [Syn.subst_shift,Syn.shift_subst,subst_row]

variable {A X Z E D N i j k : PTm n}

theorem read (u : Γ ⊢[PRAAx] unit A E D N)
    (hi : Γ ⊢[PRAAx] lt i N) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] qadd (cell A i k) (qmul (signed D zero) (cell E i k)) ≐ delta i k := by
  have h : Γ ⊢[PRAAx] row A E D N i := by ipra_elim u at i with [hi] using [subst_row]
  ipra_elim h at k with [hk] using [subst_cell,subst_qadd,subst_qmul,subst_delta,subst_signed]

theorem distribute (a b x : PTm n) :
    Γ ⊢[PRAAx] qadd (qmul a x) (qmul b x) ≐ qmul (qadd a b) x :=
  (qadd_congr (qmul_commutative _ _) (qmul_commutative _ _)).eqTrans
    ((qmul_add _ _ _).eqSymm.eqTrans (qmul_commutative _ _))

theorem term (u : Γ ⊢[PRAAx] unit A E D N) (v : Γ ⊢[PRAAx] scaled Z X (signed D zero) N)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] qadd (qmul (cell A i k) (cell X k j)) (qmul (cell E i k) (cell Z k j)) ≐
      qmul (delta i k) (cell X k j) := by
  have e := (qmul_congr (.eqRefl (cell E i k)) (entry v hk hj)).eqTrans
    ((commute_nested _ _ _).eqTrans (qmul_associative _ _ _).eqSymm)
  exact (qadd_congr (.eqRefl _) e).eqTrans
    ((distribute _ _ _).eqTrans (qmul_congr (read u hi hk) (.eqRefl _)))

def column : PTm 2 := cell (fstT (var 1)) (var 0) (sndT (var 1))

theorem column_at (X j k : PTm n) :
    Γ ⊢[PRAAx] inst2 column k (pairT X j) ≐ cell X k j := by
  ipra_eval [column,subst_cell]

theorem reconstruct (u : Γ ⊢[PRAAx] unit A E D N) (v : Γ ⊢[PRAAx] scaled Z X (signed D zero) N)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] qadd (cell (rightMap A X N N N) i j) (cell (rightMap E Z N N N) i j) ≐
      recode (cell X i j) := by
  have e := qadd_congr (right_map_cell A X N N N _ _ hi hj) (right_map_cell E Z N N N _ _ hi hj)
  refine (e.eqTrans (paired_sum_add scalarBody scalarBody _ _ _).eqSymm).eqTrans
    (.eqTrans ?_ ((GaussianRationalMatrixFiniteSums.sum_delta column N i (pairT X j) hi).eqTrans
      (recode_congr (column_at _ _ _))))
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [hk] with [u,v,hi,hj] using [subst_unit,subst_scaled,subst_signed,subst_scalarData]
  refine (paired_add_at _ _ _ _ _).eqTrans ((qadd_congr (scalar_body_at _ _ _ _ _)
    (scalar_body_at _ _ _ _ _)).eqTrans ?_)
  exact (term u v hi hj hk).eqTrans ((qmul_congr (.eqRefl _) (column_at _ _ _).eqSymm).eqTrans
    (delta_body_at _ _ _ _).eqSymm)

#print axioms reconstruct

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBezout
