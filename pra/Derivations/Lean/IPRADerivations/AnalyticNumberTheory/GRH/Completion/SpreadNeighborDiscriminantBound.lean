import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborCoprimeClearing
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborSourceLift

/-! The denominator of a marked inverse is controlled by the source
discriminant. For XG = I, X* T X = D S and A* S = Δ I one has
(X A)* T = Δ D G. The integral forward map, trace dual and target
pairings thus give integral entries of Δ D G. -/

set_option autoImplicit false
set_option maxHeartbeats 165000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborDiscriminantBound

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRightMapRank (rightMap right_map_cell)
open GaussianRationalRightInverseRank (identityCells)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData deltaBody delta_body_at sum_delta)
open GaussianRationalFiniteSum (sum_multiply multiply_body_at sum_congr_bounded)
open GaussianTranslatedNonconstant (recode_congr)
open SourceCoefficientReductionSignedScalar (signed)
open SpreadOrthogonalProjector (adjoint)
open SpreadMatrixTrace (same post read)
open SpreadNeighborTraceForm (pull)
open SpreadNeighborTraceScale (scaled after times entry)
open SpreadNeighborIntegral (integral integer)
open SpreadNeighborIntegralBasis (Basis)
open SpreadNeighborTraceProducts (agrees evaluate)
open SpreadNeighborClearing (clear)
open SpreadNeighborBezout (column column_at)
open SpreadNeighborDiscriminantMatrix (diagonal subst_diagonal diagonal_at)
open SpreadNeighborDiscriminantDual (dual)
open SpreadNeighborCoprimeClearing (replace)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {B : Basis} {A N S T U D Δ X G i f y t j : PTm n}

theorem diagonal_entry (s G : PTm n) (ht : Γ ⊢[PRAAx] lt t N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (rightMap (diagonal s N) G N N N) t j ≐ qmul s (cell G t j) := by
  refine (right_map_cell _ _ _ _ _ _ _ ht hj).eqTrans (Prf.eqTrans ?_
    ((sum_multiply (GaussianRationalMatrixFiniteSums.deltaBody column) s N (pairT t (pairT G j))).eqTrans
      ((qmul_congr (.eqRefl _) ((GaussianRationalMatrixFiniteSums.sum_delta column N t (pairT G j) ht).eqTrans
        (recode_congr (column_at _ _ _)))).eqTrans (qmul_recode_right _ _))))
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [hk] with [ht] using [subst_scalarData,subst_diagonal]
  refine (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (diagonal_at _ ht hk) (.eqRefl _)).eqTrans
    ((qmul_associative _ _ _).eqTrans (Prf.eqTrans ?_ (multiply_body_at _ _ _ _).eqSymm)))
  exact qmul_congr (.eqRefl _) ((qmul_congr (.eqRefl _) (column_at _ _ _).eqSymm).eqTrans
    (GaussianRationalMatrixFiniteSums.delta_body_at _ _ _ _).eqSymm)

theorem multiple (hd : Γ ⊢[PRAAx] le one D)
    (v : Γ ⊢[PRAAx] agrees B T N D i f y) (hx : Γ ⊢[PRAAx] integral X N)
    (a : Γ ⊢[PRAAx] identityCells (rightMap X G N N N) N)
    (h : Γ ⊢[PRAAx] same (pull T X N) U N N)
    (g : Γ ⊢[PRAAx] scaled U S (signed D zero) N)
    (b : Γ ⊢[PRAAx] dual A S Δ N)
    (ht : Γ ⊢[PRAAx] lt t N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] integer (qmul (signed Δ zero) (clear (cell G t j) D)) := by
  have z := (evaluate hd v (SpreadNeighborIntegralProduct.matrix hx b.andE₁) ht hj).andE₁
  have e := read (SpreadNeighborSourceLift.lifted_adjoint A a h) ht hj
  have m := entry (times G (after (adjoint A N N) g)) ht hj
  have r := (read (post G N b.andE₂) ht hj).eqTrans (diagonal_entry _ _ ht hj)
  refine replace (e.eqTrans (m.eqTrans ((qmul_congr (.eqRefl _) r).eqTrans ?_))) z
  exact (commute_nested _ _ _).eqTrans (qmul_congr (.eqRefl _) (qmul_commutative _ _))

#print axioms multiple

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborDiscriminantBound
