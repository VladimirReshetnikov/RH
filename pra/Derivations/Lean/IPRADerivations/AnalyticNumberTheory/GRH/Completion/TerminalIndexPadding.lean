import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexVolume
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalThetaMetric

/-! Reserve a full extra coefficient width for a local basis change.
Multiplication by the constant one realizes the same padded matrix
without assumptions on the original stored coefficient lengths. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalHorner (horner_canonical)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianScalarDeterminant (evaluated_lookup)
open RationalGaussianEmbedding (scalarOne embed_one)
open RationalPolynomialDeterminantTermsGaussianEmbedding (table_cell)
open RationalPolynomialProductGaussianEmbedding (product)
open TerminalCrossPolynomial (value)
open TerminalCrossStack (stack adjoint at_adjoint at_stack)
open TerminalIndexSplit (tableAt)
open TerminalThetaMetric (constant at_constant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def widen (C d : PTm n) := product C (constant scalarOne d) d d

def padBody : PTm 3 := widen (cell (fstT (var 2)) (var 0) (var 1)) (sndT (var 2))

def pad (P d h k : PTm n) := table padBody h k (pairT P d)

ipra_subst widen
ipra_subst pad

theorem widened (C d z : PTm n) :
    Γ ⊢[PRAAx] value (widen C d) (d+d) z ≐ value C d z := by
  have u := (at_constant (Γ := Γ) scalarOne d z).eqTrans embed_one
  exact (TerminalCrossPolynomial.mul C (constant scalarOne d) d d z).eqTrans
    ((qmul_congr (.eqRefl _) u).eqTrans (qmul_one_right _ (horner_canonical _ _ _)))

theorem padded (P d h k z i j : PTm n) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] value (cell (pad P d h k) i j) (d+d) z ≐ value (cell P i j) d z := by
  have e : Γ ⊢[PRAAx] cell (pad P d h k) i j ≐ widen (cell P i j) d := by
    refine (table_lookup padBody h k (pairT P d) i j hi hj).eqTrans ?_
    ipra_eval [padBody]
  exact (TerminalCrossPolynomial.congr e).eqTrans (widened _ _ _)

theorem read_left (P d h k z i j : PTm n) (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] cell (adjoint (pad P d h k) (d+d) h k z) i j ≐ value (cell P j i) d z :=
  (at_adjoint _ _ _ _ _ _ _ hi hj).eqTrans (padded P d h k z j i hj hi)

theorem read_right (P d h k z i j : PTm n) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (stack false (pad P d h k) (d+d) h k z) i j ≐ value (cell P i j) d z :=
  (at_stack false _ _ _ _ _ _ _ hi hj).eqTrans (padded P d h k z i j hi hj)

theorem read_basis (A k d z i j : PTm n) (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (tableAt A k d z) i j ≐ value (cell A i j) d z :=
  (evaluated_lookup _ _ _ _ _ hi hj).eqTrans (evaluate_congr (table_cell _ _ _ _ _ hi hj) (.eqRefl _))

#print axioms padded
#print axioms read_left
#print axioms read_right
#print axioms read_basis

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
