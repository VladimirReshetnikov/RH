import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianPositiveMatrixRotation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRectangularTrace

/-! # A trace polynomial for the exponential argument

For arbitrary matrices X and W each row of the exponential family
evaluates at tr(X(z) W). The coefficient width depends only on the
dimensions, with no need for a nonzero evaluation point. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianMatrixRotation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMatrixTrace (tr)
open GaussianRationalRightMapRank (rightMap)
open GaussianExponentialPolynomialSum (exponent)
open GaussianMonomialSum (positiveBody positive_at)
open GaussianRationalHorner (evaluate qmul)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalReciprocal (powerF)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B : PTm 1} {a b : PTm n}

theorem trace_term (X W : PTm 1) (j i x z : PTm n)
    (ha : Γ ⊢[PRAAx] lt a (inst1 A x)) (hb : Γ ⊢[PRAAx] lt b (inst1 B x)) :
    let y := pairT j (pairT i x)
    Γ ⊢[PRAAx] inst2 (positiveBody (coefficient X W B) (weight B)) (inst1 B x*a+b) (pairT y z) ≐
      qmul (cell (twist (inst1 X y) (inst1 A x) (inst1 B x) z) a b) (cell (inst1 W y) b a) := by
  intro y
  have p := div_mod_unique_at (Common.pos_of_one_le (le_trans (Common.one_le_succ _) hb))
    (.eqRefl (inst1 B x*a+b)) hb
  have e := (weight_at B j i x _).eqTrans (congrAdd p.andE₁ p.andE₂)
  refine (positive_at _ _ _ _ _).eqTrans ((qmul_congr (coefficient_at X W B j i x a hb)
    (congrAp2 powerF (congrSucc e) (.eqRefl z))).eqTrans ?_)
  exact (qmul_commutative _ _).eqTrans ((qmul_associative _ _ _).eqSymm.eqTrans
    (qmul_congr (twist_at _ _ ha hb).eqSymm (.eqRefl _)))

def traceCoefficients (X W A B : PTm 1) := generator (coefficient X W B) A B

theorem trace_exponent (X W A B : PTm 1) (j i x z : PTm n) :
    let y := pairT j (pairT i x)
    let r := inst1 A x
    let s := inst1 B x
    Γ ⊢[PRAAx] evaluate (exponent (traceCoefficients X W A B) (succ (inst1 (bound A B) x)) j i x) z ≐
      tr (rightMap (twist (inst1 X y) r s z) (inst1 W y) r s r) r := by
  dsimp only
  refine (rectangle_exponent _ _ _ _ _ _ _).eqTrans (trace_of_rectangle ?_)
  unfold reads readsAt
  ipra_enter [ha,hb]
  exact trace_term X W _ _ _ _ ha hb

#print axioms trace_term
#print axioms trace_exponent

end LeanProofs.IPRA.Analysis.GaussianMatrixRotation
