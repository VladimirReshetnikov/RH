import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianMonomialSum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums
import IPRADerivations.Core.LogicTactics

/-! # Sums with strictly positive rotation weights

For an input weight e(i), represent the exponent e(i)+1 by
appending one trailing zero after forming the dense polynomial.
Every term vanishes at the origin. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianMonomialSum

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderLocalPolynomialFold (valueBody)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul evaluate)
open GaussianRationalMatrixFiniteSums (sum_scale_of)
open GaussianRationalReciprocal (power power_succ)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N D x i : PTm n} {g : PTm 2}

def within (g : PTm 2) (D N x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ le (inst2 g (var 0) (Syn.shift x)) (Syn.shift D))
ipra_subst within [Syn.shift_subst,Syn.subst_shift]

def positiveBody (f g : PTm 2) : PTm 2 :=
  qmul (inst2 f (var 0) (fstT (var 1))) (power (sndT (var 1)) (succ (inst2 g (var 0) (fstT (var 1)))))

theorem positive_at (f g : PTm 2) (i x z : PTm n) :
    Γ ⊢[PRAAx] inst2 (positiveBody f g) i (pairT x z) ≐
      qmul (inst2 f i x) (power z (succ (inst2 g i x))) := by
  ipra_eval! [positiveBody,subst_inst2,GaussianRationalHorner.subst_qmul,GaussianRationalReciprocal.subst_power]

theorem positive_row (f : PTm 2) (z : PTm n) (h : Γ ⊢[PRAAx] within g D N x)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] inst2 (positiveBody f g) i (pairT x z) ≐
      qmul z (inst2 valueBody i (pairT (rows f g D N x) z)) := by
  have he : Γ ⊢[PRAAx] le (inst2 g i x) D := by ipra_elim h at i with [hi] using [within]
  refine (positive_at f g i x z).eqTrans ((qmul_congr (.eqRefl _) (power_succ _ _)).eqTrans ?_)
  exact (qmul_associative _ _ _).eqSymm.eqTrans ((qmul_commutative _ _).eqTrans
    (qmul_congr (.eqRefl _) (value_bounded f g D N x z i hi he).eqSymm))

theorem positive_sum (f : PTm 2) (z : PTm n) (h : Γ ⊢[PRAAx] within g D N x) :
    Γ ⊢[PRAAx] sum (positiveBody f g) N (pairT x z) ≐ qmul (evaluate (polynomial f g D N x) z) z := by
  refine (sum_scale_of ?_).eqTrans ((qmul_congr (.eqRefl z) (polynomial_evaluation f g D N x z).eqSymm).eqTrans
    (qmul_commutative _ _))
  ipra_enter [hi] with [h]
  exact positive_row f _ h hi

#print axioms positive_at
#print axioms positive_row
#print axioms positive_sum

end LeanProofs.IPRA.Analysis.GaussianMonomialSum
