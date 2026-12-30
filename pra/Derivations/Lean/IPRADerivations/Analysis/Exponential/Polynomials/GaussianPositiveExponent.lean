import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianPositiveMonomialSum
import IPRADerivations.Analysis.Exponential.Polynomials.GaussianExponentialFamily
import IPRADerivations.Analysis.Polynomials.Representation.GaussianPolynomialRecovery
import IPRADerivations.Foundations.FiniteQuotient

/-! # The exponential input for positive rotation weights

At each pair (j,i), use an arbitrary sum of terms c(t) z^(1+e(t)).
The maximum e(t) is bounded in terms of the shared input alone.
The count and coefficients can depend on both indices. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianExponentialPolynomialSum

open_ipra

open LeanProofs.IPRA.Foundations.FiniteQuotient (congrInst1)
open GaussianMonomialSum (polynomial polynomial_length positiveBody positive_sum within)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (evaluate hornerF)
open GaussianRationalPolynomialBuffers (higher higher_evaluation append_evaluation)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalTranslation (evaluate_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D R : PTm 1} {g : PTm 2} {i j x : PTm n}

def coefficientsAt (f g : PTm 2) (D R : PTm 1) : PTm 1 :=
  polynomial f g (inst1 D (sndT (sndT (var 0)))) R (var 0)

theorem coefficients_at (f g : PTm 2) (D R : PTm 1) (j i x : PTm n) :
    let y := pairT j (pairT i x)
    Γ ⊢[PRAAx] inst1 (coefficientsAt f g D R) y ≐ polynomial f g (inst1 D x) (inst1 R y) y := by
  intro y
  change Γ ⊢[PRAAx] Syn.subst ![y] (coefficientsAt f g D R) ≐ _
  rw [coefficientsAt,GaussianMonomialSum.subst_polynomial,subst_inst1,subst_sndT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero]
  change Γ ⊢[PRAAx] polynomial f g (inst1 D (sndT (sndT y))) (inst1 R y) y ≐ _
  ipra_congr (polynomial f g (var 0) (var 1) (var 2) : PTm 3)
    with [congrInst1 D (snd_pair j (pairT i x)).sndE,.eqRefl (inst1 R y),.eqRefl y]

theorem positive_exponent (f : PTm 2) (z : PTm n)
    (h : Γ ⊢[PRAAx] within g (inst1 D x) (inst1 R (pairT j (pairT i x))) (pairT j (pairT i x))) :
    let y := pairT j (pairT i x)
    Γ ⊢[PRAAx] evaluate (exponent (higher (coefficientsAt f g D R)) (succ (inst1 D x)) j i x) z ≐
      sum (positiveBody f g) (inst1 R y) (pairT y z) := by
  intro y
  have eq := coefficients_at (Γ := Γ) f g D R j i x
  have len := (congrFst eq).eqTrans (polynomial_length _ _ _ _ _)
  refine (append_evaluation _ z).eqTrans (Prf.eqTrans (qmul_congr ?_ (.eqRefl z)) (positive_sum f z h).eqSymm)
  exact (higher_evaluation _ _ _ z).eqTrans
    ((congrAp3 hornerF len.eqSymm (.eqRefl _) (.eqRefl z)).eqTrans (evaluate_congr eq (.eqRefl z)))

#print axioms coefficients_at
#print axioms positive_exponent

end LeanProofs.IPRA.Analysis.GaussianExponentialPolynomialSum
