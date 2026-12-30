import IPRADerivations.Analysis.Polynomials.Evaluation.Circle.GaussianDyadicOrbitTotal
import IPRADerivations.Analysis.Polynomials.RootFinding.BalancedRadius.GaussianBalancedRadiusArithmetic
import IPRADerivations.Core.EvalTactics

/-! # Computing a common rotation precision for a finite family

Choose the number of samples from the degree. A single pass
over the coefficients gives sufficient precision for every
polynomial, including those with a small constant term. -/

set_option autoImplicit false
set_option maxHeartbeats 1420000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalOrbitMoments

open_ipra

open GaussianBalancedRadiusSyntax (unit unit_positive subst_unit)
open GaussianRootSchedule (binaryLength binary_length_correct subst_binaryLength)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M i A : PTm n}

def lossBody (C : PTm 2) : PTm 2 :=
  let p := fstT (var 1)
  orbitLoss (inst2 C (var 0) (sndT (var 1))) (fstT p) (sndT p)

def sharedPrecision (C : PTm 2) (M x d k Q : PTm n) :=
  binaryLength (num 4*unit k*unit k + ap2 (sumF (lossBody C)) M (pairT (pairT d k) x)*Q)

ipra_subst sharedPrecision [subst_binaryLength,PTm.subst_add,PTm.subst_num,PTm.subst_mul,
  subst_unit,subst_ap2,subst_pairT]

theorem loss_at (C : PTm 2) (i x d k : PTm n) :
    Γ ⊢[PRAAx] inst2 (lossBody C) i (pairT (pairT d k) x) ≐ orbitLoss (inst2 C i x) d k := by
  ipra_eval! [lossBody,subst_orbitLoss,subst_inst2]

theorem samples_exceed_degree (d : PTm n) :
    Γ ⊢[PRAAx] lt d (unit (succ (binaryLength d))) :=
  lt_of_le_of_lt (binary_length_correct d).andE₁
    (GaussianBalancedRadiusArithmetic.unit_strict _ _ (le_refl _))

theorem shared_fine (C : PTm 2) (M x d k Q : PTm n) :
    Γ ⊢[PRAAx] le (num 4*unit k*unit k) (unit (sharedPrecision C M x d k Q)) :=
  le_trans (le_add_right _ _) (binary_length_correct _).andE₁

theorem shared_loss (C : PTm 2) (x d k Q : PTm n) (ha : Γ ⊢[PRAAx] le one A)
    (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] le (orbitLoss (inst2 C i x) d k * Q)
      (unit (succ k)*A*unit (sharedPrecision C M x d k Q)) := by
  have cap := le_congr (loss_at C i x d k) (.eqRefl _)
    (sum_term_le (lossBody C) (x := pairT (pairT d k) x) hi)
  have total : Γ ⊢[PRAAx] le (orbitLoss (inst2 C i x) d k * Q)
      (unit (sharedPrecision C M x d k Q)) :=
    le_trans (mul_le_mul_right Q cap) (le_trans (le_add_left _ _) (binary_length_correct _).andE₁)
  exact le_trans total (le_congr (one_mul _) (.eqRefl _)
    (mul_le_mul_right _ (Common.one_le_mul _ _ (unit_positive (succ k)) ha)))

#print axioms loss_at
#print axioms samples_exceed_degree
#print axioms shared_fine
#print axioms shared_loss

end LeanProofs.IPRA.Analysis.GaussianRationalOrbitMoments
