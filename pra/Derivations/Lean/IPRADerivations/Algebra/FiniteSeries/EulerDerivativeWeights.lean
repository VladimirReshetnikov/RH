import IPRADerivations.Algebra.FiniteSeries.EulerClearedExponential
import IPRADerivations.Algebra.DividedPowers.DerivativeWeights
import IPRADerivations.Algebra.FiniteSeries.ScaleResidue
import IPRADerivations.Algebra.FiniteSeries.DilationWeights

/-! # Read the derivative of a cleared exponential by degree -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open LeanProofs.IPRA.Algebra.DividedPowers.Cleared (derivative_weight_one)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem order_derivative_eq (p k F R S X d L A : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let q := pw p k
    let N := wordLength d L
    Γ ⊢[PRAAx] orderDerivative p k F R S X d L A ≐
      jetScale q F N p (jetAct q F R S N (coeffPower q F R S X (p+one)) (wordEuler q F d L A)) := by
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  refine (jet_scale_residue _ _ _ _ _ _ pos (derivative_weight_one p k hp)).eqTrans ?_
  refine jet_scale_congr _ _ _ (.eqRefl _) (jet_act_congr _ _ _ _ _ ?_ (.eqRefl _))
  ipra_rw [Common.mul_one_right] using [subst_coeffPower]

theorem cleared_derivative_at (p k F R S X d L A i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    let q := pw p k
    let j := quo i (wordBlock d L)
    Γ ⊢[PRAAx] entry (clearedDerivative p k F R S X d L A) i ≐
      coeffScale q F (p * (j * pw p (monus j two)))
        (coeffMul q F R S (coeffPower q F R S X (p+one)) (entry A i)) := by
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  refine (entry_congr (order_derivative_eq _ _ _ _ _ _ _ _ _ hp) (.eqRefl _)).eqTrans ?_
  refine (jet_scale_at _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (scale_mul _ _ _ _ _ pos))
  refine scalar_right_congr _ _ _ (Prf.eqTrans ?_ (scale_mul _ _ _ _ _ pos))
  refine (jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (word_euler_at _ _ _ _ _ _ hi)).eqTrans ?_
  refine (coeff_scalar_right _ _ _ _ _ _ _ pos hF).eqTrans (scalar_right_congr _ _ _ ?_)
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) (offset_dilation_at _ _ _ _ _ _ _ _ hi)).eqTrans
    (coeff_scalar_right _ _ _ _ _ _ _ pos hF)

theorem cleared_derivative_weights (p k F R S X d L A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    let q := pw p k
    let C := coeffPower q F R S X (p+one)
    Γ ⊢[PRAAx] clearedDerivative p k F R S X d L A ≐
      degreeWeights derivativeWeight q F d L (jetAct q F R S (wordLength d L) C A) p := by
  dsimp only
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hp,hF] using [subst_clearedDerivative,subst_degreeWeights,subst_jetAct,
    subst_wordLength,subst_coeffPower,subst_prime,pw]
  ipra_scope i sh Δ shifting [p,k,F,R,S,X,d,L,A]
  let q := pw p' k'
  let C := coeffPower q F' R' S' X' (p'+one)
  have left := cleared_derivative_at p' k' F' R' S' X' d' L' A' i hp hF hi
  have right := degree_weight_at derivativeWeight q F' d' L'
    (jetAct q F' R' S' (wordLength d' L') C A') p' i hi
  have act := jet_act_at q F' R' S' (wordLength d' L') C A' i hi
  refine left.eqTrans (Prf.eqTrans ?_ right.eqSymm)
  refine Prf.eqTrans ?_ (scalar_right_congr _ _ _ act).eqSymm
  ipra_rw [derivative_weight_at] using [subst_coeffScale]

#print axioms order_derivative_eq
#print axioms cleared_derivative_at
#print axioms cleared_derivative_weights

end LeanProofs.IPRA.Algebra.FiniteSeries
