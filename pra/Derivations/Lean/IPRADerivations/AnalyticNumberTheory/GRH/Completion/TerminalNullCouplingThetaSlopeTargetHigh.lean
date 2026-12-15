import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSlopeProgram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelScalar
import IPRADerivations.Algebra.FiniteSeries.DegreeClassProduct

/-! # High slope coefficients from the translated X coordinate

Above the quadratic correction, the slope coefficient is −p V[j−1].
The cleared equation for V supplies (j−1)V[j−1] = p X[j−2].
The shift of two in the coefficient index also shifts the selected
class from p+1 to p−1. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Analysis.RationalArithmetic (select_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence_decode)
open Primes (prime)
open Coefficients
open HeckeColengthResidueSums (scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem cleared_v_step (p k D R S d a i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hi : Γ ⊢[PRAAx] le one i) (hd : Γ ⊢[PRAAx] lt i d) :
    let q := pw p k
    let C := clearedCurve p k D R S a (coeffZero q D) d
    Γ ⊢[PRAAx] coeffScale q D (succ i) (inst2 readV (succ i) C) ≐
      coeffScale q D p (entry (translatedX p k D R S d a) i) := by
  intro q C
  let b := coeffZero q D
  have pos := le_trans Common.one_le_two hq
  have step := cleared_curve_step p k D R S a b d i hp hq hD hR (scalar_zero_vec _ _ _) hd
  have vanish := (congrInst2 constantBody (Common.pos_of_one_le hi) (.eqRefl (constantData q D b))).eqTrans
    (constant_succ _ _ _ _)
  refine ((snd_pair _ _).fstE.eqSymm.eqTrans step.sndE.fstE).eqTrans ?_
  refine (scalar_sum_vec _ _ _ _ _ pos).eqTrans ?_
  refine (sum_congr _ _ ((scalar_right_congr _ _ _ vanish).eqTrans (scalar_zero_vec _ _ _)) (.eqRefl _)).eqTrans ?_
  exact (zero_scalar _ _ _ _ pos).eqTrans
    (scalar_right_congr _ _ _ (sequence_decode readX (lt_of_lt_of_le hd (le_succ_self _))).eqSymm)

theorem slope_coefficient_high (p k D R S d a h j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hj : Γ ⊢[PRAAx] lt two j) (hd : Γ ⊢[PRAAx] le j d) :
    let q := pw p k
    Γ ⊢[PRAAx] coeffScale q D (p * pred j) (inst2 slopeBody j (slopeData p k D R S d a h)) ≐
      coeffScale q D (pred q * pw p (succ two)) (entry (translatedX p k D R S d a) (monus j two)) := by
  intro q
  let i := monus j two
  let C := clearedCurve p k D R S a (coeffZero q D) d
  have pos := le_trans Common.one_le_two hq
  have index : Γ ⊢[PRAAx] j ≐ succ (succ i) :=
    (eq_add_of_le (le_of_lt hj)).eqTrans (by dsimp only [i]; ipra_ring)
  have prev := (congrPred index).eqTrans (pred_succ _)
  have live := le_trans (le_succ_self (succ i)) (le_congr index (.eqRefl _) hd)
  have step := cleared_v_step p k D R S d a i hp hq hD hR (Common.one_le_monus_of_lt _ _ hj) live
  have high : Γ ⊢[PRAAx] inst2 slopeBody j (slopeData p k D R S d a h) ≐
      coeffScale q D (p * pred q) (inst2 readV (succ i) C) := by
    have hj₀ : Γ ⊢[PRAAx] lt zero j := lt_of_le_of_lt (zero_le _) hj
    refine (slope_coefficient _ _ _ _ _ _ _ _ _).eqTrans ?_
    refine (sum_congr _ _ (select_zero _ _ _ (eqb_of_ne (Order.ne_symm (Common.ne_of_lt hj₀))))
      (select_zero _ _ _ (eqb_of_ne (Order.ne_symm (Common.ne_of_lt hj))))).eqTrans ?_
    refine (add_comm_vec _ _ _ _).eqTrans ((zero_scalar _ _ _ _ pos).eqTrans ?_)
    exact scalar_right_congr _ _ _ (congrInst2 readV prev (.eqRefl _))
  have left : Γ ⊢[PRAAx] p * pred j * (p * pred q) ≐ (pred q * (p * p)) * succ i := by
    ipra_rw [prev]
    ipra_ring
  have right : Γ ⊢[PRAAx] pred q * (p * p) * p ≐ pred q * pw p (succ two) := by
    ipra_rw [pw_succ,Common.pw_two]
    ipra_ring
  refine (scalar_right_congr _ _ _ high).eqTrans ((scale_mul _ _ _ _ _ pos).eqTrans ?_)
  ipra_rw [left] using [subst_coeffScale]
  refine (scale_mul _ _ _ _ _ pos).eqSymm.eqTrans ((scalar_right_congr _ _ _ step).eqTrans ?_)
  refine (scale_mul _ _ _ _ _ pos).eqTrans ?_
  ipra_rw [right] using [subst_coeffScale]

theorem slope_target_high (p k D I R S d a h j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hI : Γ ⊢[PRAAx] le one I) (hj : Γ ⊢[PRAAx] lt p j) (hd : Γ ⊢[PRAAx] le j d) :
    let q := pw p k
    let X := generatorPower q D R S j
    let A := congruencePart q D (succ d) I (pred p) (translatedX p k D R S d a)
    Γ ⊢[PRAAx] scalarVector q D (p * pred j) (slopeTarget q p D R S I (slopeData p k D R S d a h) j) ≐
      scalarVector q D (pred q) (scalarVector q D (pw p (succ two))
        (monicMul q D R S X (entry A (monus j two)))) := by
  intro q X A
  have pos := le_trans Common.one_le_two hq
  have hj₂ := lt_of_le_of_lt hp.andE₁ hj
  have row := slope_coefficient_high p k D R S d a h j hp hq hD hR hj₂ hd
  have index := (eq_add_of_le (le_of_lt hj₂)).eqTrans (add_comm _ _)
  have shift : Γ ⊢[PRAAx] succ p ≐ pred p + two :=
    (congrSucc (prime_eq_succ_pred hp)).eqTrans (by ipra_ring)
  have live := Common.lt_succ_of_le (le_trans (Common.monus_le_self j two) hd)
  exact (degree_class_product_transfer q D R S (succ d) I (monus j two) (pred p) two j
    (succ p) X _ _ _ _ pos hD hI live index shift row).eqTrans (scale_mul _ _ _ _ _ pos).eqSymm

#print axioms slope_coefficient_high
#print axioms slope_target_high

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
