import IPRADerivations.Algebra.FiniteSeries.ModulusPeriod
import IPRADerivations.Foundations.DyadicGain

/-! # Dividing finite jets by a series with constant coefficient one

At precision N the exponent q^N suffices to kill the nonconstant
part of the denominator. Its preceding power therefore realizes
the inverse using only operations on finite jets. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.DyadicGain (amplitude_absorb)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def jetQuotient (q F R S N Y T : PTm n) :=
  jetMul q F R S N (jetPower q F R S N T (pred (pw q N))) Y
omit [Coefficients] in
ipra_subst jetQuotient [subst_jetMul,subst_jetPower,pw]

variable [ModularCoefficients]

theorem jet_inverse_power_mul (q F R S N T : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (fixedT : Γ ⊢[PRAAx] jetMul q F R S N T (jetUnit q F R S N) ≐ T)
    (initT : Γ ⊢[PRAAx] entry T zero ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetPower q F R S N T (pred (pw q N))) T ≐ jetUnit q F R S N := by
  have pos := Common.pos_of_one_le (pw_one_le (le_trans Common.one_le_two hq) N)
  refine (jet_power_succ _ _ _ _ _ _ _).eqSymm.eqTrans ?_
  exact (jet_power_congr _ _ _ _ _ (.eqRefl _) pos.eqSymm).eqTrans
    (jet_modulus_period _ _ _ _ _ _ _ hq hF hR fixedT initT (amplitude_absorb N))

theorem jet_quotient_mul (q F R S N Y T : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (fixedY : Γ ⊢[PRAAx] jetMul q F R S N Y (jetUnit q F R S N) ≐ Y)
    (fixedT : Γ ⊢[PRAAx] jetMul q F R S N T (jetUnit q F R S N) ≐ T)
    (initT : Γ ⊢[PRAAx] entry T zero ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] jetMul q F R S N T (jetQuotient q F R S N Y T) ≐ Y := by
  have pos := le_trans Common.one_le_two hq
  unfold jetQuotient
  refine (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  have inv := jet_inverse_power_mul _ _ _ _ _ _ hq hF hR fixedT initT
  refine (jet_mul_congr _ _ _ _ _ ((jet_mul_comm _ _ _ _ _ _ _ pos hF).eqTrans inv) (.eqRefl _)).eqTrans ?_
  exact (jet_mul_comm _ _ _ _ _ _ _ pos hF).eqTrans fixedY

theorem jet_quotient_of_mul (q F R S N Y T A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (fixedA : Γ ⊢[PRAAx] jetMul q F R S N A (jetUnit q F R S N) ≐ A)
    (fixedT : Γ ⊢[PRAAx] jetMul q F R S N T (jetUnit q F R S N) ≐ T)
    (initT : Γ ⊢[PRAAx] entry T zero ≐ coeffUnit q F R S)
    (eq : Γ ⊢[PRAAx] Y ≐ jetMul q F R S N T A) :
    Γ ⊢[PRAAx] jetQuotient q F R S N Y T ≐ A := by
  unfold jetQuotient
  refine (jet_mul_congr _ _ _ _ _ (.eqRefl _) eq).eqTrans ?_
  refine (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  have inv := jet_inverse_power_mul _ _ _ _ _ _ hq hF hR fixedT initT
  exact (jet_mul_congr _ _ _ _ _ inv (.eqRefl _)).eqTrans
    ((jet_mul_comm _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF).eqTrans fixedA)

#print axioms jet_inverse_power_mul
#print axioms jet_quotient_mul
#print axioms jet_quotient_of_mul

end LeanProofs.IPRA.Algebra.FiniteSeries
