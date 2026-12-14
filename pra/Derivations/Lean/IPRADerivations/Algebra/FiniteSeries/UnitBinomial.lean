import IPRADerivations.Algebra.FiniteSeries.Binomial
import IPRADerivations.Algebra.FiniteSeries.CommonPower
import IPRADerivations.Algebra.FiniteSeries.Extend
import IPRADerivations.Combinatorics.BinomialOne

/-! # Binomial expansion about the unit

The summand at index i is the i-th power of the input scaled by
the binomial coefficient. The first two summands account for the
constant and linear terms even when the jet code is unreduced. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Combinatorics.Binomial (binom bden)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_zero' binom_one)
open LeanProofs.IPRA.Analysis.Products (fact)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def unitBinomialData (q F R S N A m : PTm n) :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT N A) m)
omit [Coefficients] in
ipra_subst unitBinomialData

def unitBinomialBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  let m := sndT (sndT (var 1))
  let P := jetPower (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (var 0)
  jetScale (fstT a) (sndT a) (fstT c) (binom m (var 0)) P

theorem unit_binomial_at (q F R S N A m i : PTm n) :
    Γ ⊢[PRAAx] inst2 unitBinomialBody i (unitBinomialData q F R S N A m) ≐
      jetScale q F N (binom m i) (jetPower q F R S N A i) := by
  ipra_eval [unitBinomialBody,unitBinomialData,subst_jetScale,subst_jetPower,binom,bden,fact]

theorem unit_binomial_zero (q F R S N A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] inst2 unitBinomialBody zero (unitBinomialData q F R S N A m) ≐ jetUnit q F R S N :=
  (unit_binomial_at _ _ _ _ _ _ _ _).eqTrans
    ((jet_scale_congr _ _ _ (binom_zero' _) (jet_power_zero _ _ _ _ _ _)).eqTrans
      (jet_unit_one _ _ _ _ _ hq hF hR))

theorem unit_binomial_one (q F R S N A m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] inst2 unitBinomialBody one (unitBinomialData q F R S N A m) ≐
      jetScale q F N m (jetPower q F R S N A one) :=
  (unit_binomial_at _ _ _ _ _ _ _ _).eqTrans (jet_scale_congr _ _ _ (binom_one _ hm) (.eqRefl _))

theorem jet_unit_binomial (q F R S N A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetPower q F R S N (jetAdd q F N (jetUnit q F R S N) A) m ≐
      jetSum unitBinomialBody q F N (succ m) (unitBinomialData q F R S N A m) := by
  refine (jet_power_congr _ _ _ _ _ (jet_add_comm _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  refine (jet_binomial _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  refine jet_sum_congr _ _ _ _ _ _ _ _ ?_
  ipra_enter [_hi] with [hq,hF,hR] using [subst_unitBinomialData,subst_tripleData,subst_jetUnit,pw]
  refine (jet_row_body _ _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (unit_binomial_at _ _ _ _ _ _ _ _).eqSymm)
  refine jet_scale_congr _ _ _ (.eqRefl _) ?_
  refine (jet_mul_comm _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF).eqTrans ?_
  exact (jet_mul_congr _ _ _ _ _ (jet_unit_power _ _ _ _ _ _ hq hF hR) (.eqRefl _)).eqTrans
    (jet_power_unit _ _ _ _ _ _ _ hq hF hR)

#print axioms unit_binomial_at
#print axioms unit_binomial_zero
#print axioms unit_binomial_one
#print axioms jet_unit_binomial

end LeanProofs.IPRA.Algebra.FiniteSeries
