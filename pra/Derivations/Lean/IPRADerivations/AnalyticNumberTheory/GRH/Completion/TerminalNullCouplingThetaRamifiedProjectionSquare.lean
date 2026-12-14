import IPRADerivations.Algebra.FiniteSeries.FrobeniusSquare
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFunctionalBranches
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelScalar

/-! # Restore the quadratic term of the projected ramified logarithm

The two surviving higher powers are Y^(p+1) and Y^(2p).
Adding the degree-two monomial with coefficient γ = 2A gives
the raw ramified square. Halving takes place at the next stage. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Primes (prime)
open Coefficients
open HeckeColengthResidueSums (scalarVector subst_scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem ramified_raw_series_terms (p I d A Y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hI : Γ ⊢[PRAAx] le one I)
    (low : Γ ⊢[PRAAx] jetVanish p I (succ d) Y one)
    (eq : Γ ⊢[PRAAx] Y ≐ jetAdd p I (succ d) (indeterminateJet p I zero zero (succ d))
      (jetPower p I zero zero (succ d) Y p)) :
    let γ := scalarVector p I two A
    let N := succ d
    let act := jetAct p I zero zero N
    let add := jetAdd p I N
    let power := jetPower p I zero zero N Y
    Γ ⊢[PRAAx] add (add (act (scalarVector p I two γ) (power (p+one)))
      (act (scalarVector p I (pred p) γ) (power (two*p)))) (jetMonomial p I N two γ) ≐
      CurveBranch.ramified.rawSeries p I d γ (unit (monicPacket p I zero zero)) := by
  let γ := scalarVector p I two A
  have pos := le_trans Common.one_le_two hp.andE₁
  have hR := pw_one_le pos I
  have fixed : Γ ⊢[PRAAx] coeffMul p I zero zero (coeffUnit p I zero zero) γ ≐ γ := by
    refine (monic_unit_action _ _ _ _ _ hp.andE₁ hI hR).eqTrans ?_
    refine (scale_mul _ _ _ _ _ pos).eqTrans ?_
    ipra_rw [one_mul] using [subst_scalarVector]
  refine (jet_add_comm _ _ _ _ _).eqTrans ((jet_add_assoc _ _ _ _ _ _ pos).eqSymm.eqTrans ?_)
  refine Prf.eqTrans ?_ (linear_frobenius_square p I zero zero d γ Y hp hI hR low eq)
  exact jet_add_congr _ _ _ (jet_add_congr _ _ _
    (jet_monomial_congr _ _ _ (.eqRefl _) fixed.eqSymm) (.eqRefl _)) (.eqRefl _)

theorem ramified_raw_series_of_reduction (p I d A Y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hI : Γ ⊢[PRAAx] le one I)
    (read : Γ ⊢[PRAAx] Y ≐ linearFrobeniusSeries p I zero zero d (unit (monicPacket p I zero zero)) one) :
    let γ := scalarVector p I two A
    let N := succ d
    let act := jetAct p I zero zero N
    let add := jetAdd p I N
    let power := jetPower p I zero zero N Y
    Γ ⊢[PRAAx] add (add (act (scalarVector p I two γ) (power (p+one)))
      (act (scalarVector p I (pred p) γ) (power (two*p)))) (jetMonomial p I N two γ) ≐
      CurveBranch.ramified.rawSeries p I d γ (unit (monicPacket p I zero zero)) := by
  have hR := pw_one_le (le_trans Common.one_le_two hp.andE₁) I
  have lin := linear_frobenius_series p I zero zero d (unit (monicPacket p I zero zero))
    one hp hI hR (le_refl _)
  ipra_rw [read] using [subst_jetAdd,subst_jetAct,subst_jetPower]
  refine ramified_raw_series_terms _ _ _ _ _ hp hI lin.andE₁ (lin.andE₂.eqTrans ?_)
  exact jet_add_congr _ _ _ (indeterminate_power _ _ _ _ _ _ hp.andE₁ hI hR)
    (jet_power_congr _ _ _ _ _ (.eqRefl _) (Common.pw_one _))

#print axioms ramified_raw_series_terms
#print axioms ramified_raw_series_of_reduction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
