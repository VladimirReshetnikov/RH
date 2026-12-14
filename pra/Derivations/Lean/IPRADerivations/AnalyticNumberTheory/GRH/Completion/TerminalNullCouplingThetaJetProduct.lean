import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetTotal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetOrder

/-! When N coefficients fit below the first omitted order, the scaled exponential splits as a full product. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open Primes (prime)
open TerminalJetExponential (scales)
open HeckeColengthResidueSums (scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_exponential_product (p k F R S X U D I C d N A E a m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] scales p D I C)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (root : Γ ⊢[PRAAx] monicPower (pw p k) F R S X D ≐ scalarVector (pw p k) F p U)
    (h : Γ ⊢[PRAAx] le (m+m) d)
    (hA : Γ ⊢[PRAAx] jetVanish (pw p k) F N A a)
    (hE : Γ ⊢[PRAAx] jetVanish (pw p k) F N E a)
    (hN : Γ ⊢[PRAAx] le N (a * succ m)) :
    let q := pw p k
    let B := jetPerturbation p k F R S X I N E
    Γ ⊢[PRAAx] jetExponential p k F R S X d N (jetAdd q F N A B) m ≐
      jetMul q F R S N (jetExponential p k F R S X d N A m)
        (jetCorrection p k F R S X U C N E m) := by
  intro q B
  refine (jet_exponential_sum p k F R S X U D I C d N A E m hp hs hq hF hR root h).eqTrans ?_
  exact jet_triangle_product _ _ _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF hN
    (jet_main_graded p k F R S X d N A a m hA) (jet_residual_graded p k F R S X U C N E a m hE)

theorem jet_transfer_prefactor (W : PTm n) (p k F R S X U D I C d N A E a m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] scales p D I C)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (root : Γ ⊢[PRAAx] monicPower (pw p k) F R S X D ≐ scalarVector (pw p k) F p U)
    (h : Γ ⊢[PRAAx] le (m+m) d)
    (hA : Γ ⊢[PRAAx] jetVanish (pw p k) F N A a)
    (hE : Γ ⊢[PRAAx] jetVanish (pw p k) F N E a)
    (hN : Γ ⊢[PRAAx] le N (a * succ m)) :
    let q := pw p k
    let B := jetPerturbation p k F R S X I N E
    Γ ⊢[PRAAx] jetMul q F R S N W (jetExponential p k F R S X d N (jetAdd q F N A B) m) ≐
      jetMul q F R S N (jetMul q F R S N W (jetCorrection p k F R S X U C N E m))
        (jetExponential p k F R S X d N A m) := by
  intro q B
  have split := jet_exponential_product p k F R S X U D I C d N A E a m hp hs hq hF hR root h hA hE hN
  exact (jet_mul_congr _ _ _ _ _ (.eqRefl W)
    (split.eqTrans (jet_mul_comm _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF))).eqTrans
      (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqSymm

#print axioms jet_exponential_product
#print axioms jet_transfer_prefactor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
