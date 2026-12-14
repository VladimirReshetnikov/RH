import IPRADerivations.Algebra.FiniteSeries.ActionAdd
import IPRADerivations.Algebra.FiniteSeries.FactorActions
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrobenius
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetSplit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaWeightProduct

/-! Split one binomial cell into two ordinary exponential terms.

Each factor has its own clearing degree, twice its exponential
order. The parameter power splits by addition of orders, and
the binomial coefficient is absorbed by the two rational weights. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Combinatorics.Binomial (binom bden)
open LeanProofs.IPRA.Analysis.Products (fact)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_piece_product (p k F R S X N A B m i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (e : Γ ⊢[PRAAx] m ≐ i+j) :
    let q := pw p k
    let mul := jetMul q F R S N
    Γ ⊢[PRAAx] jetPiece p k F R S X (m+m) N m (jetScale q F N (binom m i) (mul A B)) ≐
      mul (jetPiece p k F R S X (i+i) N i A) (jetPiece p k F R S X (j+j) N j B) := by
  intro q mul
  have pos := le_trans Common.one_le_two hq
  ipra_rw [e] using [subst_jetPiece,subst_jetScale,binom,bden,fact]
  refine (jet_scale_congr _ _ _ (.eqRefl _) (jet_act_scale _ _ _ _ _ _ _ _ pos hF)).eqTrans ?_
  have powers : Γ ⊢[PRAAx] monicPower q F R S X ((p+one)*(i+j)) ≐
      monicMul q F R S (monicPower q F R S X ((p+one)*i)) (monicPower q F R S X ((p+one)*j)) := by
    ipra_rw [mul_add (p+one) i j] using [subst_monicPower]
    exact monic_power_add _ _ _ _ _ _ _ hq hF hR
  have separate := (jet_act_congr q F R S N powers (.eqRefl (mul A B))).eqTrans
    (jet_factor_action _ _ _ _ _ _ _ _ _ hq hF hR)
  refine (jet_scale_congr _ _ _ (.eqRefl _) (jet_scale_congr _ _ _ (.eqRefl _) separate)).eqTrans ?_
  exact jet_factor_scale _ _ _ _ _ _ _ _ _ _ _ pos hF (weight_product p k i j hp)

theorem jet_main_product (p k F R S X N A B m i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hi : Γ ⊢[PRAAx] le i m) :
    let q := pw p k
    let j := monus m i
    Γ ⊢[PRAAx] jetPiece p k F R S X (m+m) N m (jetCell q F R S N A B m i) ≐
      jetMul q F R S N (jetMainTerm p k F R S X (i+i) N A i)
        (jetMainTerm p k F R S X (j+j) N B j) :=
  jet_piece_product p k F R S X N _ _ m i (monus m i) hp hq hF hR (eq_add_of_le hi)

#print axioms jet_piece_product
#print axioms jet_main_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
