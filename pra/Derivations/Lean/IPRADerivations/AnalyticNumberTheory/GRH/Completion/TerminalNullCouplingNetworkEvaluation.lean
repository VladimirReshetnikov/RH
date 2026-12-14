import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingNetworkPolynomial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingProducts
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingNetworkTable

/-! Evaluate the same sparse polynomial on the assigned lifts, including its original monomial prefactor. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open TerminalFillingKronecker (labelRange substitutedExponent)
open MinorSubst (volume)
open ReplayLinear (transposeInput tariffsAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem eval_network_polynomial (a : FamilyNetwork n) (H b d A J L R B z : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (perm : Γ ⊢[PRAAx] a.permutation)
    (ha : Γ ⊢[PRAAx] labelRange A L a.r)
    (hd : Γ ⊢[PRAAx] le (networkDegree a b A J L R) d) :
    let q := pw a.p (succ H)
    let N := slotCount a.Q b
    let X := assignment q a.degree (transposeInput a H (tariffsAt a b) b)
      d N z (volume a.Q b a.m)
    let V := selectedValues a.p a.degree a.S H X a.Q b a.m a.edges a.forward A L
    let T := liftPacket a.p a.degree a.S H
    let P := single (substitutedExponent R (succ d) N) B
    Γ ⊢[PRAAx] eval q a.degree (networkPolynomial a H b d A J L R B) z ≐
      liftMul a.p a.degree a.S H (eval q a.degree P z)
        (poweredValues a.p a.degree a.S H (unit T) J V L) := by
  intro q N X V T P
  have hF := a.positive hp
  refine (eval_attach a.p a.degree a.S H _ B (networkBlocks a H b d A J L) z hp hF).eqTrans ?_
  refine HeckeColengthResidueAlgebra.product_congr _ _ _ (.eqRefl _) ?_
  refine eval_block_expansion a.p a.degree a.S H _ J (networkSeries a H b d A L) L z _ V
    hp hF (eval_initial _ _ _ _ _ hp) ?_
  exact selected_evaluates a.p a.degree a.S H _ d N a.Q b a.m a.edges a.forward A L J
    a.inverse a.r z hp perm ha (le_trans (le_add_right _ _) hd)

#print axioms eval_network_polynomial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
