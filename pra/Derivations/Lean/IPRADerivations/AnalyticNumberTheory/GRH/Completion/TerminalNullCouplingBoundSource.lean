import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingBoundSeries
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourceProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstDegree

/-! A single exponent window contains every selected product and every
substituted source monomial, including absent source coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open MinorSubst (volume)
open ReplayLinear (transposeInput tariffsAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem network_blocks_bound (a : FamilyNetwork n) (H b d A J L : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p)
    (hd : Γ ⊢[PRAAx] le (couplingTotal a.p (chosenExponents a.edges A L) J L) d) :
    Γ ⊢[PRAAx] bounded (networkBlocks a H b d A J L) (pw (succ d) (slotCount a.Q b) * d) := by
  have rep := (coupling_bounds _ _ _ _ _ hp hd).andE₂.andE₁
  exact bound_increase _ _ _ (selected_blocks_bound a.p a.degree a.S H
    (transposeInput a H (tariffsAt a b) b) d (slotCount a.Q b) a.Q b a.m a.edges a.forward A J L)
    (mul_le_mul_left _ rep)

theorem source_product_bound (a : FamilyNetwork n) (H b d A J L r : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p)
    (hd : Γ ⊢[PRAAx] le (couplingTotal a.p (chosenExponents a.edges A L) J L) d) :
    let W := pw (succ d) (slotCount a.Q b)
    let U := volume a.Q b a.m
    Γ ⊢[PRAAx] bounded (sourceProduct a H b d A J L r) (W*d + W*d*U) :=
  product_bound _ _ _ _ _ _ _ _ (network_blocks_bound a H b d A J L hp hd)
    (uniform _ _ _ _ _ _ _ _ _)

#print axioms network_blocks_bound
#print axioms source_product_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
