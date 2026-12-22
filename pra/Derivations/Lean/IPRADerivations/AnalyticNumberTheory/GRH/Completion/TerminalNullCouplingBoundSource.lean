import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingBoundSeries
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourceProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstDegree

/-! A selected block uses at most one label width per occurrence. Charging
the prefactor its actual degree puts the whole product inside `d` label widths. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open MinorSubst (degreeWord volume)
open ReplayLinear (transposeInput tariffsAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem network_blocks_bound (a : FamilyNetwork n) (H b d A J L : PTm n) {k : PTm n}
    (hp : Γ ⊢[PRAAx] prime a.p)
    (hd : Γ ⊢[PRAAx] le (couplingTotal a.p (chosenExponents a.edges A L) J L) k) :
    Γ ⊢[PRAAx] bounded (networkBlocks a H b d A J L) (pw (succ d) (slotCount a.Q b) * k) := by
  have rep := (coupling_bounds _ _ _ _ _ hp hd).andE₂.andE₁
  exact bound_increase _ _ _ (selected_blocks_bound a.p a.degree a.S H
    (transposeInput a H (tariffsAt a b) b) d (slotCount a.Q b) a.Q b a.m a.edges a.forward A J L)
    (mul_le_mul_left _ rep)

theorem source_product_bound (a : FamilyNetwork n) (H b d A J L r : PTm n) {k : PTm n}
    (hp : Γ ⊢[PRAAx] prime a.p)
    (hd : Γ ⊢[PRAAx] le (couplingTotal a.p (chosenExponents a.edges A L) J L + k) d)
    (hw : Γ ⊢[PRAAx] degreeWord d (volume a.Q b a.m) r k) :
    Γ ⊢[PRAAx] bounded (sourceProduct a H b d A J L r) (pw (succ d) (slotCount a.Q b) * d) := by
  have budget := le_congr (congrAdd (.eqRefl _) hw.andE₂.eqSymm) (.eqRefl _) hd
  refine bound_increase _ _ _ (product_bound _ _ _ _ _ _ _ _
    (network_blocks_bound a H b d A J L hp (le_refl _)) (expansion_bound _ _ _ _ _ _ _ _ _)) ?_
  exact le_congr (mul_add _ _ _) (.eqRefl _) (mul_le_mul_left _ budget)

#print axioms network_blocks_bound
#print axioms source_product_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
