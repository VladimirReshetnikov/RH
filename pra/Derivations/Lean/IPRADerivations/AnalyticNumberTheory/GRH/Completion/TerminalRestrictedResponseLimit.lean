import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRestrictedResponse

/-! Normalize the response ceiling by both the number of paths
and the actual scalar size bound. The latter may come directly
from the trace packet. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRestrictedResponseLimit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPositiveRealArithmetic (sign)
open GaussianRationalL1 (nonnegative_of_representation)
open RationalAlgebra (positive_product)
open RationalConvexSecants (scale)
open RationalIntegerNormalization (normalize_preserves_value)
open TerminalGeneratorCoordinate (selectedRows)
open TerminalGramProducer (ratio)
open TerminalRateBudget (raw scale_positive)
open TerminalRateCeiling (top bottom)
open TerminalRestrictedEnergy (allCaps)
open TerminalRestrictedPathLimit (scaled bound)
open TerminalRestrictedResponse (tests weights source_weights paths_paid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def ready (W R H : PTm n) := sign R ⋏ scale (W*W) R ≐ H

ipra_subst ready [scale,RationalArithmetic.subst_multiply,GaussianRationalSyntheticBounds.subst_natCode]

theorem path (F U m i b N G X W R H : PTm n)
    (pay : Γ ⊢[PRAAx] ready W R H)
    (hw : Γ ⊢[PRAAx] weights U m i X W)
    (h : Γ ⊢[PRAAx] tests F U m i b N G X R) :
    Γ ⊢[PRAAx] allCaps F U m i b N G X H := by
  have p := paths_paid F U m i b N G X W R pay.andE₁ hw h
  ipra_rw [pay.andE₂] at p using [TerminalRestrictedEnergy.subst_allCaps]
  exact p

theorem from_trace (A F U m D B i b N G X y R H : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hG : Γ ⊢[PRAAx] le one G)
    (src : Γ ⊢[PRAAx] selectedRows A U m D B y G X)
    (pay : Γ ⊢[PRAAx] ready B R H)
    (h : Γ ⊢[PRAAx] tests F U m i b N G X R) :
    Γ ⊢[PRAAx] allCaps F U m i b N G X H :=
  path _ _ _ _ _ _ _ _ _ _ _ pay (source_weights _ _ _ _ _ _ _ _ _ hi hG src) h

def response (D u X W : PTm 1) (C : ZT 1) :=
  let J := TerminalRateBudget.scale D u
  let z := raw u C-ZT.ofNat one
  ratio (top J z) (W*W*(X*X*bottom J z))

theorem paid {Δ : List (Fm PTm 1)} (D u X W : PTm 1) (C : ZT 1)
    (hD : Δ ⊢[PRAAx] le one D) (hx : Δ ⊢[PRAAx] le one X) (hw : Δ ⊢[PRAAx] le one W) :
    Δ ⊢[PRAAx] ready W (response D u X W C) (bound D u X C) := by
  let J := TerminalRateBudget.scale D u
  let z := raw u C-ZT.ofNat one
  have hB := (TerminalRateCeiling.paid J z (scale_positive D u hD)).andE₁.andE₂
  have h := positive_product (positive_product hx hx) hB
  have d := positive_product (positive_product hw hw) h
  exact .andI (nonnegative_of_representation _ _ _ d
    (normalize_preserves_value (ZT.ofNat (top J z)) _ d)) (scaled W (top J z) _ hw h).andE₂

#print axioms path
#print axioms from_trace
#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRestrictedResponseLimit
