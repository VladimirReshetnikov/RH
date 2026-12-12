import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRestrictedEnergy
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRestrictedPayment

/-! Divide the actual chain ceiling by the squared support count,
including normalization of the rational code. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRestrictedPathLimit

open_ipra
open LeanProofs.IPRA.Analysis
open RationalAlgebra (positive_product)
open RationalArithmetic (multiply_guard)
open RationalConvexSecants (scale)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalNormalForm (wellFormed normalize_well_formed)
open RationalRepresentations (represents_multiply)
open TerminalGramProducer (ratio)
open TerminalRateCeiling (top bottom)
open TerminalRestrictedEnergy (allCaps combined)
open TerminalRestrictedMetric (energy)
open TerminalRestrictedPayment (limit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def ready (X H L : PTm n) := wellFormed H ⋏ scale (X*X) H ≐ L

ipra_subst ready [scale,RationalArithmetic.subst_multiply,GaussianRationalSyntheticBounds.subst_natCode]

theorem scaled (X A B : PTm n) (hX : Γ ⊢[PRAAx] le one X) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] ready X (ratio A (X*X*B)) (ratio A B) := by
  have d := positive_product (positive_product hX hX) hB
  have rep := represents_multiply _ _ _ _ _ _
    (normalize_preserves_value (ZT.ofNat (X*X)) one (le_refl one))
    (normalize_preserves_value (ZT.ofNat A) (X*X*B) d)
  refine .andI (normalize_well_formed _ _ d) ?_
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _ (multiply_guard _ _)
    (normalize_well_formed _ _ hB) rep (normalize_preserves_value (ZT.ofNat A) B hB)
    (positive_product (le_refl one) d) hB
  apply ZT.derive
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,Q.mk_one,map_mul,map_one]
  ring

theorem of_paths (F U m i b N G X H L : PTm n)
    (e : Γ ⊢[PRAAx] ready X H L)
    (h : Γ ⊢[PRAAx] allCaps F U m i b N G X H) :
    Γ ⊢[PRAAx] energy F U m i b N G X L := by
  have paid := combined F U m i b N G X H e.andE₁ h
  ipra_rw [e.andE₂] at paid using [TerminalRestrictedMetric.subst_energy]
  exact paid

def bound (D u X : PTm 1) (C : ZT 1) :=
  let J := TerminalRateBudget.scale D u
  let z := TerminalRateBudget.raw u C-ZT.ofNat one
  ratio (top J z) (X*X*bottom J z)

theorem paid {Δ : List (Fm PTm 1)} (D u X : PTm 1) (C : ZT 1)
    (hD : Δ ⊢[PRAAx] le one D) (hx : Δ ⊢[PRAAx] le one X) :
    Δ ⊢[PRAAx] ready X (bound D u X C) (limit D u C) :=
  scaled _ _ _ hx (TerminalRateCeiling.paid _ _ (TerminalRateBudget.scale_positive D u hD)).andE₁.andE₂

#print axioms of_paths
#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRestrictedPathLimit
