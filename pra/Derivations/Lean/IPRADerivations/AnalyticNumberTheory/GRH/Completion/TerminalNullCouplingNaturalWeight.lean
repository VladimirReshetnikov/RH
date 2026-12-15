import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourcePrecision
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingScalarTransfer

/-! One natural weight per block length represents the cleared rational
scale for every natural input scalar and every coordinate multiplicity. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_associative multiply_congr)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open private clear_scalar from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingScalarTransfer

variable {n : ℕ} {Γ : List (Fm PTm n)}

def naturalWeight (p D d L : PTm n) :=
  scalarResidue p d (multiply (natCode (pw p d)) (unitScale p D d L (natCode one)))
ipra_subst naturalWeight [subst_scalarResidue,subst_multiply,subst_natCode,subst_unitScale]

theorem natural_weight (p D d L c z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (hL : Γ ⊢[PRAAx] le (L + L) d) :
    Γ ⊢[PRAAx] agreesAt p d (multiply (natCode (pw p d))
      (multiply (unitScale p D d L (natCode c)) (natCode z)))
      (natCode (naturalWeight p D d L * c * z)) := by
  have paid := unit_scale_degree p D d L _ hp hD hL (VectorJet.nat_integral _ one hp)
  have base := scalar_residue p d _ hp paid
  have scaled := VectorJet.multiply_natural z hp (VectorJet.multiply_natural c hp base)
  exact agree_congr ((multiply_congr (clear_scalar _ _ _ _ _) (.eqRefl _)).eqTrans
    (multiply_associative _ _ _)) (.eqRefl _) scaled

#print axioms subst_naturalWeight
#print axioms natural_weight

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
