import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordProductMap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordScaleAtomValue

/-! Read the slot charge and the actual substituted coefficient at the
same occurrence in the list of prime power blocks. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open TerminalFillingTraceLabelCounts (degreeCounts)
open ReplayLinear (transposeInput tariffsAt)

def factorValid (Q R b F z : PTm n) :=
  lt (atomE z) R ⋏ lt (atomS z) Q ⋏ lt (atomR z) b ⋏ lt (atomL z) F
ipra_subst factorValid

def factorGrades (p J T m d N C : PTm n) :=
  mapBlocks atomCharge p J T m (pairT d (pairT N C))
ipra_subst factorGrades

def factorValues (a : FamilyNetwork n) (H b d J T m : PTm n) :=
  mapBlocks atomValue a.p J T m (valueData a.p a.degree a.S H (transposeInput a H (tariffsAt a b) b)
    d a.Q b a.m a.edges a.forward)

theorem factor_grade_at (p J T m d N C i v : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hv : Γ ⊢[PRAAx] lt v (pw p (entry J i))) :
    Γ ⊢[PRAAx] occurrence (factorGrades p J T m d N C) i v ≐
      TerminalJetChain.charge C (degreeCounts (succ d) (atomJ (occurrence T i v)) N) N :=
  (map_occurrence atomCharge _ _ _ _ _ _ _ hi hv).eqTrans (atom_charge_at _ _ _ _)

theorem factor_value_at (a : FamilyNetwork n) (H b d J T m i v : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hv : Γ ⊢[PRAAx] lt v (pw a.p (entry J i))) :
    let z := occurrence T i v
    Γ ⊢[PRAAx] occurrence (factorValues a H b d J T m) i v ≐
      edgeCoefficient a H b (atomE z) (atomS z) (atomR z) d (atomJ z) (atomL z) :=
  (map_occurrence atomValue _ _ _ _ _ _ _ hi hv).eqTrans (atom_value_at _ _ _ _ _ _ _ _ _ _ _ _)

#print axioms factor_grade_at
#print axioms factor_value_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
