import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexCanonical
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexPlaces

/-! # Exceptional primes for the computed volume adjustment

The cutoff and exceptional-prime guard use the original corrected
action. The only local choices are the scalar split and the two
maps for the coefficient slices. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 11200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalPrimeValuation (nonzero)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open SpreadRamifiedIndex (readings)
open TerminalGainPrice (at_variable)
open TerminalIndexSplit (scalar)
open TerminalLatticeSample (fixed cutoff)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardBasis (simple)
open TerminalWeightedPair (atInput)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (s : SourceData) (P τ h r : PTm 1) (G V : PTm 2) (a : TerminalTraceGram.Data 1) (cut : PTm 1)

def exceptionalColumns (W L N x : PTm n) (c E F : PTm (n+1)) :=
  let p := var 0
  let z := Syn.shift x
  let b := fixed a cut r
  Fm.all (lt p (Syn.shift N) ⟶ prime p ⟶
    neg (simple s P τ h r (b.auxiliary r) (ZB.ofNat G) (ZB.ofNat V) p z
      (scalarAt (b.A r) z) (scalarAt b.degree z)) ⟶
    nonzero c ⋏ (fixedCanonical a cut r p z c E F).columns (atInput b z)
      p (scalar p (-s.rounded.val p z)) (Syn.shift W) (Syn.shift L) (scalarAt r z))

theorem canonical_needed (W L N x : PTm n) (c E F : PTm (n+1))
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hl : Γ ⊢[PRAAx] le one (scalarAt a.columns x))
    (src : Γ ⊢[PRAAx] exceptionalColumns s P τ h r G V a cut W L N x c E F) :
    Γ ⊢[PRAAx] needed s P τ h r G V (fixed a cut r) W L N x
      (fixedCanonical a cut r (var 0) (Syn.shift x) c E F) := by
  unfold needed
  ipra_enter [hi,hp,bad] with [hm,hl] using [subst_scalarAt]
  have tests := ((src.allOpen.wk.wk.wk.impE hi).impE hp).impE bad
  apply MixedData.clears_of_checks hp
  exact fixed_canonical_checks a cut r _ _ _ _ _ c E F hm hl tests.andE₁ tests.andE₂

theorem canonical_readings {Γ : List (Fm PTm 1)} (W L k : PTm 1) (c E F : PTm 2)
    (hm : Γ ⊢[PRAAx] le one a.degree)
    (hl : Γ ⊢[PRAAx] le one a.columns)
    (src : Γ ⊢[PRAAx] exceptionalColumns s P τ h r G V a cut W L
      (cutoff s P τ h k r (fixed a cut r) G V) (var 0) c E F) :
    Γ ⊢[PRAAx] readings s P τ h k G V (fixed a cut r) W L r
      (fixedCanonical a cut r (var 0) (var 1) c E F) :=
  canonical_needed s P τ h r G V a cut W L _ (var 0) c E F
    (by simpa only [at_variable] using hm) (by simpa only [at_variable] using hl) src

#print axioms canonical_readings

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
