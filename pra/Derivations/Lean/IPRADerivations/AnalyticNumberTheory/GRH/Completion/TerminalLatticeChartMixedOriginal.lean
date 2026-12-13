import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedDirect
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedPure

/-! Instantiate the measured orbit with the original corrected Gram
matrix, its field modulus and the exact signed local charge.
The samples required below are explicit powers of evaluated elements. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open Primes (prime)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalCorrectedGram (Data)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalLatticeChart (coarse horizon request refinement tracks subst_tracks)
open TerminalTraceRecovery (hankel)
open TerminalStandardBasis (simple)
open TerminalLatticeMixed (charge cut readings measured)
open TerminalTraceGenerator (relation)
open TerminalGeneratorSchedule (traces)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (s : SourceData) (P τ h r : PTm 1) (a : Data 1) (g w : PTm 2) (U : PTm 1)

open TerminalLatticeMixed (action funding samples fit direct pureData)
open TerminalGeneratorGap (divisor)
open TerminalCrossScalar (rows subst_rows)
open GaussianPolynomialMonicNorm (input subst_input)
open private subst_cost from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeDirectProgram

def pureCost (p x H Q D : PTm n) :=
  funding p (directCost s τ h r p x) (scalarAt a.F x) (scalarAt (a.H r) x)
    (scalarAt a.degree x) (mixedLength a U p x) (one+H) (divisor Q) D

def primeSamples (p x B H D : PTm n) :=
  samples p (directCost s τ h r p x) (scalarAt a.F x) (scalarAt (a.H r) x) B
    (scalarAt a.degree x) (mixedLength a U p x) (one+H) D

ipra_subst pureCost [subst_cost,subst_scalarAt]
ipra_subst primeSamples [subst_cost,subst_scalarAt]

theorem gram_input (x : PTm n) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x)) :
    Γ ⊢[PRAAx] input (scalarAt a.F x) (scalarAt (a.H r) x) (scalarAt a.degree x) zero zero := by
  have f : scalarAt a.F x = rows (scalarAt a.modulus x) (scalarAt a.degree x) :=
    subst_rows (fun _ => x) _ _
  have v : scalarAt (a.H r) x = TerminalCorrectedElement.element
      (scalarAt a.F x) (scalarAt a.D x) (scalarAt a.G x) (scalarAt a.Z x)
      (scalarAt a.degree x) (scalarAt (a.auxiliary r) x) :=
    TerminalStandardCutoff.subst_element (fun _ => x) _ _ _ _ _ _
  rw [v,f]
  exact .andI hm (.andI (TerminalCrossScalar.shaped _ _) (TerminalCorrectedElement.shaped _ _ _ _ _ _))

theorem measured_at (p x B H Q D K : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hf : Γ ⊢[PRAAx] scalarAt a.modulus x ≐ relation (scalarAt U x) (scalarAt a.degree x))
    (g' : Γ ⊢[PRAAx] pureData (scalarAt U x) B (scalarAt a.degree x) H Q K)
    (hd : Γ ⊢[PRAAx] le one D)
    (pay : Γ ⊢[PRAAx] le (pureCost s τ h r a U p x H Q D) K)
    (e : Γ ⊢[PRAAx] primeSamples s τ h r a U p x B H D) :
    Γ ⊢[PRAAx] TerminalLatticeMixed.conjugates p B (chargedAction s τ h r a p x)
      (scalarAt a.degree x) (mixedLength a U p x) (one+H) D := by
  have aeq : chargedAction s τ h r a p x =
      action (directCost s τ h r p x) (scalarAt a.F x) (scalarAt (a.H r) x) (scalarAt a.degree x) := by
    unfold chargedAction action
    rw [show scalarAt (a.A r) x = RationalMonicScalarNorm.multiplicationMatrix
      (scalarAt a.F x) (scalarAt (a.H r) x) (scalarAt a.degree x) from
      RationalMonicScalarNorm.subst_multiplicationMatrix (fun _ => x) _ _ _]
  rw [aeq]
  refine direct _ _ _ _ _ _ _ _ (divisor Q) _ K
    (.andI g'.andE₁ (.andI g'.andE₂.andE₁ (.andI (gram_input r a x hm) (.andI ?_ (.andI pay hd))))) e
  rw [show scalarAt a.F x = rows (scalarAt a.modulus x) (scalarAt a.degree x) from
    subst_rows (fun _ => x) _ _]
  ipra_rw [hf.eqTrans g'.andE₂.andE₂] using [subst_rows]

#print axioms measured_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
