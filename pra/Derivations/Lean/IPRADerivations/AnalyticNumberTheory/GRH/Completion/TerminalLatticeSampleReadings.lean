import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleJoint

/-! The local probe can take an explicit list of roots. Its
other arguments still refer to the fixed algebraic determinant.
This permits the analytic and local bounds to use literally the
same ordered list, even after canonical coefficient recoding. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open RationalGaussianEmbedding (embed embed_congr)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (qmul)
open TerminalLatticeCyclic (moments scale packet subst_moments subst_scale subst_packet)
open TerminalTraceRecovery (vector subst_vector signed)
open TerminalGeneratorProjection (source subst_source)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (subst_length)
open TerminalLatticeSource (observed radius gap integers)
open TerminalGeneratorGap (divisor)
open TerminalGeneratorSchedule (traces)
open TerminalTraceGram (Data)
open TerminalGeneratorCaps (Prior)
open TerminalGramProducer (Rates)
open TerminalGeneratorMargin (strict)
open TerminalGeneratorMultiplier (caps)
open TerminalGeneratorSide (bounds)

variable {Γ : List (Fm PTm 1)}

open TerminalLatticeSource (observed subst_observed coarseReading subst_coarseReading coarseTests)
open TerminalIndexSplit (readingHorizon directCost linearNeeded)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardBasis (simple)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalGainPrice (at_variable)
open Primes (prime)

section
variable {n : ℕ} {Δ : List (Fm PTm n)}

def rowsAt (p c F G m J A : PTm n) :=
  Fm.all (le (var 0) (Syn.shift J) ⟶ le one (var 0) ⟶
    coarseReading (Syn.shift p) (Syn.shift c) (Syn.shift F) (Syn.shift G)
      (Syn.shift m) (var 0) (Syn.shift A))

ipra_subst rowsAt [Syn.subst_shift,Syn.shift_subst]

theorem from_rows (p c F G m J A u : PTm n)
    (e : Δ ⊢[PRAAx] A ≐ observed F m u)
    (h : Δ ⊢[PRAAx] rowsAt p c F G m J A) :
    Δ ⊢[PRAAx] coarseTests p c F G m J u := by
  ipra_rw [e] at h
  simpa only [rowsAt,coarseTests,Syn.shift,subst_observed] using h

end

variable (s : SourceData) (P τ h r : PTm 1) (f : TerminalCorrectedGram.Data 1) (g w : PTm 2)

def onList (N A : PTm 1) :=
  let z := Syn.shift (var 0 : PTm 1)
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    neg (simple s P τ h r (f.auxiliary r) (ZB.ofNat g) (ZB.ofNat w)
      (var 0) z (scalarAt (f.A r) z) (scalarAt f.degree z)) ⟶
    rowsAt (var 0) (directCost s τ h r (var 0) z) (scalarAt f.modulus z)
      (scalarAt (f.H r) z) (scalarAt f.degree z) (readingHorizon f (var 0) z) (Syn.shift A))

private theorem shifted (x : PTm 1) :
    scalarAt x (var 1 : PTm 2) = Syn.shift x := by
  change scalarAt x (Syn.subst (fun i => var i.succ) (var 0 : PTm 1)) = Syn.shift x
  rw [← subst_scalarAt,at_variable]
  rfl

theorem from_list (N A u : PTm 1) (e : Γ ⊢[PRAAx] A ≐ observed f.modulus f.degree u)
    (t : Γ ⊢[PRAAx] onList s P τ h r f g w N A) :
    Γ ⊢[PRAAx] linearNeeded s P τ h r f g w N (var 0) u := by
  unfold linearNeeded
  ipra_enter [hi,hp,bad] with [e] using [subst_observed]
  have b := ((t.allOpen.wk.wk.wk.impE hi).impE hp).impE bad
  refine from_rows _ _ _ _ _ _ _ _ ?_ b
  simpa only [shifted,Syn.shift] using e

#print axioms from_rows
#print axioms from_list

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
