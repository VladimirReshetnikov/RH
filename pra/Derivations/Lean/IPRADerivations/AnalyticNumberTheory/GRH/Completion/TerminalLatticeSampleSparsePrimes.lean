import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleSparseWindow

/-! On the shared grid, test only nonsimple primes and
positive powers whose orbit spacing is divisible by that prime.
The canonicality identity transports just the ordered roots. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

open TerminalOriginalPrimeExponent (SourceData)
open TerminalGeneratorProducer (Local)
open TerminalIndexSplit (pivotChoice clock observationProgram arithmeticTable readingBudget
  linearNeeded linear_readings finite_short short_columns)
open TerminalIndexEffective (allPrimes)
open TerminalIndexTable (table)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalGainPrice (at_variable)
open Primes (prime)
open TerminalStandardBasis (simple)
open TerminalIndexSplit (directCost readingHorizon readingNeeded reading_paid)
open SignedGammaWindowSelection.Grid (subst_scalarAt)
open TerminalLatticeSource (subst_integers subst_observed)

variable (s : SourceData) (P τ h r : PTm 1) (f : TerminalCorrectedGram.Data 1) (g w : PTm 2)

def sparsePrimes (N A x : PTm n) :=
  let z := Syn.shift x
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    neg (simple s P τ h r (f.auxiliary r) (ZB.ofNat g) (ZB.ofNat w)
      (var 0) z (scalarAt (f.A r) z) (scalarAt f.degree z)) ⟶
    sparseRows (var 0) (directCost s τ h r (var 0) z) (scalarAt f.modulus z)
      (scalarAt (f.H r) z) (scalarAt f.degree z) (readingHorizon f (var 0) z) (Syn.shift A))

theorem sparse_readings (N x u : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt f.degree x))
    (int : Γ ⊢[PRAAx] integers (scalarAt f.modulus x) (scalarAt f.degree x))
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test (scalarAt f.modulus x) (scalarAt f.degree x))
    (hu : Γ ⊢[PRAAx] le (readingBudget s τ h r f N x) u)
    (b : Γ ⊢[PRAAx] sparsePrimes s P τ h r f g w N
      (observed (scalarAt f.modulus x) (scalarAt f.degree x) u) x) :
    Γ ⊢[PRAAx] readingNeeded s P τ h r f g w N x u := by
  unfold readingNeeded
  ipra_enter [hi,hp,bad] with [hm,int,rank,hu] using [subst_scalarAt,subst_integers,TerminalIndexSplit.subst_readingBudget]
  ipra_scope p sh Δ shifting [x,u,N]
  have e := ((b.allOpen.wk.wk.wk.impE hi).impE hp).impE bad
  simp only [Syn.shift,subst_observed,subst_scalarAt] at e
  refine sparse_window _ _ _ _ _ _ _ hp hm int rank ?_
    (le_trans (reading_paid s τ h r f p N' x' hi) hu) e
  change Δ ⊢[PRAAx] GaussianPolynomialMonicCompanion.rowShape (scalarAt (f.H r) x') (scalarAt f.degree x') zero
  rw [show scalarAt (f.H r) x' = TerminalCorrectedElement.element
        (scalarAt f.F x') (scalarAt f.D x') (scalarAt f.G x') (scalarAt f.Z x')
        (scalarAt f.degree x') (scalarAt (f.auxiliary r) x') from
        TerminalStandardCutoff.subst_element (fun _ => x') _ _ _ _ _ _]
  exact TerminalCorrectedElement.shaped _ _ _ _ _ _

#print axioms sparse_readings

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
