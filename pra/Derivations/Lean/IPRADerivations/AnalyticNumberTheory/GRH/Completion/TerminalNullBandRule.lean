import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBandFold

/-! The induction invariant records only the prefix representation, the joint address bound and its coefficient. The local rule is applied at this one address. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at weighted_coordinate_single)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def bandReady (p F S H J c P T s : PTm n) :=
  let b := siteWeight p J c s
  lt (bandIndex p J c P s) b ⋏ withinBand (pw p (succ H)) F b (bandProduct p F S H T s)
ipra_subst bandReady

def bandInvariant (p F S H J c P T s : PTm n) :=
  bandReady p F S H J c P T s ⋏
    entry (bandProduct p F S H T s) (bandIndex p J c P s) ≐ rem (bandScalar p J c P T s) (pw p (succ H))
ipra_subst bandInvariant

def bandAdvance (p F S H J c P T s : PTm n) :=
  let b := siteWeight p J c s
  let b' := siteWeight p J c (succ s)
  let l := bandIndex p J c P s
  bandReady p F S H J c P T s ⟶
    lt (b*entry P s+l) b' ⋏ extendsBand p F S H b b' (bandProduct p F S H T s) (entry T s) (entry P s) l
ipra_subst bandAdvance

def bandSteps (p F S H J c P T Q : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift Q) ⟶
    bandAdvance (Syn.shift p) (Syn.shift F) (Syn.shift S) (Syn.shift H)
      (Syn.shift J) (Syn.shift c) (Syn.shift P) (Syn.shift T) (var 0))
ipra_subst bandSteps [Syn.subst_shift,Syn.shift_subst]

theorem band_steps_at (p F S H J c P T Q s : PTm n)
    (h : Γ ⊢[PRAAx] bandSteps p F S H J c P T Q) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] bandAdvance p F S H J c P T s := by
  ipra_elim h at s with [hs] using [bandSteps,subst_bandAdvance]

#print axioms band_steps_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
