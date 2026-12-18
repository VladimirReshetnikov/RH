import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexBasisSide
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexQuoteRemainder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMirrorFrame

/-! # Price the ordinary and conjugate tables using the same support costs

Each side uses the unmodified class templates and auxiliary columns.
Only the support mass depends on the selected basis, and its price
is shared by both sides. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length stores)
open GaussianPositiveRealArithmetic (sign)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalConstantMatrix (segment)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)}

namespace TerminalLatticeSample

variable (a : Data 1) (L r o Y u R W : PTm 1) (b : Margins)

def basisTests :=
  let A := pool a.generator a.degree L u
  let test := fun P => packetTests a.filling A P a.degree a.classes a.rows a.coordinates
    a.columns a.group a.support r R b.short
  le one a.rows ⋏ le r a.columns ⋏ sign R ⋏
    basisPrice Y a.support a.classes a.group r R W b.selected ⋏ test a.conjugate ⋏ test a.original

theorem sides_of_basis
    (stored : Γ ⊢[PRAAx] stores L o (segment Y a.support r (pred a.degree)))
    (h : Γ ⊢[PRAAx] basisTests a L r Y u R W b) :
    let c := compile (a.withBasis r o) L r u
    Γ ⊢[PRAAx] side r b c c.conjugate ⋏ side r b c c.original := by
  dsimp only [basisTests] at h
  ipra_rcases h as ⟨hb,hr,pos,pay,left,right⟩
  exact .andI (basis_bounds hb hr stored pos pay left) (basis_bounds hb hr stored pos pay right)

#print axioms sides_of_basis

end TerminalLatticeSample

namespace SpreadRamifiedIndex.RegularWitness

open TerminalLatticeSample (basisTests sides_of_basis compile side)
open private OrbitWitness.selectedParam from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexWitness

variable (w : RegularWitness) (S : Inputs) (t D K R W : PTm 1)

def sideTests :=
  let a := w.beforeBasis S t D K
  let z := w.quotedSelection S t D K
  let e := z.frame
  basisTests a.profile e.cut (z.selectedRank S t D) (a.selectedBasis S t D) e.u R W e.margin

theorem sides_of_tests (h : Γ ⊢[PRAAx] w.sideTests S t D K R W) :
    Γ ⊢[PRAAx] w.quoteSides S t D K := by
  let a := w.beforeBasis S t D K
  let z := w.quotedSelection S t D K
  let e := z.frame
  let r := z.selectedRank S t D
  have setup : e.trace = a.profile.withBasis r (length a.frame.cut) := by
    simp only [e,z,r,a,beforeBasis,quotedSelection,selected,prepared,OrbitWitness.withBasis,
      OrbitWitness.profile,OrbitWitness.selectedRank,OrbitWitness.scheduledSteps,OrbitWitness.selectedParam,Data.withBasis]
  change Γ ⊢[PRAAx] (let c := compile e.trace e.cut r e.u
    side r e.margin c c.conjugate ⋏ side r e.margin c c.original)
  rw [setup]
  exact sides_of_basis a.profile e.cut r (length a.frame.cut) (a.selectedBasis S t D) e.u R W
    e.margin (w.mirror_stored S t D K) h

#print axioms sides_of_tests

end SpreadRamifiedIndex.RegularWitness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
