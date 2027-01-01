import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftGridObservation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDiagramBlocks

/-! # A computed filling diagram for the normalized operator

The columns, block dimensions and assignment are now functions of
the lift index. The numerical observations, permutation, scalar and
complex coefficients remain parameters. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 43000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (normSq)
open FinalLevelPlaceCount (fullCount)
open GaussianEuclideanDistanceName (fraction)
open GaussianFillingAction (coordinateCount)
open GaussianFillingBlocks (groups groups_dimensions tag tag_covers valid diagram_heights assigned)
open GaussianFillingNode (matrixBody parameters)
open GaussianGridMatrix (grid weights)
open GaussianMatrixEnergy (scaledBody squaredGain)
open GaussianRadialSplit (scale)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open Products (fact)
open RationalLogarithmRate (under)
open TerminalFillingProductAction (retainedFillingCount)
open TerminalGainCofinalSource (data)
open TerminalGramProducer (ratio)
open TerminalLiftKernel.Program (quoteNum quoteDen)
open TerminalLiftPayload (packed rates)
open TerminalRateDiagramRows (edgeDiagram edgeRank blockWidth rowData rowProgram rank_step edge_profiles)
open TerminalRateDirection (periodAt)

variable {Γ : List (Fm PTm 1)}

def edgeWidth (s : Inputs) (x t j : PTm 1) :=
  retainedFillingCount (edgeDiagram s x t j) (fullCount s.leftModulus x * blockWidth s x t)

def edgeGroups (s : Inputs) (x t j : PTm 1) :=
  groups (fullCount s.leftModulus x) (edgeRank s x t (succ j))

def edgeCoordinates (s : Inputs) (x t j : PTm 1) :=
  coordinateCount (edgeGroups s x t j) (fullCount s.leftModulus x)

def edgeGrid (s : Inputs) (x t j k extra xπ : PTm 1) :=
  grid (scale (pw x (num 6))) (edgeCoordinates s x t j) k extra xπ

def edgeMatrix (s : Inputs) (x t j k : PTm 1) (G perm : PTm 2) (v b extra p xπ z : PTm 1) :=
  let f := fullCount s.leftModulus x
  let W := blockWidth s x t
  let q := edgeGrid s x t j k extra xπ
  let m := edgeWidth s x t j
  let args := parameters (edgeDiagram s x t j) (edgeGroups s x t j) (f*W) f W v b
    q.denominator (pw x (num 6)) p q.mesh q.span
  q.sample (scaledBody (matrixBody tag perm) G) (edgeCoordinates s x t j)
    (pairT (pairT z args) (pairT m m)) m m

theorem quoted_edge (s : Inputs) (x t B I M L j J k T U P Q : PTm 1)
    (G σ τ : PTm 2) (v b extra p xπ z e : PTm 1)
    (hJ : Γ ⊢[PRAAx] le one J) (hb : Γ ⊢[PRAAx] le one b)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hB : Γ ⊢[PRAAx] le one B) (hM : Γ ⊢[PRAAx] le one M)
    (fit : Γ ⊢[PRAAx] le (M*succ (fact (pw (data s x t B zero).base two))) L)
    (hj : Γ ⊢[PRAAx] lt j (adjusted s x t B I M L).k) :
    let a := adjusted s x t B I M L
    let R := a.E*a.F
    let r := pw x (num 6)
    let count := edgeCoordinates s x t j
    let m := edgeWidth s x t j
    let q := edgeGrid s x t j k extra xπ
    let O := edgeMatrix s x t j k G σ v b extra p xπ z
    let u := packed x J R a.y e
    (Γ ⊢[PRAAx] Permutation.invAll σ τ count v) →
    (Γ ⊢[PRAAx] le (normSq (fstT v) * U) (T * (b*b))) →
    (Γ ⊢[PRAAx] under T U R (ZT.ofNat (available (periodAt s x t I M L) r a.E a.F))) →
    (Γ ⊢[PRAAx] weights G (q.size count) z (fraction P Q)) →
    (Γ ⊢[PRAAx] under P Q R (ZT.ofNat (R*pw x (num 50)))) →
    (Γ ⊢[PRAAx] squaredGain O m m (ratio (quoteNum rates j J u) (quoteDen rates j J u))) := by
  intro a R r count m q O u inv scalar base values weight
  let W := blockWidth s x t
  let args := rowData s x t j
  let N := edgeRank s x t j
  let N' := edgeRank s x t (succ j)
  exact quoted_grid s x t B I M L j J k T U P Q G tag σ τ
    (edgeDiagram s x t j) (edgeGroups s x t j) (a.f*W) W v b extra p xπ z e
    hJ hb srcF srcG six large hB hM fit hj
    (valid rowProgram a.f W args (rank_step s x t j))
    (groups_dimensions a.f N') (tag_covers a.f W)
    (assigned rowProgram a.f W N N' args) (diagram_heights rowProgram a.f W N N' args)
    (edge_profiles s x t j srcF srcG six large (le_of_lt hj)) inv scalar base values weight

#print axioms quoted_edge

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit
