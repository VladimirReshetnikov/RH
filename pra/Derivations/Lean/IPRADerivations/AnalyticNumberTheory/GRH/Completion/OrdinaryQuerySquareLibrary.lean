import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryEdgeSeeds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftEdgePolynomials

/-! # Compiling a library of square polynomials for the ordinary query

The same edge profile is used in all records. The address and column
label are preserved when passing to the rectangular matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 71000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolSide

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open OrdinaryMovingTrace (Frame)
open PrimeRemainderAdmissibleRanks (nearRank)
open SpreadRamifiedIndex (OrbitWitness)
open TerminalLiftCredit (edgeProfile seedColumn restrictEdge restrictLibrary restrictLibrary_length
  restrictLibrary_fst restrictLibrary_at)
open TerminalLiftPayload.Family (seeded_at)

variable {Γ : List (Fm PTm 1)} (y : PoolSide) (q : Request) (b : PTm 1) (f : Frame)

def fromSquares (m : PTm 1) : PoolSide :=
  let S := q.movingInputs
  let x := cutoffCoordinate
  let t := movingOrder q.tailOrder
  {y with values := restrictLibrary y.values (pathCount f b) (nearRank x) (edgeProfile S x t) (seedColumn S x t) m}

theorem square_length (m : PTm 1) :
    Γ ⊢[PRAAx] length (y.fromSquares q b f m).values ≐ length y.values :=
  restrictLibrary_length _ _ _ _ _ _

theorem square_label (m k : PTm 1) (hk : Γ ⊢[PRAAx] lt k (length y.values)) :
    Γ ⊢[PRAAx] fstT (entry (y.fromSquares q b f m).values k) ≐ fstT (entry y.values k) :=
  restrictLibrary_fst _ _ _ _ _ _ _ hk

theorem matrix_at (w : OrbitWitness) (k p : PTm 1)
    (hk : Γ ⊢[PRAAx] lt k (length y.values)) (hp : Γ ⊢[PRAAx] lt p (pathCount f b)) :
    Γ ⊢[PRAAx] fstT (entry (entry (y.fromMatrices q b f w).values k) p) ≐ entry (sndT (entry y.values k)) p :=
  (congrFst (seeded_at _ _ _ _ _ _ _ _ _ _ _ _ _ hk hp)).eqTrans (fst_pair _ _)

def squareAt (k p j : PTm 1) := entry (entry (sndT (entry y.values k)) p) j

theorem restricted_at (w : OrbitWitness) (k p j : PTm 1)
    (hk : Γ ⊢[PRAAx] lt k (length y.values)) (hp : Γ ⊢[PRAAx] lt p (pathCount f b))
    (hj : Γ ⊢[PRAAx] lt j (nearRank cutoffCoordinate)) :
    let S := q.movingInputs
    let x := cutoffCoordinate
    let t := movingOrder q.tailOrder
    let m := w.frame.trace.degree
    let Y := (y.fromSquares q b f m).fromMatrices q b f w
    Γ ⊢[PRAAx] entry (fstT (entry (entry Y.values k) p)) j ≐
      restrictEdge j (y.squareAt k p j) (edgeProfile S x t) (seedColumn S x t) m := by
  intro S x t m Y
  have key := le_congr (.eqRefl _) (y.square_length q b f m).eqSymm hk
  have row := (y.fromSquares q b f m).matrix_at q b f w k p key hp
  exact (entry_congr row (.eqRefl j)).eqTrans (restrictLibrary_at _ _ _ _ _ _ _ _ _ hk hp hj)

#print axioms square_length
#print axioms square_label
#print axioms matrix_at
#print axioms restricted_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolSide
