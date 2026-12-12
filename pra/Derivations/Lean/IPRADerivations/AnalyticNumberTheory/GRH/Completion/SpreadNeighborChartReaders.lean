import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborLocalMembership
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborChartGuards

/-! Install the two preimage programs once for all charts. The
coordinate readers are precisely the residue evaluations in the
integral basis of the complement. The same programs accept an
arbitrary column datum, so forward columns and dual lifts use one
pair of programs. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborIntegralBasis (coordinate)
open SpreadNeighborBasisChange (negative)
open SpreadNeighborFiniteAtlas (Tables)
open SpreadNeighborIsometries (Matrices)
open SpreadNeighborIntegral (lattice)
open SpreadNeighborBasisProducts (maps)
open SpreadNeighborLocalChart (images)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def withReaders (A : Program) (split : PTm 1) : Program :=
  let B := integralChart A.base.basis split A.base.size
  let H := A.base.change
  {A with base := {A.base with
    first := SpreadNeighborLocalMembership.first H split (coordinate B B.first)
    second := SpreadNeighborLocalMembership.second H split (coordinate B B.second)}}

def readTable (A : Program) (seed split places : PTm 1) :=
  ((((A.withReaders split).chartsFor split).labeled seed split places).descend seed).install.finalTables

def chartOf (T : Tables) :=
  SpreadNeighborIntegralBasis.split T.basis (negative T.change) T.change.mark

def mapsOf (T : Tables) := maps T.change T.first T.second

def membershipTests (T : Tables) (W : Matrices) (p i f N d y : PTm n) :=
  let u := pairT (inst2 T.complement d y) y
  let R := inst2 T.lifts d y
  lattice (chartOf T) p i f N (pairT d y) u (inst2 W.map d y) ⋏
    lattice (chartOf T) p i f N (pairT d y) u R ⋏
    SpreadNeighborFiniteChart.rows T.basis p i f N u (inst2 W.inverse d y) R (inst2 T.parts d y)

theorem column_tests (A : Program) (seed split places : PTm 1) (i x d f N y X : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime (inst1 split (pairT i x))) :
    let T := A.readTable seed split places
    let p := inst1 split (pairT i x)
    let z := pairT d (pairT (succ i) x)
    let L := lattice (chartOf T) p i f N z y X
    let I := images (chartOf T) (mapsOf T) p i f N z y X
    Γ ⊢[PRAAx] (L ⟶ I) ⋏ (I ⟶ L) := by
  intro T p z L I
  let B := integralChart A.base.basis split A.base.size
  exact SpreadNeighborLocalMembership.equivalent A.base.change split (coordinate B B.first)
    (coordinate B B.second) i x d f N y X hp

theorem tests_of_membership (A : Program) (seed split places : PTm 1) (W : Matrices)
    (i x d f N : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime (inst1 split (pairT i x))) :
    let T := A.readTable seed split places
    let p := inst1 split (pairT i x)
    let y := pairT (succ i) x
    (Γ ⊢[PRAAx] membershipTests T W p i f N d y) →
    (Γ ⊢[PRAAx] imageTests T W p i f N d y) := by
  intro T p y h
  let u := pairT (inst2 T.complement d y) y
  ipra_obtain ⟨forward,lifts,rows⟩ := h
  exact .andI ((column_tests A seed split places i x d f N u (inst2 W.map d y) hp).andE₁.impE forward)
    (.andI ((column_tests A seed split places i x d f N u (inst2 T.lifts d y) hp).andE₁.impE lifts) rows)

#print axioms column_tests
#print axioms tests_of_membership

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
