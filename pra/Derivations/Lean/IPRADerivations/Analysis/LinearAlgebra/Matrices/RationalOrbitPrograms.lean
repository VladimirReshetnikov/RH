import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitRankCases
import IPRADerivations.Combinatorics.WeightedTests.SpreadImageLabels

/-! # Orbit programs for a pair of actions, an exceptional list and a sum of pieces -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests
open Slots
open RationalMatrixFamilies (pieceSum sumData)
open RationalClearedSums (weights)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMinorUnion (mask)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerExtension (peak)

variable {n : ℕ}

def programs (C E U F L : PTm 2) (G H A N m s b y K w k q ρ f d z R x : PTm n) : OrbitTests n :=
  let B := Assignment.matrices C E
  let M := pw q ρ
  let D := radix M
  let a := state q d M (space q d z)
  let v := params D f a
  let I := pred (pw D f)
  let i := peak (weights (orbitTerm U)) (Slots.fixer B.action) Slots.rank I N b k (weightData U G H A N m s y) v
  let j := firstVacant D f i
  let fail := ResiduePivot.bad B.tests.kernel B.tests.readPrime
  { approx := pieceSum F
    approxArg := sumData s K w
    fixer := Slots.fixer B.action
    rank := Slots.rank
    scalar := Listing.marked L
    closed := mask fail readCount
    coset := Slots.coset B.action B.scale
    vectorChild := refineAt primal
    dualChild := refineAt Slots.dual
    pairing := ResiduePivot.pairing
    vector := orbit B.action primal
    dual := orbit B.action Slots.dual
    kernel := B.tests.kernel
    bad := fail
    lastIndex := I
    cosetCount := pw (inst2 B.scale zero a) f
    level := k
    fieldSize := q
    minorCount := succ ρ
    dimension := d
    fixerArg := v
    testArg := atPlace j M a (window q ρ (Listing.data R N x)) }

open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkLabels (labels)

theorem programs_labels {Γ : List (Fm PTm n)} (C E U F L : PTm 2)
    (G H A m s b y K w k q ρ f d z x : PTm n) {R N : PTm n}
    (hR : Γ ⊢[PRAAx] le one R) (hN : Γ ⊢[PRAAx] le one N) :
    let S := programs C E U F L G H A N m s b y K w k q ρ f d z R x
    let i := S.selected U G H A N m s b y
    Γ ⊢[PRAAx] labels (Listing.save L) (Listing.load L) S.fixer S.scalar R N
      (pairT i S.fixerArg) S.testArg (Listing.data R N x) := by
  intro S i
  let M := pw q ρ
  exact Listing.labels_of_list L (Assignment.matrices C E).action (pairT i S.fixerArg)
    (firstVacant (radix M) f i) M (state q d M (space q d z)) q ρ x hR hN

#print axioms programs_labels

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests
