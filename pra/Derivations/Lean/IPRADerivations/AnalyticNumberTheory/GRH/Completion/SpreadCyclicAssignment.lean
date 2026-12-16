import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCyclicLinkForms
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitAssignment

/-! # Link comparison with a computed maximizing assignment

The number of places bounds the rank. The zero word represents
the unrestricted group. At a proper assignment, test the leading
blocks at the first vacancy. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedOrbit

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Slots (rank_le empty_fixer readCount)
open LeanProofs.IPRA.Analysis.RationalProjectedEnergy (OrbitTests)
open LeanProofs.IPRA.Analysis.RationalSymmetricFactorization (symmetric positivePivots)
open LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests (Assignment)
open SpreadLinkLabels (labels)
open SpreadLinkRatio (lifts volume)
open SpreadBesselFactorials (series)
open SpreadLinkReserve (reserve)
open SpreadLinkFilling (bessel)
open SpreadLinkConditions (tests)
open SpreadNeighborRankWeights.Program (cardinalities numerator dimension_of_totals)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem check_from_assignment {T : OrbitTests n} {B : Assignment} {U inv F save load : PTm 2}
    {G H A N m s v b y u K w x q r L f ρ D J X Y W w₀ u₀ H₀ P Q z t : PTm n}
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (field : Γ ⊢[PRAAx] prime q)
    (arith : Γ ⊢[PRAAx] tests b q r L T.level f ρ w₀ u₀ H₀ P Q)
    (hw : Γ ⊢[PRAAx] le one W) (hy : Γ ⊢[PRAAx] le one Y)
    (vol : Γ ⊢[PRAAx] volume P Q T.level f ρ (X*reserve f (lifts ρ)) Y
      (series T.level (pred (lifts ρ))))
    (card : Γ ⊢[PRAAx] cardinalities N s v T.level L f ρ D J X
      (numerator b w₀ H₀ u₀ T.level f ρ Y) W) :
    let R := atPrime T q ρ
    let S := R.assigned B U G H A N m s b y q ρ f z t
    let i := S.selected U G H A N m s b y
    let J₀ := bessel q r T.level f ρ D
    (Γ ⊢[PRAAx] R.assignmentCases B U inv F G H A N m s v b y u K w (J₀*s) q ρ f z t
      (labels save load S.fixer S.scalar (pw (q*r) f*J₀) N
        (pairT i S.fixerArg) S.testArg x)) →
    (Γ ⊢[PRAAx] ((S.screened B.tests readCount).withPieces F s K w).check U inv G H A N m s v b y u) := by
  intro R S i J₀ cases
  exact check_from_forms (T := S) (x := x) (save := save) (load := load) (B := B.tests)
    (length := readCount) hs hp field arith hw hy vol card (rank_le _ _ i _) (empty_fixer _ _ _ _ _)
    (OrbitTests.forms_of_assignment (T := R) field cases)

#print axioms check_from_assignment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedOrbit
