import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCyclicLinkTotals
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitForms

/-! # Link the matrix tests at the first prime to the orbit check

The two programs in the kernel witness read the prime and the
blocks of the selected place. The kernel, the failure tests and
the open indicator are computed from these programs. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedOrbit

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis.RationalNaturalKernel (KernelWitness)
open LeanProofs.IPRA.Analysis.RationalProjectedEnergy (OrbitTests)
open LeanProofs.IPRA.Analysis.RationalSymmetricFactorization (symmetric positivePivots)
open SpreadFixerScore (empty)
open SpreadLinkLabels (labels)
open SpreadLinkRatio (lifts volume)
open SpreadBesselFactorials (series)
open SpreadLinkReserve (reserve)
open SpreadLinkFilling (bessel)
open SpreadLinkConditions (tests)
open SpreadNeighborRankWeights.Program (cardinalities numerator dimension_of_totals)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem check_from_forms {T : OrbitTests n} {B : KernelWitness} {length U inv F save load : PTm 2}
    {G H A N m s v b y u K w x q r L f ρ D J X Y W w₀ u₀ H₀ P Q : PTm n}
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (field : Γ ⊢[PRAAx] prime q)
    (arith : Γ ⊢[PRAAx] tests b q r L T.level f ρ w₀ u₀ H₀ P Q)
    (hw : Γ ⊢[PRAAx] le one W) (hy : Γ ⊢[PRAAx] le one Y)
    (vol : Γ ⊢[PRAAx] volume P Q T.level f ρ (X*reserve f (lifts ρ)) Y
      (series T.level (pred (lifts ρ))))
    (card : Γ ⊢[PRAAx] cardinalities N s v T.level L f ρ D J X
      (numerator b w₀ H₀ u₀ T.level f ρ Y) W)
    (hr : Γ ⊢[PRAAx] le (inst2 T.rank (T.selected U G H A N m s b y) T.fixerArg) f)
    (start : Γ ⊢[PRAAx] empty T.fixer N T.fixerArg)
    (cases : Γ ⊢[PRAAx] (atPrime T q ρ).formTests B length U inv F G H A N m s v b y u K w
      (bessel q r T.level f ρ D*s) q f
      (labels save load T.fixer T.scalar (pw (q*r) f*bessel q r T.level f ρ D) N
        (pairT (T.selected U G H A N m s b y) T.fixerArg) T.testArg x)) :
    Γ ⊢[PRAAx] (((atPrime T q ρ).screened B length).withPieces F s K w).check U inv G H A N m s v b y u := by
  exact check_from_totals (T := (atPrime T q ρ).screened B length)
    (x := x) (save := save) (load := load) hs hp arith hw hy vol card hr start
    (OrbitTests.decay_of_forms (T := atPrime T q ρ) field cases)

#print axioms check_from_forms

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedOrbit
