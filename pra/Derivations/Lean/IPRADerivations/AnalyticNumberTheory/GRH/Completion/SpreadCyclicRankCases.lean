import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCyclicLinkFilling
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitRankCases

/-! # Reduce the orbit check to the two moment estimates and matrix actions -/

set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 8200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedOrbit

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Slots (rank_le empty_fixer readCount state space)
open LeanProofs.IPRA.Analysis.RationalProjectedEnergy (OrbitTests)
open LeanProofs.IPRA.Analysis.RationalSymmetricFactorization (symmetric positivePivots)
open LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests.Assignment (matrices matrixLaws)
open SpreadLinkLabels (labels)
open SpreadLinkFilling (bessel range)
open SpreadLinkRatio (dimensions)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem check_from_matrices {T : OrbitTests n} {C E U inv F save load : PTm 2}
    {G H A N m s v b y u K w x q r L f ρ D J X Y W z t : PTm n}
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (field : Γ ⊢[PRAAx] prime q)
    (h : Γ ⊢[PRAAx] range b q r L T.level f ρ)
    (dims : Γ ⊢[PRAAx] dimensions N s v (bessel q r T.level f ρ D)
      b (q*r) L T.level f ρ D J X Y W) :
    let R := atPrime T q ρ
    let B := matrices C E
    let a := space q R.dimension z
    let S := R.assigned B U G H A N m s b y q ρ f (state q R.dimension (pw q ρ) a) t
    let i := S.selected U G H A N m s b y
    let J₀ := bessel q r T.level f ρ D
    (Γ ⊢[PRAAx] matrixLaws inv C E N q R.dimension f u a) →
    (Γ ⊢[PRAAx] (S.screened B.tests readCount).rankCases U F G H A N m s v b y K w (J₀*s) q ρ f
      (labels save load S.fixer S.scalar (pw (q*r) f*J₀) N
        (pairT i S.fixerArg) S.testArg x)) →
    (Γ ⊢[PRAAx] ((S.screened B.tests readCount).withPieces F s K w).check U inv G H A N m s v b y u) := by
  intro R B a S i J₀ act cases
  have hd : Γ ⊢[PRAAx] le ρ R.dimension := by
    change Γ ⊢[PRAAx] le ρ (T.level+(two*ρ+one))
    ipra_le!
  have hq := le_trans Common.one_le_two field.andE₁
  have split := OrbitTests.cases_of_matrices (T := R) (t := t) hq hd act cases
  exact check_from_dimensions (T := S.screened B.tests readCount) (x := x)
    (save := save) (load := load) hs hp h dims (rank_le _ _ i _) (empty_fixer _ _ _ _ _)
    (OrbitTests.decay_of_forms (T := S) field (OrbitTests.forms_of_assignment (T := R) field split))

#print axioms check_from_matrices

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedOrbit
