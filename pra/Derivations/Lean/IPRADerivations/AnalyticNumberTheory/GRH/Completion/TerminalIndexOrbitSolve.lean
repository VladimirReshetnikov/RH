import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexOrbitSeed

/-! Build the complete integral coordinate table using the solver on
one right-hand side followed by companion iteration. -/

set_option autoImplicit false
set_option maxHeartbeats 235000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open TerminalIndexedColumn (first join compose)
open TerminalIndexedCompanion (companion)
open TerminalIndexedMatrix (same mul lift)
open TerminalLatticeMap (carries)
open TerminalLocalCoefficient (coefficients)
open TerminalLocalSolver (solve)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem normalized (B D m : PTm n) :
    Γ ⊢[PRAAx] first (lift (solve B D m) m) (lift (seed B D m) m) m :=
  RationalMatrixDilation.first_repeatFirst (solve B D m) m

theorem seed_equation (p B D m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant B m)) :
    Γ ⊢[PRAAx] first (lift D m) (mul (lift B m) (lift (seed B D m) m) m) m := by
  have solved := RationalFirstColumnSolver.solved B D m (TerminalLocalMinor.rank p B m hp hn)
  exact join (RationalColumnComposition.restrict (RationalSquareComposition.symm solved))
    (compose (lift B m) (normalized _ _ _))

def coordinatesAt (C B D m : PTm n) := collect (companion C m) (seed B D m) m

ipra_subst coordinatesAt

theorem map_of_minors (p G X C B D m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant B m)) (hc : Γ ⊢[PRAAx] coefficients p C m)
    (h : Γ ⊢[PRAAx] shifts G C B m)
    (e : Γ ⊢[PRAAx] same (mul G X m) (mul X G m) m)
    (d : Γ ⊢[PRAAx] same (mul X (lift B m) m) (lift D m) m)
    (t : Γ ⊢[PRAAx] minors p B D m) :
    Γ ⊢[PRAAx] carries p X B B (coordinatesAt C B D m) m :=
  map _ _ _ _ _ _ _ _ hp hc h e d (seed_integral p B D m hp hn t) (seed_equation p B D m hp hn)

#print axioms seed_equation
#print axioms map_of_minors

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexOrbit
