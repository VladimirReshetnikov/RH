import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePath
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCoordinatePrice

/-! Accept local chains into the effective signed lattice, without
requiring determinant replacements as separate inputs. The source
basis is the final entry of the chain. -/

set_option autoImplicit false
set_option maxHeartbeats 130000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticePrice

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Primes (prime)
open RationalMatrixProductDeterminant (product)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCoordinatePrice (scale tests)
open TerminalEffectiveColumns (columns)
open TerminalIndexedMatrix (lift same mul assoc trans symm refl compose lift_product)
open TerminalLatticeMap (carries)
open TerminalLatticePath (steps power)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardBasis (localAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  (s : SourceData) (P τ h r u : PTm 1) (G V : ZB)

private theorem coordinates {X B L U S p m : PTm n}
    (target : Γ ⊢[PRAAx] same (lift L m) (lift (product B S m) m) m)
    (map : Γ ⊢[PRAAx] carries p (lift X m) B L U m) :
    Γ ⊢[PRAAx] same (lift (product X B m) m) (lift (product B (product S U m) m) m) m := by
  have t := trans target (lift_product B S m)
  have a := compose t (refl (lift U m) m)
  have b := trans (lift_product X B m) map.andE₂
  have c := trans b a
  have d := trans c (assoc (lift B m) (lift S m) (lift U m) m)
  have e := compose (refl (lift B m) m) (lift_product S U m (Γ := Γ))
  have f := trans (lift_product B (product S U m) m) e
  exact trans d (symm f)

theorem paid (p x X B L U m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant B m))
    (target : Γ ⊢[PRAAx] same (lift L m)
      (lift (product B (scale s P τ h r u G V p x m) m) m) m)
    (map : Γ ⊢[PRAAx] carries p (lift X m) B L U m) :
    Γ ⊢[PRAAx] columns s P τ h r u G V p x B (product X B m) m :=
  tests s P τ h r u G V p x B (product X B m) U m hp hn map.andE₁ (coordinates target map)

theorem local_at (A m : PTm 1) (p x B U : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant (entry B (scalarAt P x)) (scalarAt m x)))
    (target : Γ ⊢[PRAAx] same (lift (entry B zero) (scalarAt m x))
      (lift (product (entry B (scalarAt P x)) (scale s P τ h r u G V p x (scalarAt m x))
        (scalarAt m x)) (scalarAt m x)) (scalarAt m x))
    (maps : Γ ⊢[PRAAx] steps p (lift (scalarAt A x) (scalarAt m x)) B U (scalarAt m x) (scalarAt P x)) :
    Γ ⊢[PRAAx] localAt s P τ h r u G V A m p x (entry B (scalarAt P x)) :=
  paid s P τ h r u G V p x (TerminalLocalProfile.operator (scalarAt A x) (scalarAt m x) (scalarAt P x))
    (entry B (scalarAt P x)) (entry B zero) (TerminalLatticePath.walk U (scalarAt m x) (scalarAt P x))
    (scalarAt m x) hp hn target (power p (scalarAt A x) B U (scalarAt m x) (scalarAt P x) hp maps)

#print axioms paid
#print axioms local_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticePrice
