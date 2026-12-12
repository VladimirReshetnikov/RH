import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexOrbitBasis

/-! In a cyclic basis the first column suffices for every commuting
operator. All remaining columns are computed from the integral monic
relation of the same generator. -/

set_option autoImplicit false
set_option maxHeartbeats 225000
set_option maxRecDepth 6900

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalDeterminantPrimeIntegral (integralMatrix)
open TerminalIndexedColumn (first)
open TerminalIndexedCompanion (companion integral_companion)
open TerminalIndexedMatrix (lift mul same trans symm assoc compose refl)
open TerminalLatticeMap (carries)
open TerminalLocalCoefficient (coefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem commuting (G X C B D m : PTm n)
    (h : Γ ⊢[PRAAx] shifts G C B m)
    (e : Γ ⊢[PRAAx] same (mul G X m) (mul X G m) m)
    (d : Γ ⊢[PRAAx] same (mul X (lift B m) m) (lift D m) m) :
    Γ ⊢[PRAAx] shifts G C D m := by
  unfold shifts at h ⊢
  have a := trans (compose (refl G m) (symm d)) (symm (assoc G X (lift B m) m))
  have b := trans (compose e (refl (lift B m) m)) (assoc X G (lift B m) m)
  have c := trans (compose (refl X m) h) (symm (assoc X (lift B m) (lift (companion C m) m) m))
  have k := compose d (refl (lift (companion C m) m) m)
  have u := trans a b
  have v := trans c k
  exact trans u v

theorem map (p G X C B D U m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] coefficients p C m)
    (h : Γ ⊢[PRAAx] shifts G C B m)
    (e : Γ ⊢[PRAAx] same (mul G X m) (mul X G m) m)
    (d : Γ ⊢[PRAAx] same (mul X (lift B m) m) (lift D m) m)
    (u : Γ ⊢[PRAAx] integralMatrix p U m)
    (a : Γ ⊢[PRAAx] first (lift D m) (mul (lift B m) (lift U m) m) m) :
    Γ ⊢[PRAAx] carries p X B B (collect (companion C m) U m) m :=
  .andI (integral _ _ _ _ hp (integral_companion _ _ _ hp hc) u)
    (trans d (coordinates G C B D U m h (commuting G X C B D m h e d) a))

#print axioms commuting
#print axioms map

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexOrbit
