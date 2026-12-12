import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexAllowance

/-! Two independent changes of the selected columns. Each determinant
loss is paid once at the full exponent. The changed Gram action uses
the original per-column gain on each side. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalArithmetic (multiply)
open RationalMatrixProductDeterminant (product)
open RationalScalarPowerGaussianEmbedding (power)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalEffectiveColumns (columns)
open TerminalIndexedCompanion (unit)
open TerminalIndexedMatrix (lift refl)
open TerminalLocalProfile (operator)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalWeightedOrbit (maps)
open TerminalWeightedScalar (matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def change (p P X U Y m : PTm n) (l : ZT n) :=
  factor X U Y m ⋏ maps Y U Y m ⋏ matrix p (scalar p l) (operator U m P) m

theorem remove (p P X U Y m c : PTm n) (l : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (e : Γ ⊢[PRAAx] change p P X U Y m l)
    (w : Γ ⊢[PRAAx] matrix p c (operator Y m P) m) :
    Γ ⊢[PRAAx] matrix p (multiply (scalar p l) c) (operator X m P) m :=
  join hp (powers p X U Y m P hp e.andE₁ e.andE₂.andE₁) e.andE₂.andE₂ w

theorem both (p P X U Z V Y m k : PTm n) (a l b : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (left : Γ ⊢[PRAAx] change p P X U Z m l)
    (right : Γ ⊢[PRAAx] change p P Z V Y m b)
    (w : Γ ⊢[PRAAx] matrix p (power (scalar p (-a)) (k+k)) Y m) :
    Γ ⊢[PRAAx] matrix p (charge p k P a l b) (operator X m P) m :=
  remove _ _ _ _ _ _ _ _ hp left
    (remove _ _ _ _ _ _ _ _ hp right (TerminalWeightedPower.powered p _ Y m P hp w))

variable (s : SourceData) (P τ h r u : PTm 1) (G V : ZB)

theorem bilateral (p x X U Z W Y m : PTm n) (l b : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (left : Γ ⊢[PRAAx] change p (scalarAt P x) X U Z m l)
    (right : Γ ⊢[PRAAx] change p (scalarAt P x) Z W Y m b)
    (w : Γ ⊢[PRAAx] matrix p (power (scalar p (-s.rounded.val p x)) (scalarAt r x+scalarAt r x)) Y m)
    (budget : Γ ⊢[PRAAx] fees s P τ h u G V p x m l b) :
    Γ ⊢[PRAAx] columns s P τ h r u G V p x (unit m)
      (product (operator X m (scalarAt P x)) (unit m) m) m := by
  have full := both p (scalarAt P x) X U Z W Y m (scalarAt r x) (s.rounded.val p x) l b hp left right w
  have eq := TerminalWeightedPair.action p X X m hp (refl (lift X m) m)
  have fee := funded s P τ h r u G V p x m l b hp budget
  exact exact_columns s P τ h r u G V p x _ X (unit m) X m hp
    (TerminalStandardPower.basis p m hp).andE₁ fee.andE₁ eq full fee.andE₂

#print axioms both
#print axioms bilateral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
