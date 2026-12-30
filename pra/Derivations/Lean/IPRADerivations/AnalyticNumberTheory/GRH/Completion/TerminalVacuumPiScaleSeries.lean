import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumTwoSidedSeries
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianNamedAxisDual
import IPRADerivations.Analysis.Gamma.HalfInteger.SquareRoots.GaussianNamedPiScale

/-! # Signed Gaussian reciprocal with the archimedean scale

Both operators are supplied in the same convention. Their forward
tables represent T⁻¹ and S⁻¹ and their recovery tables represent T
and S. Transposing the second pair in reverse order gives right
multiplication by S. The scalar is computed from d and D. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumPiScaleSeries

open_ipra

open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open GaussianNamedAxisOperator (Op ready)
open GaussianNamedAxisDual (dual ready_dual)
open GaussianNamedScalarMatrix (operator table)
open GaussianNamedTwoSidedAction (bundle)
open GaussianNamedPiScale (nameF data bound)
open GaussianSignedShell (invertible)
open TerminalVacuumTwoSidedSeries (series args scaled_reciprocal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scalar := operator nameF (GaussianNameReciprocal.nameF nameF)

def values (l r : Op) (R C P d D y z u v e : PTm n) :=
  let x := data two D d
  let inv := GaussianNameReciprocal.nameData (bound two D d) x
  args scalar l (dual r) R C P d
    (bundle (table (phi P) x) y v) (bundle (table (phi P) inv) z u) e

theorem reciprocal (E S : PTm 3) (l r : Op) (R C P d D y z u v e : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (class7 : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7) (hD : Γ ⊢[PRAAx] le one D)
    (hl : Γ ⊢[PRAAx] ready l (phi P) R y z) (hr : Γ ⊢[PRAAx] ready r (phi P) C u v) :
    Γ ⊢[PRAAx] invertible (series E S scalar l (dual r)) (values l r R C P d D y z u v e) := by
  have c := GaussianNamedPiScale.certified two D d Common.one_le_two hD
    (le_trans Common.one_le_two hd.andE₁)
  exact scaled_reciprocal E S nameF l (dual r) R C P d (bound two D d) (data two D d)
    y z v u e hP hd class7 c.andE₁ c.andE₂.andE₁ hl (ready_dual r _ _ _ _ hr)

theorem reciprocal_closed (E S : PTm 3) (l r : Op) :
    let R : PTm 10 := var 0
    let C : PTm 10 := var 1
    let P : PTm 10 := var 2
    let d : PTm 10 := var 3
    let D : PTm 10 := var 4
    let y : PTm 10 := var 5
    let z : PTm 10 := var 6
    let u : PTm 10 := var 7
    let v : PTm 10 := var 8
    let e : PTm 10 := var 9
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 10
      (le one P ⋏ Primes.prime d ⋏ (rem d (num 8) ≐ num 7) ⋏ le one D ⋏
        ready l (phi P) R y z ⋏ ready r (phi P) C u v ⟶
        invertible (series E S scalar l (dual r)) (values l r R C P d D y z u v e)) := by
  refine closeUniv 10 (.impI ?_)
  ipra_branch inputs
  ipra_rcases inputs as ⟨hP,hd,class7,hD,hl,hr⟩
  exact reciprocal E S l r _ _ _ _ _ _ _ _ _ _ hP hd class7 hD hl hr

#print axioms reciprocal
#print axioms reciprocal_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumPiScaleSeries
