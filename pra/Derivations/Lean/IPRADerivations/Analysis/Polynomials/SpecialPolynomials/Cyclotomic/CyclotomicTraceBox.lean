import IPRADerivations.Analysis.LinearAlgebra.Gram.QuadraticRowEnergy
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRefinedCount

/-! # Integral label boxes from energy bounds on two matrices

A row of either coefficient table encodes a single entry of a
square matrix over the order. Interleave its real and quadratic
coordinates in the order used by the trace metric. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 33000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.FilteredEnumeration

open LeanProofs.IPRA.Foundations.BoundedSyntax (onRows)
open LeanProofs.IPRA.QBody (boundedEnergy subst_boundedEnergy rect_small_of_energy
  unitDual subst_unitDual)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def energyPair (G R : QBody) (H P U b x i : PTm n) :=
  boundedEnergy G H b (U*U) (phi P) (pairT i x) ⋏
  boundedEnergy R H b (U*U) (phi P) (pairT i x)

ipra_subst energyPair [subst_boundedEnergy,phi,subst_pairT]

def energyPairs (G R : QBody) (mask : PTm 2) (N H P U b x : PTm n) :=
  onRows mask N x (energyPair G R (Syn.shift H) (Syn.shift P) (Syn.shift U)
    (Syn.shift b) (Syn.shift x) (var 0))

theorem short_pairs_of_energy (G R : QBody) (mask : PTm 2) (N H P U b x : PTm n)
    (d : Γ ⊢[PRAAx] unitDual H (two*phi P))
    (e : Γ ⊢[PRAAx] energyPairs G R mask N H P U b x) :
    Γ ⊢[PRAAx] shortPairs G R mask N P U b x := by
  have s := step_of_all e
  unfold shortPairs onRows
  ipra_enter [_hi,_ai] with [d] using [subst_unitDual,phi]
  exact .andI (rect_small_of_energy G _ _ _ _ _ d s.andE₁)
    (rect_small_of_energy R _ _ _ _ _ d s.andE₂)

#print axioms short_pairs_of_energy

end LeanProofs.IPRA.Analysis.CyclotomicFrame
