import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalClassLookup

/-! # The identity class occurs in every stable list of point codes

There are no primes through cutoff zero. The payload of such a row
is immaterial, and the row need not lie below the stabilization bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 44000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.GeneratedModels
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem isometric_zero (L : PTm 2) (E a H U h t : PTm n) :
    Γ ⊢[PRAAx] isometricPoint L E a H U h zero t := by
  unfold isometricPoint
  ipra_enter [low,hp] using [subst_prime,PTm.subst_zero]
  exact le_lt_absurd _ low (le_trans Common.one_le_two hp.andE₁)

theorem code_zero_active (E a C U h : PTm 1) (t y : PTm n) :
    Γ ⊢[PRAAx] neg (inst2 (isometricMask codeRows codeIndex E a C U h) (pairT zero t) y ≐ zero) := by
  refine (codeMask_iff E a C U h (pairT zero t) y).iffMpr ?_
  ipra_rw [fst_pair] using [subst_isometricPoint]
  exact isometric_zero codeRows _ _ _ _ _ _

theorem code_length_positive {M : PRAModel} {x : M.V} {R : PTm 3} {E a C U h B b y : PTm 1}
    (s : FirstCover.Stable M x R b y)
    (labels : ∀ N, FirstCover.Labels M x R N y B
      (activeRow M x (isometricMask codeRows codeIndex E a C U h) y)) :
    le one (FirstCover.length R b y) ∈ theory M x := by
  have f : pointAt codeRows E a C U h y zero zero ∈ theory M x := by
    ipra_derive []
    exact isometric_zero codeRows _ _ _ _ _ _
  ipra_derive [low := (s.code_spec (point_matches labels f)).1]
  exact lt_of_le_of_lt (zero_le _) low

#print axioms isometric_zero
#print axioms code_zero_active
#print axioms code_length_positive

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
