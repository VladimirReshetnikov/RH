import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalClassFrame

/-! # Local changes of frame for a pair of class representatives

A transition from i to j multiplies the local frame at i on the left
to give the local frame at j. A class factor certifies that this map
is an integral block-algebra matrix at every prime. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalMatrixAlgebra (integralRect)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def localMatrix (Y L : PTm 2) (p U h D x i : PTm n) :=
  frame (point L p D (U*h) (pairT i (payload U h D x))) (inst2 Y i x) (U*h)

def transition (Y L : PTm 2) (p U h D x i j : PTm n) :=
  quotient (localMatrix Y L p U h D x j) (localMatrix Y L p U h D x i) (U*h)

ipra_subst localMatrix [subst_frame,subst_point,subst_pairT,subst_payload,subst_inst2]
ipra_subst transition [subst_quotient,subst_localMatrix]

variable {Y L : PTm 2} {p E a C U h D R x i j : PTm n}

theorem local_matrix_regular (hp : Γ ⊢[PRAAx] prime p) (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (f : Γ ⊢[PRAAx] classFrame Y L E a C U h D R x i) :
    Γ ⊢[PRAAx] regularGL E a U h (localMatrix Y L p U h D x i) :=
  regular_frame b.andE₂.andE₁.andE₁ (frame_at_prime hp b f.andE₂.andE₁).andE₁.andE₁ f.andE₁

theorem transition_integral (hp : Γ ⊢[PRAAx] prime p)
    (fac : Γ ⊢[PRAAx] classFactor Y L E a C U h D x i j) :
    let t := transition Y L p U h D x i j
    Γ ⊢[PRAAx] isBlockAlgMat E a U U h t ⋏ integralRect p t (U*h) (U*h) := by
  have f := (global_factor_at fac hp).andE₂
  exact .andI f.andE₁.andE₁.andE₁ f.andE₂.andE₁

#print axioms subst_localMatrix
#print axioms subst_transition
#print axioms local_matrix_regular
#print axioms transition_integral

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
