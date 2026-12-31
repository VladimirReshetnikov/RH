import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalReferenceTransition
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLevelFamily
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrincipalTransition
import IPRADerivations.Core.GuardedEquivalence

/-! # Comparing frame transitions through a common reference

At every prime through K, the reference changes for i and j agree to
precision vₚ(K) exactly when the transition from i to j is principal.
The changes between j and the reference must be integral in both directions. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 37000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val subst_val)
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat)
open RationalLevelFamily (regular congruent)
open RationalMatrixAlgebra (identityMat subst_identityMat integralRect subst_integralRect)
open RationalMatrixValuation (modAt subst_modAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def parameters (U h D x i r : PTm n) := pairT U (pairT h (pairT D (pairT x (pairT i r))))

ipra_subst parameters

def transitions (Y L : PTm 2) : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (pairVectorField 5 (var 1)))
    (transition Y L (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)

theorem transitions_at (Y L : PTm 2) (p U h D x i r : PTm n) :
    Γ ⊢[PRAAx] inst2 (transitions Y L) p (parameters U h D x i r) ≐ transition Y L p U h D x i r := by
  refine (subst_pairVector_eq (k := 5)
    (transition Y L (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)) p ![U,h,D,x,i,r]).eqTrans ?_
  rw [subst_transition]
  exact .eqRefl _

def principalLevel (Y L : PTm 2) (U h D K x i j : PTm n) :=
  let t := fun z : PTm n => Syn.shift z
  let m := t U*t h
  Fm.all (le (var 0) (t K) ⟶ prime (var 0) ⟶ modAt (var 0) (val (var 0) (t K))
    (transition Y L (var 0) (t U) (t h) (t D) (t x) (t i) (t j)) (identityMat m) m m)

ipra_subst principalLevel [subst_prime,subst_modAt,subst_val,subst_transition,subst_identityMat]

variable {Y L : PTm 2} {E a C U h D R x i j r : PTm n}

private theorem regular_of_eq {A B p : PTm n} (e : Γ ⊢[PRAAx] A ≐ B)
    (f : Γ ⊢[PRAAx] isBlockAlgMat E a U U h B ⋏ integralRect p B (U*h) (U*h)) :
    Γ ⊢[PRAAx] isBlockAlgMat E a U U h A ⋏ integralRect p A (U*h) (U*h) := by
  ipra_rw [e] using [subst_isBlockAlgMat,subst_integralRect]
  exact f

private theorem mod_at_iff (p s m : PTm n) {A B A' B' : PTm n}
    (e : Γ ⊢[PRAAx] A ≐ A') (f : Γ ⊢[PRAAx] B ≐ B') :
    Γ ⊢[PRAAx] Fm.iff (modAt p s A B m m) (modAt p s A' B' m m) := by
  ipra_rw [e,f] using [Fm.iff,subst_modAt]
  exact .iffRefl _

theorem regular_transition (K : PTm n) (fac : Γ ⊢[PRAAx] classFactor Y L E a C U h D x i r) :
    Γ ⊢[PRAAx] regular (transitions Y L) E a U U h K (parameters U h D x i r) := by
  unfold regular
  ipra_enter [_hl,hp] with [fac] using [subst_classFactor,subst_parameters,subst_prime,
    subst_isBlockAlgMat,subst_integralRect,subst_inst2]
  ipra_scope p _ _ shifting [U,h,D,x,i,r]
  exact regular_of_eq (transitions_at Y L p U' h' D' x' i' r') (transition_integral hp fac)

theorem transition_iff (K i : PTm n) (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (fj : Γ ⊢[PRAAx] classFrame Y L E a C U h D R x j)
    (fr : Γ ⊢[PRAAx] classFrame Y L E a C U h D R x r)
    (jr : Γ ⊢[PRAAx] classFactor Y L E a C U h D x j r)
    (rj : Γ ⊢[PRAAx] classFactor Y L E a C U h D x r j) :
    Γ ⊢[PRAAx] Fm.iff
      (congruent (transitions Y L) (U*h) (U*h) K (parameters U h D x i r) (parameters U h D x j r))
      (principalLevel Y L U h D K x i j) := by
  unfold congruent principalLevel
  refine .iffAll (.iffImpUnder (.iffImpUnder ?_))
  ipra_step [_hl,hp] with [b,fj,fr,jr,rj] using [subst_traceBasis,subst_classFrame,subst_classFactor,
    subst_parameters,subst_inst2,subst_modAt,subst_val,subst_transition,subst_identityMat]
  ipra_scope p _ _ shifting [U,h,D,K,x,i,j,r]
  refine (mod_at_iff p (val p K') (U'*h') (transitions_at Y L p U' h' D' x' i' r')
    (transitions_at Y L p U' h' D' x' j' r')).iffTrans ?_
  let M := localMatrix Y L p U' h' D' x'
  exact principal_transition_iff (B := M j') (R := M r') (m := U'*h') (s := val p K') (M i') hp
    (local_matrix_regular hp b fj).andE₂ (local_matrix_regular hp b fr).andE₂
    (transition_integral hp jr).andE₂ (transition_integral hp rj).andE₂

#print axioms subst_parameters
#print axioms transitions_at
#print axioms subst_principalLevel
#print axioms regular_transition
#print axioms transition_iff

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
