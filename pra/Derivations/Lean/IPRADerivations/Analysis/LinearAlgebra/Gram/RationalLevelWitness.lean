import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTransitionWord
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTransportEquivalence

/-! # A double-coset factorization gives an explicit principal witness

The computed transition k is on the right of the factorization
g = γ G k. The test for a candidate γ examines its inverse k⁻¹.
Integrality of the trace adjoint suffices to reverse the orientation. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 52000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val subst_val)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matInv_unique)
open RationalMatrixValuation (modAt subst_modAt principal_inverse)
open RationalPositiveDefiniteInverse (ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a C U h D K g G A B p : PTm n}

theorem local_change_of_factor (hp : Γ ⊢[PRAAx] prime p) (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (hg : Γ ⊢[PRAAx] nonzero (determinant g (U*h)))
    (f : Γ ⊢[PRAAx] localFactor E a (basisTraceGram E C h) p U h g G A B) :
    let m := U*h
    let Z := transport g G (quotient A B m) m
    let k := quotient (frame G B m) (frame g A m) m
    Γ ⊢[PRAAx] integralRect p Z m m ⋏ matEq (matMul Z k m m m) (identityMat m) m m := by
  have unit := f.andE₂.andE₁
  have prod := transport_factor hg f.andE₂.andE₂.andE₂
  have e := matInv_unique _ _ _ _ prod (ratInv_mul_right _ _ unit.andE₁.andE₂)
  exact .andI (integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _) e
    (integral_isometry_inverse hp b unit f.andE₂.andE₂.andE₁)) prod

variable {Y L : PTm 2} {x i j R : PTm n}

theorem principal_level_at (f : Γ ⊢[PRAAx] principalLevel Y L U h D K x i j)
    (hp : Γ ⊢[PRAAx] prime p) (leK : Γ ⊢[PRAAx] le p K) :
    Γ ⊢[PRAAx] modAt p (val p K) (transition Y L p U h D x i j) (identityMat (U*h)) (U*h) (U*h) := by
  ipra_elim f at p with [leK,hp] using [principalLevel,subst_prime,subst_val,subst_modAt,
    subst_transition,subst_identityMat]

theorem sends_of_level (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (row : Γ ⊢[PRAAx] classFrame Y L E a C U h D R x i)
    (f : Γ ⊢[PRAAx] levelFactor Y L E a C U h D K x i j) :
    let z := payload U h D x
    let γ := quotient (inst2 Y i x) (inst2 Y j x) (U*h)
    Γ ⊢[PRAAx] sends L E a (basisTraceGram E C h) U h D K γ (pairT i z) (pairT j z) := by
  have v := valid_point (frame_point row)
  refine .andI (global_factor_at f.andE₁ prime_two).andE₁ (.andI ?_ ?_)
  · unfold integralThrough
    ipra_enter [_le,hp] with [b,v,f] using [subst_integralRect,subst_changeAt,subst_traceBasis,
      subst_validPoint,subst_levelFactor,subst_prime,subst_quotient,subst_inst2,subst_payload,subst_pairT]
    exact (local_change_of_factor hp b (valid_at hp v) (global_factor_at f.andE₁ hp)).andE₁
  unfold principalChange
  ipra_enter [leK,hp] with [b,v,f] using [subst_traceBasis,subst_validPoint,subst_levelFactor,
    subst_prime,subst_val,subst_modAt,subst_identityMat,subst_changeAt,subst_quotient,
    subst_inst2,subst_pairT,subst_payload]
  have z := local_change_of_factor hp b (valid_at hp v) (global_factor_at f.andE₁ hp)
  exact principal_inverse hp z.andE₁ z.andE₂ (principal_level_at f.andE₂ hp leK)

theorem equivalent_of_level {F : TransportLevel} {c : PTm n}
    (inc : Γ ⊢[PRAAx] containsPrincipal F (U*h) K c) (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (row : Γ ⊢[PRAAx] classFrame Y L E a C U h D R x i)
    (f : Γ ⊢[PRAAx] levelFactor Y L E a C U h D K x i j) :
    let z := payload U h D x
    Γ ⊢[PRAAx] equivalentAt F L E a (basisTraceGram E C h) U h D c (pairT i z) (pairT j z) :=
  equivalent_of_accepts (accepts_of_sends inc (sends_of_level b row f))

#print axioms local_change_of_factor
#print axioms principal_level_at
#print axioms sends_of_level
#print axioms equivalent_of_level

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
