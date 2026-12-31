import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceOrderReduction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOverorderEquivalence

/-! # One change of basis at all primes outside a fixed integer

Keep the chosen numerator and denominator fixed while quantifying
over primes. Only the forward basis needs a local argument. The
inverse has integral entries over the integers. -/

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 1900000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (subst_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integerRect subst_integerRect integral_of_integer)
open RationalLocalQuotient (quotient subst_quotient inverse_scale)
open RationalMatrixAlgebra
open RationalMatrixValuation (reducedOutside subst_reducedOutside reducedOutside_at reduced_radical)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M X d p E a D G C : PTm n}

def integralOutside (M X d : PTm n) :=
  Fm.all (prime (var 0) ⟶ neg (dvd (var 0) (Syn.shift M)) ⟶
    integralRect (var 0) (Syn.shift X) (Syn.shift d) (Syn.shift d))

ipra_subst integralOutside [subst_prime,subst_dvd,subst_integralRect]

theorem integralOutside_at (i : Γ ⊢[PRAAx] integralOutside M X d)
    (hp : Γ ⊢[PRAAx] prime p) (away : Γ ⊢[PRAAx] neg (dvd p M)) :
    Γ ⊢[PRAAx] integralRect p X d d := by
  ipra_elim i at p with [hp,away] using [integralOutside,subst_prime,subst_dvd,subst_integralRect]

theorem over_local_outside (ord : Γ ⊢[PRAAx] orderData E a d D)
    (red : Γ ⊢[PRAAx] reducedOutside M E d)
    (ig : Γ ⊢[PRAAx] integerRect G d d) (pg : Γ ⊢[PRAAx] le one (weight G d))
    (hc : Γ ⊢[PRAAx] le one C) (closed : Γ ⊢[PRAAx] overClosed E G d C) :
    Γ ⊢[PRAAx] integralOutside M (quotient C G d) d := by
  unfold integralOutside
  ipra_enter [hp,away] with [ord,red,ig,pg,hc,closed] using [subst_prime,subst_dvd,
    subst_orderData,subst_reducedOutside,subst_integerRect,subst_weight,
    subst_overClosed,subst_quotient,subst_integralRect]
  have rp := reducedOutside_at red hp away
  ipra_rcases reduced_radical hp ord.andE₁.andE₁ rp as ⟨r,t,nil⟩
  exact over_local_basis ord hp r t nil ig pg hc closed

#print axioms subst_integralOutside
#print axioms integralOutside_at
#print axioms over_local_outside

namespace OrderProgram

variable {Δ : List (Fm PTm 1)} {s : OrderProgram} {N q : PTm 1}

def sameOutside (s : OrderProgram) (N : PTm 1) :=
  integralOutside N s.toOriginal s.d ⋏ integerRect s.toEnlarged s.d s.d ⋏
    matEq (matMul s.toOriginal s.toEnlarged s.d s.d s.d) (identityMat s.d) s.d s.d ⋏
    matEq (matMul s.toEnlarged s.toOriginal s.d s.d s.d) (identityMat s.d) s.d s.d

theorem same_outside (ord : Δ ⊢[PRAAx] orderData s.E s.e s.d s.D)
    (red : Δ ⊢[PRAAx] reducedOutside N s.E s.d) : Δ ⊢[PRAAx] s.sameOutside N := by
  ipra_rcases chosen (p := s) ord as ⟨a,hc,u⟩
  have f := stage_full ord a hc (le_refl _)
  have i := over_local_outside ord red f.andE₁ f.andE₂ hc (stabilizer_closure ord a hc u)
  exact .andI i (.andI (basis_inverse_integer (s := s) ord)
    (inverse_scale s.basis s.denom s.d hc f.andE₂))

theorem sameAt_of_outside (h : Δ ⊢[PRAAx] s.sameOutside N)
    (hp : Δ ⊢[PRAAx] prime q) (away : Δ ⊢[PRAAx] neg (dvd q N)) : Δ ⊢[PRAAx] s.sameAt q :=
  .andI (integralOutside_at h.andE₁ hp away)
    (.andI (integral_of_integer hp h.andE₂.andE₁) h.andE₂.andE₂)

#print axioms same_outside
#print axioms sameAt_of_outside

end OrderProgram
end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
