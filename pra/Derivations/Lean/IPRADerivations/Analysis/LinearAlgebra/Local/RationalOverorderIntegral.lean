import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOverorderOutside

/-! # From a finite list of local basis tests to an integral basis change

A local check at p lets us remove a factor p from the exceptional
integer. Repeated factors use the same check. Once the exceptional
integer is one, the finite denominator test gives integral matrices. -/

set_option autoImplicit false
set_option maxRecDepth 33000
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (subst_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (prime_not_dvd_mul)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDivisorSupport (supportedBy subst_supportedBy avoid of_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalIntegralBlocks (integerRect rectTests integer_of_rectTests integral_of_integer)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {M p X d : PTm n}

theorem strip_supported {R : PTm n} (h : Γ ⊢[PRAAx] integralOutside (R*M) X d)
    (s : Γ ⊢[PRAAx] supportedBy R p)
    (hp : Γ ⊢[PRAAx] prime p) (i : Γ ⊢[PRAAx] integralRect p X d d) :
    Γ ⊢[PRAAx] integralOutside M X d := by
  unfold integralOutside
  ipra_enter [hq,away] with [h,s,hp,i] using
    [subst_prime,subst_dvd,subst_supportedBy,subst_integralOutside,subst_integralRect]
  ipra_scope q sh _
  ipra_cases eq_or_ne (rem (sh p) q) zero as [div,miss] with [h,s,hp,i,hq,away]
  · ipra_rw [prime_eq_of_dvd hp hq.andE₁ div] using [subst_integralRect]
    exact i
  exact integralOutside_at h hq (prime_not_dvd_mul hq (avoid s hq miss) away)

theorem strip_exceptional (h : Γ ⊢[PRAAx] integralOutside (p*M) X d)
    (hp : Γ ⊢[PRAAx] prime p) (i : Γ ⊢[PRAAx] integralRect p X d d) :
    Γ ⊢[PRAAx] integralOutside M X d :=
  strip_supported h (of_dvd (dvd_refl p)) hp i

theorem integer_of_outside_one (i : Γ ⊢[PRAAx] integralOutside one X d) :
    Γ ⊢[PRAAx] integerRect X d d := by
  apply integer_of_rectTests
  ipra_enter [_bound,hp] with [i] using [rectTests,subst_integralOutside,subst_prime,subst_integralRect]
  exact integralOutside_at i hp (Common.not_dvd_one hp.andE₁)

#print axioms strip_supported
#print axioms strip_exceptional
#print axioms integer_of_outside_one

namespace OrderProgram

variable {Δ : List (Fm PTm 1)} {s : OrderProgram} {N q : PTm 1}

def sameIntegral (s : OrderProgram) :=
  integerRect s.toOriginal s.d s.d ⋏ integerRect s.toEnlarged s.d s.d ⋏
    matEq (matMul s.toOriginal s.toEnlarged s.d s.d s.d) (identityMat s.d) s.d s.d ⋏
    matEq (matMul s.toEnlarged s.toOriginal s.d s.d s.d) (identityMat s.d) s.d s.d

theorem sameAt_of_integral (h : Δ ⊢[PRAAx] s.sameIntegral) (hq : Δ ⊢[PRAAx] prime q) :
    Δ ⊢[PRAAx] s.sameAt q :=
  .andI (integral_of_integer hq h.andE₁)
    (.andI (integral_of_integer hq h.andE₂.andE₁) h.andE₂.andE₂)

theorem sameIntegral_of_outside (h : Δ ⊢[PRAAx] s.sameOutside N)
    (i : Δ ⊢[PRAAx] integralOutside one s.toOriginal s.d) : Δ ⊢[PRAAx] s.sameIntegral :=
  .andI (integer_of_outside_one i) h.andE₂

#print axioms sameAt_of_integral
#print axioms sameIntegral_of_outside

end OrderProgram
end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
