import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOverorderLocal
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOverorderInverse
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalBasisChange
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalReducedRadical

/-! # Local comparison with the computed maximal order

The old and new lattices agree locally wherever a radical
generator is available. In particular this works at each prime
where the residue algebra is reduced, even if it divides the denominator used
to write down the new basis. -/

set_option autoImplicit false
set_option maxRecDepth 41000
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.OrderProgram

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalIntegralBlocks (integral_of_integer)
open RationalLocalQuotient (quotient inverse_scale integral_change_iff)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalMatrixValuation (radicalAt nilpotentAt reducedAt reduced_radical)
open RationalPositiveDefiniteInverse (ratInv)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (inRegAlg)

variable {Γ : List (Fm PTm 1)} {s : OrderProgram} {p R k X n : PTm 1}

def toOriginal (s : OrderProgram) := quotient s.denom s.basis s.d

def toEnlarged (s : OrderProgram) := scaleMat (natCode s.denom) (ratInv s.basis s.d) s.d s.d

def sameAt (s : OrderProgram) (p : PTm 1) :=
  integralRect p s.toOriginal s.d s.d ⋏ integralRect p s.toEnlarged s.d s.d ⋏
    matEq (matMul s.toOriginal s.toEnlarged s.d s.d s.d) (identityMat s.d) s.d s.d ⋏
    matEq (matMul s.toEnlarged s.toOriginal s.d s.d s.d) (identityMat s.d) s.d s.d

theorem same_of_radical (ord : Γ ⊢[PRAAx] orderData s.E s.e s.d s.D) (hp : Γ ⊢[PRAAx] prime p)
    (r : Γ ⊢[PRAAx] radicalAt p s.E s.e R s.d) (t : Γ ⊢[PRAAx] inRegAlg s.E s.e s.d R)
    (nil : Γ ⊢[PRAAx] nilpotentAt p R s.d k) :
    Γ ⊢[PRAAx] s.sameAt p := by
  have hc := (chosen (p := s) ord).andE₂.andE₁
  have pg := (basis_data (p := s) ord).andE₂.andE₁
  exact .andI (basis_local (s := s) ord hp r t nil)
    (.andI (integral_of_integer hp (basis_inverse_integer (s := s) ord))
      (inverse_scale s.basis s.denom s.d hc pg))

theorem same_of_reduced (ord : Γ ⊢[PRAAx] orderData s.E s.e s.d s.D)
    (hp : Γ ⊢[PRAAx] prime p) (red : Γ ⊢[PRAAx] reducedAt p s.E s.d) :
    Γ ⊢[PRAAx] s.sameAt p := by
  ipra_rcases reduced_radical hp ord.andE₁.andE₁ red as ⟨r,t,nil⟩
  exact same_of_radical ord hp r t nil

theorem integral_iff (hp : Γ ⊢[PRAAx] prime p) (eq : Γ ⊢[PRAAx] s.sameAt p)
    (wf : Γ ⊢[PRAAx] wellFormedRect X s.d n) :
    Γ ⊢[PRAAx] Fm.iff (integralRect p (matMul s.toOriginal X s.d s.d n) s.d n)
      (integralRect p X s.d n) ⋏
    Fm.iff (integralRect p (matMul s.toEnlarged X s.d s.d n) s.d n)
      (integralRect p X s.d n) := by
  unfold sameAt at eq
  ipra_rcases eq as ⟨u,v,uv,vu⟩
  exact .andI (integral_change_iff X n hp u v vu wf) (integral_change_iff X n hp v u uv wf)

#print axioms same_of_radical
#print axioms same_of_reduced
#print axioms integral_iff

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.OrderProgram
