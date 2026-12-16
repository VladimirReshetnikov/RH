import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalQuotient
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralPairing
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralPrimes

/-! # Integral quotient from local lifts and a level congruence

The coordinates, lattice metric, and transformation can vary with
the prime. Each prime checks the same rational difference A. The
global quotient is obtained by dividing A by M, without gluing
the different local matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 8400

namespace LeanProofs.IPRA.Analysis.RationalLocalQuotient

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalDeterminantPrimeIntegral (primeTests integerMatrix integer_of_prime_tests)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalMetricPairing (pairing subst_pairing integral_lift lift_multiple)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A a m M p J N K S Y : PTm n}

def liftAt (A a m M p J N K S Y : PTm n) :=
  integralRect p J a a ⋏ integralRect p N a m ⋏ integralRect p S a a ⋏ integralRect p Y a m ⋏
  matEq (scaleMat (natCode M) S a a) (matSub (identityMat a) K a a) a a ⋏
  matEq (matSub (pairing J N Y a m) (pairing J N (matMul K Y a a m) a m) m m) A m m

ipra_subst liftAt [subst_integralRect,subst_matEq,subst_scaleMat,subst_natCode,
  subst_matSub,subst_identityMat,subst_pairing,subst_matMul]

theorem integral_of_lift (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one M)
    (h : Γ ⊢[PRAAx] liftAt A a m M p J N K S Y) :
    Γ ⊢[PRAAx] integralRect p (quotient M A m) m m := by
  unfold liftAt at h
  ipra_rcases h as ⟨hj,hn,hs,hy,cong,eq⟩
  exact integral_of_multiple p M A _ m hp hm
    (matEq_trans (lift_multiple J N K S Y a m M cong) eq)
    (integral_lift p J N S Y a m hp hj hn hs hy)

structure Lifts where
  metric : PTm 2
  first : PTm 2
  transform : PTm 2
  correction : PTm 2
  second : PTm 2

def Lifts.localData (d : Lifts) (A a m M p x : PTm n) :=
  liftAt A a m M p (inst2 d.metric p x) (inst2 d.first p x) (inst2 d.transform p x)
    (inst2 d.correction p x) (inst2 d.second p x)

def Lifts.valid (d : Lifts) (A a m M x : PTm n) :=
  Fm.all (le (var 0) (succ (quotient (Syn.shift M) (Syn.shift A) (Syn.shift m))) ⟶ prime (var 0) ⟶
    d.localData (Syn.shift A) (Syn.shift a) (Syn.shift m) (Syn.shift M) (var 0) (Syn.shift x))

namespace Lifts

ipra_subst localData [subst_liftAt,subst_inst2]
ipra_subst valid [Syn.shift_subst,Syn.subst_shift,subst_prime,subst_quotient,subst_localData]

theorem integer_quotient (d : Lifts) {x : PTm n} (hm : Γ ⊢[PRAAx] le one M)
    (h : Γ ⊢[PRAAx] d.valid A a m M x) :
    Γ ⊢[PRAAx] integerMatrix (quotient M A m) m := by
  apply integer_of_prime_tests
  ipra_enter [bound,hp] with [hm] using [primeTests,subst_quotient,subst_prime,subst_integralRect]
  have localTest := (h.allOpen.wk.wk.impE bound).impE hp
  exact integral_of_lift hp hm localTest

#print axioms integer_quotient

end Lifts
end LeanProofs.IPRA.Analysis.RationalLocalQuotient
