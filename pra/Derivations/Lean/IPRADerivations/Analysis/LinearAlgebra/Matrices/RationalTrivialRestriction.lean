import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRamifiedBudget

/-! # The unrestricted integral test at an ordinary prime

When every joint column with integral source coordinates passes the
test, any integral restriction works. Taking the identity leaves the
source lattice unchanged and costs zero. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalMatrixAlgebra
open RationalPrimeValuation (congr_value)
open RationalPrimeValuationOrder (value_one)
open PolynomialBisection (zle_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p H V F K T m s d f k X : PTm n}

theorem priced_identity (s β : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] pricedRestriction p (identityMat s) s β := by
  have unit := value_one p hp
  have det := congr_value p _ _ hp unit.andE₁ (determinant_identityMat s)
  have bound : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (ZT.ofNat β) :=
    le_congr (add_zero zero).eqSymm (add_zero β).eqSymm (zero_le β)
  exact .andI (integralRect_identityMat _ _ hp) (.andI det.andE₁
    (zle_congr ((ZT.toZ_eq det.andE₂).trans (ZT.toZ_eq unit.andE₂)).symm rfl bound))

def onIntegralRamified (p H V F T m s d f : PTm n) :=
  Fm.all (joint (Syn.shift T) (Syn.shift s) (Syn.shift d) (Syn.shift f) (var 0) (Syn.shift s) ⟶
    integralRect (Syn.shift p) (matMul (Syn.shift F) (var 0)
      (Syn.shift s) (Syn.shift s) (Syn.shift s)) (Syn.shift s) (Syn.shift s) ⟶
    integralRect (Syn.shift p) (matMul (matMul (Syn.shift H) (Syn.shift V) (Syn.shift m)
      (Syn.shift m) (Syn.shift s)) (var 0) (Syn.shift m) (Syn.shift s) (Syn.shift s))
      (Syn.shift m) (Syn.shift s))

ipra_subst onIntegralRamified [Syn.shift_subst,Syn.subst_shift,subst_joint,subst_integralRect,
  subst_matMul]

theorem integral_ramified_at (h : Γ ⊢[PRAAx] onIntegralRamified p H V F T m s d f)
    (hx : Γ ⊢[PRAAx] joint T s d f X s)
    (hi : Γ ⊢[PRAAx] integralRect p (matMul F X s s s) s s) :
    Γ ⊢[PRAAx] integralRect p (matMul (matMul H V m m s) X m s s) m s := by
  ipra_elim h at X with [hx,hi] using [onIntegralRamified,subst_joint,subst_integralRect,subst_matMul]

theorem onGenerated_of_integral (hp : Γ ⊢[PRAAx] prime p)
    (hK : Γ ⊢[PRAAx] integralRect p K s k)
    (h : Γ ⊢[PRAAx] onIntegralRamified p H V F T m s d f) :
    Γ ⊢[PRAAx] onGenerated p H V F K T m s d f k := by
  unfold onGenerated restrictedAt
  ipra_enter [hx,hb,he] with [hp,h,hK] using [subst_prime,subst_onIntegralRamified,
    subst_integralRect,subst_joint,subst_matEq,subst_matMul]
  exact integral_ramified_at h hx (integralRect_congr_matEq _ _ _ _ _ hp
    (wellFormedRect_matMul _ _ _ _ _) he (integralRect_matMul _ _ _ _ _ _ hp hK hb))

theorem onRamified_of_integral (hp : Γ ⊢[PRAAx] prime p)
    (hK : Γ ⊢[PRAAx] integralRect p K s s)
    (h : Γ ⊢[PRAAx] onIntegralRamified p H V F T m s d f) :
    Γ ⊢[PRAAx] onRamified p H V F K T m s d f :=
  onGenerated_of_integral hp hK h

theorem onRamified_identity (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] onIntegralRamified p H V F T m s d f) :
    Γ ⊢[PRAAx] onRamified p H V F (identityMat s) T m s d f :=
  onRamified_of_integral hp (integralRect_identityMat _ _ hp) h

theorem onIntegralRamified_of_identity
    (h : Γ ⊢[PRAAx] onRamified p H V F (identityMat s) T m s d f) :
    Γ ⊢[PRAAx] onIntegralRamified p H V F T m s d f := by
  unfold onIntegralRamified
  ipra_enter [hx,hi] with [h] using [subst_onRamified,subst_identityMat,subst_joint,
    subst_integralRect,subst_matMul]
  exact ramified_at h hx hi (matEq_symm (matMul_id_left _ _ _))

#print axioms priced_identity
#print axioms onRamified_identity
#print axioms onIntegralRamified_of_identity

end LeanProofs.IPRA.Analysis.RationalCyclicAction
