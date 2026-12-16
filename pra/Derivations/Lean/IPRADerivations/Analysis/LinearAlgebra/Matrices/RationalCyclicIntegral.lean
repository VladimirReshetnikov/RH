import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicKernel

/-! # Integrality of the product and the undivided cyclic sums -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open RationalMatrixAlgebra
open RationalBlockTriangular
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq matSub_self
  matAdd_sub_cancel matMul_sub_left matMul_sub_right)
open RationalLocalExceptional (matMul_add_left matMul_add_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

def integralFamily (p T m f : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    integralRect (Syn.shift p) (entry (Syn.shift T) (var 0)) (Syn.shift m) (Syn.shift m))

ipra_subst integralFamily [Syn.shift_subst,Syn.subst_shift]

theorem integral_at {p T m f j : PTm n} (h : Γ ⊢[PRAAx] integralFamily p T m f)
    (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] integralRect p (entry T j) m m := by
  ipra_elim h at j with [hj] using [integralFamily,subst_integralRect,subst_entry]

theorem difference_integral (p T m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integralRect p T m m) :
    Γ ⊢[PRAAx] integralRect p (difference T m) m m :=
  integralRect_matAdd p _ _ m m hp (integralRect_identityMat p m hp) (integralRect_matNeg p T m m hp h)

theorem product_integral (p T m f : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integralFamily p T m f) :
    Γ ⊢[PRAAx] integralRect p (product T m f) m m := by
  ipra_binduct_upto f using [subst_integralRect,subst_product]
  · ipra_rw [product_zero] using [subst_integralRect]
    exact integralRect_identityMat _ _ hp
  · ipra_step [ih,hj] with [hp,h] using [subst_prime,subst_integralFamily,subst_integralRect,subst_product]
    ipra_rw [product_succ] using [subst_integralRect]
    exact integralRect_matMul _ _ _ _ _ _ hp ih (difference_integral _ _ _ hp (integral_at h hj))

theorem power_integral (p T m i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integralRect p T m m) :
    Γ ⊢[PRAAx] integralRect p (power T m i) m m := by
  ipra_binduct i using [subst_integralRect,subst_power]
  · ipra_rw [power_zero] using [subst_integralRect]
    exact integralRect_identityMat _ _ hp
  · ipra_step [ih] with [hp,h] using [subst_prime,subst_integralRect,subst_power]
    ipra_rw [power_succ] using [subst_integralRect]
    exact integralRect_matMul _ _ _ _ _ _ hp h ih

theorem orbit_integral (p T m i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integralRect p T m m) :
    Γ ⊢[PRAAx] integralRect p (orbitSum T m i) m m := by
  ipra_binduct i using [subst_integralRect,subst_orbitSum]
  · ipra_rw [orbit_zero] using [subst_integralRect]
    exact integralRect_zeroMat _ _ _ hp
  · ipra_step [ih] with [hp,h] using [subst_prime,subst_integralRect,subst_orbitSum]
    ipra_rw [orbit_succ] using [subst_integralRect]
    exact integralRect_matAdd _ _ _ _ _ hp ih (power_integral _ _ _ _ hp h)

theorem primitive_integral (p T m i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integralRect p T m m) :
    Γ ⊢[PRAAx] integralRect p (primitive T m i) m m := by
  ipra_binduct i using [subst_integralRect,subst_primitive]
  · ipra_rw [primitive_zero] using [subst_integralRect]
    exact integralRect_zeroMat _ _ _ hp
  · ipra_step [ih] with [hp,h] using [subst_prime,subst_integralRect,subst_primitive]
    ipra_rw [primitive_succ] using [subst_integralRect]
    exact integralRect_matAdd _ _ _ _ _ hp ih (orbit_integral _ _ _ _ hp h)

#print axioms product_integral
#print axioms primitive_integral

end LeanProofs.IPRA.Analysis.RationalCyclicAction
