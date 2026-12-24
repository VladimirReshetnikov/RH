import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimitiveEvaluation

/-! # Evaluation programs on coprime tensor factors

Project a primitive root to the two conductors, then tensor the rows
for the two projections. Their eigenvalues multiply back to the root
modulo q, and the tensor of the two normalizing columns still works. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (subst_primitivePeriod primitive_period_projections)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.CoprimePowerProjections
  (project subst_project project_product)
open RationalKroneckerProduct (matKron subst_matKron)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {q D E A B X Y m r z t : PTm n} {F G : PTm 2}

def tensorRowData (D E m r z t : PTm n) :=
  pairT (pairT D E) (pairT (pairT m r) (pairT z t))
ipra_subst tensorRowData [subst_pairT]

def tensorRow (F G : PTm 2) : PTm 2 :=
  let de := fstT (var 1)
  let mr := fstT (sndT (var 1))
  let zt := sndT (sndT (var 1))
  matKron (inst2 F (project (var 0) (fstT de) (sndT de)) (fstT zt))
    (inst2 G (project (var 0) (sndT de) (fstT de)) (sndT zt))
    one (fstT mr) one (sndT mr)

theorem tensorRow_at (F G : PTm 2) (D E m r z t w : PTm n) :
    Γ ⊢[PRAAx] inst2 (tensorRow F G) w (tensorRowData D E m r z t) ≐
      matKron (inst2 F (project w D E) z) (inst2 G (project w E D) t) one m one r := by
  ipra_eval! [tensorRow,tensorRowData,subst_inst2,subst_matKron,subst_project]

theorem primitiveRows_kron (hq : Γ ⊢[PRAAx] prime q)
    (hd : Γ ⊢[PRAAx] le one D) (he : Γ ⊢[PRAAx] le one E)
    (hc : Γ ⊢[PRAAx] gcd D E ≐ one) (ib : Γ ⊢[PRAAx] integralRect q B r r)
    (iy : Γ ⊢[PRAAx] integralRect q Y r one)
    (left : Γ ⊢[PRAAx] primitiveRows F q D A X m z)
    (right : Γ ⊢[PRAAx] primitiveRows G q E B Y r t) :
    Γ ⊢[PRAAx] primitiveRows (tensorRow F G) q (D*E)
      (matKron A B m m r r) (matKron X Y m one r one) (m*r) (tensorRowData D E m r z t) := by
  unfold primitiveRows
  ipra_enter [root] with [hq,hd,he,hc,ib,iy,left,right] using [subst_prime,↓Gcd.subst_gcd,
    subst_integralRect,subst_primitiveRows,subst_primitivePeriod,subst_unitEigenrow,subst_inst2,
    subst_matKron,subst_tensorRowData]
  have p := primitive_period_projections hq.andE₁ hd he hc root
  ipra_rw [tensorRow_at] using [subst_unitEigenrow]
  refine unitEigenrow_rem hq ?_ (unitEigenrow_kron hq ib iy
    (primitiveRows_at left p.andE₁) (primitiveRows_at right p.andE₂))
  ipra_rw [Common.pw_one] using [rem]
  exact project_product hq.andE₁ hd he hc root.andE₁

#print axioms subst_tensorRowData
#print axioms tensorRow_at
#print axioms primitiveRows_kron

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
