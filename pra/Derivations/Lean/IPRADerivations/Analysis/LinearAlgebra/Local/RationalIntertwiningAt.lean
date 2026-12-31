import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionLoss
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions

/-! # Intertwining two matrix actions modulo a prime power

Only the factors multiplying errors need to be locally integral.
The rectangular map W can have denominators at p. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 33000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (matAdd)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k W A B C D P Q m d : PTm n}

def intertwinesAt (p k W A B m d : PTm n) :=
  modAt p k (matMul W B m d d) (matMul A W m m d) m d

ipra_subst intertwinesAt [subst_modAt,subst_matMul]

theorem intertwines_mul (hp : Γ ⊢[PRAAx] prime p)
    (ia : Γ ⊢[PRAAx] integralRect p A m m) (iD : Γ ⊢[PRAAx] integralRect p D d d)
    (ab : Γ ⊢[PRAAx] intertwinesAt p k W A B m d)
    (cd : Γ ⊢[PRAAx] intertwinesAt p k W C D m d) :
    Γ ⊢[PRAAx] intertwinesAt p k W (matMul A C m m m) (matMul B D d d d) m d := by
  unfold intertwinesAt at ab cd ⊢
  have r := congrAt hp (rightAt hp ab iD)
    (matEq_symm (matMul_assoc W B D m d d d)) (matMul_assoc A W D m m d d)
  exact transAt hp r (congrAt hp (leftAt hp ia cd)
    (matEq_refl _ _ _) (matEq_symm (matMul_assoc A C W m m m d)))

theorem intertwines_inverse (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] unimodular p A P m) (b : Γ ⊢[PRAAx] unimodular p B Q d)
    (ab : Γ ⊢[PRAAx] intertwinesAt p k W A B m d) :
    Γ ⊢[PRAAx] intertwinesAt p k W P Q m d := by
  unfold intertwinesAt at ab ⊢
  ipra_obtain ⟨_,ip,_,pa⟩ := a
  ipra_obtain ⟨_,iq,bq,_⟩ := b
  refine congrAt hp (rightAt hp (leftAt hp ip (symmAt hp ab)) iq) ?_ ?_
  · ipra_mat_mul [pa]
  · ipra_mat_mul [bq]

theorem intertwines_plus (hp : Γ ⊢[PRAAx] prime p)
    (ab : Γ ⊢[PRAAx] intertwinesAt p k W A B m d) :
    Γ ⊢[PRAAx] intertwinesAt p k W (matAdd (identityMat m) A m m)
      (matAdd (identityMat d) B d d) m d := by
  unfold intertwinesAt at ab ⊢
  exact of_equal hp (by ipra_mat_expr) ab

theorem intertwines_minus (hp : Γ ⊢[PRAAx] prime p)
    (ab : Γ ⊢[PRAAx] intertwinesAt p k W A B m d) :
    Γ ⊢[PRAAx] intertwinesAt p k W (matSub (identityMat m) A m m)
      (matSub (identityMat d) B d d) m d := by
  unfold intertwinesAt at ab ⊢
  exact of_equal hp (by ipra_mat_expr) (symmAt hp ab)

#print axioms subst_intertwinesAt
#print axioms intertwines_mul
#print axioms intertwines_inverse
#print axioms intertwines_plus
#print axioms intertwines_minus

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
