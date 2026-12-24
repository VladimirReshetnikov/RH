import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNaturalCongruence
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDistributivity

/-! # Arithmetic of approximate eigenvalues

A congruence AX ≡ aX can be evaluated on sums and products at
the same precision. Products need only the left factor to be integral.
The columns of X may be tested for nonvanishing separately. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalBlockTriangular (zeroMat matAdd matMul_zero_left)
open RationalCyclicAction (power subst_power power_zero power_succ)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_one scaleMat_mul_right scaleMat_mul_left)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_add_left)
open RationalNaturalScaling (scale_zero)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k A B U m r a b : PTm n}

def acts (p k A U m r a : PTm n) :=
  modAt p k (matMul A U m m r) (scaleMat (natCode a) U m r) m r

ipra_subst acts [subst_modAt,subst_matMul,subst_scaleMat,subst_natCode]

theorem acts_congr (hp : Γ ⊢[PRAAx] prime p) (eq : Γ ⊢[PRAAx] matEq A B m m)
    (e : Γ ⊢[PRAAx] a ≐ b) (x : Γ ⊢[PRAAx] acts p k A U m r a) :
    Γ ⊢[PRAAx] acts p k B U m r b :=
  transAt hp (eqAt hp (matMul_congr_left U m m r (matEq_symm eq)))
    (transAt hp x (eqAt hp (nat_scale_congr U m r e)))

theorem acts_rem (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] integralRect p U m r)
    (e : Γ ⊢[PRAAx] rem a (pw p k) ≐ rem b (pw p k))
    (x : Γ ⊢[PRAAx] acts p k A U m r a) :
    Γ ⊢[PRAAx] acts p k A U m r b :=
  transAt hp x (natAt hp u e)

theorem acts_zero (k U m r : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] acts p k (zeroMat m m) U m r zero :=
  eqAt hp (matEq_trans (matMul_zero_left _ _ _ _) (matEq_symm (scale_zero _ _ _)))

theorem acts_id (k U m r : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] acts p k (identityMat m) U m r one :=
  eqAt hp (matEq_trans (matMul_id_left _ _ _) (matEq_symm (scaleMat_one _ _ _)))

theorem acts_add (hp : Γ ⊢[PRAAx] prime p) (x : Γ ⊢[PRAAx] acts p k A U m r a)
    (y : Γ ⊢[PRAAx] acts p k B U m r b) :
    Γ ⊢[PRAAx] acts p k (matAdd A B m m) U m r (a+b) :=
  transAt hp (eqAt hp (matMul_add_left _ _ _ _ _ _))
    (transAt hp (addAt hp x y) (eqAt hp (nat_scale_add _ _ _ _ _)))

theorem acts_scale (t : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] acts p k A U m r a) :
    Γ ⊢[PRAAx] acts p k (scaleMat (natCode t) A m m) U m r (t*a) :=
  transAt hp (eqAt hp (scaleMat_mul_right _ _ _ _ _ _))
    (transAt hp (scaleAt t hp x) (eqAt hp (nat_scale_mul _ _ _ _ _)))

theorem acts_mul (hp : Γ ⊢[PRAAx] prime p) (int : Γ ⊢[PRAAx] integralRect p A m m)
    (x : Γ ⊢[PRAAx] acts p k A U m r a) (y : Γ ⊢[PRAAx] acts p k B U m r b) :
    Γ ⊢[PRAAx] acts p k (matMul A B m m m) U m r (a*b) := by
  refine transAt hp (eqAt hp (matMul_assoc _ _ _ _ _ _ _)) (transAt hp (leftAt hp int y) ?_)
  refine transAt hp (eqAt hp (scaleMat_mul_left _ _ _ _ _ _)) (transAt hp (scaleAt b hp x) ?_)
  exact eqAt hp (matEq_trans (nat_scale_mul _ _ _ _ _) (nat_scale_congr _ _ _ (mul_comm _ _)))

theorem acts_power (i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (int : Γ ⊢[PRAAx] integralRect p A m m) (x : Γ ⊢[PRAAx] acts p k A U m r a) :
    Γ ⊢[PRAAx] acts p k (power A m i) U m r (pw a i) := by
  ipra_binduct i using [subst_acts,subst_power,pw]
  · ipra_rw [power_zero,pw_zero] using [subst_acts]
    exact acts_id _ _ _ _ hp
  · ipra_step [ih] with [hp,int,x] using [subst_prime,subst_integralRect,subst_acts,subst_power,pw]
    ipra_rw [power_succ,pw_succ] using [subst_acts]
    exact acts_congr hp (matEq_refl _ _ _) (mul_comm _ _) (acts_mul hp int x ih)

#print axioms subst_acts
#print axioms acts_congr
#print axioms acts_rem
#print axioms acts_zero
#print axioms acts_id
#print axioms acts_add
#print axioms acts_scale
#print axioms acts_mul
#print axioms acts_power

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
