import IPRADerivations.Analysis.LinearAlgebra.Local.RationalEigenSum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicIntegral

/-! # Approximate left eigenvalues

For a common row block L the congruences LA ≡ aL and LB ≡ bL give
L(AB) ≡ abL at the same precision when B is locally integral. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalBlockTriangular (zeroMat matAdd matMul_zero_right)
open RationalCyclicAction (power subst_power power_zero power_succ power_integral)
open RationalGreedySubspaceSelection (matSum subst_matSum matSum_zero matSum_succ)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_one scaleMat_mul_left scaleMat_mul_right)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_add_right)
open RationalNaturalScaling (scale_zero)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k A B L m s a b : PTm n}

def actsLeft (p k A L m s a : PTm n) :=
  modAt p k (matMul L A s m m) (scaleMat (natCode a) L s m) s m

ipra_subst actsLeft [subst_modAt,subst_matMul,subst_scaleMat,subst_natCode]

theorem actsLeft_congr (hp : Γ ⊢[PRAAx] prime p) (eq : Γ ⊢[PRAAx] matEq A B m m)
    (e : Γ ⊢[PRAAx] a ≐ b) (x : Γ ⊢[PRAAx] actsLeft p k A L m s a) :
    Γ ⊢[PRAAx] actsLeft p k B L m s b :=
  transAt hp (eqAt hp (matMul_congr_right L s m m (matEq_symm eq)))
    (transAt hp x (eqAt hp (nat_scale_congr L s m e)))

theorem actsLeft_rem (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] integralRect p L s m)
    (e : Γ ⊢[PRAAx] rem a (pw p k) ≐ rem b (pw p k))
    (x : Γ ⊢[PRAAx] actsLeft p k A L m s a) :
    Γ ⊢[PRAAx] actsLeft p k A L m s b :=
  transAt hp x (natAt hp u e)

theorem actsLeft_zero (k L m s : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] actsLeft p k (zeroMat m m) L m s zero :=
  eqAt hp (matEq_trans (matMul_zero_right s m m L) (matEq_symm (scale_zero _ _ _)))

theorem actsLeft_id (k L m s : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] actsLeft p k (identityMat m) L m s one :=
  eqAt hp (matEq_trans (matMul_id_right L s m) (matEq_symm (scaleMat_one _ _ _)))

theorem actsLeft_add (hp : Γ ⊢[PRAAx] prime p) (x : Γ ⊢[PRAAx] actsLeft p k A L m s a)
    (y : Γ ⊢[PRAAx] actsLeft p k B L m s b) :
    Γ ⊢[PRAAx] actsLeft p k (matAdd A B m m) L m s (a+b) :=
  transAt hp (eqAt hp (matMul_add_right L A B s m m))
    (transAt hp (addAt hp x y) (eqAt hp (nat_scale_add _ _ _ _ _)))

theorem actsLeft_scale (t : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] actsLeft p k A L m s a) :
    Γ ⊢[PRAAx] actsLeft p k (scaleMat (natCode t) A m m) L m s (t*a) :=
  transAt hp (eqAt hp (scaleMat_mul_left (natCode t) L A s m m))
    (transAt hp (scaleAt t hp x) (eqAt hp (nat_scale_mul _ _ _ _ _)))

theorem actsLeft_mul (hp : Γ ⊢[PRAAx] prime p) (int : Γ ⊢[PRAAx] integralRect p B m m)
    (x : Γ ⊢[PRAAx] actsLeft p k A L m s a) (y : Γ ⊢[PRAAx] actsLeft p k B L m s b) :
    Γ ⊢[PRAAx] actsLeft p k (matMul A B m m m) L m s (a*b) := by
  refine transAt hp (eqAt hp (matEq_symm (matMul_assoc L A B s m m m)))
    (transAt hp (rightAt hp x int) ?_)
  exact transAt hp (eqAt hp (scaleMat_mul_right (natCode a) L B s m m))
    (transAt hp (scaleAt a hp y) (eqAt hp (nat_scale_mul _ _ _ _ _)))

theorem actsLeft_power (i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (int : Γ ⊢[PRAAx] integralRect p A m m) (x : Γ ⊢[PRAAx] actsLeft p k A L m s a) :
    Γ ⊢[PRAAx] actsLeft p k (power A m i) L m s (pw a i) := by
  ipra_binduct i using [subst_actsLeft,subst_power,pw]
  · ipra_rw [power_zero,pw_zero] using [subst_actsLeft]
    exact actsLeft_id _ _ _ _ hp
  · ipra_step [ih] with [hp,int,x] using
      [subst_prime,subst_integralRect,subst_actsLeft,subst_power,pw]
    ipra_rw [power_succ,pw_succ] using [subst_actsLeft]
    exact actsLeft_congr hp (matEq_refl _ _ _) (mul_comm _ _)
      (actsLeft_mul hp (power_integral _ _ _ _ hp int) x ih)

theorem actsLeft_matSum (F G : PTm 2) (N y z m : PTm n) {p k L s : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (row : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      actsLeft (Syn.shift p) (Syn.shift k) (inst2 F (var 0) (Syn.shift y)) (Syn.shift L)
        (Syn.shift m) (Syn.shift s) (inst2 G (var 0) (Syn.shift z)))) :
    Γ ⊢[PRAAx] actsLeft p k (matSum F N y m) L m s (ap2 (sumF G) N z) := by
  ipra_binduct_upto N using [subst_actsLeft,subst_matSum,subst_ap2]
  · exact actsLeft_congr hp (matEq_symm (matSum_zero F y m)) (sum_zero G z).eqSymm
      (actsLeft_zero k L m s hp)
  · ipra_step [ih,hi] with [hp] using [subst_prime,subst_actsLeft,subst_matSum,subst_ap2]
    exact actsLeft_congr hp (matEq_symm (matSum_succ F _ _ _)) (sum_succ' G _ _).eqSymm
      (actsLeft_add hp ih (row.allOpen.wk.wk.impE hi))

#print axioms subst_actsLeft
#print axioms actsLeft_congr
#print axioms actsLeft_rem
#print axioms actsLeft_zero
#print axioms actsLeft_id
#print axioms actsLeft_add
#print axioms actsLeft_scale
#print axioms actsLeft_mul
#print axioms actsLeft_power
#print axioms actsLeft_matSum

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
