import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSylvesterStep
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicIntegral

/-! # Descent along powers on both sides of a Sylvester equation -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalCyclicAction (power subst_power power_zero power_succ power_integral commute_power
  commutes flip)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B X Z m k p e : PTm n} {s : ZT n}

private theorem previous_left (i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] integralRect p A m m)
    (eq : Γ ⊢[PRAAx] signedDifference X (matMul A X m m k) Z m k)
    (z : Γ ⊢[PRAAx] bound p Z m k s)
    (next : Γ ⊢[PRAAx] bound p (matMul (matMul A (power A m i) m m m) X m m k) m k s) :
    Γ ⊢[PRAAx] bound p (matMul (power A m i) X m m k) m k s := by
  have comm : Γ ⊢[PRAAx] commutes A A m := matEq_refl _ _ _
  have swap := matEq_trans (matEq_symm (matMul_assoc (power A m i) A X m m m k))
    (matMul_congr_left _ _ _ _ (flip (commute_power i comm)))
  exact bound_difference hp (shift_left eq swap (matEq_refl _ _ _)) next
    (integral_left hp (power_integral _ _ _ _ hp a) z)

theorem descend_left (e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] integralRect p A m m)
    (eq : Γ ⊢[PRAAx] signedDifference X (matMul A X m m k) Z m k)
    (z : Γ ⊢[PRAAx] bound p Z m k s) :
    Γ ⊢[PRAAx] bound p (matMul (power A m e) X m m k) m k s ⟶ bound p X m k s := by
  ipra_binduct e using [subst_bound,subst_matMul,subst_power]
  · ipra_rw [power_zero] using [subst_bound,subst_matMul]
    exact .impI (of_equal hp.wk (matEq_symm (matMul_id_left _ _ _)) .hyp0)
  · ipra_step [ih] with [hp,a,eq,z] using [subst_prime,subst_integralRect,
      subst_signedDifference,subst_matMul,subst_bound,subst_power]
    ipra_rw [power_succ] using [subst_bound,subst_matMul]
    exact .impI (ih.wk.impE (previous_left _ hp.wk a.wk eq.wk z.wk .hyp0))

private theorem previous_right (i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] integralRect p A m m) (b : Γ ⊢[PRAAx] integralRect p B k k)
    (eq : Γ ⊢[PRAAx] signedDifference X (matMul A X m m k) (matMul X B m k k) m k)
    (l : Γ ⊢[PRAAx] bound p (matMul (power A m e) X m m k) m k s)
    (next : Γ ⊢[PRAAx] bound p (matMul X (matMul B (power B k i) k k k) m k k) m k s) :
    Γ ⊢[PRAAx] bound p (matMul X (power B k i) m k k) m k s := by
  have shifted := shift_right eq (matMul_assoc A X (power B k i) m m k k)
    (matMul_assoc _ _ _ _ _ _ _)
  exact (descend_left e hp a shifted next).impE (of_equal hp (matEq_symm
    (matMul_assoc _ _ _ _ _ _ _)) (integral_right hp l (power_integral _ _ _ _ hp b)))

/-- Bounds on Aᵉ X and X Bᶠ descend to X if X = ±(A X − X B). -/
theorem descend_powers (f : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] integralRect p A m m) (b : Γ ⊢[PRAAx] integralRect p B k k)
    (eq : Γ ⊢[PRAAx] signedDifference X (matMul A X m m k) (matMul X B m k k) m k)
    (l : Γ ⊢[PRAAx] bound p (matMul (power A m e) X m m k) m k s) :
    Γ ⊢[PRAAx] bound p (matMul X (power B k f) m k k) m k s ⟶ bound p X m k s := by
  ipra_binduct f using [subst_bound,subst_matMul,subst_power]
  · ipra_rw [power_zero] using [subst_bound,subst_matMul]
    exact .impI (of_equal hp.wk (matEq_symm (matMul_id_right _ _ _)) .hyp0)
  · ipra_step [ih] with [hp,a,b,eq,l] using [subst_prime,subst_integralRect,
      subst_signedDifference,subst_matMul,subst_bound,subst_power]
    ipra_rw [power_succ] using [subst_bound,subst_matMul]
    exact .impI (ih.wk.impE (previous_right _ hp.wk a.wk b.wk eq.wk l.wk .hyp0))

#print axioms descend_left
#print axioms descend_powers

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
