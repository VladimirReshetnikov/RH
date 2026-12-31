import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNegacyclicIntegral
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLevelApproximation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLevelFamily
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalResidueColumnCongruence

/-! # A single integer recording a column at all primes of the level

Patching after division by K produces an integral lift of an
integral family. Its base-K code agrees for two families exactly
when their columns agree at every required prime power. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.Analysis.RationalLevelFamily

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (subst_val)
open RationalIntegralBlocks (integral_of_integer)
open RationalLocalApproximation (lift subst_lift lift_at integer_lift levelIntegral)
open RationalMatrixAlgebra
open RationalMatrixValuation (subst_modAt symmAt transAt)
open RationalNegacyclic (integer_standard)
open RationalResidueColumn (code subst_code localCongr subst_localCongr local_congr_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def residue (F : PTm 2) (m K x : PTm n) := code (lift F m one K x) m K K

ipra_subst residue [subst_code,subst_lift]

theorem residue_bound (F : PTm 2) (m K x : PTm n) (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] lt (residue F m K x) (pw K m) :=
  RationalResidueColumn.code_lt _ m K hk

theorem lift_congruent_iff (F : PTm 2) (m K x y : PTm n) (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] Fm.iff (localCongr (lift F m one K x) (lift F m one K y) m K)
      (congruent F m one K x y) := by
  refine .iffI ?_ ?_
  · unfold congruent
    ipra_enter [e,hl,hp] with [hk] using [subst_localCongr,subst_lift,subst_prime,subst_val,
      subst_inst2,subst_modAt]
    ipra_scope p _ _ shifting [m,x,y]
    exact transAt hp (symmAt hp (lift_at F m' one _ x' p hk hp hl))
      (transAt hp (local_congr_at e hp hl) (lift_at F m' one _ y' p hk hp hl))
  unfold localCongr
  ipra_enter [e,hl,hp] with [hk] using [subst_congruent,subst_lift,subst_prime,subst_val,subst_modAt]
  ipra_scope p _ _ shifting [m,x,y]
  exact transAt hp (lift_at F m' one _ x' p hk hp hl)
    (transAt hp (congruent_at e hp hl) (symmAt hp (lift_at F m' one _ y' p hk hp hl)))

theorem residue_iff (F : PTm 2) (m K x y : PTm n) (hk : Γ ⊢[PRAAx] le one K)
    (l : Γ ⊢[PRAAx] levelIntegral F m one K x) (r : Γ ⊢[PRAAx] levelIntegral F m one K y) :
    Γ ⊢[PRAAx] Fm.iff (residue F m K x ≐ residue F m K y) (congruent F m one K x y) :=
  (RationalResidueColumn.code_iff _ _ m K (integer_lift F m one K x hk l)
    (integer_lift F m one K y hk r) hk).iffTrans (lift_congruent_iff F m K x y hk)

theorem integral_col {F : PTm 2} {E a u v h K x j : PTm n}
    (hh : Γ ⊢[PRAAx] le one h)
    (f : Γ ⊢[PRAAx] regular F E a u v h K x) (hj : Γ ⊢[PRAAx] lt j v) :
    Γ ⊢[PRAAx] levelIntegral (colProgram F) (u*h) one K (colArgs u v h x j) := by
  unfold levelIntegral
  ipra_enter [hl,hp] with [hh,f,hj] using [subst_regular,subst_prime,subst_integralRect,
    subst_inst2,subst_colArgs]
  ipra_scope p _ _ shifting [u,v,h,x,j]
  ipra_rw [col_program_at F p u' v' h' x' j'] using [subst_integralRect,subst_inst2]
  have pos := lt_congr (add_zero _) (.eqRefl _) (Order.mul_add_lt_mul hj hh)
  exact integralRect_matMul _ _ _ _ _ _ hp (regular_at f hp hl).andE₂
    (integral_of_integer hp (integer_standard pos))

#print axioms residue_bound
#print axioms lift_congruent_iff
#print axioms residue_iff
#print axioms integral_col

end LeanProofs.IPRA.Analysis.RationalLevelFamily
