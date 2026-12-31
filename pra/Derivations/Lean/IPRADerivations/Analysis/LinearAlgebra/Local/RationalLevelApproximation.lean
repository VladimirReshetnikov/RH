import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalFactorialIntegral
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSimultaneousApproximation

/-! # Simultaneous matrix residues modulo a positive level

Patch the local matrices divided by K, then multiply by K. This restores
the prescribed matrices to precision vₚ(K) at p ≤ K. If the prescriptions
are integral there, the lift has denominator one everywhere. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLocalApproximation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open RationalDivision (reciprocal subst_reciprocal)
open RationalFactorialIntegral (value_natCode)
open RationalIntegralBlocks (integerRect rectTests integer_of_rectTests)
open RationalLocalEigenvalueCount (integral_scalarOfNat)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_reciprocal integralRect_scaleMat
  wellFormedRect_scaleMat)
open RationalMatrixTraceAndProjectors (scaleMat_sub matAdd_sub_cancel)
open RationalMatrixValuation
open RationalPrimeValuationOrder (atLeast_congr_bound zle_refl)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def divided (F : PTm 2) : PTm 2 :=
  let u := var 1
  let v := sndT (sndT u)
  scaleMat (reciprocal (natCode (fstT v))) (inst2 F (var 0) (sndT v)) (fstT u) (fstT (sndT u))

private def args (r s K x : PTm n) := pairT r (pairT s (pairT K x))

ipra_subst args

private theorem divided_at (F : PTm 2) (r s K x p : PTm n) :
    Γ ⊢[PRAAx] inst2 (divided F) p (args r s K x) ≐
      scaleMat (reciprocal (natCode K)) (inst2 F p x) r s := by
  ipra_eval! [divided,args,subst_scaleMat,subst_reciprocal,subst_natCode,subst_inst2]

def lift (F : PTm 2) (r s K x : PTm n) :=
  scaleMat (natCode K) (patch (divided F) r s K (args r s K x)) r s

ipra_subst lift [subst_scaleMat,subst_natCode,subst_patch,subst_args]

theorem lift_at (F : PTm 2) (r s K x p : PTm n) (hk : Γ ⊢[PRAAx] le one K)
    (hp : Γ ⊢[PRAAx] prime p) (hle : Γ ⊢[PRAAx] le p K) :
    Γ ⊢[PRAAx] modAt p (val p K) (lift F r s K x) (inst2 F p x) r s := by
  have v := value_natCode p K hp hk
  have e := scaleMat_reciprocal v.andE₁ (matEq_refl (scaleMat (reciprocal (natCode K))
    (inst2 F p x) r s) r s)
  have d := patch_at (divided F) r s K (args r s K x) p hp hle
  ipra_rw [divided_at] at d using [subst_integralRect,RationalMatrixTraceAndProjectors.subst_matSub]
  refine symmAt hp (transAt hp (eqAt hp (matEq_symm e)) ?_)
  refine of_equal hp (matEq_symm (scaleMat_sub _ _ _ _ _)) ?_
  refine change_bound ?_ (bound_scale hp (atLeast_congr_bound (ZT.eq_symm v.andE₂)
    (.impI (zle_refl _))) (of_integral hp d))
  unfold ZT.eq
  ipra_ring

def levelIntegral (F : PTm 2) (r s K x : PTm n) :=
  Fm.all (le (var 0) (Syn.shift K) ⟶ prime (var 0) ⟶
    integralRect (var 0) (inst2 F (var 0) (Syn.shift x)) (Syn.shift r) (Syn.shift s))

ipra_subst levelIntegral [subst_prime,subst_integralRect,subst_inst2]

theorem integral_lift (F : PTm 2) (r s K x p : PTm n) (hk : Γ ⊢[PRAAx] le one K)
    (ints : Γ ⊢[PRAAx] levelIntegral F r s K x) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p (lift F r s K x) r s := by
  ipra_cases lt_or_le K p as [gt,leK] with [hk,ints,hp]
  · exact integralRect_scaleMat _ _ _ _ _ hp (integral_scalarOfNat p K hp)
      (patch_away _ _ _ _ _ _ hp gt)
  refine integral_of_bound hp (wellFormedRect_scaleMat _ _ _ _) ?_
  refine of_equal hp (matEq_symm (matAdd_sub_cancel _ _ _ _))
    (sum_bound hp (lowerAt (zero_le _) (lift_at F r s K x p hk hp leK)) (of_integral hp ?_))
  ipra_elim ints at p with [leK,hp] using [levelIntegral,subst_prime,subst_integralRect,subst_inst2]

theorem integer_lift (F : PTm 2) (r s K x : PTm n) (hk : Γ ⊢[PRAAx] le one K)
    (ints : Γ ⊢[PRAAx] levelIntegral F r s K x) :
    Γ ⊢[PRAAx] integerRect (lift F r s K x) r s := by
  apply integer_of_rectTests
  ipra_enter [_bound,hp] with [hk,ints] using
    [rectTests,subst_prime,subst_integralRect,subst_levelIntegral,subst_lift]
  exact integral_lift F _ _ _ _ _ hk ints hp

#print axioms subst_lift
#print axioms lift_at
#print axioms subst_levelIntegral
#print axioms integral_lift
#print axioms integer_lift

end LeanProofs.IPRA.Analysis.RationalLocalApproximation
