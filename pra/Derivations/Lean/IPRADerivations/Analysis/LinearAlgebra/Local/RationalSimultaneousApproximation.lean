import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalApproximation
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.FactorVector
import IPRADerivations.Core.EvalTactics

/-! # Simultaneous approximation at a finite set of primes

At each prime subtract the current approximation from the prescribed
matrix and correct this difference. Each correction is integral away
from its own prime. The resulting matrix agrees with every prescription
through D modulo integral matrices and is integral above D. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalLocalApproximation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (subst_isP)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01 isP_of_prime prime_of_isP)
open RationalBlockTriangular (zeroMat subst_zeroMat integralRect_zeroMat matAdd subst_matAdd
  integralRect_matAdd)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_add_cancel matAdd_sub_cancel
  wellFormedRect_matSub)
open RationalMatrixValuation

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def delta (q A r s : PTm n) :=
  condVal (isP q) (correction q A r s) (zeroMat r s)

ipra_subst delta [subst_condVal,subst_isP,subst_correction,subst_zeroMat]

private theorem delta_away (q A r s p : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hne : Γ ⊢[PRAAx] neg (p ≐ q)) :
    Γ ⊢[PRAAx] integralRect p (delta q A r s) r s := by
  unfold delta
  ipra_cases isP_01 q as [no,yes] with [hp,hne]
  · ipra_rw [condVal_zero no] using [subst_integralRect]
    exact integralRect_zeroMat _ _ _ hp
  ipra_rw [condVal_one yes] using [subst_integralRect]
  exact correction_away q A r s p (prime_of_isP yes) hp hne

private def update (q A Z r s : PTm n) :=
  matAdd (delta q (matSub A Z r s) r s) Z r s

ipra_subst update [subst_matAdd,subst_delta,subst_matSub]

private theorem update_here (p A Z r s : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] modAt p zero A (update p A Z r s) r s := by
  unfold update delta
  ipra_rw [condVal_one (isP_of_prime hp)] using [subst_modAt,subst_matAdd]
  exact symmAt hp (transAt hp (addAt hp (correction_here _ _ _ _ hp)
    (eqAt hp (matEq_refl Z r s))) (eqAt hp (matAdd_sub_cancel A Z r s)))

private def init : PTm 1 := zeroMat (fstT (var 0)) (fstT (sndT (var 0)))

private def step (F : PTm 2) : PTm 3 :=
  let z := var (n := 3) 2
  update (var 0) (inst2 F (var 0) (sndT (sndT z))) (var 1) (fstT z) (fstT (sndT z))

private def accum (F : PTm 2) (r s x k : PTm n) :=
  ap2 (rec2 init (step F)) k (pairT r (pairT s x))

ipra_subst accum

private theorem accum_zero (F : PTm 2) (r s x : PTm n) :
    Γ ⊢[PRAAx] accum F r s x zero ≐ zeroMat r s := by
  ipra_eval [accum,init,subst_zeroMat]

private theorem accum_succ (F : PTm 2) (r s x k : PTm n) :
    Γ ⊢[PRAAx] accum F r s x (succ k) ≐ update k (inst2 F k x) (accum F r s x k) r s := by
  ipra_eval [accum,step,subst_update,subst_inst2]
  change Γ ⊢[PRAAx] update k (inst2 F k (sndT (sndT (pairT r (pairT s x)))))
    (accum F r s x k) r s ≐ _
  ipra_rw [snd_pair,snd_pair] using [subst_update,subst_inst2]

private def fits (p A Z r s k : PTm n) :=
  (lt p k ⟶ modAt p zero A Z r s) ⋏ (le k p ⟶ integralRect p Z r s)

ipra_subst fits [subst_modAt,subst_integralRect]

private theorem advance (F : PTm 2) (r s x p k Z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ih : Γ ⊢[PRAAx] fits p (inst2 F p x) Z r s k) :
    Γ ⊢[PRAAx] fits p (inst2 F p x) (update k (inst2 F k x) Z r s) r s (succ k) := by
  refine .andI ?_ ?_
  · ipra_enter [h] with [hp,ih]
    ipra_cases Order.lt_succ_cases h as [early,hit] with [hp,ih]
    · have t := delta_away k (matSub (inst2 F k x) Z r s) r s p hp (Common.ne_of_lt early)
      exact transAt hp (ih.andE₁.impE early) (symmAt hp
        (of_equal hp (matSub_add_cancel _ _ _ _) (of_integral hp t)))
    ipra_rw [← hit] using [subst_modAt,subst_update,subst_inst2]
    exact update_here _ _ _ _ _ hp
  ipra_enter [h] with [hp,ih]
  exact integralRect_matAdd _ _ _ _ _ hp
    (delta_away k _ r s p hp (Order.ne_symm (Common.ne_of_lt h)))
    (ih.andE₂.impE (le_of_lt h))

private theorem accum_fits (F : PTm 2) (r s x p k : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] fits p (inst2 F p x) (accum F r s x k) r s k := by
  ipra_binduct k using [subst_fits,subst_inst2,subst_accum]
  · ipra_rw [accum_zero] using [subst_fits]
    exact .andI (.impI (lt_zero_absurd _ Prf.hyp0)) (.impI (integralRect_zeroMat _ _ _ hp.wk))
  ipra_step [ih] with [hp] using [subst_prime,subst_fits,subst_inst2,subst_accum]
  ipra_rw [accum_succ] using [subst_fits]
  exact advance F _ _ _ _ _ _ hp ih

def patch (F : PTm 2) (r s D x : PTm n) := accum F r s x (succ D)

ipra_subst patch [subst_accum]

theorem patch_at (F : PTm 2) (r s D x p : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hle : Γ ⊢[PRAAx] le p D) :
    Γ ⊢[PRAAx] integralRect p (matSub (inst2 F p x) (patch F r s D x) r s) r s :=
  integral_of_bound hp (wellFormedRect_matSub _ _ _ _)
    ((accum_fits F r s x p (succ D) hp).andE₁.impE (Order.lt_succ_of_le hle))

theorem patch_away (F : PTm 2) (r s D x p : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hgt : Γ ⊢[PRAAx] lt D p) :
    Γ ⊢[PRAAx] integralRect p (patch F r s D x) r s :=
  (accum_fits F r s x p (succ D) hp).andE₂.impE hgt

#print axioms subst_patch
#print axioms patch_at
#print axioms patch_away

end LeanProofs.IPRA.Analysis.RationalLocalApproximation
