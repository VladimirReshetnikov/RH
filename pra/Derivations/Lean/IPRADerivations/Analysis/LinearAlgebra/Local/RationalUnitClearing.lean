import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEntryExpansion
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNaturalCongruence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalValuationClearing

/-! # A uniform local denominator for a linear matrix operation

Sum the clearing exponents of the images of the matrix units.
Linearity is needed only at zero, at the full prefix, and along the
entry expansion of the given argument. The exponent is computed
before that argument is chosen. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 24500

namespace LeanProofs.IPRA.Analysis.RationalEntryExpansion

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat integralRect_matAdd
  integralRect_zeroMat)
open RationalDeterminantPrimeIntegral (integral)
open RationalDivision (rationalEq_refl)
open RationalLocalInversion (clearMatExp subst_clearMatExp)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (scaleMat_add)
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_comm scaleMat_congr_matEq
  integralRect_scaleMat wellFormedRect_scaleMat)
open RationalMatrixValuation (pPow_code integral_of_scaled_bound bound_mono clear_bound)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {p m t u v x X i e A B C c : PTm n}

def cleared (p e A u v : PTm n) :=
  integralRect p (scaleMat (natCode (pw p e)) A u v) u v
ipra_subst cleared [subst_integralRect,subst_scaleMat,subst_natCode,subst_ap2]

theorem of_exponent (hp : Γ ⊢[PRAAx] prime p) (he : Γ ⊢[PRAAx] le (clearMatExp p A u v) e) :
    Γ ⊢[PRAAx] cleared p e A u v := by
  unfold cleared
  ipra_rw [← pPow_code p e] using [subst_integralRect,subst_scaleMat]
  exact integral_of_scaled_bound (s := ⟨zero,e⟩) hp (bound_mono
    (le_congr (zero_add _).eqSymm (zero_add _).eqSymm he) (clear_bound A u v hp))

theorem cleared_eq (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] matEq A B u v)
    (hb : Γ ⊢[PRAAx] cleared p e B u v) : Γ ⊢[PRAAx] cleared p e A u v :=
  integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_scaleMat _ _ _ _)
    (scaleMat_congr_matEq (rationalEq_refl _) h) hb

theorem cleared_zero (e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] matEq A (zeroMat u v) u v) :
    Γ ⊢[PRAAx] cleared p e A u v := by
  refine cleared_eq hp h (integralRect_congr_matEq _ _ _ _ _ hp
    (wellFormedRect_scaleMat _ _ _ _) ?_ (integralRect_zeroMat p u v hp))
  ipra_mat_expr

theorem cleared_update (hp : Γ ⊢[PRAAx] prime p)
    (eq : Γ ⊢[PRAAx] matEq C (matAdd A (scaleMat c B u v) u v) u v)
    (ha : Γ ⊢[PRAAx] cleared p e A u v) (hb : Γ ⊢[PRAAx] cleared p e B u v)
    (hc : Γ ⊢[PRAAx] integral p c) :
    Γ ⊢[PRAAx] cleared p e C u v := by
  let a := natCode (pw p e)
  have h := integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_scaleMat _ _ _ _)
    (scaleMat_comm a c B u v) (integralRect_scaleMat _ _ _ _ _ hp hc hb)
  exact cleared_eq hp eq (integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_scaleMat _ _ _ _)
    (scaleMat_add a A (scaleMat c B u v) u v) (integralRect_matAdd _ _ _ _ _ hp ha h))

private def cost (F : PTm 2) : PTm 2 :=
  let y := fstT (var 1)
  let z := sndT (var 1)
  let a := fstT y
  let d := sndT y
  clearMatExp (fstT a) (inst2 F (unitAt (fstT d) (sndT d) (var 0)) (sndT a)) (fstT z) (sndT z)

private def args (p m t u v x : PTm n) := pairT (pairT (pairT p x) (pairT m t)) (pairT u v)
def uniform (F : PTm 2) (p m t u v x : PTm n) := ap2 (sumF (cost F)) (m*t) (args p m t u v x)
ipra_subst uniform [subst_ap2,args,subst_pairT]

theorem unit_bound (F : PTm 2) (u v x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt i (m*t)) :
    Γ ⊢[PRAAx] cleared p (uniform F p m t u v x) (inst2 F (unitAt m t i) x) u v := by
  have q : Γ ⊢[PRAAx] inst2 (cost F) i (args p m t u v x) ≐
      clearMatExp p (inst2 F (unitAt m t i) x) u v := by
    unfold args
    ipra_eval! [cost,subst_clearMatExp,subst_inst2,subst_unitAt]
  exact of_exponent hp (le_congr q (.eqRefl _) (sum_term_le (cost F) hi))

def increment (F : PTm 2) (x X m t u v i : PTm n) :=
  matEq (inst2 F (prefixAt X m t (succ i)) x)
    (matAdd (inst2 F (prefixAt X m t i) x)
      (scaleMat (value X t i) (inst2 F (unitAt m t i) x) u v) u v) u v

def expands (F : PTm 2) (x X m t u v : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m * Syn.shift t) ⟶
    increment F (Syn.shift x) (Syn.shift X) (Syn.shift m) (Syn.shift t) (Syn.shift u)
      (Syn.shift v) (var 0))

ipra_subst increment [subst_matEq,subst_inst2,subst_matAdd,subst_scaleMat,subst_value,
  subst_prefixAt,subst_unitAt]
ipra_subst expands [Syn.shift_subst,Syn.subst_shift,subst_increment]

theorem increment_at (steps : Γ ⊢[PRAAx] expands F x X m t u v)
    (hi : Γ ⊢[PRAAx] lt i (m*t)) : Γ ⊢[PRAAx] increment F x X m t u v i := by
  ipra_elim steps at i with [hi] using [expands,subst_increment]

theorem prefix_cleared (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] integralRect p X m t)
    (base : Γ ⊢[PRAAx] matEq (inst2 F (prefixAt X m t zero) x) (zeroMat u v) u v)
    (steps : Γ ⊢[PRAAx] expands F x X m t u v) (hi : Γ ⊢[PRAAx] le i (m*t)) :
    Γ ⊢[PRAAx] cleared p (uniform F p m t u v x) (inst2 F (prefixAt X m t i) x) u v := by
  ipra_binduct_upto i using [subst_cleared,subst_uniform,subst_inst2,subst_prefixAt]
  · exact cleared_zero _ hp base
  ipra_step [ih,hj] with [hp,hx,steps,hi] using [subst_prime,subst_integralRect,subst_expands,
    subst_cleared,subst_uniform,subst_inst2,subst_prefixAt]
  have bound := le_trans hj hi
  exact cleared_update hp (increment_at steps bound) ih (unit_bound F _ _ _ hp bound)
    (integral_value hx bound)

theorem uniform_clearing (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] integralRect p X m t)
    (base : Γ ⊢[PRAAx] matEq (inst2 F (prefixAt X m t zero) x) (zeroMat u v) u v)
    (steps : Γ ⊢[PRAAx] expands F x X m t u v)
    (full : Γ ⊢[PRAAx] matEq (inst2 F (prefixAt X m t (m*t)) x) A u v) :
    Γ ⊢[PRAAx] cleared p (uniform F p m t u v x) A u v :=
  cleared_eq hp (matEq_symm full) (prefix_cleared hp hx base steps (le_refl _))

#print axioms of_exponent
#print axioms cleared_eq
#print axioms cleared_zero
#print axioms cleared_update
#print axioms unit_bound
#print axioms increment_at
#print axioms prefix_cleared
#print axioms uniform_clearing

end LeanProofs.IPRA.Analysis.RationalEntryExpansion
