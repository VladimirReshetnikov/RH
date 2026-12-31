import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerComparison
import IPRADerivations.Algebra.QuadraticFractionRows

/-! # Prime-power tests for principal divisibility

Check the same signed row at every prime-power component of a positive
modulus. In a quadratic order this keeps the generator fixed throughout. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PrimePowerCRT

open_ipra
open Primes (prime)
open LeanProofs.IPRA.InductTactics (subst_up_shift_raw subst_inst_shift_raw)
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal
  (principalBit row rowArgs realArgs imagArgs liftZ liftQ subst_args)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean
  (subst_remainder remainder_range rem_remainder_of_dvd)
open LeanProofs.IPRA.ZB (testDiv subst_testDiv divides_at testDiv_of_all)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem testDiv_parts (f : ZB) (N x K : PTm n) (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] Fm.iff (le one (testDiv f N x K))
      (Fm.all (lt (var 0) (succ (Syn.shift K)) ⟶ prime (var 0) ⟶
        le one (testDiv f (Syn.shift N) (Syn.shift x) (primePart (var 0) (Syn.shift K))))) := by
  refine .iffI ?_ ?_
  · ipra_enter [h,_hlt,hp] with [hk] using [subst_testDiv]
    refine testDiv_of_all f _ _ _ ?_
    ipra_enter [hi] with [hk,hp,h] using [Fermat.subst_prime,subst_testDiv,subst_primePart]
    have e := divides_at _ _ _ _ _ h hi
    exact (rem_remainder_of_dvd _ hk (part_positive _ _ hp) (part_dvd _ _)).eqSymm.eqTrans
      ((rem_of_eq e).eqTrans (rem_zero _))
  · ipra_enter [h] with [hk]
    refine testDiv_of_all f _ _ _ ?_
    ipra_enter [hi] with [hk,h] using [Fermat.subst_prime,subst_testDiv,subst_primePart,subst_up_shift_raw]
    refine (Division.div_mod_of_lt (Common.pos_of_one_le hk)
      (remainder_range _ _ hk)).andE₂.eqSymm.eqTrans (dvd_of_parts _ _ hk ?_)
    ipra_enter [hlt,hp] with [hk,hi,h] using
      [subst_remainder,ZB.subst_val,Fermat.subst_prime,subst_testDiv,subst_primePart,subst_up_shift_raw]
    ipra_specialize h at (var 0) as e with [hlt,hp] using
      [Fermat.subst_prime,subst_testDiv,subst_primePart,subst_inst_shift_raw]
    exact (rem_remainder_of_dvd _ hk (part_positive _ _ hp) (part_dvd _ _)).eqTrans
      (divides_at _ _ _ _ _ e hi)

theorem principal_parts (f g : ZB) (a b : ZT n) (π : QT n) (K N x : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] Fm.iff (le one (principalBit f g a b π K N x))
      (Fm.all (lt (var 0) (succ (Syn.shift K)) ⟶ prime (var 0) ⟶
        le one (principalBit f g (liftZ a) (liftZ b) (liftQ π)
          (primePart (var 0) (Syn.shift K)) (Syn.shift N) (Syn.shift x)))) := by
  simpa only [principalBit,rowArgs,realArgs,imagArgs,Syn.shift,liftZ,liftQ,
    PTm.subst_add,ZB.subst_joinArgs,subst_args,ZT.subst_add,ZT.subst_mul,ZT.subst_neg]
    using testDiv_parts (row f g) (N+N) (rowArgs a b π N x) K hk

#print axioms testDiv_parts
#print axioms principal_parts

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PrimePowerCRT
