import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.AbsoluteComparison
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeValuationOrder
import IPRADerivations.Foundations.GeneratedModels.Membership
import IPRADerivations.Foundations.MaximalContexts.Instances
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Fermat

/-! # Comparing rational quotients at the prime divisors of one cross product

For nonzero x, y and z, it suffices to compare the valuations of
x and y at the prime divisors of |num x| den y. Dividing both by z
does not enlarge the set of primes that need testing. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 14200

namespace LeanProofs.IPRA.Analysis.RationalPrimeValuation

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_mul val_zero_of_not_dvd)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated all_iff theory mem_imp_iff
  mem_neg_iff of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RationalDivision (divide)
open RationalNormalForm (denominator_positive)
open RationalPrimeValuationOrder (nonzero_divide value_divide)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x y p : PTm n}

theorem value_le_off_cross (hx : Γ ⊢[PRAAx] nonzero x) (hy : Γ ⊢[PRAAx] nonzero y)
    (hp : Γ ⊢[PRAAx] prime p) (off : Γ ⊢[PRAAx] neg (dvd p (absCross x y))) :
    Γ ⊢[PRAAx] zle (value p x) (value p y) := by
  have e := val_zero_of_not_dvd hp.andE₁ (Common.pos_of_one_le (absCross_positive y hx)) off
  have cross (u v : PTm n) (h : Γ ⊢[PRAAx] nonzero u) :=
    val_mul hp (Common.pos_of_one_le h) (Common.pos_of_one_le (denominator_positive v))
  exact le_congr (e.eqSymm.eqTrans (cross _ _ hx)) (cross _ _ hy) (zero_le _)

variable {D : PRAModel} {t : D.V} {X Y Z : PTm 1}

theorem absCross_divide_of_support (gen : Generated D t)
    (hx : nonzero X ∈ theory D t) (hy : nonzero Y ∈ theory D t) (hz : nonzero Z ∈ theory D t)
    (h : ∀ p : PTm 1, prime p ∈ theory D t → dvd p (absCross X Y) ∈ theory D t →
      zle (value p X) (value p Y) ∈ theory D t) :
    le (absCross (divide X Z) (divide Y Z)) (absCross (divide Y Z) (divide X Z)) ∈ theory D t := by
  have vals : Fm.all (prime (var 0) ⟶ zle (value (var 0) (Syn.shift (divide X Z)))
      (value (var 0) (Syn.shift (divide Y Z)))) ∈ theory D t := by
    rw [all_iff gen]
    intro p
    simp only [Fm.subst_imp,subst_prime,ZT.subst_zle,subst_value,Syn.subst_inst_shift,
      Syn.subst_var,Syn.inst_zero,mem_imp_iff]
    intro hp
    have cmp : zle (value p X) (value p Y) ∈ theory D t := by
      by_cases d : dvd p (absCross X Y) ∈ theory D t
      · exact h p hp d
      ipra_derive [hp,hx,hy,off := mem_neg_iff.mpr d]
      exact value_le_off_cross hx hy hp off
    ipra_derive [hp,hx,hy,hz,cmp]
    refine IntOrder.zle_congr (ZT.toZ_eq (value_divide p X Z hp hx hz).andE₂).symm
      (ZT.toZ_eq (value_divide p Y Z hp hy hz).andE₂).symm ?_
    ipra_zle zsl cmp
  ipra_derive [hx,hy,hz,vals]
  exact absCross_le (nonzero_divide hx hz) (nonzero_divide hy hz) vals

#print axioms value_le_off_cross
#print axioms absCross_divide_of_support

end LeanProofs.IPRA.Analysis.RationalPrimeValuation
