import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.Agreement
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianBudgets.GaussianRationalSyntheticBounds
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart
import IPRADerivations.Core.SumLemmas

/-! # Moving a rational scale across a finite sum of natural representatives

The first direction uses exact values. The converse direction only
needs agreement to the specified prime-power precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_add natCode_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_add add_congr)
open RationalFiniteSum (subst_sum)
open RationalDivision (multiply_zero_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sum_scaled_natural (f g : PTm 2) (x y N c : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ multiply (Syn.shift c) (natCode (inst2 g (var 0) (Syn.shift y))))) :
    Γ ⊢[PRAAx] RationalFiniteSum.sum f N x ≐ multiply c (natCode (ap2 (sumF g) N y)) := by
  ipra_induct_upto N using [subst_sum,subst_multiply,subst_natCode]
  · refine (RationalGaussianRealPart.rational_sum_zero f x).eqTrans ?_
    exact (multiply_zero_right _).eqSymm.eqTrans
      (multiply_congr (.eqRefl _) (natCode_congr (sum_zero g y).eqSymm))
  · ipra_step [ih,hr] using [subst_sum,subst_multiply,subst_natCode]
    refine (RationalFiniteSum.sum_succ _ _ _).eqTrans ((add_congr ih (h.allOpen.wk2.impE hr)).eqTrans ?_)
    refine (multiply_add _ _ _).eqSymm.eqTrans (multiply_congr (.eqRefl _) ?_)
    exact (natCode_add _ _).eqTrans (natCode_congr (sum_succ' g _ _).eqSymm)

theorem scaled_natural_sum (s g : PTm 2) (p k q L z u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      agreesAt (Syn.shift p) (Syn.shift k)
        (multiply (natCode (Syn.shift q)) (inst2 s (var 0) (Syn.shift z)))
        (natCode (inst2 g (var 0) (Syn.shift u))))) :
    Γ ⊢[PRAAx] agreesAt p k (multiply (natCode q) (RationalFiniteSum.sum s L z))
      (natCode (ap2 (sumF g) L u)) := by
  ipra_induct_upto L using [subst_agreesAt,subst_multiply,subst_natCode,subst_sum]
  · refine agree_congr ?_ (natCode_congr (sum_zero g u).eqSymm) (agree_self p k _ hp)
    exact (multiply_zero_right _).eqSymm.eqTrans
      (multiply_congr (.eqRefl _) (RationalGaussianRealPart.rational_sum_zero s z).eqSymm)
  · ipra_step [ih,ht] with [hp] using [subst_agreesAt,subst_multiply,subst_natCode,subst_sum,subst_prime]
    refine agree_congr ?_ ?_ (agree_add hp ih (h.allOpen.wk2.impE ht))
    · exact (multiply_add _ _ _).eqSymm.eqTrans
        (multiply_congr (.eqRefl _) (RationalFiniteSum.sum_succ _ _ _).eqSymm)
    · exact (natCode_add _ _).eqTrans (natCode_congr (sum_succ' _ _ _).eqSymm)

#print axioms sum_scaled_natural
#print axioms scaled_natural_sum

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
