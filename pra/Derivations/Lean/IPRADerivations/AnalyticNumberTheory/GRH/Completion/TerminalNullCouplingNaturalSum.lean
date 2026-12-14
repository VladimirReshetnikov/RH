import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullAccuracySum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSumNatural

/-! A common scale may be applied to the rational sum after the natural
representatives have been summed at the same precision. -/

set_option autoImplicit false
set_option maxHeartbeats 710000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_add natCode_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_add)
open RationalFiniteSum (subst_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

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
    exact (TerminalJetExponential.multiply_zero_right _).eqSymm.eqTrans
      (multiply_congr (.eqRefl _) (RationalGaussianRealPart.rational_sum_zero s z).eqSymm)
  · ipra_step [ih,ht] with [hp] using [subst_agreesAt,subst_multiply,subst_natCode,subst_sum,subst_prime]
    refine agree_congr ?_ ?_ (agree_add hp ih (h.allOpen.wk.wk.impE ht))
    · exact (multiply_add _ _ _).eqSymm.eqTrans
        (multiply_congr (.eqRefl _) (RationalFiniteSum.sum_succ _ _ _).eqSymm)
    · exact (natCode_add _ _).eqTrans (natCode_congr (sum_succ' _ _ _).eqSymm)

#print axioms scaled_natural_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
