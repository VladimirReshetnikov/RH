import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullAccuracyAdd

/-! Pass p-adic agreement through a bounded sum of rational terms. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open Valuation (pw_pos')
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_mul')
open RationalSupMetric (denominatorOf numeratorOf)
open RationalArithmetic (add negative multiply represents subst_add subst_negative subst_multiply)
open RationalRepresentations (represents_self represents_add represents_multiply represents_negative)
open RationalAlgebra (add_congr negative_congr multiply_congr add_shuffle negative_add multiply_add
  multiply_negative multiply_associative multiply_commutative)
open RationalNormalForm (denominator_positive absolute_scale_right)
open SpreadCodedPAdicIntegrality (sDivisible subst_sDivisible sDivisible_add sDivisible_congr
  sDivisible_of_represents sDivisible_normalize sDivisible_multiply sDivisible_zero_exp
  sDivisible_congr_exp)
open private dvd_pw_cancel_of_not_dvd from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedPAdicIntegrality

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem agree_sum (A B : PTm 2) (p k N x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      agreesAt (Syn.shift p) (Syn.shift k) (inst2 A (var 0) (Syn.shift x))
        (inst2 B (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] agreesAt p k (RationalFiniteSum.sum A N x) (RationalFiniteSum.sum B N y) := by
  ipra_induct_upto N using [subst_agreesAt,RationalFiniteSum.subst_sum]
  · exact agree_congr (RationalFiniteSum.sum_zero _ _).eqSymm
      (RationalFiniteSum.sum_zero _ _).eqSymm (agree_self _ _ _ hp)
  · ipra_step [ih,hi] with [hp] using [subst_agreesAt,RationalFiniteSum.subst_sum,subst_prime]
    exact agree_congr (RationalFiniteSum.sum_succ _ _ _).eqSymm
      (RationalFiniteSum.sum_succ _ _ _).eqSymm (agree_add hp ih (h.allOpen.wk.wk.impE hi))

#print axioms agree_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
