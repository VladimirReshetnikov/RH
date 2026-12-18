import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeDyadicNorm

/-! # Both flat norm tests for the computed numerator

The empty norm is 1/H, the main norm 2^k/H. Both factors H cancel
in the archimedean comparison. The prime support of the numerator
is contained in the range as soon as the range contains two. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.FlatRows

open_ipra
open LeanProofs.IPRA.Foundations.BinaryRatio (powerDigits power_covers)
open FactorialSupport (ratioBelow subst_ratioBelow ratio_of_below below_pow below_of_lt)
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedPrimeHeight (atIndex atPair Scale)

variable {Γ : List (Fm PTm 1)}

private theorem ratio {T H C D N : PTm 1} (e : PTm 1)
    (ht : Γ ⊢[PRAAx] le one T) (hn : Γ ⊢[PRAAx] lt two N)
    (hc : Γ ⊢[PRAAx] C ≐ pw two (powerDigits T e)) (hd : Γ ⊢[PRAAx] D ≐ H) :
    Γ ⊢[PRAAx] le (one*D*pw (two*T) e) (H*C*pw (pred (two*T)) e) ⋏
      ratioBelow C D N := by
  refine .andI ?_ ?_
  · have a := mul_le_mul_left H (power_covers e ht)
    refine le_congr (congrMul ((one_mul D).eqTrans hd).eqSymm (.eqRefl _)) ?_ a
    exact (congrMul (.eqRefl H) ((mul_comm _ _).eqTrans (congrMul hc.eqSymm (.eqRefl _)))).eqTrans
      (mul_assoc _ _ _).eqSymm
  · ipra_rw [hc] using [subst_ratioBelow]
    exact ratio_of_below D (pw_one_le Common.one_le_two _) (below_pow _ (below_of_lt Common.one_le_two hn))

theorem dyadic_comparison (s : Inputs) (x q p : PTm 1) (S : Scale)
    (u b w Y M L V E : PTm 1)
    (hq : Γ ⊢[PRAAx] le two (idx q)) (hp : Γ ⊢[PRAAx] le two (idx p))
    (ht : Γ ⊢[PRAAx] le one (S.index.index.U*S.index.index.F))
    (hn : Γ ⊢[PRAAx] lt two S.index.index.N) :
    let A := dyadicRows s x q p S u b w Y M L V E
    Γ ⊢[PRAAx] A.supportedComparison s x q p S u b w Y M L V E := by
  let T := S.index.index.U*S.index.index.F
  let f := idx (fullCount s.leftModulus x)
  let r := idx (auxiliaryRank x)
  let J := idx Y * mainJets (weights (idx b) r zero) (weights (idx w) r zero)
    (idx u) f (var 0) (clamped r) (idx M) (idx L) (idx E) (idx V)
  have e := digits_at (Γ := Γ) s x S u b w Y M L V E
  have num := (at_power (Γ := Γ) (jetDigits s x S u b w Y M L V E)).eqTrans
    (congrAp2 powF e (.eqRefl two))
  have den := at_denominator _ (level_positive s x q p hq hp)
  rw [level_at] at den
  exact ratio (normExponent T f J) ht hn num den

theorem dyadic_tested (s : Inputs) (x q p : PTm 1) (S : Scale)
    (u b w Y M L V E : PTm 1)
    (hq : Γ ⊢[PRAAx] le two (idx q)) (hp : Γ ⊢[PRAAx] le two (idx p))
    (ht : Γ ⊢[PRAAx] le one (S.index.index.U*S.index.index.F))
    (hn : Γ ⊢[PRAAx] lt two S.index.index.N) :
    let A := dyadicRows s x q p S u b w Y M L V E
    Γ ⊢[PRAAx] (A.input s x q p b w S.c).supportedTests s x q p S u b w Y M L V E
      (two*(S.index.index.U*S.index.index.F)) :=
  supported_tested _ s x q p S u b w Y M L V E hq hp ht
    (dyadic_comparison s x q p S u b w Y M L V E hq hp ht hn)

#print axioms dyadic_comparison
#print axioms dyadic_tested

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.FlatRows
