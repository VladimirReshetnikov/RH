import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSourceCredit
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalPrimeWeightSupport

/-! The selected ceiling dominates every exponent funded by the
unrounded source gain after subtracting the explicit small-prime
loss allowance, the exceptional level and one logarithm for each
prime on the source support. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.SumTactics (inst2_mul)
open Products (fact)
open PrimeRemainderCofinalWeightBase (logDenominator logNumerator)
open PrimeRemainderHarmonicBound (logNum)
open TerminalGainPrice (at_variable target)
open TerminalGainCeiling (exponent)
open TerminalGainWeight (column column_reads)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalSourceCredit (count comparison levelBudget source_cost)
open TerminalSourceGain (copiesAt scale mesh length supported)
open Valuation (isP isP_01)

variable {Γ : List (Fm PTm 1)}

def weights (s : SourceData) (M L : PTm 1) :=
  TerminalPrimeWeightSupport.column s (column M L)

def rounding (s : SourceData) (M L : PTm 1) :=
  scale s*(s.far*(s.far*fact L)+logNum M (fact L) s.exceptionPrime)

theorem support (s : SourceData) (M L : PTm 1)
    (hQ : Γ ⊢[PRAAx] le one s.conductor)
    (hx : Γ ⊢[PRAAx] le one s.near) (hN : Γ ⊢[PRAAx] le s.near s.far)
    (hb : Γ ⊢[PRAAx] le one s.base)
    (div : Γ ⊢[PRAAx] dvd (s.conductor*s.far) s.base) :
    Γ ⊢[PRAAx] supported s (weights s M L) M L (count s) := by
  apply TerminalPrimeWeightSupport.supported s (column M L) (count s) (var 0)
  all_goals simp only [at_variable]; assumption

private theorem log_ceiling {n : ℕ} {Δ : List (Fm PTm n)} (i x : PTm n) :
    Δ ⊢[PRAAx] le (isP i*x) x := by
  ipra_cases (isP_01 i) as [hz,ho]
  · exact le_congr (mul_eq_zero_of_left hz).eqSymm (.eqRefl _) (zero_le _)
  · exact le_congr ((congrMul ho (.eqRefl _)).eqTrans (one_mul _)).eqSymm (.eqRefl _) (le_refl _)

theorem rounded (s : SourceData) (M L : PTm 1) (hp : Γ ⊢[PRAAx] le s.far s.exceptionPrime) :
    Γ ⊢[PRAAx] le (ap2 (sumF (s.divisor*weights s M L)) (count s) (var 0)) (rounding s M L) := by
  have rows := column_reads (Γ := Γ) M L (count s) (var 0)
  rw [at_variable,at_variable] at rows
  have cut := TerminalPrimeWeightSupport.log_budget (Γ := Γ) s (column M L) (var 0) M (fact L)
  simp only [at_variable] at cut
  have paid := cut hp (by
    refine .allI (.impI ?_)
    have value := rows.allOpen.wk.impE Prf.hyp0
    simp only [TerminalGainWeight.log,Syn.shift,fact,subst_ap2,PTm.subst_zero] at value ⊢
    exact le_congr value.eqSymm (.eqRefl _) (log_ceiling _ _))
  have eq := sum_scale_bounded (Γ := Γ) (s.divisor*weights s M L) (weights s M L) (count s)
    (scale s) (var 0) (var 0) (by
      refine .allI (.impI ?_)
      rw [inst2_mul]
      exact congrMul ((TerminalSourceGain.constant s (count s)).allOpen.wk.impE Prf.hyp0) (.eqRefl _))
  exact le_congr eq.eqSymm (.eqRefl _) (mul_le_mul_left _ paid)

def gainCheck (s : SourceData) (r D S : PTm 1) (v b : ZT 1) :=
  let M := mesh s r (count s) D
  let L := length s r (count s) D
  comparison s (weights s M L) r D (fact L) (rounding s M L) (target S L one v b)

theorem lower (s : SourceData) (B q r D S : PTm 1) (v b : ZT 1)
    (hL : s.baseLogNum = logNumerator B q s.far) (hF : s.baseLogDen = logDenominator B s.far)
    (hS : Γ ⊢[PRAAx] le one S) (hm : Γ ⊢[PRAAx] le two s.lifts)
    (hN : Γ ⊢[PRAAx] le (num 8) s.far) (hp : Γ ⊢[PRAAx] le s.far s.exceptionPrime)
    (hB : Γ ⊢[PRAAx] le one B) (hq : Γ ⊢[PRAAx] le one q) (inside : Γ ⊢[PRAAx] le q s.far)
    (hQ : Γ ⊢[PRAAx] le one s.conductor)
    (hx : Γ ⊢[PRAAx] le one s.near) (hX : Γ ⊢[PRAAx] le s.near s.far)
    (hb : Γ ⊢[PRAAx] le one s.base) (div : Γ ⊢[PRAAx] dvd (s.conductor*s.far) s.base)
    (levelPaid : Γ ⊢[PRAAx] levelBudget s (mesh s r (count s) D) (fact (length s r (count s) D)))
    (gain : Γ ⊢[PRAAx] gainCheck s r D S v b) :
    Γ ⊢[PRAAx] zle v (exponent S D (copiesAt s r) (count s) b) := by
  have pos : Γ ⊢[PRAAx] le one s.baseLogDen := by
    rw [hF]
    exact GammaEulerMesh.factorial_positive _
  exact TerminalSourceCredit.lower s _ r D S _ v b hS pos
    (support s _ _ hQ hx hX hb div)
    (source_cost s B q _ _ hL hF hm hN hp hB hq inside levelPaid) (rounded s _ _ hp) gain

#print axioms rounded
#print axioms lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceBudget
