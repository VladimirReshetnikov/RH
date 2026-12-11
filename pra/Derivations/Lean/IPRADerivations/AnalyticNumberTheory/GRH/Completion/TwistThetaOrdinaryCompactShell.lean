import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryCompactWitness
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryOddPoisson

/-! Specialize the odd interval comparison to each actual compact
witness required by the ordinary shell selector. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryCompactShell

open_ipra
open OrdinaryInvolutionReportChoice (candidateCompact shellCompact)
open TwistChoiceSelection (candidate_guards)
open TwistThetaOrdinaryAbelSchedule (head_chart_guards)
open TwistThetaOrdinaryBoundaryClosure (subst_selectorData)
open TwistThetaOrdinaryCompactPoisson (comparisonDenominator comparison_denominator_positive)
open TwistThetaOrdinaryCompactWitness (of_interval)
open TwistThetaOrdinaryReportSchedule (cutoff_fits_time)
open TwistThetaOrdinaryUniformRight (uniformSchedule)
open TwistThetaPrimitiveCatalogueWidth (selectorData)
open TwistThetaStripNormalizationSchedule (stripHeight)
open TwistThetaWidthAnnulus (widthAt subst_widthAt subst_primeCutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem candidate_witness (q a k V s p₀ z H : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le one k) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] candidateCompact q a k V s p₀ z H := by
  unfold candidateCompact
  ipra_enter [inside, candidate, _off] with [hq, hk, hV] using [subst_primeCutoff, subst_selectorData, subst_inst2]
  ipra_scope P sh Δ shifting [q, a, k, V, s, p₀, z, H]
  let d := pred P
  let P₁ := succ d
  let X := q'*V'
  let T := pw X k'
  let Y := stripHeight X k' H'
  let C := X*X+num 3
  let J := uniformSchedule T z' Y C
  let R : PTm (n+1) := num 4*(two*num 64)
  let D := comparisonDenominator P₁ T (two*R)
  ipra_rcases candidate_guards P q' a' (selectorData q' k' V' s' p₀' z') candidate as ⟨prime, _, class7, odd, _⟩
  have read : Δ ⊢[PRAAx] P ≐ P₁ := prime_eq_succ_pred prime
  have prime' : Δ ⊢[PRAAx] Primes.prime P₁ := by
    ipra_transport prime with [read] using [AnalyticNumberTheory.Fermat.subst_prime]
  have odd' : Δ ⊢[PRAAx] par P₁ ≐ one := (congrAp1 parF read).eqSymm.eqTrans odd
  have class7' : Δ ⊢[PRAAx] rem P₁ (num 8) ≐ num 7 :=
    (congrAp2 remF read (.eqRefl _)).eqSymm.eqTrans class7
  have base : Δ ⊢[PRAAx] le one X := Common.one_le_mul q' V' hq hV
  have hT : Δ ⊢[PRAAx] le one T := pw_one_le base k'
  have hP : Δ ⊢[PRAAx] le one P₁ := Common.one_le_succ d
  have conductor : Δ ⊢[PRAAx] le P₁ (pw X (two*k')) :=
    le_congr read (.eqRefl _) (le_trans inside (cutoff_fits_time q' k' V' hq hk))
  have fits : Δ ⊢[PRAAx] le P₁ (T*T) := le_congr (.eqRefl _) (by unfold T; ipra_pow_eq) conductor
  have mesh := (head_chart_guards (Γ := Δ) P₁ T z' Y C hP hT fits).andE₁
  have hD : Δ ⊢[PRAAx] le one D :=
    comparison_denominator_positive P₁ T (two*R) hP hT (by ipra_pos using [R])
  exact (of_interval true d q' k' V' z' H' prime' odd' base conductor)
    (TwistThetaOrdinaryOddPoisson.on_interval P₁ J.timeDenominator D z' _ _ _ _ prime' odd' class7' mesh hD)

/-- Every candidate of every detector shell gets its actual compact
witness from the uniformly available odd interval comparison. -/
theorem shell_compact (q a k W N s p₀ z H : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le one k) (hW : Γ ⊢[PRAAx] le one W) :
    Γ ⊢[PRAAx] shellCompact q a k W N s p₀ z H := by
  unfold shellCompact
  ipra_enter [_live] with [hq, hk, hW] using [subst_widthAt, OrdinaryInvolutionReportChoice.subst_candidateCompact]
  ipra_scope i sh Δ shifting [q, a, k, W, s, p₀, z, H]
  let V := widthAt W' (succ i)
  have hV : Δ ⊢[PRAAx] le one V :=
    Common.one_le_mul W' (pw two (succ i)) hW (pw_one_le Common.one_le_two (succ i))
  exact candidate_witness q' a' k' V s' p₀' z' H' hq hk hV

#print axioms candidate_witness
#print axioms shell_compact

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryCompactShell
