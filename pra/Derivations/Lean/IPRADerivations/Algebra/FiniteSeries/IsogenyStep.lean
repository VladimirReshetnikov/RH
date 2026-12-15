import IPRADerivations.Algebra.FiniteSeries.IsogenyCoefficient
import IPRADerivations.Algebra.FiniteSeries.IsogenyEquation
import IPRADerivations.Algebra.FiniteSeries.EvaluationPrefix

/-! # Recovering the next coefficient of the divided parameter

Only agreement in smaller degrees is used to evaluate the nonlinear
series. The factor p^(j+1) in that evaluation follows by dilation.
The available two extra digits determine the projected quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough same_through_induct same_through_at)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

theorem isogeny_step_of_reduction (p d D I R S r s P K t A E j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (red : Γ ⊢[PRAAx] isogenyReduction (pw p (d+d)) p D I R S r s P K t)
    (eq : Γ ⊢[PRAAx] isogenyEquation (pw p (d+d)) p D R S d P A E)
    (high : Γ ⊢[PRAAx] le one j) (hj : Γ ⊢[PRAAx] lt j d)
    (prior : let q := pw p (d+d)
      Γ ⊢[PRAAx] sameThrough A (jetDilation q D (succ d) p (dividedParameter q p D d A)) j) :
    let q := pw p (d+d)
    let Y := dividedParameter q p D d A
    Γ ⊢[PRAAx] vectorMultiple D (pw p (succ j)) (entry A (succ j)) ⋏
      entry (projectJet p I (succ d) Y) (succ j) ≐
        entry (projectJet p I (succ d) (evalJet q D R S d (succ d) Y E)) (succ j) := by
  intro q Y
  let N := succ d
  let T := jetDilation q D N p Y
  let H := evalJet q D R S d N Y E
  have hq := red.andE₁
  have hD := red.andE₂.andE₁
  have hR := red.andE₂.andE₂.andE₁
  have hi := Common.succ_le_succ hj
  have next := eval_jet_next q D R S d N A T E j eq.andE₂.andE₁ eq.andE₂.andE₂.andE₂.andE₁ hi prior
  have dil := jet_dilation_eval q D R S d N p Y E hq hD hR
  have scaled := next.eqTrans ((entry_congr dil.eqSymm (.eqRefl (succ j))).eqTrans
    (jet_dilation_at _ _ _ _ _ _ hi))
  have h₂ := le_trans (Common.succ_le_succ high) hj
  have space : Γ ⊢[PRAAx] lt (succ (succ j)) (d+d) :=
    le_congr (by ipra_ring) (.eqRefl _) (Common.add_le_add hj h₂)
  have row := isogeny_at _ _ _ _ _ _ _ _ _ (succ j) eq hi
  have clear := row.eqTrans (sum_congr _ _
    (mul_pair_congr q D R S (.eqRefl P) scaled) (.eqRefl _))
  have value := isogeny_high p (d+d) D I R S r s P K t j (entry A (succ j)) (entry H (succ j))
    hp space high red (isogeny_normal _ _ _ _ _ _ _ _ _ _ eq hi) clear
  unfold isogenyReduction at red
  ipra_rcases red as ⟨_,_,_,div,_,bound,_,_,_,_,_⟩
  exact .andI value.andE₁ ((project_divided_at _ _ _ _ _ _ _ (le_trans Common.one_le_two hp.andE₁)
    (le_trans Common.one_le_two hq) div bound hi).eqTrans
    (value.andE₂.eqTrans (project_jet_at _ _ _ _ _ hi).eqSymm))

theorem isogeny_dilation_of_reduction (p d D I R S r s P K t A E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (red : Γ ⊢[PRAAx] isogenyReduction (pw p (d+d)) p D I R S r s P K t)
    (eq : Γ ⊢[PRAAx] isogenyEquation (pw p (d+d)) p D R S d P A E) :
    let q := pw p (d+d)
    Γ ⊢[PRAAx] A ≐ jetDilation q D (succ d) p (dividedParameter q p D d A) := by
  intro q
  let T := jetDilation q D (succ d) p (dividedParameter q p D d A)
  have pos := le_trans Common.one_le_two hp.andE₁
  have hq := le_trans Common.one_le_two red.andE₁
  have start := Common.one_le_succ (Γ := Γ) d
  have low := isogeny_initial _ _ _ _ _ _ _ _ zero pos eq start Common.one_le_two
  have first := divided_parameter_dilation q p D d A zero hq pos start
    (isogeny_normal _ _ _ _ _ _ _ _ _ _ eq start) low
  have rows : Γ ⊢[PRAAx] sameThrough A T d := by
    unfold T q
    refine same_through_induct _ _ _ first.eqSymm ?_
    ipra_enter [hj,prior] with [hp,red,eq,pos,hq] using [subst_prime,subst_isogenyReduction,subst_isogenyEquation,pw,
      Foundations.SequencePrefix.subst_sameThrough,subst_jetDilation,subst_dividedParameter,subst_entry]
    ipra_scope j sh Δ
    have hi := Common.succ_le_succ hj
    refine (divided_parameter_dilation _ _ _ _ _ _ hq pos hi
      (isogeny_normal _ _ _ _ _ _ _ _ _ _ eq hi) ?_).eqSymm
    ipra_cases (lt_or_le j one) as [early,high] with [hp,red,eq,pos,hj,hi,prior]
    · exact isogeny_initial _ _ _ _ _ _ _ _ _ pos eq hi (Common.succ_le_succ early)
    · exact (isogeny_step_of_reduction _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp red eq high hj prior).andE₁
  refine eq.andE₁.eqSymm.eqTrans ?_
  unfold T q at rows
  unfold q
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [rows,eq] using [Foundations.SequencePrefix.subst_sameThrough,subst_isogenyEquation,subst_jetDilation,
    subst_dividedParameter,subst_jetScale,pw]
  exact (entry_congr eq.andE₁ (.eqRefl _)).eqTrans (same_through_at rows (Common.le_of_lt_succ hi))

#print axioms isogeny_step_of_reduction
#print axioms isogeny_dilation_of_reduction

end LeanProofs.IPRA.Algebra.FiniteSeries
