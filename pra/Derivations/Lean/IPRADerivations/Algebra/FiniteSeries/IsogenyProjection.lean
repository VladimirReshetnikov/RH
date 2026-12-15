import IPRADerivations.Algebra.FiniteSeries.IsogenyStep
import IPRADerivations.Algebra.FiniteSeries.IsogenyLinear
import IPRADerivations.Algebra.FiniteSeries.EvaluationMap
import IPRADerivations.Algebra.FiniteSeries.EvaluationTruncatedPower

/-! # Projection of the higher terms of the divided parameter

After the exact dilation identity is known, apply the coefficient
calculation again at each degree. The nonlinear series reduces to
one monomial and hence gives a power of the projected parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open Coefficients CoordinateCoefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem project_parameter_power (q p D I R S r s d Y E m : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (lo : Γ ⊢[PRAAx] le one I)
    (hr : Γ ⊢[PRAAx] lt r (pw p I))
    (hom : Γ ⊢[PRAAx] coeffHom projectBody q D R S p I r s (pairT p I))
    (low : Γ ⊢[PRAAx] jetVanish q D (succ d) Y one)
    (red : Γ ⊢[PRAAx] projectJet p I (succ d) E ≐
      jetMonomial p I (succ d) m (coeffUnit p I r s)) :
    Γ ⊢[PRAAx] projectJet p I (succ d) (evalJet q D R S d (succ d) Y E) ≐
      jetPower p I r s (succ d) (projectJet p I (succ d) Y) m := by
  refine (jet_map_eval _ _ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
  refine (eval_jet_congr _ _ _ _ _ _ (.eqRefl _) red).eqTrans ?_
  exact eval_jet_monomial_truncated _ _ _ _ _ _ _ hp lo hr
    (jet_map_vanish _ _ _ _ _ _ _ _ _ _ _ _ _ hom low)

theorem isogeny_project_at [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
    (p d D I R S r s P K t A E Y j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (data : Γ ⊢[PRAAx] isogenyReduction (pw p (d+d)) p D I R S r s P K t)
    (eq : Γ ⊢[PRAAx] isogenyEquation (pw p (d+d)) p D R S d P A E)
    (dil : Γ ⊢[PRAAx] A ≐ jetDilation (pw p (d+d)) D (succ d) p Y)
    (y : Γ ⊢[PRAAx] Y ≐ dividedParameter (pw p (d+d)) p D d A)
    (hj : Γ ⊢[PRAAx] lt j (succ d)) (high : Γ ⊢[PRAAx] le two j) :
    Γ ⊢[PRAAx] entry (projectJet p I (succ d) Y) j ≐ entry (projectJet p I (succ d)
      (evalJet (pw p (d+d)) D R S d (succ d) Y E)) j := by
  let Z := jetDilation (pw p (d+d)) D (succ d) p (dividedParameter (pw p (d+d)) p D d A)
  ipra_rw [y] at dil using [subst_jetDilation]
  have prior : Γ ⊢[PRAAx] sameThrough A Z (pred j) := by
    unfold sameThrough Z
    ipra_enter [_hi] with [dil] using [subst_entry,subst_jetDilation,subst_dividedParameter,pw]
    exact entry_congr dil (.eqRefl _)
  have pos := Common.pos_of_one_le (le_trans Common.one_le_two high)
  have prev := Common.le_of_lt_succ (a := one) (le_congr (.eqRefl _) pos high)
  have room := Common.le_of_lt_succ (lt_congr pos (.eqRefl _) hj)
  ipra_rw [y,pos] using [subst_projectJet,subst_evalJet,subst_entry]
  exact (isogeny_step_of_reduction _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp data eq prev room prior).andE₂

theorem project_zero_add [CoordinateCoefficients] (p I N A : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    let B := projectJet p I N A
    Γ ⊢[PRAAx] jetAdd p I N (jetZero p I N) B ≐ B := by
  intro B
  unfold B
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hp] using [subst_jetAdd,subst_jetZero,subst_projectJet]
  refine (jet_add_at _ _ _ _ _ _ hi).eqTrans ?_
  refine (sum_congr _ _ (jet_zero_at _ _ _ _ hi) (project_jet_at _ _ _ _ _ hi)).eqTrans ?_
  refine Prf.eqTrans ?_ (project_jet_at _ _ _ _ _ hi).eqSymm
  ipra_scope i sh Δ shifting [p,I,A]
  have add := zero_scalar p' I' one (entry A' i) hp
  rw [coordinate_scale] at add
  exact add

#print axioms project_parameter_power
#print axioms isogeny_project_at
#print axioms project_zero_add

end LeanProofs.IPRA.Algebra.FiniteSeries
