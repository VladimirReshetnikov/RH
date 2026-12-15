import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaEvaluateQuadratic
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaDerivativeMap
import IPRADerivations.Algebra.DividedPowers.GaussianWeights
import IPRADerivations.Algebra.FiniteSeries.MonomialScale
import IPRADerivations.Algebra.FiniteSeries.EvenMonomialRead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFactorialWeight

/-! # Reading the weighted Gaussian as a quadratic exponential

If −e = 2u, substitution at pz turns the quadratic coefficient
into pu in the cleared exponential convention. The summation
index j reads exactly the row 2j of the weighted table. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open DividedPowers.TableRing

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem gaussian_even_rows (p k F R S d e u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (he : let q := pw p k
      Γ ⊢[PRAAx] coeffScale q F (pred q) e ≐ coeffScale q F two u) :
    let q := pw p k
    let N := succ d
    let h := coeffScale q F p u
    let B := jetMainData p k F R S (coeffUnit q F R S) zero N (jetMonomial q F N two h)
    let A := derivativeMap p k F N (gaussian q F R S N e)
    Γ ⊢[PRAAx] evenMonomials orderExpBody evenRead q F N (quo d two) B A := by
  dsimp only at he ⊢
  unfold evenMonomials
  ipra_enter [hj] with [hp,hq,hF,hR,he] using [subst_prime,pw,quo,subst_coeffUnit,
    subst_coeffScale,subst_jetMainData,subst_jetMonomial,subst_derivativeMap,subst_gaussian]
  ipra_scope j sh Δ shifting [p,k,F,R,S,d,e,u]
  let q := pw p' k'
  let N := succ d'
  let h := coeffScale q F' p' u'
  have live := Common.lt_succ_of_le (le_congr (double_index j) (.eqRefl _)
    (Division.mul_le_of_le_quo (.eqRefl two) hj))
  refine (order_exp_at _ _ _ _ _ _ _ _ _).eqTrans ?_
  refine (jet_scaled_monomial_power q F' R' S' N (weight p' k' (j+j) j) two h j
    ((p'+one)*j) hq hF hR).eqTrans ?_
  refine jet_monomial_congr _ _ _ (double_index j) (Prf.eqTrans ?_ (even_read _ _).eqSymm)
  refine Prf.eqTrans ?_ (derivative_map_at _ _ _ _ _ _ live).eqSymm
  refine Prf.eqTrans ?_ (scalar_right_congr _ _ _ (gaussian_at _ _ _ _ _ _ _ live)).eqSymm
  exact (gaussian_weighted_even _ _ _ _ _ _ _ _ _ _ hq hF hR (weight_even _ _ _ hp) he).eqSymm

theorem gaussian_quadratic (p k F R S d e u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (he : let q := pw p k
      Γ ⊢[PRAAx] coeffScale q F (pred q) e ≐ coeffScale q F two u) :
    let q := pw p k
    let G := gaussian q F R S (succ d) e
    Γ ⊢[PRAAx] derivativeMap p k F (succ d) G ≐
      quadraticSeries p k F R S d (coeffScale q F p u) := by
  have rows := gaussian_even_rows p k F R S d e u hp hq hF hR he
  dsimp only at rows ⊢
  refine (sequence_eq_of_entries _ _ _ _ _ ?_).eqSymm
  ipra_enter [hi] with [hq,rows] using [subst_evenMonomials,subst_jetMainData,subst_coeffUnit,
    subst_coeffScale,subst_jetMonomial,subst_derivativeMap,subst_gaussian,subst_jetSum,pw,quo]
  ipra_scope i sh Δ
  have pos := le_trans Common.one_le_two hq
  refine jet_sum_even_read _ _ _ _ _ _ _ pos hi rows ?_ ?_
  · refine (scalar_right_congr _ _ _ (derivative_map_at _ _ _ _ _ _ hi)).eqTrans ?_
    refine (scale_mul _ _ _ _ _ pos).eqTrans ?_
    refine Prf.eqTrans ?_ (derivative_map_at _ _ _ _ _ _ hi).eqSymm
    ipra_rw [one_mul] using [subst_coeffScale]
  · refine .impI ?_
    have odd : (i ≐ succ (half i + half i)) :: Δ ⊢[PRAAx] lt (succ (half i + half i)) _ :=
      lt_congr Prf.hyp0 (.eqRefl _) hi.wk
    refine (entry_congr (.eqRefl _) Prf.hyp0).eqTrans ?_
    refine (derivative_map_at _ _ _ _ _ _ odd).eqTrans ?_
    exact (scalar_right_congr _ _ _ (gaussian_at _ _ _ _ _ _ _ odd)).eqTrans
      (gaussian_weighted_odd _ _ _ _ _ _ _)

#print axioms gaussian_even_rows
#print axioms gaussian_quadratic

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
