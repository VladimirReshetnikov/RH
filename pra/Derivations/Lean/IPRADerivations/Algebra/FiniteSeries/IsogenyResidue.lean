import IPRADerivations.Algebra.FiniteSeries.IsogenyProjection
import IPRADerivations.Algebra.FiniteSeries.LinearTail

/-! # The parameter equation in the residue algebra

The endomorphism supplies the nonlinear tail. Reduction gives
Y = z + Y^m with unit tangent, including when m exceeds the cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

theorem isogeny_residue_of_reduction (p d D I R S r s P K t A E m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (data : Γ ⊢[PRAAx] isogenyReduction (pw p (d+d)) p D I R S r s P K t)
    (eq : Γ ⊢[PRAAx] isogenyEquation (pw p (d+d)) p D R S d P A E)
    (hm : Γ ⊢[PRAAx] le two m)
    (red : Γ ⊢[PRAAx] projectJet p I (succ d) E ≐
      jetMonomial p I (succ d) m (coeffUnit p I r s)) :
    let q := pw p (d+d)
    let Y := dividedParameter q p D d A
    let B := projectJet p I (succ d) Y
    Γ ⊢[PRAAx] jetVanish q D (succ d) Y one ⋏
      B ≐ jetAdd p I (succ d) (indeterminateJet p I r s (succ d))
        (jetPower p I r s (succ d) B m) := by
  intro q Y B
  have dil := isogeny_dilation_of_reduction _ _ _ _ _ _ _ _ _ _ _ _ _ hp data eq
  have norm := divided_parameter_normal q p D d A (le_trans Common.one_le_two data.andE₁)
  have low := divided_vanish q p D d A Y eq.andE₂.andE₁ norm dil
  have facts := data
  unfold isogenyReduction at facts
  ipra_rcases facts as ⟨_,_,_,_,lo,hi,hr,hom,_,_,_⟩
  have start := jet_map_vanish _ _ _ _ _ _ _ _ _ _ _ _ _ hom low
  have lin := divided_linear _ _ _ _ _ _ _ _ _ _ _ _ hp hd hi hom eq dil
  have off := jet_vanish_power p I r s (succ d) B one m start
  ipra_rw [one_mul] at off using [subst_jetVanish]
  have power := project_parameter_power q p D I R S r s d Y E m hp.andE₁ lo hr hom low red
  refine .andI low ((project_zero_add p I (succ d) Y (le_trans Common.one_le_two hp.andE₁)).eqSymm.eqTrans ?_)
  refine jet_linear_tail _ _ _ _ _ _ _ start lin (jet_vanish_weaken _ _ _ _ _ _ off hm) ?_
  unfold B Y q at *
  ipra_enter [hj,high] with [hp,data,eq,dil,power] using [subst_prime,subst_isogenyReduction,subst_isogenyEquation,pw,
    subst_jetPower,subst_projectJet,subst_entry,subst_evalJet,subst_jetDilation,subst_dividedParameter]
  exact (isogeny_project_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp data eq dil (.eqRefl _) hj high).eqTrans
    (entry_congr power (.eqRefl _))

#print axioms isogeny_residue_of_reduction

end LeanProofs.IPRA.Algebra.FiniteSeries
