import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.PlaceWeightCorrections
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoiceGain
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalOriginalPrimeGainSum
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainPartnerUnit
import IPRADerivations.Foundations.BackwardViability
import IPRADerivations.Foundations.ChineseRemainder

/-! # The collision term in a marked edge

For a positive partner exponent the two surviving class-one bits
are the indicator in New.Data.IsCollision. At unit powers the second
class test reduces to a divisibility test independent of the source. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice

open_ipra
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.IPRA.Foundations.BackwardViability (mul_bit)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)
open PrimeRemainderPlaceWeights (placeWeight placeCutoff place_weight_bounds long_bound short_bound)
open TerminalOriginalPrimeGain (partnerAt selected)
open TerminalOriginalPrimeGainSum (classOneMask subst_classOneMask)
open TerminalGainPartnerUnit (factor opposite partner_readback)

variable {k : ℕ} {Γ : List (Fm PTm k)}

def liveMask (q τ M : PTm k) := classOneMask q τ*eqb M zero
ipra_subst liveMask [subst_classOneMask]

theorem live_bit (q τ M : PTm k) :
    Γ ⊢[PRAAx] (liveMask q τ M ≐ zero) ⋎ (liveMask q τ M ≐ one) :=
  mul_bit (Common.eqb_zero_or_one _ _) (Common.eqb_zero_or_one _ _)

/-- A long collision costs only the remaining excess. In particular
it never costs both the long order and the column offset. -/
theorem correction_bound (u D q places x N b m B H τ σ M M' : PTm k)
    (hD : Γ ⊢[PRAAx] le one D) (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (D*N) b)
    (hu : Γ ⊢[PRAAx] le one u) :
    let l := liveMask q τ M
    let r := liveMask q σ M'
    let c := selected places τ
    let f := selected places σ
    let V := placeWeight f x N b
    Γ ⊢[PRAAx] le (correction u (classOneMask q τ*(x*b)*eqb M zero)
      (classOneMask q σ*(x*b)*eqb M' zero) (placeWeight c x N b) V m B H)
      (l*monus one r*(sg (monus (placeCutoff f x N) u)*(u*B)) + l*r*monus (x*b) (u*V) +
        c*monus one f*sg (monus N (x*u))*(monus u one*H)) := by
  intro l r c f V
  have cap := (place_weight_bounds f D x N b hD hx hN hb div).andE₂.andE₂.andE₂
  have left : Γ ⊢[PRAAx] classOneMask q τ*(x*b)*eqb M zero ≐ l*(x*b) := by
    ipra_lc [l,liveMask]
  have right : Γ ⊢[PRAAx] classOneMask q σ*(x*b)*eqb M' zero ≐ r*(x*b) := by
    ipra_lc [r,liveMask]
  ipra_rw [left,right] using [subst_correction]
  exact Common.add_le_add
    (long_bound u _ V B l r _ hu cap (live_bit _ _ _) (live_bit _ _ _))
    (short_bound D x N b u c f m H hD hx hN hb div hu
      (Common.sg_zero_or_one _) (Common.sg_zero_or_one _))

/-- At a class-one source the partner class depends only on u. -/
theorem partner_class_one (q D u τ σ : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D)
    (div : Γ ⊢[PRAAx] dvd q D) (unit : Γ ⊢[PRAAx] gcd u D ≐ one)
    (route : Γ ⊢[PRAAx] σ ≐ partnerAt D u τ) (src : Γ ⊢[PRAAx] rem τ q ≐ rem one q) :
    Γ ⊢[PRAAx] classOneMask q σ ≐ eqb (rem (u+one) q) zero := by
  rw [partner_readback] at route
  have proj : Γ ⊢[PRAAx] rem σ q ≐ rem (factor D u) q :=
    (rem_of_eq route).eqTrans ((rem_rem_of_dvd div).eqTrans
      ((Division.rem_mul_congr_all src (.eqRefl _)).eqTrans (rem_of_eq (one_mul _))))
  have cancel := (Division.rem_add_congr_all (.eqRefl (rem u q)) proj).eqTrans
    (dvd_trans_all div (opposite D u hD unit))
  ipra_cases (eq_or_ne (rem σ q) (rem one q)) as [hit,miss] with [hq,cancel]
  · have ok := (Division.rem_add_congr_all (.eqRefl (rem u q)) hit.eqSymm).eqTrans cancel
    exact (eqb_of_eq hit).eqTrans (eqb_of_eq ok).eqSymm
  · refine (eqb_of_ne miss).eqTrans (eqb_of_ne ?_).eqSymm
    ipra_enter [bad] with [hq,miss,cancel]
    exact miss.impE (rem_of_balanced_add (Common.pos_of_one_le hq) (add_comm σ u)
      (add_comm one u) (.eqRefl _) (cancel.eqTrans bad.eqSymm))

/-- A unit multiplier returns a class-one label to class one
exactly when u is minus one modulo q. Both marks still matter. -/
theorem collision_read (q D u τ σ M M' : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D)
    (div : Γ ⊢[PRAAx] dvd q D) (unit : Γ ⊢[PRAAx] gcd u D ≐ one)
    (route : Γ ⊢[PRAAx] σ ≐ partnerAt D u τ) :
    Γ ⊢[PRAAx] liveMask q τ M*liveMask q σ M' ≐
      liveMask q τ M*eqb (rem (u+one) q) zero*eqb M' zero := by
  ipra_cases (eq_or_ne (rem τ q) (rem one q)) as [src,absent] with [hq,hD,div,unit,route]
  · have bit := partner_class_one q D u τ σ hq hD div unit route src
    ipra_lc [liveMask] 𝔞 (liveMask q τ M*eqb M' zero)*natEq bit
  · unfold liveMask classOneMask
    ipra_rw* [eqb_of_ne absent,zero_mul]

#print axioms subst_liveMask
#print axioms live_bit
#print axioms correction_bound
#print axioms partner_class_one
#print axioms collision_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice
