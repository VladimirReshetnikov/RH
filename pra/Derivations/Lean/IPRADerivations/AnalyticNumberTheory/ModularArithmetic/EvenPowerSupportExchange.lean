import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.EvenPowerSupportAction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.EvenPowerSupportTable
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.DyadicMarkedPowers
import IPRADerivations.Algebra.FiniteSeries.NegativePowerExchange

/-! # Transport row codes on a supported half-orbit

Multiplication by p² preserves both the support bit and the selected
half. Multiplication by any negative odd power therefore exchanges the
two restricted tables whenever the original data are constant along
p² orbits. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.AnalyticNumberTheory.EvenPowerSupport

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.PermutationIncidence (exchangeFamily)
open LeanProofs.IPRA.Algebra.FiniteSeries (positiveGaps)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_mul_left)
open ReducedResidues (label unitAction invariantUnder subst_invariantUnder invariant_at unit_action_of_coprime
  dyadicMarks subst_dyadicMarks dyadic_mark_at forwardTable oppositeCodes odd_gap_exchange)
open OddPowerPeriod (width subst_width)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem support_step {p q e D s : PTm n}
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (hq : Γ ⊢[PRAAx] le one q) (div : Γ ⊢[PRAAx] dvd q D)
    (he : Γ ⊢[PRAAx] le one e) (hit : Γ ⊢[PRAAx] dvd q (pw p e+one))
    (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    let t := entry (unitAction D (p*p)) s
    Γ ⊢[PRAAx] lt t (phi D) ⋏ support p q e (label D t) ≐ support p q e (label D s) := by
  intro t
  have act := unit_action_of_coprime hD (coprime_mul_left cop cop) hs
  have sq : Γ ⊢[PRAAx] pw p (two*one) ≐ p*p :=
    (congrAp2 powF (Common.mul_one_right two) (.eqRefl _)).eqTrans (Common.pw_two _)
  have shift : Γ ⊢[PRAAx] rem (label D t) q ≐ rem (label D s * pw p (two*one)) q :=
    (rem_of_eq act.andE₂).eqTrans ((rem_rem_of_dvd div).eqTrans
      (rem_of_eq ((mul_comm _ _).eqTrans (congrMul (.eqRefl _) sq.eqSymm))))
  exact .andI act.andE₁ (even_action p q e _ _ one hq he (period _ _ _ hit) shift).eqSymm

theorem support_invariant {p q e D M : PTm n}
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (hq : Γ ⊢[PRAAx] le one q) (div : Γ ⊢[PRAAx] dvd q D)
    (he : Γ ⊢[PRAAx] le one e) (hit : Γ ⊢[PRAAx] dvd q (pw p e+one))
    (fixed : Γ ⊢[PRAAx] invariantUnder D (p*p) M) :
    Γ ⊢[PRAAx] invariantUnder D (p*p) (supportTable p q e D M) := by
  unfold invariantUnder
  ipra_enter [hs] with [hD,hq,div,he,hit,fixed] using [subst_supportTable,subst_entry,
    ReducedResidues.subst_unitAction,subst_invariantUnder,phi,dvd,rem,pw,subst_ap2]
  ipra_scope s sh Δ shifting [p,q,e,D,M]
  have step := support_step hD (ReducedResidues.shift_coprime cop).wk hq div he hit hs
  exact (table_at p' q' e' D' M' _ step.andE₁).eqTrans
    ((congrMul step.andE₂ (invariant_at fixed hs)).eqTrans (table_at p' q' e' D' M' s hs).eqSymm)

private def halfBody : PTm 2 :=
  entry (fstT (var 1)) (var 0) * entry (sndT (var 1)) (var 0)

def oriented (p D V : PTm n) := sequence halfBody (phi D) (pairT (dyadicMarks p D) V)
ipra_subst oriented [subst_sequence,subst_dyadicMarks,phi,subst_ap2]

theorem oriented_at (p D V s : PTm n) (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    Γ ⊢[PRAAx] entry (oriented p D V) s ≐ entry (dyadicMarks p D) s * entry V s := by
  refine (sequence_decode halfBody hs).eqTrans ?_
  ipra_eval [halfBody,subst_entry]

theorem dyadic_step {p D s : PTm n}
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (span : Γ ⊢[PRAAx] dvd (two*width p) D) (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    let t := entry (unitAction D (p*p)) s
    Γ ⊢[PRAAx] lt t (phi D) ⋏ entry (dyadicMarks p D) t ≐ entry (dyadicMarks p D) s := by
  intro t
  have act := unit_action_of_coprime hD (coprime_mul_left cop cop) hs
  have even := dvd_trans_all (dvd_mul_all (width p) (dvd_refl two)) span
  have sq := OddPowerPeriod.square p (width p) (HalfPeriodBit.odd_of_unit even cop) Valuation.val_dvd
  have eq : Γ ⊢[PRAAx] rem (label D t) (two*width p) ≐ rem (label D s) (two*width p) :=
    (rem_of_eq act.andE₂).eqTrans ((rem_rem_of_dvd span).eqTrans
      ((Division.rem_mul_congr_all sq (.eqRefl _)).eqTrans (rem_of_eq (one_mul _))))
  refine .andI act.andE₁ ((dyadic_mark_at p D t act.andE₁).eqTrans
    (Prf.eqTrans ?_ (dyadic_mark_at p D s hs).eqSymm))
  unfold HalfPeriodBit.mark
  ipra_rw [eq]

theorem oriented_invariant {p D V : PTm n}
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (span : Γ ⊢[PRAAx] dvd (two*width p) D) (fixed : Γ ⊢[PRAAx] invariantUnder D (p*p) V) :
    Γ ⊢[PRAAx] invariantUnder D (p*p) (oriented p D V) := by
  unfold invariantUnder
  ipra_enter [hs] with [hD,span,fixed] using [subst_oriented,subst_entry,subst_invariantUnder,
    ReducedResidues.subst_unitAction,subst_width,phi,dvd,rem,subst_ap2]
  ipra_scope s sh Δ shifting [p,D,V]
  have step := dyadic_step hD (ReducedResidues.shift_coprime cop).wk span hs
  exact (oriented_at p' D' V' _ step.andE₁).eqTrans
    ((congrMul step.andE₂ (invariant_at fixed hs)).eqTrans (oriented_at p' D' V' s hs).eqSymm)

theorem supported_exchange {p q e D V : PTm n} (r : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (hq : Γ ⊢[PRAAx] le one q) (div : Γ ⊢[PRAAx] dvd q D)
    (he : Γ ⊢[PRAAx] le one e) (hit : Γ ⊢[PRAAx] dvd q (pw p e+one))
    (span : Γ ⊢[PRAAx] dvd (two*width p) D) (fixed : Γ ⊢[PRAAx] invariantUnder D (p*p) V) :
    let M := supportTable p q e D (oriented p D V)
    Γ ⊢[PRAAx] exchangeFamily (forwardTable p D (positiveGaps two r) r)
      M (oppositeCodes p D M) (phi D) r :=
  odd_gap_exchange r hD cop (support_invariant hD cop hq div he hit
    (oriented_invariant hD cop span fixed))

#print axioms support_step
#print axioms support_invariant
#print axioms oriented_at
#print axioms dyadic_step
#print axioms oriented_invariant
#print axioms supported_exchange

end LeanProofs.IPRA.AnalyticNumberTheory.EvenPowerSupport
