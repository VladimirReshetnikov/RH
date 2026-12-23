import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.DyadicMarkedPowers
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.EvenPowerSupport
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OppositeOrder
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OddUnitExchange
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitOrbitScore

/-! # A marked representative in the class of one

The support search gives an even power of p. The same power of −p
reaches that residue and preserves the label modulo twice the dyadic
width. Hence the new site retains the original mark. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace ModularArithmetic

theorem negative_even_power (p D i : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] rem (pw (negativePower p D one) (two*i)) D ≐ rem (pw p (two*i)) D := by
  have pair := negative_times_odd p D zero hD
  ipra_rw [mul_zero two] at pair using [subst_negativePower,rem,pw]
  have sq := pair.eqTrans (rem_of_eq (Common.pw_one (p*p)))
  exact (rem_of_eq (even_power_square _ i).eqSymm).eqTrans
    ((Order.pw_rem_congr (Common.pos_of_one_le hD) sq i).eqTrans (rem_of_eq (even_power_square _ i)))

#print axioms negative_even_power

end ModularArithmetic

namespace EvenPowerSupport

open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_pow_left)
open LeanProofs.IPRA.Division (rem_mul_congr_all)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open ModularArithmetic (negativePower negative_even_power)
open OppositeOrder (opposite opposite_unit)
open OddPowerPeriod (width)
open ReducedResidues (label unit_action_of_coprime dyadicMarks dyadic_mark_at)
open ReducedResidues.UnitOrbit (site)
open Totient (phi)

variable {p q e D s : PTm n}

theorem even_site (i : PTm n) (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (span : Γ ⊢[PRAAx] dvd (two*width p) D) (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    let t := site D (negativePower p D one) s (two*i)
    Γ ⊢[PRAAx] lt t (phi D) ⋏ label D t ≐ rem (label D s * pw p (two*i)) D ⋏
      entry (dyadicMarks p D) t ≐ entry (dyadicMarks p D) s := by
  intro t
  have unit := opposite_unit cop (opposite p D hD)
  have act := unit_action_of_coprime hD (coprime_pow_left unit (two*i)) hs
  have read : Γ ⊢[PRAAx] label D t ≐ rem (label D s * pw p (two*i)) D :=
    act.andE₂.eqTrans ((rem_mul_congr_all (negative_even_power p D i hD) (.eqRefl _)).eqTrans
      (rem_of_eq (mul_comm _ _)))
  have even := dvd_trans_all (dvd_mul_all (width p) (dvd_refl two)) span
  have sq := OddPowerPeriod.square p (width p) (HalfPeriodBit.odd_of_unit even cop) Valuation.val_dvd
  have same : Γ ⊢[PRAAx] rem (label D t) (two*width p) ≐ rem (label D s) (two*width p) :=
    (rem_of_eq read).eqTrans ((rem_rem_of_dvd span).eqTrans
      ((rem_mul_congr_all (.eqRefl _) (OddPowerPeriod.even_power _ _ i sq)).eqTrans
        (rem_of_eq (Common.mul_one_right _))))
  refine .andI act.andE₁ (.andI read ((dyadic_mark_at p D t act.andE₁).eqTrans
    (Prf.eqTrans ?_ (dyadic_mark_at p D s hs).eqSymm)))
  unfold HalfPeriodBit.mark
  ipra_rw [same]

theorem marked_witness (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (div : Γ ⊢[PRAAx] dvd q D) (span : Γ ⊢[PRAAx] dvd (two*width p) D)
    (hs : Γ ⊢[PRAAx] lt s (phi D)) (live : Γ ⊢[PRAAx] support p q e (label D s) ≐ one)
    (marked : Γ ⊢[PRAAx] entry (dyadicMarks p D) s ≐ one) :
    let i := index p q e (label D s)
    let t := site D (negativePower p D one) s (two*i)
    Γ ⊢[PRAAx] lt t (phi D) ⋏ entry (dyadicMarks p D) t ≐ one ⋏ rem (label D t) q ≐ rem one q := by
  intro i t
  have a := even_site i hD cop span hs
  have hit := (witness p q e (label D s) live).andE₂
  exact .andI a.andE₁ (.andI (a.andE₂.andE₂.eqTrans marked)
    ((rem_of_eq a.andE₂.andE₁).eqTrans ((rem_rem_of_dvd div).eqTrans hit)))

#print axioms even_site
#print axioms marked_witness

end EvenPowerSupport
end LeanProofs.IPRA.AnalyticNumberTheory
