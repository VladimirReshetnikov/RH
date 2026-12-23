import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.EvenPowerSupportOrbit
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitOrbitChoice

/-! # One marked class-one address for each supported orbit

Search by all powers of −p. At a supported marked site an even
power already reaches a marked class-one site, hence the chosen
representative has both properties. The choice is unchanged by −p. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.EvenPowerSupport

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open ModularArithmetic (negativePower subst_negativePower)
open ReducedResidues (label subst_label dyadicMarks subst_dyadicMarks unitAction)
open ReducedResidues.UnitOrbit (rep rep_spec subst_rep least_on_orbit shift_rep)
open OppositeOrder (opposite opposite_unit)
open OddPowerPeriod (width)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q D e s : PTm n}

def target (p q D s : PTm n) :=
  pairT (entry (dyadicMarks p D) s) (rem (label D s) q)
ipra_subst target [subst_entry,subst_dyadicMarks,subst_label,rem,subst_ap2]

def penalty : PTm 2 :=
  let q := fstT (sndT (var 1))
  monus one (eqb (target (fstT (var 1)) q (sndT (sndT (var 1))) (var 0))
    (pairT one (rem one q)))

def chosen (p q D s : PTm n) :=
  rep penalty D (negativePower p D one) (pairT p (pairT q D)) s
ipra_subst chosen [subst_rep,subst_negativePower]

theorem penalty_at (p q D s : PTm n) :
    Γ ⊢[PRAAx] inst2 penalty s (pairT p (pairT q D)) ≐
      monus one (eqb (target p q D s) (pairT one (rem one q))) := by
  ipra_eval [penalty,subst_target,subst_eqb,rem,subst_ap2]

theorem chosen_shift (q : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (cop : Γ ⊢[PRAAx] gcd p D ≐ one) (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    Γ ⊢[PRAAx] chosen p q D (entry (unitAction D (negativePower p D one)) s) ≐ chosen p q D s :=
  shift_rep penalty _ hD (opposite_unit cop (opposite p D hD)) hs

theorem choose_in_class (i : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    let t := ReducedResidues.UnitOrbit.site D (negativePower p D one) s i
    let u := chosen p q D s
    (Γ ⊢[PRAAx] entry (dyadicMarks p D) t ≐ one) →
    (Γ ⊢[PRAAx] rem (label D t) q ≐ rem one q) →
    (Γ ⊢[PRAAx] lt u (phi D) ⋏ entry (dyadicMarks p D) u ≐ one ⋏ rem (label D u) q ≐ rem one q) := by
  intro t u mark kind
  have unit := opposite_unit cop (opposite p D hD)
  let X := pairT p (pairT q D)
  have win := least_on_orbit penalty X i hD unit hs
    ((penalty_at p q D _).eqTrans (Common.eqb_compl_zero_of_eq (congrPairT mark kind)))
  have z := Common.eq_of_eqb_compl_zero ((penalty_at p q D u).eqSymm.eqTrans win.andE₁)
  exact .andI (rep_spec penalty X hD unit hs).andE₂.andE₂.andE₁
    (.andI ((fst_pair _ _).eqSymm.eqTrans ((congrFst z).eqTrans (fst_pair _ _)))
      ((snd_pair _ _).eqSymm.eqTrans ((congrSnd z).eqTrans (snd_pair _ _))))

theorem chosen_marked (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (div : Γ ⊢[PRAAx] dvd q D) (span : Γ ⊢[PRAAx] dvd (two*width p) D)
    (hs : Γ ⊢[PRAAx] lt s (phi D)) (live : Γ ⊢[PRAAx] support p q e (label D s) ≐ one)
    (marked : Γ ⊢[PRAAx] entry (dyadicMarks p D) s ≐ one) :
    let u := chosen p q D s
    Γ ⊢[PRAAx] lt u (phi D) ⋏ entry (dyadicMarks p D) u ≐ one ⋏ rem (label D u) q ≐ rem one q := by
  intro u
  have h := (marked_witness hD cop div span hs live marked).andE₂
  exact choose_in_class (two*index p q e (label D s)) hD cop hs h.andE₁ h.andE₂

#print axioms choose_in_class
#print axioms penalty_at
#print axioms chosen_shift
#print axioms chosen_marked

end LeanProofs.IPRA.AnalyticNumberTheory.EvenPowerSupport
