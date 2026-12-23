import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MarkedOrbitChoice
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ClassOneMarks
import IPRADerivations.Foundations.FiberMembers

/-! # Which marked orbits carry a positive multiplicity?

A site contributes exactly when it is marked and has class one. Its
contribution goes to the chosen representative. Thus the occupied
addresses are precisely the eligible fixed points of the choice. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.EvenPowerSupport

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.NaturalHistogram (fiber subst_fiber member_spec member_le contributor)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open ClassOneMarks (markedBody marked_at)
open ModularArithmetic (negativePower subst_negativePower)
open OppositeOrder (opposite opposite_unit)
open ReducedResidues (label subst_label dyadicMarks subst_dyadicMarks dyadic_mark_bit unit_action_one subst_unitAction)
open ReducedResidues.UnitOrbit (address address_at parameters subst_parameters site idempotent)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q D s t : PTm n}

def inputs (p q D : PTm n) := parameters D (negativePower p D one) (pairT p (pairT q D))
def weights (p q D : PTm n) := pairT q (pairT D (dyadicMarks p D))
ipra_subst inputs [subst_parameters,subst_negativePower]
ipra_subst weights [subst_dyadicMarks]

def multiplicity (p q D t : PTm n) :=
  fiber markedBody (address penalty) (phi D) (weights p q D) (inputs p q D) t
ipra_subst multiplicity [subst_fiber,phi,subst_ap2,subst_weights,subst_inputs]

def eligible (p q D t : PTm n) :=
  entry (dyadicMarks p D) t ≐ one ⋏ rem (label D t) q ≐ rem one q
ipra_subst eligible [subst_dyadicMarks,subst_entry,subst_label,rem,subst_ap2]

private theorem term_one (valid : Γ ⊢[PRAAx] eligible p q D t) :
    Γ ⊢[PRAAx] inst2 markedBody t (weights p q D) ≐ one := by
  have nz : Γ ⊢[PRAAx] neg (entry (dyadicMarks p D) t ≐ zero) :=
    .impI (Foundations.BoundedReflection.one_ne_zero _ (valid.andE₁.wk.eqSymm.eqTrans Prf.hyp0))
  exact (marked_at _ _ _ _).eqTrans
    ((congrMul (eqb_of_eq valid.andE₂) (Common.eqb_compl_one_of_ne nz)).eqTrans (one_mul _))

private theorem term_active (hs : Γ ⊢[PRAAx] lt s (phi D))
    (nz : Γ ⊢[PRAAx] neg (inst2 markedBody s (weights p q D) ≐ zero)) :
    Γ ⊢[PRAAx] eligible p q D s := by
  have read := marked_at (Γ := Γ) q D (dyadicMarks p D) s
  refine .andI (.orE (dyadic_mark_bit p D s hs) ?_ Prf.hyp0) (Common.eq_of_eqb_ne ?_)
  · exact .botE _ (nz.wk.impE (read.wk.eqTrans (mul_eq_zero_of_right (Common.eqb_compl_zero_of_eq Prf.hyp0))))
  · exact .impI (nz.wk.impE (read.wk.eqTrans (mul_eq_zero_of_left Prf.hyp0)))

theorem positive_at (ht : Γ ⊢[PRAAx] lt t (phi D)) (valid : Γ ⊢[PRAAx] eligible p q D t)
    (fixed : Γ ⊢[PRAAx] chosen p q D t ≐ t) :
    Γ ⊢[PRAAx] le one (multiplicity p q D t) :=
  le_congr (term_one valid) (.eqRefl _) (member_le markedBody (address penalty) ht
    ((address_at _ _ _ _ _).eqTrans fixed))

theorem occupied (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (nz : Γ ⊢[PRAAx] neg (multiplicity p q D t ≐ zero)) :
    Γ ⊢[PRAAx] lt t (phi D) ⋏ eligible p q D t ⋏ chosen p q D t ≐ t := by
  let g := address penalty
  let s := contributor markedBody g (phi D) (weights p q D) (inputs p q D) t
  let a := negativePower p D one
  let X := pairT p (pairT q D)
  have w := member_spec markedBody g nz
  have ok := term_active w.andE₁ w.andE₂.andE₂
  have atZero : Γ ⊢[PRAAx] site D a s zero ≐ s := by
    unfold site
    ipra_rw [pw_zero,unit_action_one hD w.andE₁] using [subst_entry,subst_unitAction]
  have read : Γ ⊢[PRAAx] chosen p q D s ≐ t :=
    (address_at penalty D a X s).eqSymm.eqTrans w.andE₂.andE₁
  have full := choose_in_class (q := q) zero hD cop w.andE₁
    ((entry_congr (.eqRefl _) atZero).eqTrans ok.andE₁) (by
      ipra_rw [atZero] using [subst_label,rem,subst_ap2]
      exact ok.andE₂)
  have fixed := idempotent penalty X hD (opposite_unit cop (opposite p D hD)) w.andE₁
  refine .andI (lt_congr read (.eqRefl _) full.andE₁) (.andI ?_ ?_)
  · ipra_rw [read.eqSymm] using [subst_eligible]
    exact full.andE₂
  · ipra_rw [read.eqSymm] using [subst_chosen]
    exact fixed

#print axioms positive_at
#print axioms occupied

end LeanProofs.IPRA.AnalyticNumberTheory.EvenPowerSupport
