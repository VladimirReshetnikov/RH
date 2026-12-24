import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PeriodicTranslation

/-! # Reading a signed congruence through an additive label

The positive and negative parts stay in the domain of the label map.
Their absolute difference has the label of zero if the period divides it. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.Foundations.SumLabelFold
open LeanProofs.IPRA.IntOrder (zabs)
open LeanProofs.IPRA.DiophantineNumberTheory.ThueGrid (ad_cases)

variable {n : ℕ} {Γ : List (Fm PTm n)} (V : PTm 2) (op : PTm 3)
variable {m w : PTm n}

theorem periodic_signed_zero (z : ZT n)
    (law : Γ ⊢[PRAAx] preservesAdd V op w)
    (period : Γ ⊢[PRAAx] inst2 V m w ≐ inst2 V zero w)
    (h : Γ ⊢[PRAAx] dvd m (zabs z)) :
    Γ ⊢[PRAAx] inst2 V z.pos w ≐ inst2 V z.neg w := by
  have hit := (map_rem V op w (zabs z) law period).eqTrans (congrInst2 V h (.eqRefl w))
  have shift (a : PTm n) : Γ ⊢[PRAAx] inst2 V (a + zabs z) w ≐ inst2 V a w :=
    (map_add_left V op w a law hit).eqTrans (congrInst2 V (add_zero a) (.eqRefl w))
  ipra_cases (ad_cases z.pos z.neg) as [a,b] with [hp := shift z.pos, hn := shift z.neg]
  · exact ((congrInst2 V a (.eqRefl w)).eqTrans hp).eqSymm
  · exact (congrInst2 V b (.eqRefl w)).eqTrans hn

theorem periodic_signed_residue (z : ZT n) (x : PTm n)
    (law : Γ ⊢[PRAAx] preservesAdd V op w)
    (period : Γ ⊢[PRAAx] inst2 V m w ≐ inst2 V zero w)
    (h : Γ ⊢[PRAAx] dvd m (zabs (z - ZT.ofNat x))) :
    Γ ⊢[PRAAx] inst2 V z.pos w ≐ inst2 V (z.neg + x) w :=
  (congrInst2 V (add_zero z.pos).eqSymm (.eqRefl w)).eqTrans
    (periodic_signed_zero V op (z - ZT.ofNat x) law period h)

#print axioms periodic_signed_zero
#print axioms periodic_signed_residue

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
