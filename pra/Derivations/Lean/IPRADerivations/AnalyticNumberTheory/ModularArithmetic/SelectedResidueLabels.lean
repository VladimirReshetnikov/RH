import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PeriodicSignedLabels
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.SignedLabelProduct

/-! # Selecting a residue label with a binary weight

An omitted coefficient contributes the identity label. A selected
coefficient can be replaced by any congruent natural representative
with the specified label. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.Foundations.SumLabelFold (preservesAdd)
open LeanProofs.IPRA.IntOrder (zabs subst_zabs zabs_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} (L : PTm 2) (op : PTm 3)
variable {m w b r g : PTm n} {x z : ZT n}

def selected (m w b : PTm n) (x : ZT n) (r g : PTm n) :=
  ((b ≐ zero) ⟶ (r ≐ zero) ⋏ (g ≐ inst2 L zero w)) ⋏
  ((b ≐ one) ⟶ dvd m (zabs (x - ZT.ofNat r)) ⋏ (inst2 L r w ≐ g))
ipra_subst selected [dvd,rem,subst_ap2,subst_zabs,ZT.subst_sub,ZT.subst_ofNat,subst_inst2]

private theorem omitted (h : Γ ⊢[PRAAx] ZT.eq z (ZT.ofNat zero))
    (zeroRow : Γ ⊢[PRAAx] (r ≐ zero) ⋏ (g ≐ inst2 L zero w)) :
    Γ ⊢[PRAAx] reads L w z r g := by
  have eq : Γ ⊢[PRAAx] z.pos ≐ z.neg + r := by
    change Γ ⊢[PRAAx] z.pos + zero ≐ zero + z.neg at h
    ipra_lc natEq h - natEq zeroRow.andE₁
  exact .andI (congrInst2 L eq (.eqRefl w))
    ((congrInst2 L zeroRow.andE₁ (.eqRefl w)).eqTrans zeroRow.andE₂.eqSymm)

theorem read_selected (law : Γ ⊢[PRAAx] preservesAdd L op w)
    (period : Γ ⊢[PRAAx] inst2 L m w ≐ inst2 L zero w)
    (bit : Γ ⊢[PRAAx] (b ≐ zero) ⋎ (b ≐ one))
    (value : Γ ⊢[PRAAx] ZT.eq z (ZT.ofNat b * x))
    (data : Γ ⊢[PRAAx] selected L m w b x r g) :
    Γ ⊢[PRAAx] reads L w z r g := by
  ipra_cases bit as [off,on] with [law,period,value,data]
  · refine omitted L ?_ (data.andE₁.impE off)
    ipra_lc ZT.toZ_eq value + ZT.toZ _ x * natEq off
  · have active := data.andE₂.impE on
    refine .andI (periodic_signed_residue L op z r law period ?_) active.andE₂
    refine dvd_congr (zabs_congr ?_) active.andE₁
    ipra_lc -ZT.toZ_eq value - ZT.toZ _ x * natEq on

#print axioms subst_selected
#print axioms read_selected

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
