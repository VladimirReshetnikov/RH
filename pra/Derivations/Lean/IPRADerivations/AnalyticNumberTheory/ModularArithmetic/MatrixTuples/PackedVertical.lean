import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedColumnRead
import IPRADerivations.Foundations.WordZipInverse

/-! # Vertical concatenation of two residue matrices

The top m rows of each column occupy the low m digits. The
remaining t rows occupy the high t digits. Either part can be empty. -/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (coef_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m t N d i j A F V : PTm n}

def vertical (p m t d F V : PTm n) := WordZip.join (pw p t) (pw p m) d V F

def upperPart (p m t d A : PTm n) := WordZip.low (pw p t) (pw p m) d A

def lowerPart (p m t d A : PTm n) := WordZip.high (pw p t) (pw p m) d A

ipra_subst vertical [WordZip.subst_join]
ipra_subst upperPart [WordZip.subst_low]
ipra_subst lowerPart [WordZip.subst_high]

theorem vertical_radix (p : PTm n) (hn : Γ ⊢[PRAAx] N ≐ m+t) :
    Γ ⊢[PRAAx] pw p N ≐ pw p t * pw p m :=
  (congrAp2 powF hn (.eqRefl _)).eqTrans ((pw_add _ _ _).eqTrans (IPRA.mul_comm _ _))

theorem vertical_lt (d F V : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ m+t) :
    Γ ⊢[PRAAx] lt (vertical p m t d F V) (size p N d) :=
  lt_congr (.eqRefl _) (congrAp2 powF (.eqRefl _) (vertical_radix p hn).eqSymm)
    (WordZip.join_lt _ _ _ (pw_one_le hp _) (pw_one_le hp _))

theorem upperPart_lt (m t d A : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (upperPart p m t d A) (size p m d) :=
  WordZip.low_lt _ _ _ (pw_one_le hp _)

theorem lowerPart_lt (m t d A : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (lowerPart p m t d A) (size p t d) :=
  WordZip.high_lt _ _ _ (pw_one_le hp _)

theorem upper_vertical (t V : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hf : Γ ⊢[PRAAx] lt F (size p m d)) :
    Γ ⊢[PRAAx] upperPart p m t d (vertical p m t d F V) ≐ F :=
  WordZip.low_join _ (pw_one_le hp _) (pw_one_le hp _) hf

theorem lower_vertical (m F : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hv : Γ ⊢[PRAAx] lt V (size p t d)) :
    Γ ⊢[PRAAx] lowerPart p m t d (vertical p m t d F V) ≐ V :=
  WordZip.high_join _ (pw_one_le hp _) (pw_one_le hp _) hv

theorem vertical_parts (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ m+t)
    (ha : Γ ⊢[PRAAx] lt A (size p N d)) :
    Γ ⊢[PRAAx] vertical p m t d (upperPart p m t d A) (lowerPart p m t d A) ≐ A :=
  WordZip.join_high_low (pw_one_le hp _) (pw_one_le hp _)
    (lt_congr (.eqRefl _) (congrAp2 powF (.eqRefl _) (vertical_radix p hn)) ha)

theorem vertical_column (F V : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hn : Γ ⊢[PRAAx] N ≐ m+t) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] column p N (vertical p m t d F V) j ≐ column p t V j * pw p m + column p m F j :=
  (coef_congr (vertical_radix _ hn) (.eqRefl _) (.eqRefl _)).eqTrans
    (WordZip.join_digit _ _ (pw_one_le hp _) (pw_one_le hp _) hj)

#print axioms vertical_parts
#print axioms vertical_column

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
