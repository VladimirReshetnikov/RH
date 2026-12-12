import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftResidual
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGramProducer
import IPRADerivations.Foundations.MixedRadixExpansion

/-! A rational bound for varying lift dimensions and gains.
The prefix products are literal natural products at the requested
depth. Each observed step pays a factor four for its residual. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftProduct

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MixedRadix (Pl prod_succ')
open GaussianRationalL1 (nonnegative_of_representation)
open RationalAlgebra (positive_product)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (multiply multiply_monotone multiply_guard)
open RationalConvexSecants (scale multiply_natural_representation)
open RationalFiniteSum (canonical_equal)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalNormalForm (normalize_well_formed)
open TerminalGramProducer (ratio)
open private product from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedTriangle

variable {n : ℕ} {Γ : List (Fm PTm n)}

def upper (a : PTm 2) (I k x : PTm n) := I*Pl (num 4*a) k x
def lower (d : PTm 2) (D k x : PTm n) := D*Pl d k x
def level (a d : PTm 2) (I D k x : PTm n) := ratio (upper a I k x) (lower d D k x)

def gain (a d : PTm 2) (k x : PTm n) := ratio (inst2 a k x) (inst2 d k x)

def predicted (a d : PTm 2) (I D k x : PTm n) :=
  multiply (gain a d k x) (level a d I D k x)

ipra_subst upper [Pl]
ipra_subst lower [Pl]
ipra_subst level [ratio]
ipra_subst gain [ratio]
ipra_subst predicted

theorem first (a d : PTm 2) (I D x : PTm n) :
    Γ ⊢[PRAAx] level a d I D zero x ≐ ratio I D := by
  have h : Γ ⊢[PRAAx] upper a I zero x ≐ I :=
    (congrMul (.eqRefl _) (prod_zero _ _)).eqTrans (Common.mul_one_right _)
  have e : Γ ⊢[PRAAx] lower d D zero x ≐ D :=
    (congrMul (.eqRefl _) (prod_zero _ _)).eqTrans (Common.mul_one_right _)
  unfold level
  ipra_rw [h,e] using [ratio]

theorem upper_step (a : PTm 2) (I k x : PTm n) :
    Γ ⊢[PRAAx] upper a I (succ k) x ≐ upper a I k x*(num 4*inst2 a k x) := by
  have e := prod_succ' (Γ := Γ) (num 4*a) k x
  simp [inst2] at e
  exact (congrMul (.eqRefl I) e).eqTrans (mul_assoc _ _ _).eqSymm

theorem lower_step (d : PTm 2) (D k x : PTm n) :
    Γ ⊢[PRAAx] lower d D (succ k) x ≐ lower d D k x*inst2 d k x :=
  (congrMul (.eqRefl D) (prod_succ' d k x)).eqTrans (mul_assoc _ _ _).eqSymm

theorem next (a d : PTm 2) (I D k x : PTm n)
    (hd : Γ ⊢[PRAAx] le one (inst2 d k x)) (h : Γ ⊢[PRAAx] le one (lower d D k x)) :
    Γ ⊢[PRAAx] level a d I D (succ k) x ≐ scale (num 4) (predicted a d I D k x) := by
  have firstStep := normalize_preserves_value (ZT.ofNat (inst2 a k x)) _ hd
  have prev := normalize_preserves_value (ZT.ofNat (upper a I k x)) _ h
  have p := multiply_natural_representation (num 4) _ _ _ (product firstStep prev)
  unfold level
  ipra_rw [upper_step a I k x,lower_step d D k x] using [ratio]
  have den := positive_product h hd
  refine canonical_equal _ _ _ _ _ _ (normalize_well_formed _ _ den) (multiply_guard _ _)
    (normalize_preserves_value (ZT.ofNat (upper a I k x*(num 4*inst2 a k x))) _ den)
    p den (positive_product hd h) ?_
  apply ZT.derive
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul]
  ring

theorem apply_gain (a d : PTm 2) (I D k x R : PTm n)
    (hd : Γ ⊢[PRAAx] le one (inst2 d k x))
    (h : Γ ⊢[PRAAx] rationalLE R (level a d I D k x)) :
    Γ ⊢[PRAAx] rationalLE (multiply (gain a d k x) R) (predicted a d I D k x) :=
  multiply_monotone _ _ _ (nonnegative_of_representation _ _ _ hd
    (normalize_preserves_value (ZT.ofNat (inst2 a k x)) _ hd)) h

#print axioms first
#print axioms next
#print axioms apply_gain

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftProduct
