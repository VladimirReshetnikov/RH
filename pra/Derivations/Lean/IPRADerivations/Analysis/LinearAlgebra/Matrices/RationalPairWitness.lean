import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairAllowance
import IPRADerivations.Combinatorics.WeightedTests.SpreadComputedRates

/-! # Certify an individual pairing with a computed weight

Only a positive contribution needs an input. That input records the
output, the piece, and both matrix indices. The same input specifies
the gains and the bounds on the two squared norms. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8700

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
  (Rates)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Rates (data subst_data subst_multiplier)
open RationalMetricTraceInequalities (hsInner hsNormSq subst_hsInner subst_hsNormSq)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open GaussianRationalSyntheticBounds (natCode natCode_order natCode_nonnegative subst_natCode)
open RationalClearedSums (splitMass subst_splitMass zero_weight_le)
open RationalArithmetic (multiply multiply_monotone subst_multiply)
open RationalArgmin (rationalLE subst_rationalLE transitive rationalLE_congr)
open RationalDivision (multiply_zero_right)

structure PairData where
  rates : Rates
  label : PTm 2
  out : PTm 2
  piece : PTm 2
  left : PTm 2
  right : PTm 2
  firstGauge : PTm 2
  secondGauge : PTm 2

namespace PairData

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p : PairData} {H A B s P Q t g J x i j k m w : PTm n}

def sizeTest (H A s P G v t u : PTm n) :=
  le one (v * P * G) ⋏
    rationalLE (multiply (natCode (v * P * G)) (hsNormSq H H A s s)) (natCode (t * u))

def matchesPair (p : PairData) (H A B s P t J x i j k m w : PTm n) :=
  let d := inst2 p.rates.d w x
  let e := inst2 p.rates.e w x
  let R := inst2 p.rates.R w x
  let u := inst2 p.rates.u w x
  let v := inst2 p.rates.v w x
  let G := inst2 p.firstGauge w x
  let F := inst2 p.secondGauge w x
  lt w J ⋏ inst2 p.out w x ≐ i ⋏ inst2 p.piece w x ≐ j ⋏
  inst2 p.left w x ≐ k ⋏ inst2 p.right w x ≐ m ⋏
  le (d * e * (d * e)) (R * R * (G * F)) ⋏ sizeTest H A s P G v t u ⋏ sizeTest H B s P F v t u

def witness (p : PairData) (H A B s P t J x i j k m : PTm n) :=
  rationalLE (hsInner H H A B s s) (natCode zero) ⋎
  Fm.ex (p.matchesPair (Syn.shift H) (Syn.shift A) (Syn.shift B) (Syn.shift s)
    (Syn.shift P) (Syn.shift t) (Syn.shift J) (Syn.shift x)
    (Syn.shift i) (Syn.shift j) (Syn.shift k) (Syn.shift m) (var 0))

def charge (p : PairData) (H A B s P Q t g J x i j k m : PTm n) :=
  rationalLE (multiply (natCode (g * (p.rates.multiplier J P x * Q))) (hsInner H H A B s s))
    (natCode (splitMass p.left p.right (available p.out p.piece p.rates.weights) J k m x x
      (address i j x x (data J P Q t x))))

ipra_subst sizeTest
ipra_subst matchesPair
ipra_subst witness [Syn.shift_subst,Syn.subst_shift]
ipra_subst charge

theorem of_match (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (Q : PTm n) (mask : Γ ⊢[PRAAx] le g one)
    (h : Γ ⊢[PRAAx] p.matchesPair H A B s P t J x i j k m w) :
    Γ ⊢[PRAAx] p.charge H A B s P Q t g J x i j k m := by
  unfold matchesPair at h
  ipra_rcases h as ⟨hw,ho,hj,hk,hm,gain,ha,hb⟩
  have clear := p.rates.clear P x hw
  exact assigned_member hw ho hj hk hm (p.rates.weights_at _ _ _ _ _ _)
    (inner_allowance hs hp hs hp Q mask clear gain ha.andE₁ hb.andE₁ ha.andE₂ hb.andE₂)

theorem of_witness (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (Q : PTm n) (mask : Γ ⊢[PRAAx] le g one)
    (h : Γ ⊢[PRAAx] p.witness H A B s P t J x i j k m) :
    Γ ⊢[PRAAx] p.charge H A B s P Q t g J x i j k m := by
  unfold witness at h
  ipra_rcases h as small | ⟨hit⟩ with [hs,hp,mask] using [subst_charge,subst_symmetric,subst_positivePivots]
  · unfold charge
    refine transitive (multiply_monotone _ _ _ (natCode_nonnegative _) small) ?_
    exact rationalLE_congr (multiply_zero_right _).eqSymm (.eqRefl _) (natCode_order _ _ (zero_le _))
  exact of_match hs hp _ mask hit

theorem masked_out (p : PairData) (H A B s P Q t J x i j k m : PTm n)
    (off : Γ ⊢[PRAAx] g ≐ zero) :
    Γ ⊢[PRAAx] p.charge H A B s P Q t g J x i j k m := by
  unfold charge
  have e := (congrMul off (.eqRefl (p.rates.multiplier J P x * Q))).eqTrans (zero_mul _)
  ipra_rw [e] using [subst_rationalLE,subst_multiply,subst_natCode]
  exact zero_weight_le _ _

#print axioms of_witness
#print axioms masked_out

end PairData
end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
