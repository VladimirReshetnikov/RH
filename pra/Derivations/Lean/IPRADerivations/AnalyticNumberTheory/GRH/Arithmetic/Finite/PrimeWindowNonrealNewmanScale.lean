import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowNonrealNewmanGuard
import IPRADerivations.Core.OrderTactics

/-! Pay the explicit nonreal Newman threshold from a modulus bounded
by a fixed power of the original shrinking-disk parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowNonrealNewmanScale

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open NonrealEulerCenterPayment (requiredDenominator)
open PrimeWindowNearOneDerivativeBound (derivativeCap inverseRadius)
open PrimeWindowNearOneRawBound (growthRadius growthCap)
open PrimeWindowNearOneTaylorBound (valueCap)
open PrimeWindowNonrealNewmanGuard (comparisonCap squareCap threshold)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The explicit threshold is bounded by the twenty-first power of
a common logarithmic majorant, leaving room in the original exponent 25. -/
theorem threshold_power_bound (q A : PTm n)
    (hA : Γ ⊢[PRAAx] le (num 512) A)
    (hG : Γ ⊢[PRAAx] le (growthRadius q one) A) :
    Γ ⊢[PRAAx] le (threshold q) (pw A (num 21)) := by
  let R := inverseRadius q
  let H := derivativeCap q
  let L := comparisonCap q
  let B := squareCap q
  let P (k : ℕ) : PTm n := pw A (num k)
  have h12 : Γ ⊢[PRAAx] le (num 12) A := by ipra_le! with [hA]
  have h2 : Γ ⊢[PRAAx] le two A := by ipra_le! with [hA]
  have h1 : Γ ⊢[PRAAx] le one A := by ipra_le! with [hA]
  have sq : Γ ⊢[PRAAx] P 2 ≐ A*A := Common.pw_two A
  have cube : Γ ⊢[PRAAx] P 3 ≐ P 2*A := pw_succ A (num 2)
  have fourth : Γ ⊢[PRAAx] P 4 ≐ A*P 3 := (pw_succ A (num 3)).eqTrans (mul_comm _ _)
  have vBound : Γ ⊢[PRAAx] le (valueCap q one) (num 8*A) := by
    ipra_le! with [hG, hA] using [valueCap, growthCap]
  have rBound : Γ ⊢[PRAAx] le R (two*A) := mul_le_mul_left two hG
  have hBound : Γ ⊢[PRAAx] le H (num 16*P 2) :=
    le_congr (.eqRefl _) (by ipra_lc -16*natEq sq) (Common.mul_le_mul rBound vBound)
  have hSqOne : Γ ⊢[PRAAx] le one (P 2) := pw_one_le h1 _
  have small : Γ ⊢[PRAAx] le L (num 257*P 2) := by ipra_le! with [hBound, hSqOne] using [L, comparisonCap, H]
  have lBound : Γ ⊢[PRAAx] le L (P 3) :=
    le_trans small (le_congr (mul_comm _ _) cube.eqSymm (mul_le_mul_left (P 2) (by ipra_le! with [hA])))
  have bBound : Γ ⊢[PRAAx] le B (P 2) := by ipra_le! with [vBound, hA, sq] using [B, squareCap]
  have lFour : Γ ⊢[PRAAx] le (num 12*L) (P 4) :=
    le_congr (.eqRefl _) fourth.eqSymm (Common.mul_le_mul h12 lBound)
  have bThree : Γ ⊢[PRAAx] le (B*two) (P 3) :=
    le_congr (.eqRefl _) cube.eqSymm (Common.mul_le_mul bBound h2)
  have fourthFourth : Γ ⊢[PRAAx] pw (P 4) (num 4) ≐ P 16 :=
    (pw_pow A (num 4) (num 4)).eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl _))
  have e : Γ ⊢[PRAAx] A*P 16*P 3 ≐ P 20 := by
    have e1 : Γ ⊢[PRAAx] A*P 16 ≐ P 17 :=
      (mul_comm _ _).eqTrans (pw_succ A (num 16)).eqSymm
    have e2 : Γ ⊢[PRAAx] P 17*P 3 ≐ P 20 :=
      (pw_add A (num 17) (num 3)).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl _))
    exact (congrMul e1 (.eqRefl _)).eqTrans e2
  have euler : Γ ⊢[PRAAx] le (requiredDenominator (num 12*L) (B*two)) (P 20) :=
    le_congr (.eqRefl _) e (Common.mul_le_mul (Common.mul_le_mul (by ipra_le! with [hA])
      (le_congr (.eqRefl _) fourthFourth (pw_le_pw (num 4) lFour))) bThree)
  have radial : Γ ⊢[PRAAx] le (num 4*R) (P 2) := by ipra_le! with [rBound, hA, sq] using [R]
  have radial20 : Γ ⊢[PRAAx] le (num 4*R) (P 20) := le_trans radial (pw_le_pw_exp h1 (by ipra_le!))
  have h20 : Γ ⊢[PRAAx] le one (P 20) := pw_one_le h1 _
  have finalStep : Γ ⊢[PRAAx] le (num 3*P 20) (P 21) := le_congr (.eqRefl _)
    ((mul_comm _ _).eqTrans (pw_succ A (num 20)).eqSymm) (mul_le_mul_right (P 20) (by ipra_le! with [hA]))
  exact le_trans (Common.succ_le_succ (add_le_add₂ euler radial20)) (le_trans (by ipra_le! with [h20]) finalStep)

private theorem bit_length_of_dyadic (q k : PTm n) (h : Γ ⊢[PRAAx] le q (pw two k)) :
    Γ ⊢[PRAAx] le (binaryLength q) k :=
  .orE (lt_or_le k (binaryLength q))
    (.botE _ ((binary_length_minimal q k Prf.hyp0).impE h.wk)) Prf.hyp0

/-- Polynomial-size levels have logarithmic bit length in the
original parameter, uniformly in the modulus. -/
theorem level_bit_length (q X A : PTm n) (h : Γ ⊢[PRAAx] le q (pw X A)) :
    Γ ⊢[PRAAx] le (binaryLength q) (A*binaryLength X) := by
  have big := pw_le_pw A (binary_length_correct (Γ := Γ) X).andE₁
  have packing := (pw_pow (Γ := Γ) two (binaryLength X) A).eqTrans (congrAp2 powF (mul_comm _ _) (.eqRefl _))
  exact bit_length_of_dyadic q _ (le_trans h (le_congr (.eqRefl _) packing big))

private def scaleBase (A : PTm n) := num 512+num 5*A

/-- A sufficient lower bound on the binary logarithm of the original
parameter for all levels that are at most its A-th power. -/
def exponentFloor (A : PTm n) := num 64*(num 128*scaleBase A)

/-- The original cofinal small-disk parameter pays the nonreal chart
uniformly in every polynomial-size modulus. -/
theorem threshold_cofinal (q X A : PTm n)
    (hq : Γ ⊢[PRAAx] le q (pw X A))
    (hX : Γ ⊢[PRAAx] le (exponentFloor A) (pred (binaryLength X))) :
    Γ ⊢[PRAAx] le (threshold q) X := by
  let b := binaryLength X
  let v := pred b
  let C := scaleBase A
  let j := quo v (num 64)
  let S := C*b
  have p64 : Γ ⊢[PRAAx] (num 64 : PTm n) ≐ succ (num 63) := .eqRefl _
  have a : Γ ⊢[PRAAx] le (num 128*C) j := Division.le_quo_of_mul_le p64 hX
  have cPos : Γ ⊢[PRAAx] le one C := by ipra_pos using [C, scaleBase]
  have jPos : Γ ⊢[PRAAx] le one j := by ipra_le! with [a, cPos] using [C]
  have vBelow : Γ ⊢[PRAAx] le v b := by
    have e : Γ ⊢[PRAAx] monus b one ≐ pred b :=
      (monus_succ b zero).eqTrans (congrPred (monus_zero b))
    exact le_congr e (.eqRefl _) (Common.monus_le_self b one)
  have bPos : Γ ⊢[PRAAx] le one b :=
    le_trans (le_trans jPos (Division.quo_le_self p64)) vBelow
  have sb : Γ ⊢[PRAAx] b ≐ succ v := Common.pos_of_one_le bPos
  have sizeS : Γ ⊢[PRAAx] le (num 512) S := by ipra_le! with [bPos] using [S, C, scaleBase]
  have G2 : Γ ⊢[PRAAx] le (growthRadius q one) S := by
    ipra_le! with [Common.succ_le_succ (PrimeWindowNearOneHeadScale.unit_height_log_budget q),
      level_bit_length q X A hq, bPos] using [growthRadius, S, C, scaleBase, b]
  have jb : Γ ⊢[PRAAx] le b (num 64*succ j) :=
    le_congr sb.eqSymm (.eqRefl _) (Division.lt_mul_succ_quo p64)
  have fit : Γ ⊢[PRAAx] le S (j*j) := by ipra_le! with [jb, jPos, a] using [S, C, b]
  have pow42 : Γ ⊢[PRAAx] pw (j*j) (num 21) ≐ pw j (num 42) :=
    ((congrAp2 powF (.eqRefl _) (Common.pw_two j).eqSymm).eqTrans (pw_pow j two (num 21))).eqTrans
      (congrAp2 powF (by ipra_ring) (.eqRefl _))
  have H1 := le_trans (threshold_power_bound q S sizeS G2)
    (le_congr (.eqRefl _) pow42 (pw_le_pw (num 21) fit))
  have hj : Γ ⊢[PRAAx] le j (pw two j) :=
    le_trans (le_succ_self j) (RationalClosure.succ_le_two_pow j)
  have H2 := le_trans (pw_le_pw_exp jPos (by ipra_le! : Γ ⊢[PRAAx] le (num 42 : PTm n) (num 64)))
    (le_congr (.eqRefl _) (pw_pow two j (num 64)) (pw_le_pw (num 64) hj))
  have exponent : Γ ⊢[PRAAx] le (j*num 64) v := Division.quo_mul_le p64
  have lower : Γ ⊢[PRAAx] le (pw two v) X := by
    refine .orE (lt_or_le X (pw two v)) ?_ Prf.hyp0
    exact .botE _ ((binary_length_minimal X v (Common.pred_lt sb).wk).impE (le_of_lt Prf.hyp0))
  exact le_trans H1 (le_trans H2 (le_trans (pw_le_pw_exp Common.one_le_two exponent) lower))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowNonrealNewmanScale
