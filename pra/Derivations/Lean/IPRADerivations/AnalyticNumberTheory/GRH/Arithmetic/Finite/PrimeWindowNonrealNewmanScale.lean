import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowNonrealNewmanGuard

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
  let g := growthRadius q one
  let R := inverseRadius q
  let H := derivativeCap q
  let L := comparisonCap q
  let B := squareCap q
  let P (k : ℕ) : PTm n := pw A (num k)
  have h12 : Γ ⊢[PRAAx] le (num 12) A := le_trans (by ipra_le 500) hA
  have h9 : Γ ⊢[PRAAx] le (num 9) A := le_trans (by ipra_le 3) h12
  have h3 : Γ ⊢[PRAAx] le (num 3) A := le_trans (by ipra_le 6) h9
  have h2 : Γ ⊢[PRAAx] le two A := le_trans (by ipra_le 1) h3
  have h1 : Γ ⊢[PRAAx] le one A := le_trans Common.one_le_two h2
  have sq : Γ ⊢[PRAAx] P 2 ≐ A*A := Common.pw_two A
  have cube : Γ ⊢[PRAAx] P 3 ≐ P 2*A := pw_succ A (num 2)
  have fourth : Γ ⊢[PRAAx] P 4 ≐ A*P 3 := (pw_succ A (num 3)).eqTrans (mul_comm _ _)
  have vBound : Γ ⊢[PRAAx] le (valueCap q one) (num 8*A) := by
    dsimp only [valueCap,growthCap]
    ipra_le 7*sl hG + sl h12
  have rBound : Γ ⊢[PRAAx] le R (two*A) := mul_le_mul_left two hG
  have hBound : Γ ⊢[PRAAx] le H (num 16*P 2) :=
    le_congr (.eqRefl _) (by ipra_lc -16*natEq sq) (Common.mul_le_mul rBound vBound)
  have hSqOne : Γ ⊢[PRAAx] le one (P 2) := pw_one_le h1 _
  have small : Γ ⊢[PRAAx] le L (num 257*P 2) := by
    dsimp only [L,comparisonCap,H]
    ipra_le 16*sl hBound + sl hSqOne
  have large : Γ ⊢[PRAAx] le (num 257) A := le_trans (by ipra_le 255) hA
  have lBound : Γ ⊢[PRAAx] le L (P 3) :=
    le_trans small (le_congr (mul_comm _ _) cube.eqSymm (mul_le_mul_left (P 2) large))
  have bBound : Γ ⊢[PRAAx] le B (P 2) := by
    have line : Γ ⊢[PRAAx] le B (num 9*A) := by
      dsimp only [B,squareCap]
      ipra_le sl vBound + sl h1
    exact le_trans line (le_congr (.eqRefl _) sq.eqSymm (mul_le_mul_right A h9))
  have lFour : Γ ⊢[PRAAx] le (num 12*L) (P 4) :=
    le_congr (.eqRefl _) fourth.eqSymm (Common.mul_le_mul h12 lBound)
  have bThree : Γ ⊢[PRAAx] le (B*two) (P 3) :=
    le_congr (.eqRefl _) cube.eqSymm (Common.mul_le_mul bBound h2)
  have fourthFourth : Γ ⊢[PRAAx] pw (P 4) (num 4) ≐ P 16 :=
    (pw_pow A (num 4) (num 4)).eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl _))
  have h128 : Γ ⊢[PRAAx] le (num 128) A := le_trans (by ipra_le 384) hA
  have e : Γ ⊢[PRAAx] A*P 16*P 3 ≐ P 20 := by
    have e1 : Γ ⊢[PRAAx] A*P 16 ≐ P 17 :=
      (mul_comm _ _).eqTrans (pw_succ A (num 16)).eqSymm
    have e2 : Γ ⊢[PRAAx] P 17*P 3 ≐ P 20 :=
      (pw_add A (num 17) (num 3)).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl _))
    exact (congrMul e1 (.eqRefl _)).eqTrans e2
  have euler : Γ ⊢[PRAAx] le (requiredDenominator (num 12*L) (B*two)) (P 20) :=
    le_congr (.eqRefl _) e (Common.mul_le_mul (Common.mul_le_mul h128
      (le_congr (.eqRefl _) fourthFourth (pw_le_pw (num 4) lFour))) bThree)
  have radial : Γ ⊢[PRAAx] le (num 4*R) (P 2) := by
    dsimp only [R]
    ipra_le 4*sl rBound + Groth.ι (IPRA.Q.mk Γ A)*sl (le_trans (by ipra_le 1 : Γ ⊢[PRAAx] le (num 8) (num 9)) h9)
      with natEq sq
  have radial20 := le_trans radial (pw_le_pw_exp h1 (show Γ ⊢[PRAAx] le (num 2) (num 20) by ipra_le 18))
  have h20 : Γ ⊢[PRAAx] le one (P 20) := pw_one_le h1 _
  have s : Γ ⊢[PRAAx] le (succ (P 20+P 20)) (num 3*P 20) := by ipra_le sl h20
  have finalStep : Γ ⊢[PRAAx] le (num 3*P 20) (P 21) :=
    le_congr (.eqRefl _) ((mul_comm _ _).eqTrans (pw_succ A (num 20)).eqSymm) (mul_le_mul_right (P 20) h3)
  exact le_trans (Common.succ_le_succ (add_le_add₂ euler radial20)) (le_trans s finalStep)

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
  have cLower : Γ ⊢[PRAAx] le (num 512) C := le_add_right _ _
  have cPos : Γ ⊢[PRAAx] le one C :=
    le_trans (Common.one_le_succ (num 511)) cLower
  have jPos : Γ ⊢[PRAAx] le one j :=
    le_trans (GaussianRationalHorner.positive_product _ _ (Common.one_le_succ _) cPos) a
  have vBelow : Γ ⊢[PRAAx] le v b := by
    have e : Γ ⊢[PRAAx] monus b one ≐ pred b :=
      (monus_succ b zero).eqTrans (congrPred (monus_zero b))
    exact le_congr e (.eqRefl _) (Common.monus_le_self b one)
  have bPos : Γ ⊢[PRAAx] le one b :=
    le_trans (le_trans jPos (Division.quo_le_self p64)) vBelow
  have sb : Γ ⊢[PRAAx] b ≐ succ v := Common.pos_of_one_le bPos
  have sizeS : Γ ⊢[PRAAx] le (num 512) S :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (Common.mul_le_mul cLower bPos)
  have G0 : Γ ⊢[PRAAx] le (growthRadius q one) (num 55+num 5*binaryLength q) :=
    le_congr (.eqRefl _) (by ipra_ring)
      (Common.succ_le_succ (PrimeWindowNearOneHeadScale.unit_height_log_budget q))
  have G1 : Γ ⊢[PRAAx] le (growthRadius q one) (num 55+num 5*(A*b)) :=
    le_trans G0 (add_le_add_left (num 55) (mul_le_mul_left (num 5) (level_bit_length q X A hq)))
  have G2 : Γ ⊢[PRAAx] le (growthRadius q one) S := le_trans G1 (by
    dsimp only [S,C,scaleBase]
    ipra_le 512*sl bPos + 457)
  have jb : Γ ⊢[PRAAx] le b (num 64*succ j) :=
    le_congr sb.eqSymm (.eqRefl _) (Division.lt_mul_succ_quo p64)
  have jb' : Γ ⊢[PRAAx] le b (num 128*j) :=
    le_trans jb (by ipra_le 64*sl jPos)
  have fit : Γ ⊢[PRAAx] le S (j*j) :=
    le_trans (mul_le_mul_left C jb') (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right j a))
  have pow42 : Γ ⊢[PRAAx] pw (j*j) (num 21) ≐ pw j (num 42) :=
    ((congrAp2 powF (.eqRefl _) (Common.pw_two j).eqSymm).eqTrans (pw_pow j two (num 21))).eqTrans
      (congrAp2 powF (by ipra_ring) (.eqRefl _))
  have H1 := le_trans (threshold_power_bound q S sizeS G2)
    (le_congr (.eqRefl _) pow42 (pw_le_pw (num 21) fit))
  have h42 : Γ ⊢[PRAAx] le (num 42 : PTm n) (num 64) := by ipra_le 22
  have hj : Γ ⊢[PRAAx] le j (pw two j) :=
    le_trans (le_succ_self j) (RationalClosure.succ_le_two_pow j)
  have H2 := le_trans (pw_le_pw_exp jPos h42)
    (le_congr (.eqRefl _) (pw_pow two j (num 64)) (pw_le_pw (num 64) hj))
  have exponent : Γ ⊢[PRAAx] le (j*num 64) v := Division.quo_mul_le p64
  have lower : Γ ⊢[PRAAx] le (pw two v) X := by
    refine .orE (lt_or_le X (pw two v)) ?_ Prf.hyp0
    exact .botE _ ((binary_length_minimal X v (Common.pred_lt sb).wk).impE (le_of_lt Prf.hyp0))
  exact le_trans H1 (le_trans H2 (le_trans (pw_le_pw_exp Common.one_le_two exponent) lower))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowNonrealNewmanScale
