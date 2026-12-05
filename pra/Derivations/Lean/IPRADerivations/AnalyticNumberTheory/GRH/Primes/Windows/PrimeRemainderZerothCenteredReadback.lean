import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothChargeBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothPrimeMass

/-! Put the original two cleared centered columns on their exact zeroth
geometric mass denominator, separating the prime, slope, and center terms. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothCenteredReadback

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CenteredGeometricPrimeMoment (Data negativeMoment positiveMoment)
open GaussianDominantPairAlgebra (radius_congr radius_multiply radiusPoint)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same radius_rescale)
open GaussianNameArithmetic (sum_difference)
open GaussianRationalHorner (positive_product qadd qmul)
open GaussianRationalMetric (qnegative qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr reverse_difference)
open GeometricMomentBoundary (pointwiseProduct)
open PrimeRemainderGeometricHinge (lastCutoff momentNumerator primeHinge primeRemainderHinge)
open PrimeRemainderZerothChargeBounds (constantMass linearMass)
open PrimeRemainderZerothGeometricCharges (constantNumerator linearNumerator massDenominator)
open PrimeRemainderZerothPrimeMass (hingeDenominator hinge_denominator_positive normalizedPrimeMass)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def terminalData (data : Data) := { data.arithmetic with cutoff := lastCutoff data.grid data.horizon }

def centeredDenominator (data : Data) (x : PTm n) : PTm n :=
  let q := scalarAt data.arithmetic.modulus x
  let K := scalarAt (lastCutoff data.grid data.horizon) x
  let F := fact (scalarAt data.arithmetic.horizon x)
  phi q*(fact K*F*hingeDenominator data.grid data.horizon x)

def centerSample (data : Data) (x : PTm n) : PTm n :=
  let F := fact (scalarAt data.arithmetic.horizon x)
  qsub (radiusPoint (scalarAt data.centerPos x) F) (radiusPoint (scalarAt data.centerNeg x) F)

def slopeSample (data : Data) (x : PTm n) : PTm n :=
  let q := scalarAt data.arithmetic.modulus x
  let F := fact (scalarAt data.arithmetic.horizon x)
  radiusPoint (scalarAt data.logSlope x) (phi q*F)

def normalizedCentered (data : Data) (x : PTm n) : PTm n :=
  let D := centeredDenominator data x
  qsub (radiusPoint (positiveMoment data x) D) (radiusPoint (negativeMoment data x) D)

/-- Read the exact original centered geometric value before dividing
by the real rate. The same center and harmonic data are retained. -/
theorem normalized_centered_readback (data : Data) (x : PTm n)
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x))
    (hOrder : Γ ⊢[PRAAx] scalarAt data.grid.order x ≐ zero) :
    Γ ⊢[PRAAx] normalizedCentered data x ≐
      qsub (qsub (normalizedPrimeMass data.grid data.horizon (terminalData data) x)
        (qmul (slopeSample data x) (linearMass data.grid data.horizon x)))
        (qmul (centerSample data x) (constantMass data.grid data.horizon x)) := by
  let grid := data.grid
  let horizon := data.horizon
  let S := scalarAt grid.denominator x
  let E := pw (scalarAt grid.scale x) (num 3)
  let H := scalarAt horizon x
  let U := pw (succ S) E
  let K := scalarAt (lastCutoff grid horizon) x
  let P := phi (scalarAt data.arithmetic.modulus x)
  let F := fact (scalarAt data.arithmetic.horizon x)
  let D := hingeDenominator grid horizon x
  let Q := centeredDenominator data x
  let J := massDenominator grid horizon x
  let C := constantNumerator grid horizon x
  let L := linearNumerator grid horizon x
  let M := momentNumerator (primeRemainderHinge grid horizon (terminalData data)) H (succ K) x
  let B := fact K*pw U H
  let B₀ := fact K*pw (scalarAt (primeHinge grid horizon zero).largeBase x) H
  let C₀ := ap2 (sumF (pw (var 0) (scalarAt grid.order (var 1))*
    (SignedGammaGeometricWeights.geometricGrid grid horizon).weight)) H x
  let L₀ := ap2 (sumF ((var 0)*(pw (var 0) (scalarAt grid.order (var 1))*
    (SignedGammaGeometricWeights.geometricGrid grid horizon).weight))) H x
  let A := scalarAt data.logSlope x
  let C₁ := scalarAt data.centerPos x
  let C₂ := scalarAt data.centerNeg x
  let k := scalarAt grid.order x
  let scale := pw (scalarAt grid.scale x) k*pw S k
  have hP : Γ ⊢[PRAAx] le one P := Common.one_le_of_pos
    (LeanProofs.IPRA.AnalyticNumberTheory.Order.phi_pos (Common.pos_of_one_le hq))
  have hF : Γ ⊢[PRAAx] le one F := GammaEulerMesh.factorial_positive _
  have hK : Γ ⊢[PRAAx] le one (fact K) := GammaEulerMesh.factorial_positive K
  have hD := hinge_denominator_positive (Γ := Γ) grid horizon x
  have hS : Γ ⊢[PRAAx] le one (succ S) := Common.one_le_succ S
  have hJ : Γ ⊢[PRAAx] le one J := positive_product _ _ (Common.one_le_succ (num 8)) (pw_one_le hS _)
  have hB : Γ ⊢[PRAAx] le one B := positive_product _ _ hK (pw_one_le (pw_one_le hS E) H)
  have hQ : Γ ⊢[PRAAx] le one Q := positive_product _ _ hP (positive_product _ _ (positive_product _ _ hK hF) hD)
  have s1 : Γ ⊢[PRAAx] scale ≐ one :=
    (congrMul ((congrAp2 powF hOrder (.eqRefl _)).eqTrans (pw_zero _))
      ((congrAp2 powF hOrder (.eqRefl _)).eqTrans (pw_zero _))).eqTrans (one_mul _)
  have const : Γ ⊢[PRAAx] C₀ ≐ C := by
    dsimp only [C₀]
    refine sum_congr_bounded _ _ _ _ H (.allI (.impI ?_))
    let X := Syn.shift x
    let Δ := lt (var 0) (Syn.shift H) :: Γ.map Fm.shift
    have order : Δ ⊢[PRAAx] scalarAt grid.order X ≐ zero := by
      simpa only [Δ,X,Syn.shift,scalarAt,Syn.subst_subst,PTm.subst_zero] using (Order.shift_eq hOrder).wk
    simp only [inst2,PTm.subst_mul,subst_ap2,scalarAt,Syn.subst_subst,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    exact (congrMul ((congrAp2 powF order (.eqRefl _)).eqTrans (pw_zero _)) (.eqRefl _)).eqTrans (one_mul _)
  have linear : Γ ⊢[PRAAx] L₀ ≐ L := by
    dsimp only [L₀]
    refine sum_congr_bounded _ _ _ _ H (.allI (.impI ?_))
    let X := Syn.shift x
    let Δ := lt (var 0) (Syn.shift H) :: Γ.map Fm.shift
    have order : Δ ⊢[PRAAx] scalarAt grid.order X ≐ zero := by
      simpa only [Δ,X,Syn.shift,scalarAt,Syn.subst_subst,PTm.subst_zero] using (Order.shift_eq hOrder).wk
    simp only [pointwiseProduct,inst2,PTm.subst_mul,subst_ap2,scalarAt,Syn.subst_subst,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one]
    exact congrMul (.eqRefl _)
      ((congrMul ((congrAp2 powF order (.eqRefl _)).eqTrans (pw_zero _)) (.eqRefl _)).eqTrans (one_mul _))
  have expand : Γ ⊢[PRAAx] D ≐ J*pw U H := by
    have t : Γ ⊢[PRAAx] D ≐ succ S*(num 9*(pw (succ S) H*pw U H)) :=
      congrMul (.eqRefl _) (congrMul (.eqRefl _) (pw_mul_bases (succ S) U H))
    exact t.eqTrans ((by ipra_ring : Γ ⊢[PRAAx] succ S*(num 9*(pw (succ S) H*pw U H)) ≐
      (num 9*(pw (succ S) H*succ S))*pw U H).eqTrans
        (congrMul (congrMul (.eqRefl _) (pw_succ _ _).eqSymm) (.eqRefl _)))
  have denC : Γ ⊢[PRAAx] Q ≐ (F*J)*(B*P) :=
    (congrMul (.eqRefl P) (congrMul (.eqRefl _) expand)).eqTrans (by dsimp only [B]; ipra_ring)
  have denL : Γ ⊢[PRAAx] Q ≐ ((P*F)*J)*B :=
    (congrMul (.eqRefl P) (congrMul (.eqRefl _) expand)).eqTrans (by dsimp only [B]; ipra_ring)
  have prime : Γ ⊢[PRAAx] radiusPoint (P*M) Q ≐ normalizedPrimeMass grid horizon (terminalData data) x :=
    (radius_congr (mul_comm P M) (mul_comm P _)).eqTrans
      (radius_rescale M (fact K*F*D) P (positive_product _ _ (positive_product _ _ hK hF) hD) hP)
  have centerRead (c : PTm n) : Γ ⊢[PRAAx] radiusPoint (B*P*c*C) Q ≐ qmul (radiusPoint c F) (constantMass grid horizon x) :=
    (radius_congr (by ipra_ring) denC).eqTrans
      ((radius_rescale _ _ _ (positive_product _ _ hF hJ) (positive_product _ _ hB hP)).eqTrans
        (radius_multiply c F C J hF hJ).eqSymm)
  have slopeRead : Γ ⊢[PRAAx] radiusPoint (B*(A*L)) Q ≐ qmul (slopeSample data x) (linearMass grid horizon x) :=
    (radius_congr (mul_comm _ _) denL).eqTrans
      ((radius_rescale _ _ _ (positive_product _ _ (positive_product _ _ hP hF) hJ) hB).eqTrans
        (radius_multiply A (P*F) L J (positive_product _ _ hP hF) hJ).eqSymm)
  have readBase : scalarAt (primeHinge grid horizon zero).largeBase x = U := by
    simp only [primeHinge,scalarAt,PTm.subst_num,PTm.subst_succ,subst_ap2,U,S,E]
  have readB : Γ ⊢[PRAAx] B₀ ≐ B := by
    change Γ ⊢[PRAAx] fact K*pw (scalarAt (primeHinge grid horizon zero).largeBase x) H ≐ fact K*pw U H
    rw [readBase]
    exact .eqRefl _
  have numPos : Γ ⊢[PRAAx] positiveMoment data x ≐ P*M+(B*P*C₂*C) := by
    change Γ ⊢[PRAAx] scale*(P*M+B₀*P*C₂*C₀) ≐ _
    exact (congrMul s1 (congrAdd (.eqRefl _) (congrMul (congrMul (congrMul readB (.eqRefl P))
      (.eqRefl C₂)) const))).eqTrans (one_mul _)
  have numNeg : Γ ⊢[PRAAx] negativeMoment data x ≐ B*(A*L)+(B*P*C₁*C) := by
    change Γ ⊢[PRAAx] scale*(B₀*(A*L₀+P*C₁*C₀)) ≐ _
    exact (congrMul s1 (congrMul readB (congrAdd (congrMul (.eqRefl A) linear)
      (congrMul (.eqRefl (P*C₁)) const)))).eqTrans ((one_mul _).eqTrans (by ipra_ring))
  have pos := (radius_congr numPos (.eqRefl Q)).eqTrans ((radius_add_same _ _ Q hQ).eqSymm.eqTrans
    (qadd_congr prime (centerRead C₂)))
  have neg := (radius_congr numNeg (.eqRefl Q)).eqTrans ((radius_add_same _ _ Q hQ).eqSymm.eqTrans
    (qadd_congr slopeRead (centerRead C₁)))
  let T := constantMass grid horizon x
  let V := radiusPoint C₁ F
  let W := radiusPoint C₂ F
  have center : Γ ⊢[PRAAx] qsub (qmul W T) (qmul V T) ≐ qnegative (qmul (centerSample data x) T) :=
    (reverse_difference (qmul V T) (qmul W T)).eqTrans
      (GaussianInverseBinomialRows.negative_congr (GaussianEulerBetaPrimitivePascal.right_product_difference V W T).eqSymm)
  exact (qsub_congr pos neg).eqTrans
    ((sum_difference _ _ _ _).eqTrans (qadd_congr (.eqRefl _) center))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothCenteredReadback
