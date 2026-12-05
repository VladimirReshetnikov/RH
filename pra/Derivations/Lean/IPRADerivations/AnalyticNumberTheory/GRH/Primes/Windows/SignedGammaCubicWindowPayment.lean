import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaCubicMomentDirection
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaGeometricMoments

/-! Compute the least natural allowance for the original cubic chart
comparison and cancel its common factors against the geometric
window mass. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaCubicWindowPayment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CenteredGeometricPrimeModel (amplitudeScale sourceDenominator)
open CenteredGeometricPrimeModelGuard (scaledDenominator scaledNormalizer)
open CenteredGeometricPrimeMoment (Data momentScale negativeMoment positiveMoment)
open CenteredGeometricPrimeSource (sourcePos sourceNeg)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalNaturalScale (natScale)
open SignedGammaComputedMesh (harmonicClock meshPairAt namedNodes)
open SignedGammaCubicMomentDirection (original_directions_of_cubic_chart)
open SignedGammaGeometricAmplitudeBound (weightDenominator)
open SignedGammaGeometricMoments (geometric_moment_gap_at_threshold)
open SignedGammaGeometricTotalAmplitude (totalAmplitude)
open SignedGammaGeometricWeights (centralScale geometricGrid)
open SignedGammaLiteralBaseRows (physicalBody)
open SignedGammaMomentBudget (componentMoment)
open SignedGammaNormalizedErrorPayment (kernelCost)
open SignedGammaNormalizedPhysicalRows (normalizedChartRows)
open SignedGammaSharpPhysicalStep (fineFloor)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def ceilingQuotient (N D : PTm n) : PTm n := quo (N+pred D) D

/-- Exactly the least natural multiplier making the positive divisor
cover the dividend. -/
theorem ceiling_quotient_le_iff (N D B : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] Fm.iff (le (ceilingQuotient N D) B) (le N (D*B)) := by
  let p := pred D
  let q := ceilingQuotient N D
  have hd : Γ ⊢[PRAAx] D ≐ succ p := Common.pos_of_one_le hD
  have expand (b : PTm n) : Γ ⊢[PRAAx] D*succ b ≐ succ (D*b+p) :=
    (mul_succ D b).eqTrans ((congrAdd (.eqRefl _) hd).eqTrans (add_succ (D*b) p))
  have pay : Γ ⊢[PRAAx] le N (D*q) := by
    have upper : Γ ⊢[PRAAx] lt (N+p) (D*succ q) := Division.lt_mul_succ_quo hd
    exact le_of_add_le_add_right (Common.le_of_lt_succ (lt_congr (.eqRefl _) (expand q) upper))
  refine .andI (.impI ?_) (.impI ?_)
  · exact le_trans pay.wk (mul_le_mul_left D Prf.hyp0)
  · have upper := Common.lt_succ_of_le (add_le_add_right p (Prf.hyp0 : le N (D*B) :: Γ ⊢[PRAAx] le N (D*B)))
    exact Common.le_of_lt_succ
      (Division.quo_lt_of_lt_mul hd.wk (lt_congr (.eqRefl _) (expand B).eqSymm.wk upper))

/-- The error numerator entering the original cubic chart comparison. -/
def chartError (a K T E M : PTm n) : PTm n :=
  let A := two*pw a (num 3)
  M*pw A K*kernelCost T A K+pw two K*(one+E)

def leastAllowance (data : Data) (x E Q F H : PTm n) : PTm n :=
  let S := scalarAt data.grid.denominator x
  let a := scalarAt data.grid.scale x
  let K := scalarAt data.grid.order x
  let U := pw a (num 3)
  let D := scaledDenominator data x*pw S K
  ceilingQuotient (D*((E*H+F*Q)*pw (two*two) K)) ((Q*H)*(U*pw U K))

/-- The least paid allowance as an ordinary cleared comparison. -/
theorem least_allowance_le_iff (data : Data) (x E Q F H B : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hQ : Γ ⊢[PRAAx] le one Q) (hH : Γ ⊢[PRAAx] le one H) :
    let S := scalarAt data.grid.denominator x
    let K := scalarAt data.grid.order x
    let U := pw (scalarAt data.grid.scale x) (num 3)
    let D := scaledDenominator data x*pw S K
    Γ ⊢[PRAAx] Fm.iff (le (leastAllowance data x E Q F H) B)
      (le (D*((E*H+F*Q)*pw (two*two) K)) ((Q*H)*((U*pw U K)*B))) := by
  intro S K U D
  have hU : Γ ⊢[PRAAx] le one U := pw_one_le ha (num 3)
  let W := (Q*H)*(U*pw U K)
  let N := D*((E*H+F*Q)*pw (two*two) K)
  have hW : Γ ⊢[PRAAx] le one W := positive_product _ _
    (positive_product _ _ hQ hH) (positive_product _ _ hU (pw_one_le hU K))
  have cut := ceiling_quotient_le_iff N W B hW
  have read : Γ ⊢[PRAAx] W*B ≐ (Q*H)*((U*pw U K)*B) := mul_assoc _ _ _
  exact .andI (.impI (le_congr (.eqRefl _) read.wk (.impE cut.andE₁.wk Prf.hyp0)))
    (.impI (.impE cut.andE₂.wk (le_congr (.eqRefl _) read.eqSymm.wk Prf.hyp0)))

/-- The exact original signed moment inequalities hold at the computed
least natural allowance. -/
theorem original_directions_at_least_allowance (data : Data) (x Q l C T E M F H : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x))
    (hK : Γ ⊢[PRAAx] le (num 3) (scalarAt data.grid.order x))
    (hQ : Γ ⊢[PRAAx] le one Q) (hH : Γ ⊢[PRAAx] le one H)
    (hCut : Γ ⊢[PRAAx] le (scalarAt data.horizon x) (scalarAt data.grid.denominator x*T))
    (hFine : Γ ⊢[PRAAx] le (fineFloor (scalarAt data.grid.scale x) T) Q)
    (hl : Γ ⊢[PRAAx] le (harmonicClock data.grid data.horizon (sourcePos data) (sourceNeg data) x Q) l)
    (hC : Γ ⊢[PRAAx] length C ≐ succ (scalarAt data.grid.order x)) :
    let a := scalarAt data.grid.scale x
    let U := pw a (num 3)
    let K := scalarAt data.grid.order x
    let J := pw Q (succ K)
    let p := meshPairAt data.grid data.horizon (sourcePos data) (sourceNeg data) x Q l
    let y := namedNodes data.grid data.horizon (sourcePos data) (sourceNeg data) x Q
    let W := totalAmplitude data.grid data.horizon (sourcePos data) x+
      totalAmplitude data.grid data.horizon (sourceNeg data) x
    let B := leastAllowance data x (chartError a K T E M) Q F H
    (Γ ⊢[PRAAx] le (U*W) (M*scaledDenominator data x)) →
    (Γ ⊢[PRAAx] normalizedChartRows data.grid data.horizon (sourcePos data) (sourceNeg data)
      physicalBody p y (scaledNormalizer data x) C Q E J) →
    (Γ ⊢[PRAAx] bounded (natScale (fact K) (entry C zero)) F H) →
    (Γ ⊢[PRAAx] le (positiveMoment data x) (negativeMoment data x+B) ⋏
      le (negativeMoment data x) (positiveMoment data x+B)) := by
  intro a U K J p y W B mass rows value
  let er := chartError a K T E M
  have pay := (least_allowance_le_iff data x er Q F H B ha hQ hH).iffMp (le_refl B)
  exact original_directions_of_cubic_chart data x Q l C T E M F H B
    hS ha hq hK hQ hH hCut hFine hl hC mass rows value pay

/-- Divide the exact chart payment by the common powers of the
geometric denominator and weight. The source denominator still
appears when the window allowance is in raw integer units. -/
theorem least_allowance_at_central_mass (data : Data) (x E Q F H G : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hQ : Γ ⊢[PRAAx] le one Q) (hH : Γ ⊢[PRAAx] le one H) :
    let S := scalarAt data.grid.denominator x
    let N := scalarAt data.horizon x
    let a := scalarAt data.grid.scale x
    let K := scalarAt data.grid.order x
    let U := pw a (num 3)
    let L := U*pw (pw a two) K
    let R := pw (two*two) K
    let Z := sourceDenominator data x
    let B := (centralScale S N K)*G
    Γ ⊢[PRAAx] Fm.iff (le (leastAllowance data x E Q F H) B)
      (le (((num 9*succ S)*Z)*((E*H+F*Q)*R)) (((Q*H)*L)*(S*G))) := by
  intro S N a K U L R Z B
  let A := pw a K
  let W := pw (succ S) N
  let P := (A*pw S K*pw S K)*W
  let O := (E*H+F*Q)*R
  let D := scaledDenominator data x*pw S K
  have hP : Γ ⊢[PRAAx] le one P := positive_product _ _
    (positive_product _ _ (positive_product _ _ (pw_one_le ha K) (pw_one_le hS K)) (pw_one_le hS K))
    (pw_one_le (Common.one_le_succ S) N)
  have readPow : Γ ⊢[PRAAx] pw U K ≐ A*pw (pw a two) K :=
    (congrAp2 powF (.eqRefl K) ((pw_succ a two).eqTrans (mul_comm _ _))).eqTrans (pw_mul_bases a (pw a two) K)
  have readB : Γ ⊢[PRAAx] B ≐ (S*(pw S K*pw S K)*W)*G := by
    dsimp only [B, centralScale, W]
    exact congrMul (congrMul (congrMul (.eqRefl _) (pw_add S K K)) (.eqRefl _)) (.eqRefl _)
  have readD : Γ ⊢[PRAAx] D*O ≐ P*(((num 9*succ S)*Z)*O) := by
    dsimp only [D, scaledDenominator, amplitudeScale, momentScale, weightDenominator, P, A, W, S, N, a, K, Z]
    ipra_ring
  have readPaid : Γ ⊢[PRAAx] (Q*H)*((U*pw U K)*B) ≐ P*(((Q*H)*L)*(S*G)) :=
    (congrMul (.eqRefl _) (congrMul (congrMul (.eqRefl _) readPow) readB)).eqTrans
      (by dsimp only [P,L,W,A]; ipra_ring)
  have allowance := least_allowance_le_iff data x E Q F H B ha hQ hH
  refine .andI (.impI ?_) (.impI ?_)
  · exact Common.mul_cancel_le hP.wk (le_congr readD.wk readPaid.wk (.impE allowance.andE₁.wk Prf.hyp0))
  · exact .impE allowance.andE₂.wk
      (le_congr readD.eqSymm.wk readPaid.eqSymm.wk (mul_le_mul_left P Prf.hyp0))

/-- Divide the exact chart payment by the common powers of the
geometric denominator and weight. The source denominator still
appears when the window allowance is in raw integer units. -/
theorem least_allowance_at_window_mass (data : Data) (x E Q F H G : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hQ : Γ ⊢[PRAAx] le one Q) (hH : Γ ⊢[PRAAx] le one H) :
    let S := scalarAt data.grid.denominator x
    let N := scalarAt data.horizon x
    let a := scalarAt data.grid.scale x
    let K := scalarAt data.grid.order x
    let U := pw a (num 3)
    let L := U*pw (pw a two) K
    let R := pw (two*two) K
    let Z := sourceDenominator data x
    let B := (S*centralScale S N K)*G
    Γ ⊢[PRAAx] Fm.iff (le (leastAllowance data x E Q F H) B)
      (le (((num 9*succ S)*Z)*((E*H+F*Q)*R)) (((Q*H)*L)*((S*S)*G))) := by
  intro S N a K U L R Z B
  let m := centralScale S N K
  have core := least_allowance_at_central_mass data x E Q F H (S*G) ha hS hQ hH
  have budget : Γ ⊢[PRAAx] m*(S*G) ≐ B := by dsimp only [B,m]; ipra_ring
  have rate : Γ ⊢[PRAAx] S*(S*G) ≐ (S*S)*G := (mul_assoc S S G).eqSymm
  refine .andI (.impI ?_) (.impI ?_)
  · exact le_congr (.eqRefl _) (congrMul (.eqRefl _) rate).wk
      (.impE core.andE₁.wk (le_congr (.eqRefl _) budget.eqSymm.wk Prf.hyp0))
  · exact le_congr (.eqRefl _) budget.wk
      (.impE core.andE₂.wk (le_congr (.eqRefl _) (congrMul (.eqRefl _) rate.eqSymm).wk Prf.hyp0))

/-- Once a source denominator is included in the window allowance, the
sufficient reciprocal rate is 18·4^K/(S·a³·a^(2K)). -/
theorem pay_window_at_reciprocal_rate (data : Data) (x E Q F H G : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hQ : Γ ⊢[PRAAx] le one Q) (hH : Γ ⊢[PRAAx] le one H) :
    let S := scalarAt data.grid.denominator x
    let N := scalarAt data.horizon x
    let a := scalarAt data.grid.scale x
    let K := scalarAt data.grid.order x
    let U := pw a (num 3)
    let L := U*pw (pw a two) K
    let R := pw (two*two) K
    let Z := sourceDenominator data x
    (Γ ⊢[PRAAx] le (num 18*((E*H+F*Q)*R)) (((Q*H)*L)*(S*G))) →
    (Γ ⊢[PRAAx] le (leastAllowance data x E Q F H) ((S*centralScale S N K)*(Z*G))) := by
  intro S N a K U L R Z pay
  let O := (E*H+F*Q)*R
  have twice : Γ ⊢[PRAAx] le (succ S) (two*S) :=
    le_congr (succ_eq_add_one S).eqSymm (by ipra_ring) (add_le_add_left S hS)
  have first : Γ ⊢[PRAAx] le (((num 9*succ S)*Z)*O) ((Z*S)*(num 18*O)) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right O
      (mul_le_mul_right Z (mul_le_mul_left (num 9) twice)))
  have last : Γ ⊢[PRAAx] le ((Z*S)*(num 18*O)) (((Q*H)*L)*((S*S)*(Z*G))) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left (Z*S) pay)
  exact (least_allowance_at_window_mass data x E Q F H (Z*G) ha hS hQ hH).iffMpr (le_trans first last)

/-- When each literal column is cleared by S, the sufficient rate
for the original moment allowance is 18·4^K/(a³·a^(2K)). -/
theorem pay_scaled_columns_at_reciprocal_rate (data : Data) (x E Q F H G : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hQ : Γ ⊢[PRAAx] le one Q) (hH : Γ ⊢[PRAAx] le one H) :
    let S := scalarAt data.grid.denominator x
    let N := scalarAt data.horizon x
    let a := scalarAt data.grid.scale x
    let K := scalarAt data.grid.order x
    let U := pw a (num 3)
    let L := U*pw (pw a two) K
    let R := pw (two*two) K
    let Z := sourceDenominator data x
    (Γ ⊢[PRAAx] le (num 18*((E*H+F*Q)*R)) (((Q*H)*L)*G)) →
    (Γ ⊢[PRAAx] le (leastAllowance data x E Q F H) (centralScale S N K*(Z*G))) := by
  intro S N a K U L R Z pay
  let O := (E*H+F*Q)*R
  have twice : Γ ⊢[PRAAx] le (succ S) (two*S) :=
    le_congr (succ_eq_add_one S).eqSymm (by ipra_ring) (add_le_add_left S hS)
  have first : Γ ⊢[PRAAx] le (((num 9*succ S)*Z)*O) ((Z*S)*(num 18*O)) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right O
      (mul_le_mul_right Z (mul_le_mul_left (num 9) twice)))
  have last : Γ ⊢[PRAAx] le ((Z*S)*(num 18*O)) (((Q*H)*L)*(S*(Z*G))) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left (Z*S) pay)
  exact (least_allowance_at_central_mass data x E Q F H (Z*G) ha hS hQ hH).iffMpr (le_trans first last)

/-- Transfer a paid original moment inequality through an exact signed
column readback at a positive common integer scale. -/
theorem window_direction_of_signed_readback (P M p m D B G : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (read : Γ ⊢[PRAAx] P+D*m ≐ M+D*p)
    (direction : Γ ⊢[PRAAx] le P (M+B)) (hpay : Γ ⊢[PRAAx] le B (D*G)) :
    Γ ⊢[PRAAx] le p (m+G) := by
  have scale := le_trans direction (add_le_add_left M hpay)
  have expanded := add_le_add_right (D*m) scale
  have common : Γ ⊢[PRAAx] le (D*p+M) (D*(m+G)+M) :=
    le_congr (read.eqTrans (add_comm M (D*p))) (by ipra_ring) expanded
  exact Common.mul_cancel_le hD (le_of_add_le_add_right common)

/-- Apply the established geometric window threshold to the two
original centered signed comparisons and their exact raw columns. -/
theorem window_gap_of_paid_original_directions (grid : Grid) (horizon : PTm 1) (f g : Data)
    (x b F G Bf Bg Cf Cg W : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (hN : Γ ⊢[PRAAx] le (scalarAt grid.denominator x+scalarAt grid.denominator x) (scalarAt horizon x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt grid.scale x))
    (hUpos : Γ ⊢[PRAAx] le one (scalarAt grid.multiplier x))
    (hk : Γ ⊢[PRAAx] scalarAt grid.order x ≐ SignedGammaMomentBudget.order b)
    (hU : Γ ⊢[PRAAx] scalarAt grid.multiplier x*scalarAt grid.denominator x ≐
      scalarAt grid.tolerance x*pw (scalarAt grid.scale x) b)
    (hc : Γ ⊢[PRAAx] le (scalarAt grid.place x) (scalarAt grid.multiplier x*pw (scalarAt grid.scale x) (num 12)))
    (hCf : Γ ⊢[PRAAx] le one Cf) (hCg : Γ ⊢[PRAAx] le one Cg) :
    let geo := geometricGrid grid horizon
    let S := scalarAt grid.denominator x
    let N := scalarAt horizon x
    let K := scalarAt grid.order x
    let fp := componentMoment geo geo.fpos N x
    let fm := componentMoment geo geo.fneg N x
    let gp := componentMoment geo geo.gpos N x
    let gm := componentMoment geo geo.gneg N x
    (Γ ⊢[PRAAx] positiveMoment f x+Cf*fm ≐ negativeMoment f x+Cf*fp) →
    (Γ ⊢[PRAAx] positiveMoment g x+Cg*gm ≐ negativeMoment g x+Cg*gp) →
    (Γ ⊢[PRAAx] le (positiveMoment f x) (negativeMoment f x+F)) →
    (Γ ⊢[PRAAx] le (negativeMoment g x) (positiveMoment g x+G)) →
    (Γ ⊢[PRAAx] le F (Cf*Bf) ⋏ le G (Cg*Bg) ⋏ le (Bf+Bg) (S*centralScale S N K*W)) →
    (Γ ⊢[PRAAx] lt (W+two*scalarAt grid.growth x*(num 18*SignedGammaGeometricMoments.tailCoefficient K))
      (scalarAt grid.scale x)) →
    (Γ ⊢[PRAAx] lt (ap2 (sumF geo.paidColumn) N x) (ap2 (sumF geo.targetColumn) N x)) := by
  intro geo S N K fp fm gp gm readF readG dirF dirG pay threshold
  have one := window_direction_of_signed_readback (positiveMoment f x) (negativeMoment f x)
    fp fm Cf F Bf hCf readF dirF pay.andE₁
  have two := window_direction_of_signed_readback (negativeMoment g x) (positiveMoment g x)
    gm gp Cg G Bg hCg readG.eqSymm dirG pay.andE₂.andE₁
  exact geometric_moment_gap_at_threshold grid horizon x b Bf Bg W hS hN ha hUpos hk hU hc
    one two pay.andE₂.andE₂ threshold

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaCubicWindowPayment
