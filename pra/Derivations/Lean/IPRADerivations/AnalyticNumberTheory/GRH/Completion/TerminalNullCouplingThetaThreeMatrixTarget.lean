import IPRADerivations.Algebra.FiniteSeries.RationalMatrixProgram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeGeneralRead
import IPRADerivations.Analysis.Exponential.FiniteSeries.RationalQuadraticPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeIntegralRead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeTarget

/-! # Matrix read and full-precision integrality for a rational target at three

A single rational matrix supplies the two families of linear forms.
Reduce its entries for the modular calculation and use the original
rows for the rational product. In degree 4j, divide the coefficient
by 28^j. In any degree one can instead prove that both the raw read
and G vanish. The same matrix and prefactor work in both cases. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.DividedPowers
open TableRing
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Analysis.RationalQuadraticExponential (series)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num)
open Primes (prime)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarZero)
open TerminalJetExponential (inertDegree)
open ModularArithmetic (primePowerInverse)
open MinorSubst (volume degreeWord)
open HeckeColengthResidueSums (scalarVector)
open LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral (integral)
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticBounds (natCode)
open LeanProofs.IPRA.Analysis.RationalPolynomialPrimeIntegral (coefficients)

variable {Γ : List (Fm PTm 1)}

theorem three_matrix_target (v : FamilyNetwork 1) (H c b S d u W e j A G : PTm 1)
    (atThree : v.p = num 3) (hd : Γ ⊢[PRAAx] le one d)
    (w : Γ ⊢[PRAAx] degreeWord d (volume v.Q b v.m) e d)
    (hr : Γ ⊢[PRAAx] le one (c*(u*u))) :
    let k := d+d
    let L := volume v.Q b v.m
    let p : PTm 1 := num 3
    let q := pw p k
    let D := inertDegree p
    let R := weightedRoot q p (pred q * primePowerInverse p k two)
    let X := MonicBasis.basis q D one
    let y := primePowerInverse p k (num 32)
    let a := septicThreeCoefficient q D R S X y k
    let K := septicThreeRadical q D R S y k
    let V := septicThreeWeight q D R S K k
    let M := residueMatrix p k D R S (b*v.m*H) L W
    let Z := rationalMatrixForms d L (b*v.m*H) W
    let l := matrixProgram q D R S d L M
    let U := curveProgram l p k D R S X d L a V (var 0)
    let C := integralWordTable p k D R S X d L A
    let P := commonSource U v H c b D d R S (threeSourceTable S d L C) u (var 0)
    let i := LeanProofs.IPRA.Algebra.FiniteSeries.wordIndex d L e d
    let Y := series p d (integerTheta 56 septicLinear d) (pairT (num 6) zero)
    let B := rationalFormProduct d L (b*v.m*H) Z Y
    let T := scalarVector q D (pred q) (actionScalar q D R S two)
    let value := threeWordRead d L (rationalWordTable d L A) B c u e j
    let raw := wordPowerRead d L (rationalWordTable d L A) B (c*(u*u)) e d
    (Γ ⊢[PRAAx] coefficients p A (Algebra.FiniteSeries.wordBlock d L)) →
    (Γ ⊢[PRAAx] integralRows p W (b*v.m*H) L) →
    (Γ ⊢[PRAAx] (d ≐ num 4*j ⋏ G ≐ value) ⋎ (raw ≐ scalarZero ⋏ G ≐ scalarZero)) →
    (Γ ⊢[PRAAx] integral p (multiply (natCode q) G) ⋏
      monicMul q D R S (degreeFactor q D R S X T D d) (entry P i) ≐ target p d D R S G) := by
  intro k L p q D R X y a K V M Z l U C P i Y B T value raw ha hw eq
  have hp : Γ ⊢[PRAAx] prime p := prime_num 3 1 (by decide) (by decide) (by decide)
  have hk : Γ ⊢[PRAAx] le one k := le_trans hd (le_add_left d d)
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have hD := le_trans Common.one_le_two (inert_three_width (Γ := Γ) (n := 1))
  have hR := weighted_root_lt q p D (pred q * primePowerInverse p k two) (le_trans Common.one_le_two hq) hD
  have unit := (MonicBasis.unit_basis q D zero zero hq hD
    (pw_one_le (le_trans Common.one_le_two hq) D)).eqTrans (MonicBasis.unit_basis q D R S hq hD hR).eqSymm
  have hz := integral_matrix_forms p k D R S X d L (b*v.m*H) W hp hq hD hR unit hw
  have hs := Analysis.RationalQuadraticExponential.series_prefix p k D R S X d
    (integerTheta 56 septicLinear d) (pairT (num 6) zero) _ hp (le_refl _) (.eqRefl _)
  have hb := scaled_linear_product l _ _ _ _ _ _ _ _ _ _ _ _ _ hp hq hD hR hz hs
    (matrix_linear_forms q D R S d L M (b*v.m*H))
  apply three_scaled_target d S G (entry P i) hd
  refine .orE eq ?_ ?_
  · exact scaled_entry_congr Prf.hyp0.andE₂ (.eqRefl _)
      (three_integral_read v H c b S d u M e j A B atThree hd.wk w.wk Prf.hyp0.andE₁ hr.wk ha.wk hb.wk)
  · have read := three_general_read v H c b S d C u M e (rationalWordTable d L A) B atThree hd w hr
      (integral_word_dilation p k D R S X d L A hp ha) hb
    refine scaled_entry_congr Prf.hyp0.andE₂ (.eqRefl _) ?_
    exact scaled_entry_zero_root p k D R S _ X d _ hp.wk
      (scaled_entry_congr Prf.hyp0.andE₁.eqSymm (.eqRefl _) read.wk)

#print axioms three_matrix_target

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
