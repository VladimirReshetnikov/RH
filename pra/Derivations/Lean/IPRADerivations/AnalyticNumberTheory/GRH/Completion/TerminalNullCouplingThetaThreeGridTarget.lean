import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeGridDescent
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeExponent
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeTarget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaUnitAction
import IPRADerivations.Algebra.FiniteSeries.RationalRootUnscale
import IPRADerivations.Algebra.DividedPowers.SepticThreeInverse

/-! # Target comparison for the period-five grid at three

The source uses the computed exponent. Two identities at the selected
word remain as hypotheses. The first compares the rescaled source to
the projected product. The second identifies the rational target. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.DividedPowers.TableRing
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num num_le not_dvd_num)
open TerminalJetExponential (inertDegree)
open ModularArithmetic (primePowerInverse)
open MinorSubst (volume degreeWord)
open HeckeColengthResidueSums (scalarVector)
open LeanProofs.IPRA.Analysis
open RationalPolynomialPrimeIntegral (coefficients)
open RationalGaussianEmbedding (scalarZero)
open RationalNaturalFractions (unitWeight)
open RationalDeterminantPrimeIntegral (integral)
open RationalArithmetic (multiply)
open GaussianRationalSyntheticBounds (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem three_grid_target (v : FamilyNetwork n) (b d S s t A W r e j G : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hr : Γ ⊢[PRAAx] le one r)
    (w : Γ ⊢[PRAAx] degreeWord d (volume (threeNetwork v).Q b (threeNetwork v).m) e d) :
    let p : PTm n := num 3
    let k := d+d
    let q := pw p k
    let D := inertDegree p
    let z := threeNetwork v
    let L := volume z.Q b z.m
    let R := weightedRoot q p (pred q * primePowerInverse p k two)
    let X := MonicBasis.basis q D one
    let V := scalarVector q D (pred q) (actionScalar q D R S two)
    let Z := septicThreeFourth q D R S (primePowerInverse p k (num 32)) k
    let P := sourceJet z b d D R S W (threeExponent v b d S)
    let i := Algebra.FiniteSeries.wordIndex d L e d
    let raw := wordPowerRead d L (rationalWordTable d L A) (threeGridTable v b d) r e d
    (Γ ⊢[PRAAx] coefficients p A (Algebra.FiniteSeries.wordBlock d L)) →
    (Γ ⊢[PRAAx] entry (wordRescale q D R S d L Z P) i ≐ entry (threeGridProduct v b d S s t A r) i) →
    (Γ ⊢[PRAAx] (d ≐ num 4*j ⋏ G ≐ unitWeight raw (pw (num 28) j)) ⋎
      (raw ≐ scalarZero ⋏ G ≐ scalarZero)) →
    (Γ ⊢[PRAAx] integral p (multiply (natCode q) G) ⋏
      monicMul q D R S (degreeFactor q D R S X V D d) (entry P i) ≐ target p d D R S G) := by
  intro p k q D z L R X V Z P i raw ha matchAt value
  have hp : Γ ⊢[PRAAx] Primes.prime p := prime_num 3 1 (by decide) (by decide) (by decide)
  have hk := le_trans hd (le_add_left d d)
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have pos := le_trans Common.one_le_two hq
  have hD := le_trans Common.one_le_two (inert_three_width (Γ := Γ) (n := n))
  have hR := weighted_root_lt q p D (pred q * primePowerInverse p k two) pos hD
  apply three_scaled_target d S G (entry P i) hd
  refine scaled_entry_unscale p k D R S X d L Z (septicThreeInverse k D R S) (num 4) (num 28)
    P e d j raw G hp hk hD hR (num_le (a := 1) (b := 28) (by decide))
    (.impI (not_dvd_num 28 3 (by decide) (by decide) (.eqRefl _) .hyp0)) w (le_refl d) ?_
    (septic_three_inverse _ _ _ _ hk hD hR) (septic_three_fourth_power _ _ _ _ hk hD hR) ?_ value
  · exact (jet_mul_comm _ _ _ _ _ _ _ pos hD).eqTrans (jet_product_unit_right _ _ _ _ _ _ _ hq hD hR)
  · exact scaled_entry_congr (.eqRefl _) matchAt
      (three_grid_descent v b d S s t A r e d hd hr w (le_refl d) ha)

#print axioms three_grid_target

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
