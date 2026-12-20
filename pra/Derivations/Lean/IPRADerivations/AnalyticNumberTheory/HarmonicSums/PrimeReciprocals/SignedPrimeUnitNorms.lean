import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalEqualPowers
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalChainUnit
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeLiftComparison

/-! # No scalar slots for two unit-normalized lift diagrams

If the square factors and chain denominators are all one, the
normalized scalars already agree. Use the empty family of ratios.
The cost and integrality tests are then vacuous at every cutoff.
-/

set_option autoImplicit false
set_option maxHeartbeats 465000
set_option maxRecDepth 15500

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open GRH.TerminalGainFold (weighted)
open GaussianRationalSyntheticBounds (natCode)
open Primes (prime)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq)
open RationalChainVolume (scalar_one)
open RationalDividedPowers (one_squared)
open RationalDivision (divide divide_self rationalEq_of_eq subst_divide)
open RationalGaussianEmbedding (scalarOne)
open RationalLiftChainExchange (ratProd_ones ratProd_zero)
open RationalLogarithmRate (scalarFactors)
open RationalPrimeValuation (value integralFactors signedPower)
open RationalPrimeValuationOrder (value_one not_dvd_one_of_prime)
open RationalScalarDeterminantGaussianEmbedding renaming product → scalarProduct
open RationalScalarPowerGaussianEmbedding (power power_zero subst_power)
open RationalDividedPowers (scalar_one_power)

variable {Γ : List (Fm PTm 1)} {Δ : List (Fm PTm 2)} {X Y : Fiber}

theorem Fiber.initial_units (m : PTm 1)
    (hX : X.diagram.A = scalarOne) (hY : Y.diagram.A = scalarOne) :
    Δ ⊢[PRAAx] rationalEq (scalarProduct (X.chain m).A (Syn.shift m) (X.chain m).key)
      (scalarProduct (Y.chain m).A (Syn.shift m) (Y.chain m).key) := by
  dsimp only [chain]
  rw [hX,hY]
  exact rationalEq_of_eq ((ratProd_ones _ _).eqTrans (ratProd_ones _ _).eqSymm)

theorem Fiber.scalar_unit (m : PTm 1) (hc : X.diagram.C = scalarOne) (hq : X.q = scalarOne) :
    Δ ⊢[PRAAx] (X.chain m).c ≐ scalarOne := by
  dsimp only [chain]
  rw [hc,hq]
  exact scalar_one _ _

private theorem square_unit {x : PTm 2} (h : Δ ⊢[PRAAx] x ≐ scalarOne) :
    Δ ⊢[PRAAx] power x two ≐ scalarOne := by
  ipra_rw [h] using [subst_power]
  exact scalar_one_power _

private theorem signed_unit (hp : Δ ⊢[PRAAx] prime (var 0)) :
    Δ ⊢[PRAAx] signedPower (natCode one) (ZT.ofNat zero) ≐ scalarOne := by
  change Δ ⊢[PRAAx] divide (power (natCode one) zero) (power (natCode one) zero) ≐ scalarOne
  ipra_rw [power_zero] using [subst_divide]
  exact divide_self _ (value_one _ hp).andE₁

theorem ChainRatios.norms_of_units (d : ChainRatios) (A : Family) (m S : PTm 1)
    (hp : Δ ⊢[PRAAx] prime (var 0)) (hX : X.diagram.C = scalarOne) (hQ : X.q = scalarOne)
    (hY : Y.diagram.C = scalarOne) (hR : Y.q = scalarOne) :
    Δ ⊢[PRAAx] d.norms X Y A scalarOne one (ZT.ofNat zero) m zero S := by
  simp only [norms,costs,RationalProductValues.regular,RationalProductValues.charges,Syn.shift,PTm.subst_zero]
  refine .andI (value_one _ hp).andE₁ (.andI (le_refl one) (.andI (not_dvd_one_of_prime hp)
    (.andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ ?_))))))
  · exact .allI (.impI (lt_zero_absurd _ Prf.hyp0))
  · exact .allI (.impI (lt_zero_absurd _ Prf.hyp0))
  · have right := (multiply_congr (.eqRefl scalarOne)
      (square_unit (ratProd_zero (Γ := Δ) d.f d.x))).eqTrans one_squared
    exact rationalEq_of_eq ((square_unit (Fiber.scalar_unit m hX hQ)).eqTrans right.eqSymm)
  · have c := (multiply_congr (.eqRefl scalarOne) (signed_unit hp)).eqTrans one_squared
    have right := (multiply_congr c (square_unit (ratProd_zero (Γ := Δ) d.g d.y))).eqTrans one_squared
    exact rationalEq_of_eq ((square_unit (Fiber.scalar_unit m hY hR)).eqTrans right.eqSymm)
  · exact .allI (.impI (lt_zero_absurd _ Prf.hyp0))

theorem ChainRatios.empty_inputs (d : ChainRatios) (A : Family) (K N : PTm 1) :
    Γ ⊢[PRAAx] scalarFactors d.h A.arch zero d.u K (var 0) ⋏ integralFactors d.h zero d.u N := by
  simp only [scalarFactors,integralFactors,RationalDeterminantPrimeIntegral.integralTerms,Syn.shift,PTm.subst_zero]
  exact .andI (.allI (.impI (lt_zero_absurd _ Prf.hyp0)))
    (.allI (.impI (.impI (.allI (.impI (lt_zero_absurd _ Prf.hyp0))))))

theorem Family.each_empty (A : Family) (s : Scale) (b : ZT 1) :
    Γ ⊢[PRAAx] A.each s zero b := by
  simp only [Family.each,factors,Syn.shift,PTm.subst_zero]
  exact .allI (.impI (lt_zero_absurd _ Prf.hyp0))

namespace LiftComparison

variable (W : LiftComparison) {v m S N : PTm 1} {a R : ZB}

def unitMatrices (a R : ZB) (v m S N : PTm 1) :=
  let p : PTm 2 := var 0
  let x : PTm 2 := var 1
  let n := Syn.shift m
  let s := Syn.shift S
  let X := W.X.chain m
  let Y := W.Y.chain m
  Fm.all (lt p (Syn.shift N) ⟶ prime p ⟶
    (W.X.tests v m ⋏ W.Y.tests v m ⋏
      zle (a.val p x) (-(ZT.ofNat s*value p (divide X.Z Y.Z))) ⋏
      W.L.images W.P X.D Y.D W.X.diagram.initial W.Y.diagram.initial (weighted R one)
        p n s X.key Y.key (Syn.shift W.u) W.r (pairT p x)))

theorem matrices_of_units (A : Family)
    (aX : W.X.diagram.A = scalarOne) (cX : W.X.diagram.C = scalarOne) (qX : W.X.q = scalarOne)
    (aY : W.Y.diagram.A = scalarOne) (cY : W.Y.diagram.C = scalarOne) (qY : W.Y.q = scalarOne)
    (h : Γ ⊢[PRAAx] W.unitMatrices a R v m S N) :
    Γ ⊢[PRAAx] W.matrices a R v m S N
      (W.ratios.norms W.X W.Y A scalarOne one (ZT.ofNat zero) m zero S) := by
  dsimp only [matrices]
  ipra_enter [hi,hp]
  have t := (h.allOpen.wk.wk.impE hi).impE hp
  ipra_rcases t as ⟨left,right,read,images⟩
  exact .andI left (.andI right (.andI (Fiber.initial_units m aX aY) (.andI read
    (.andI (W.ratios.norms_of_units A m S hp cX qX cY qY)
      (RationalLiftCompression.Lift.charges_of_image hp images)))))

theorem chain_of_units (A : Family)
    (aX : W.X.diagram.A = scalarOne) (cX : W.X.diagram.C = scalarOne) (qX : W.X.q = scalarOne)
    (aY : W.Y.diagram.A = scalarOne) (cY : W.Y.diagram.C = scalarOne) (qY : W.Y.q = scalarOne)
    (h : Γ ⊢[PRAAx] W.unitMatrices a R v m S N) :
    Γ ⊢[PRAAx] chainTests (W.X.chain m) (W.Y.chain m) (W.correction zero) a R
      (A.feeSum zero) v m S N :=
  W.chain_of_norms (W.ratios.empty_inputs A one N).andE₁
    (W.matrices_of_units A aX cX qX aY cY qY h)

end LiftComparison

#print axioms Fiber.initial_units
#print axioms ChainRatios.norms_of_units
#print axioms ChainRatios.empty_inputs
#print axioms Family.each_empty
#print axioms LiftComparison.matrices_of_units
#print axioms LiftComparison.chain_of_units

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
