import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripMellinDilation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripTimePhase
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightCommonQuadrature

/-! On the common compact window each full complex column separates
into its native (n^{-s}) coefficient and the same Gamma quadrature. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripMellinCommonColumn

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open ComplexLogarithmRemainder (re)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianGammaEulerHeadShift (shifted subst_shifted)
open GaussianRationalDistanceOrder (distance_congr distance_radius_scale distance_triangle_same)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open PolynomialBisection (zle_congr zle_scale_cancel zle_trans)
open TwistThetaGaussianShiftIdentity (piBound)
open TwistThetaRightCommonInterval (fineStart columnStart columnLength common_interval)
open TwistThetaRightCommonQuadrature (compactQuadrature)
open TwistThetaRightCompactVariation (cellError cellErrorDenominator)
open TwistThetaRightDilatedCommonClock (coefficient)
open TwistThetaRightDilatedSuffixAlignment (suffix_against_fine_mesh)
open TwistThetaRightRefinement (suffix subst_meshData)
open TwistThetaStripMellinDilation (namedSuffix named_suffix_dilated dilationError)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A uniform observation cap for the full reciprocal coefficient, at
the exact complex exponent on the strip. -/
theorem strip_coefficient_bound (k r w R B : PTm n)
    (h : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source (shifted w B) R B two) :
    Γ ⊢[PRAAx] bounded (coefficient k r w B) (num 9) one := by
  let s := shifted w B
  let z := shifted s B
  let K := succ k
  have hB := h.andE₂.andE₁.andE₁
  have disk : Γ ⊢[PRAAx] GaussianEulerUpperPowerCoefficients.source z (R+one) B :=
    .andI hB (GaussianGammaEulerShiftLimit.shifted_bound s R B h.andE₂.andE₁.andE₂)
  have zeroBound : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (ZT.ofNat B) := by
    apply zle_of_toZ B
    simp [ZT.toZ_ofNat, Q.mk_zero]
  have margin := zle_trans zeroBound h.andE₂.andE₂
  have sign : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (re s) := by
    apply zle_scale_cancel Common.one_le_two
    exact zle_congr (by simp [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_zero]) rfl margin
  have right : Γ ⊢[PRAAx] zle (ZT.ofNat B) (re z) := by
    apply zle_congr _ _ (PolynomialBisection.zle_add sign (PolynomialBisection.zle_refl (ZT.ofNat B)))
    · simp [ZT.toZ_add,ZT.toZ_ofNat,Q.mk_zero]
    · simp [z, shifted, GaussianGammaEulerHeadLower.translated, GaussianRootAlgebra.re_add,
        GaussianRootAlgebra.re_scale, GaussianRootAlgebra.re_one, ZT.toZ_add, ZT.toZ_ofNat]
  have time : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source z B one K :=
    .andI hB (.andI (le_refl one) (Common.one_le_succ k))
  have norm := TwistThetaStripTimePhase.raw_phase_bound r z (R+one) B one K disk time
    (.orI₂ (.andI right (Common.one_le_succ k)))
  exact bounded_radius_mono _ _ _ _ _ (unit_positive r) (le_refl one)
    (by ipra_le! with [unit_positive (Γ := Γ) r]) norm

/-- The original compact rows of a column compare with its named
coefficient times the same fine Gamma quadrature for every strip point. -/
theorem named_column_against_common_quadrature (C W E T H k j p q z r t w B R : PTm n)
    (hk : Γ ⊢[PRAAx] lt k C) (hW : Γ ⊢[PRAAx] le one W)
    (hE : Γ ⊢[PRAAx] le two E) (hT : Γ ⊢[PRAAx] le one T)
    (hH : Γ ⊢[PRAAx] le (T*(E*fineStart C W)) H)
    (hs : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source (shifted w B) R B E)
    (half : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source (shifted w B) R B two)
    (hj : Γ ⊢[PRAAx] le j one) (mesh : Γ ⊢[PRAAx] le (two*T*C*piBound z) W) :
    let K := succ k
    let V := E*fineStart C W
    let L := columnStart C W k
    let N := columnLength C W E T k
    let D := cellErrorDenominator r t p q V
    let A := cellError r t p q R E T (T*V) K V z
    Γ ⊢[PRAAx] distanceBounded (namedSuffix L N k V j p z r w B)
      (qmul (coefficient k r w B) (compactQuadrature C W E T V j q z t w B))
      ((N*dilationError k V R E T)*D+num 9*((N*(K*two))*D+((K*N)*A)*unit r)) ((V*unit r)*D) := by
  intro K V L N D A
  let S := fineStart C W
  ipra_rcases (common_interval C W E T H k hk hW hE hT hH) as ⟨_, hN, start, width, finish, _⟩
  have hFact := Common.one_le_of_pos (Primes.fact_pos (Γ := Γ) C)
  have hV : Γ ⊢[PRAAx] le one V := by ipra_pos with [hFact,hW,hE] using [V,fineStart]
  change Γ ⊢[PRAAx] K*L ≐ S at start
  change Γ ⊢[PRAAx] K*N ≐ monus (E*T) one*S at width
  change Γ ⊢[PRAAx] K*(L+N) ≐ T*V at finish
  have hK : Γ ⊢[PRAAx] le one K := Common.one_le_succ k
  have bottom : Γ ⊢[PRAAx] le V (E*succ (K*L)) := by ipra_le! with [start] using [V]
  have time : Γ ⊢[PRAAx] le (succ (K*L)) (succ L*K) :=
    le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left (K*L) hK)
  have lower : Γ ⊢[PRAAx] le V (E*(succ L*K)) := le_trans bottom (mul_le_mul_left E time)
  have top : Γ ⊢[PRAAx] le (K*(L+N)) (T*V) := le_congr finish.eqSymm (.eqRefl _) (le_refl (T*V))
  have upper : Γ ⊢[PRAAx] le ((L+N)*K) (T*V) := le_congr (mul_comm K (L+N)) (.eqRefl _) top
  have coarseMesh : Γ ⊢[PRAAx] le (two*T*K*piBound z) V := by
    ipra_le! with [hk,mesh,hFact,hE] using [K,V,S,fineStart]
  have first := named_suffix_dilated L N k V j p z r w B R E T hs hV hj lower upper
  have refined := suffix_against_fine_mesh L N k V j p q z r t w B R E T hs hN hV hT hj bottom top coarseMesh
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _
    (GaussianNamedInverseRate.denominator_positive V r t hV)
    (GaussianNamedSmallPerturbationTransport.denominator_positive p q (V*V) (positive_product _ _ hV hV))
  have hBase := positive_product V (unit r) hV (unit_positive r)
  have den := positive_product _ _ hBase hD
  have second := distance_mul_left_one den (strip_coefficient_bound k r w R B half) refined
  let c := coefficient k r w B
  have read : Γ ⊢[PRAAx] suffix one (K*L) (K*N) V j q z t (shifted w B) B ≐
      compactQuadrature C W E T V j q z t w B := by
    unfold compactQuadrature
    ipra_congr (suffix one (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8))
      with [start, width, .eqRefl V, .eqRefl j, .eqRefl q, .eqRefl z, .eqRefl t, .eqRefl _, .eqRefl B]
      using [suffix, GaussianDominantPairAlgebra.subst_radiusPoint, subst_meshData,
        GaussianRationalFiniteSum.subst_sum, GaussianRationalHorner.subst_qmul]
  exact distance_congr (.eqRefl _) (qmul_congr (.eqRefl c) read) (.eqRefl _) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ den (distance_radius_scale hBase hD first) second)

#print axioms strip_coefficient_bound
#print axioms named_column_against_common_quadrature

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripMellinCommonColumn
