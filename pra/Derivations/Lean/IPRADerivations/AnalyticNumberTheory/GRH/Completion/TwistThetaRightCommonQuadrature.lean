import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightCommonWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightSuffixComparison

/-! The complete native column on the shared right-endpoint compact quadrature. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightCommonQuadrature

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open ComplexLogarithmRemainder (re)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (subst_radiusPoint)
open GaussianGammaEulerHeadShift (shifted subst_shifted)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (subst_sum)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (distanceBounded)
open TwistThetaGaussianShiftIdentity (piBound)
open TwistThetaRightColumnTail (tail)
open TwistThetaRightCommonInterval (fineStart columnStart columnLength common_interval)
open TwistThetaRightCommonWindow (native_common_window)
open TwistThetaRightCompactVariation (cellError cellErrorDenominator)
open TwistThetaRightDilatedCommonClock (coefficient)
open TwistThetaRightPhase (gridPhase gridData)
open TwistThetaRightRefinement (suffix subst_meshData)
open TwistThetaRightSuffixComparison (native_suffix_against_fine_mesh)
open TwistThetaRightSuffixDilation (suffixError)
open TwistThetaRightTimeKernel (quadrature)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def compactQuadrature (C W E T V j q z t w B : PTm n) : PTm n :=
  let S := fineStart C W
  suffix one S (monus (E*T) one*S) V j q z t (shifted w B) B

/-- The compact quadrature in each full column is independent of the
coefficient index. Only the reciprocal Dirichlet observation and the
error radii retain the index. -/
theorem native_column_against_common_quadrature (C W E T H k j p q z r t w B R : PTm n)
    (hk : Γ ⊢[PRAAx] lt k C) (hW : Γ ⊢[PRAAx] le one W)
    (hE : Γ ⊢[PRAAx] le two E) (hT : Γ ⊢[PRAAx] le one T)
    (hH : Γ ⊢[PRAAx] le (T*(E*fineStart C W)) H)
    (hs : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source (shifted w B) R B E)
    (hj : Γ ⊢[PRAAx] le j one) (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B))
    (mesh : Γ ⊢[PRAAx] le (two*T*C*piBound z) W) :
    let K := succ k
    let S := fineStart C W
    let V := E*S
    let L := columnStart C W k
    let N := columnLength C W E T k
    let D := cellErrorDenominator r t p q V
    let A := cellError r t p q R E T (T*V) K V z
    let compactError := suffixError L N k V*D+(num 15*((N*(K*two))*D+((K*N)*A)*unit r))*V
    let compactDen := (V*D)*(V*unit r)
    let tailDen := T*(K*K)*(E*E)
    Γ ⊢[PRAAx] distanceBounded (quadrature gridPhase H k V j p z (gridData r w B V))
      (qmul (coefficient k r w B) (compactQuadrature C W E T V j q z t w B))
      ((E*E+T)*compactDen+compactError*tailDen) (tailDen*compactDen) := by
  intro K S V L N D A compactError compactDen tailDen
  ipra_rcases (common_interval C W E T H k hk hW hE hT hH) as
    ⟨_, hN, start, width, finish, _⟩
  have hFact : Γ ⊢[PRAAx] le one (fact C) :=
    Common.one_le_of_pos (Primes.fact_pos C)
  have hS : Γ ⊢[PRAAx] le one S := by
    ipra_pos with [hFact, hW] using [S, fineStart]
  have hV : Γ ⊢[PRAAx] le one V := by ipra_pos with [hS, hE] using [V]
  change Γ ⊢[PRAAx] K*L ≐ S at start
  change Γ ⊢[PRAAx] K*N ≐ monus (E*T) one*S at width
  change Γ ⊢[PRAAx] K*(L+N) ≐ T*V at finish
  have bottom : Γ ⊢[PRAAx] le V (E*succ (K*L)) := by
    ipra_le! with [start] using [V]
  have top : Γ ⊢[PRAAx] le (K*(L+N)) (T*V) :=
    le_congr finish.eqSymm (.eqRefl _) (le_refl _)
  have coarseMesh : Γ ⊢[PRAAx] le (two*T*K*piBound z) V := by
    ipra_le! with [hk, mesh, hFact, hE] using [K, V, S, fineStart]
  have fine := native_suffix_against_fine_mesh L N k V j p q z r t w B R E T
    hs hN hV hT hj hw bottom top coarseMesh
  let c := coefficient k r w B
  have read : Γ ⊢[PRAAx] suffix one (K*L) (K*N) V j q z t (shifted w B) B ≐
      compactQuadrature C W E T V j q z t w B := by
    unfold compactQuadrature
    ipra_congr (suffix one (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8))
      with [start, width, Prf.eqRefl V, Prf.eqRefl j, Prf.eqRefl q, Prf.eqRefl z,
        Prf.eqRefl t, Prf.eqRefl (shifted w B), Prf.eqRefl B]
      using [suffix, subst_radiusPoint, subst_meshData, subst_sum, subst_qmul]
  have second : Γ ⊢[PRAAx] distanceBounded (tail gridPhase L N k V j p z (gridData r w B V))
      (qmul c (compactQuadrature C W E T V j q z t w B)) compactError compactDen :=
    distance_congr (.eqRefl _) (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl c) read)
      (.eqRefl _) (.eqRefl _) fine
  have first := native_common_window C W E T H k j p z r w B hk hW hE hT hH hs.andE₁ hj hw
  have hd : Γ ⊢[PRAAx] le one D := GaussianRationalHorner.positive_product _ _
    (GaussianNamedInverseRate.denominator_positive V r t hV)
    (GaussianNamedSmallPerturbationTransport.denominator_positive p q (V*V)
      (by ipra_pos with [hV]))
  have hCompact : Γ ⊢[PRAAx] le one compactDen := by
    ipra_pos with [hV, hd, unit_positive (Γ := Γ) r] using [compactDen]
  have hTail : Γ ⊢[PRAAx] le one tailDen := by ipra_pos with [hT, hE] using [tailDen, K]
  ipra_metric_chain [first, second] with [hCompact, hTail]

#print axioms native_column_against_common_quadrature

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightCommonQuadrature
