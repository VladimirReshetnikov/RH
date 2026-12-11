import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripMellinHead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripMellinCommonColumn

/-! A complete literal ordinary Mellin column agrees with the native
complex Dirichlet observation times the common compact Gamma quadrature. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryMellinColumn

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open ComplexLogarithmRemainder (re)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalHorner (qadd qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qadd_sub_cancel qsub_congr)
open GaussianReciprocalHorner (qadd_commutative)
open GaussianReconstructionRoots (distance_triangle)
open TwistThetaGaussianShiftIdentity (piBound)
open TwistThetaRightCommonInterval (fineStart columnStart columnLength common_interval)
open TwistThetaRightCommonQuadrature (compactQuadrature)
open TwistThetaRightCompactVariation (cellError cellErrorDenominator)
open TwistThetaRightDilatedCommonClock (coefficient)
open TwistThetaRightNamedKernel (namedBody namedData namedQuadrature subst_namedData)
open TwistThetaStripMellinColumnEnds (ordinary_column_head column_tail)
open TwistThetaStripMellinCommonColumn (named_column_against_common_quadrature)
open TwistThetaStripMellinDilation (namedSuffix dilationError)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def endError (E T K : PTm n) : PTm n := num 13*E+two*(T*(K*K))
def endDen (E T K : PTm n) : PTm n := (T*(K*K))*E

/-- A bound for the prefix omitted when the column is dilated by k+1.
U measures the accuracy and may be smaller than the reciprocal cutoff E. -/
def HeadBound (Γ : List (Fm PTm n)) (E U k j p z r w B : PTm n) : Prop :=
  ∀ L V, (Γ ⊢[PRAAx] le one L) → (Γ ⊢[PRAAx] le one V) →
    (Γ ⊢[PRAAx] E*(succ k*L) ≐ V) →
    (Γ ⊢[PRAAx] bounded (namedQuadrature L k V j p z r w B) two U)

theorem odd_head (E k p z r w R B : PTm n)
    (hE : Γ ⊢[PRAAx] le one E)
    (half : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source (shifted w B) R B two) :
    HeadBound Γ E E k one p z r w B := by
  intro L V _ hV scale
  have small : Γ ⊢[PRAAx] le L V :=
    le_congr (one_mul L) ((mul_assoc E (succ k) L).eqTrans scale)
      (mul_le_mul_right L (positive_product _ _ hE (Common.one_le_succ k)))
  exact bounded_radius_mono _ _ _ _ _ hV hE (le_congr (by ipra_ring) (congrMul (.eqRefl two) scale)
    (le_refl _)) (ordinary_column_head L k V p z r w R B half hV small)

/-- A single square allowance pays the head for every column of either parity. -/
theorem square_head (E U k j p z r w R B : PTm n)
    (hj : Γ ⊢[PRAAx] le j one) (hU : Γ ⊢[PRAAx] le one U)
    (paid : Γ ⊢[PRAAx] le ((num 120*U)*(num 120*U)) E)
    (half : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source (shifted w B) R B two) :
    HeadBound Γ E U k j p z r w B := by
  intro L V hL _ scale
  have hP : Γ ⊢[PRAAx] le one (num 120*U) := by ipra_pos with [hU]
  have cut := le_trans paid (le_congr (Common.mul_one_right E) (.eqRefl _)
    (mul_le_mul_left E (Common.one_le_succ k)))
  exact bounded_radius_mono _ _ _ _ _ hP hU (by ipra_le!)
    (TwistThetaStripMellinHead.column_head L k V j p z r w R B (E*succ k) (num 120*U) hj hL hP
      ((mul_assoc E (succ k) L).eqTrans scale) cut half)

theorem column_window (C W E T H k j U p z r w R B : PTm n)
    (hj : Γ ⊢[PRAAx] le j one) (hU : Γ ⊢[PRAAx] le one U)
    (head : HeadBound Γ E U k j p z r w B)
    (hk : Γ ⊢[PRAAx] lt k C) (hW : Γ ⊢[PRAAx] le one W)
    (hE : Γ ⊢[PRAAx] le two E) (hT : Γ ⊢[PRAAx] le one T) (long : Γ ⊢[PRAAx] le C T)
    (hH : Γ ⊢[PRAAx] le (T*(E*fineStart C W)) H)
    (up : Γ ⊢[PRAAx] GaussianEulerUpperPowerCoefficients.source w R B)
    (right : Γ ⊢[PRAAx] zle (re w) (ZT.ofNat B)) :
    let K := succ k
    let V := E*fineStart C W
    let L := columnStart C W k
    let N := columnLength C W E T k
    Γ ⊢[PRAAx] distanceBounded (namedQuadrature H k V j p z r w B)
      (namedSuffix L N k V j p z r w B) (endError U T K) (endDen U T K) := by
  intro K V L N
  let S := fineStart C W
  let M := monus H (L+N)
  let D := T*(K*K)
  let y := namedData k V j p z r w B
  let compact := namedSuffix L N k V j p z r w B
  let later := namedSuffix (L+N) M k V j p z r w B
  ipra_rcases common_interval C W E T H k hk hW hE hT hH as ⟨hL, _, start, _, finish, length⟩
  have hK : Γ ⊢[PRAAx] le one K := Common.one_le_succ k
  have hE₁ := le_trans Common.one_le_two hE
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos with [hT,hK] using [D]
  have hV : Γ ⊢[PRAAx] le one V := by
    have hFact := Common.one_le_of_pos (Primes.fact_pos (Γ := Γ) C)
    ipra_pos with [hE₁,hFact,hW] using [V,fineStart]
  change Γ ⊢[PRAAx] K*L ≐ S at start
  change Γ ⊢[PRAAx] K*(L+N) ≐ T*V at finish
  have scale : Γ ⊢[PRAAx] E*(K*L) ≐ V := congrMul (.eqRefl E) start
  have large : Γ ⊢[PRAAx] le V (L+N) :=
    Common.mul_cancel_le hK (le_congr (.eqRefl _) finish.eqSymm (mul_le_mul_right V (le_trans hk long)))
  have hEnd := le_trans hV large
  have hTill : Γ ⊢[PRAAx] le one (pw K (num 3)*(L+N)) := by ipra_pos with [hK,hEnd]
  have headSmall := head L V hL hV scale
  have tail := column_tail (L+N) M k V j p z r w R B hj up hV right large
  have tailDen : Γ ⊢[PRAAx] pw K (num 3)*(L+N) ≐ V*D :=
    ((by ipra_pow_eq : Γ ⊢[PRAAx] pw K (num 3)*(L+N) ≐ (K*K)*(K*(L+N))).eqTrans
      (congrMul (.eqRefl (K*K)) finish)).eqTrans (by unfold D; ipra_ring)
  have tailPay : Γ ⊢[PRAAx] le ((num 13*V)*D) (num 13*(pw K (num 3)*(L+N))) :=
    le_congr (by ipra_ring) (congrMul (.eqRefl _) tailDen.eqSymm) (le_refl _)
  have tailSmall := bounded_radius_mono _ _ _ _ _ hTill hD tailPay tail
  have splitLater : Γ ⊢[PRAAx] namedQuadrature H k V j p z r w B ≐
      qadd (namedQuadrature (L+N) k V j p z r w B) later := by
    have full : Γ ⊢[PRAAx] namedQuadrature H k V j p z r w B ≐
        namedQuadrature ((L+N)+M) k V j p z r w B := by
      ipra_congr (namedQuadrature (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
        with [length, .eqRefl k, .eqRefl V, .eqRefl j, .eqRefl p, .eqRefl z, .eqRefl r, .eqRefl w, .eqRefl B]
        using [namedQuadrature, GaussianRationalFiniteSum.subst_sum, subst_namedData]
    exact full.eqTrans (by ipra_qsum_split (L+N) M using [namedQuadrature, later, namedSuffix])
  have splitHead : Γ ⊢[PRAAx] namedQuadrature (L+N) k V j p z r w B ≐
      qadd (namedQuadrature L k V j p z r w B) compact := by
    ipra_qsum_split L N using [namedQuadrature, compact, namedSuffix]
  have cancelLater := (qsub_congr splitLater (.eqRefl (sum namedBody (L+N) y))).eqTrans
    (qadd_sub_cancel (sum namedBody (L+N) y) later (sum_canonical (offB namedBody) M (pairT (L+N) y)))
  have cancelHead := (qsub_congr
    (splitHead.eqTrans (qadd_commutative (sum namedBody L y) compact)) (.eqRefl compact)).eqTrans
    (qadd_sub_cancel compact (sum namedBody L y) (sum_canonical namedBody L y))
  exact distance_triangle _ _ _ _ _ _ _ hD hU
    (bound_congr cancelLater.eqSymm (.eqRefl _) (.eqRefl _) tailSmall)
    (bound_congr cancelHead.eqSymm (.eqRefl _) (.eqRefl _) headSmall)

theorem full_column (C W E T H k j U p q z r t w B R : PTm n)
    (hj : Γ ⊢[PRAAx] le j one) (hU : Γ ⊢[PRAAx] le one U)
    (head : HeadBound Γ E U k j p z r w B)
    (hk : Γ ⊢[PRAAx] lt k C) (hW : Γ ⊢[PRAAx] le one W)
    (hE : Γ ⊢[PRAAx] le two E) (hT : Γ ⊢[PRAAx] le one T) (long : Γ ⊢[PRAAx] le C T)
    (hH : Γ ⊢[PRAAx] le (T*(E*fineStart C W)) H)
    (up : Γ ⊢[PRAAx] GaussianEulerUpperPowerCoefficients.source w R B)
    (half : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source (shifted w B) R B two)
    (right : Γ ⊢[PRAAx] zle (re w) (ZT.ofNat B))
    (mesh : Γ ⊢[PRAAx] le (two*T*C*piBound z) W) :
    let K := succ k
    let V := E*fineStart C W
    let N := columnLength C W E T k
    let D := cellErrorDenominator r t p q V
    let A := cellError r t p q R E T (T*V) K V z
    let compactError := (N*dilationError k V R E T)*D+num 9*((N*(K*two))*D+((K*N)*A)*unit r)
    let compactDen := (V*unit r)*D
    Γ ⊢[PRAAx] distanceBounded (namedQuadrature H k V j p z r w B)
      (qmul (coefficient k r w B) (compactQuadrature C W E T V j q z t w B))
      (endError U T K*compactDen+compactError*endDen U T K) (endDen U T K*compactDen) := by
  intro K V N D A compactError compactDen
  have hE₁ := le_trans Common.one_le_two hE
  have hK : Γ ⊢[PRAAx] le one K := Common.one_le_succ k
  have hV : Γ ⊢[PRAAx] le one V := by
    have hFact := Common.one_le_of_pos (Primes.fact_pos (Γ := Γ) C)
    ipra_pos with [hE₁,hFact,hW] using [V,fineStart]
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _
    (GaussianNamedInverseRate.denominator_positive V r t hV)
    (GaussianNamedSmallPerturbationTransport.denominator_positive p q (V*V) (positive_product _ _ hV hV))
  have hCompact := positive_product _ _ (positive_product V (unit r) hV (unit_positive r)) hD
  have hEnds : Γ ⊢[PRAAx] le one (endDen U T K) := by ipra_pos with [hK,hT,hU] using [endDen]
  have disk := half.andE₂.andE₁
  have src : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source (shifted w B) R B E :=
    .andI disk.andE₁ (.andI hE₁ disk.andE₂)
  have drop := column_window C W E T H k j U p z r w R B hj hU head hk hW hE hT long hH up right
  have core := named_column_against_common_quadrature C W E T H k j p q z r t w B R hk hW hE hT hH
    src half hj mesh
  exact distance_triangle _ _ _ _ _ _ _ hEnds hCompact drop core

/-- Removing the times below (1/(E n)) and above (T/n) from
the literal column costs at most (2/E+13/(Tn^2)). -/
theorem ordinary_column_window (C W E T H k p z r w R B : PTm n)
    (hk : Γ ⊢[PRAAx] lt k C) (hW : Γ ⊢[PRAAx] le one W)
    (hE : Γ ⊢[PRAAx] le two E) (hT : Γ ⊢[PRAAx] le one T) (long : Γ ⊢[PRAAx] le C T)
    (hH : Γ ⊢[PRAAx] le (T*(E*fineStart C W)) H)
    (up : Γ ⊢[PRAAx] GaussianEulerUpperPowerCoefficients.source w R B)
    (half : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source (shifted w B) R B two)
    (right : Γ ⊢[PRAAx] zle (re w) (ZT.ofNat B)) :
    let K := succ k
    let V := E*fineStart C W
    let L := columnStart C W k
    let N := columnLength C W E T k
    Γ ⊢[PRAAx] distanceBounded (namedQuadrature H k V one p z r w B)
      (namedSuffix L N k V one p z r w B) (endError E T K) (endDen E T K) :=
  column_window C W E T H k one E p z r w R B (le_refl one) (le_trans Common.one_le_two hE)
    (odd_head E k p z r w R B (le_trans Common.one_le_two hE) half) hk hW hE hT long hH up right

/-- Compare the entire original ordinary column, including both omitted
ends, to the full complex reciprocal coefficient times the common
compact Gamma observation. -/
theorem ordinary_full_column (C W E T H k p q z r t w B R : PTm n)
    (hk : Γ ⊢[PRAAx] lt k C) (hW : Γ ⊢[PRAAx] le one W)
    (hE : Γ ⊢[PRAAx] le two E) (hT : Γ ⊢[PRAAx] le one T) (long : Γ ⊢[PRAAx] le C T)
    (hH : Γ ⊢[PRAAx] le (T*(E*fineStart C W)) H)
    (up : Γ ⊢[PRAAx] GaussianEulerUpperPowerCoefficients.source w R B)
    (half : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source (shifted w B) R B two)
    (right : Γ ⊢[PRAAx] zle (re w) (ZT.ofNat B))
    (mesh : Γ ⊢[PRAAx] le (two*T*C*piBound z) W) :
    let K := succ k
    let V := E*fineStart C W
    let N := columnLength C W E T k
    let D := cellErrorDenominator r t p q V
    let A := cellError r t p q R E T (T*V) K V z
    let compactError := (N*dilationError k V R E T)*D+num 9*((N*(K*two))*D+((K*N)*A)*unit r)
    let compactDen := (V*unit r)*D
    Γ ⊢[PRAAx] distanceBounded (namedQuadrature H k V one p z r w B)
      (qmul (coefficient k r w B) (compactQuadrature C W E T V one q z t w B))
      (endError E T K*compactDen+compactError*endDen E T K) (endDen E T K*compactDen) :=
  full_column C W E T H k one E p q z r t w B R (le_refl one) (le_trans Common.one_le_two hE)
    (odd_head E k p z r w R B (le_trans Common.one_le_two hE) half) hk hW hE hT long hH up half right mesh

#print axioms square_head
#print axioms full_column
#print axioms ordinary_column_window
#print axioms ordinary_full_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryMellinColumn
