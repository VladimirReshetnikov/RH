import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryMellinColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightCommonBudget

/-! The full strip columns fit the existing spatial and observation
schedule, with a common bound for the two excised time intervals. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryMellinBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerCompactPowerMajorant (majorant)
open GaussianEulerCompactPowerVariation (lipschitz)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (distanceBounded)
open TwistThetaGaussianShiftIdentity (piBound squareIncrement)
open TwistThetaOrdinaryMellinColumn (endError endDen HeadBound full_column odd_head square_head)
open TwistThetaRightCommonBudget (compactError compactDen)
open TwistThetaRightCommonInterval (fineStart columnStart columnLength common_interval)
open TwistThetaRightCommonQuadrature (compactQuadrature)
open TwistThetaRightCompactVariation (cellError cellErrorDenominator error_mono)
open TwistThetaRightDilatedCommonClock (coefficient)
open TwistThetaRightNamedKernel (namedQuadrature)
open TwistThetaStripMellinDilation (dilationError)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem cell_clock_share (C R E T V r z : PTm n) (hC : Γ ⊢[PRAAx] le C T) :
    let D := cellErrorDenominator r r r r V
    let P := cellError r r r r R E T (T*V) C V z
    Γ ⊢[PRAAx] le ((two*C*majorant R E T)*D) (P*unit r) := by
  intro D P
  let U := unit r
  let M := majorant R E T
  let A := GaussianNamedInverseRate.rateNumerator (lipschitz R E T*C) V r r*
    GaussianNamedSmallPerturbationTransport.budgetDenominator r r (V*V)
  let B := C*(V*U*U)+T*(num 3*(squareIncrement (T*V) C*piBound z)*U*U)
  let F := GaussianNamedInverseRate.rateDenominator V r r
  have room : Γ ⊢[PRAAx] le ((two*T*M)*D) (P*U) :=
    le_of_eq_add (d := (A+M*(B*F))*U) (by
      dsimp only [D,P,U,M,A,B,F,cellError,cellErrorDenominator,
        TwistThetaGaussianParityVariation.errorNumerator, GaussianNamedSmallPerturbationTransport.budgetNumerator,
        GaussianNamedSmallPerturbationTransport.budgetDenominator, GaussianNamedInverseRate.rateDenominator]
      ipra_ring)
  exact le_trans (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (two*M*D) hC)) room

private theorem compact_numerator_mono (C R E T V r z N k : PTm n)
    (hk : Γ ⊢[PRAAx] le (succ k) C) (hCT : Γ ⊢[PRAAx] le C T)
    (hN : Γ ⊢[PRAAx] le N (T*V)) (hKN : Γ ⊢[PRAAx] le (succ k*N) (T*V)) :
    let K := succ k
    let D := cellErrorDenominator r r r r V
    let A := cellError r r r r R E T (T*V) K V z
    let F := (N*dilationError k V R E T)*D+num 9*((N*(K*two))*D+((K*N)*A)*unit r)
    Γ ⊢[PRAAx] le (F*V) (compactError C E T V R r r r r z) := by
  intro K D A F
  let J := T*V
  let U := unit r
  let M := majorant R E T
  let P := cellError r r r r R E T J C V z
  have hA : Γ ⊢[PRAAx] le A P := error_mono r r r r R E T J J K C V z (le_refl J) hk
  have hM : Γ ⊢[PRAAx] le (K*M) (C*M) := mul_le_mul_right M hk
  have hdil : Γ ⊢[PRAAx] le (N*dilationError k V R E T) (J*((two+two*V)+(C*M)*two)) :=
    Common.mul_le_mul hN (add_le_add₂ (le_refl (two+two*V)) (mul_le_mul_right two hM))
  have hRet : Γ ⊢[PRAAx] le (N*(K*two)) (J*two) :=
    le_congr (by dsimp only [K]; ipra_ring) (.eqRefl _) (mul_le_mul_right two hKN)
  let base := J*(two+two*V)*D*V
  let charge := J*(two*C*M)*D*V
  let variation := num 9*((J*two)*D+(J*P)*U)*V
  have lifted : Γ ⊢[PRAAx] le (F*V) ((base+charge)+variation) := by
    have first := mul_le_mul_right D hdil
    have last := mul_le_mul_left (num 9)
      (add_le_add₂ (mul_le_mul_right D hRet) (mul_le_mul_right U (Common.mul_le_mul hKN hA)))
    exact le_congr (.eqRefl _) (by dsimp only [base, charge, variation, J]; ipra_ring)
      (mul_le_mul_right V (add_le_add₂ first last))
  let paid := J*P*U*V
  have room : Γ ⊢[PRAAx] le charge paid :=
    le_congr (by dsimp only [charge]; ipra_ring) (by dsimp only [paid]; ipra_ring)
      (mul_le_mul_right (J*V) (cell_clock_share C R E T V r z hCT))
  have rest : Γ ⊢[PRAAx] le ((base+paid)+variation) (compactError C E T V R r r r r z) := by
    apply le_of_eq_add (d :=
      J*(two*V+num 10*J+(C*(two*V+num 11*J))*two)*D+
        (num 6*((J*two)*D)+num 5*((J*P)*U))*V)
    dsimp only [compactError,base,paid,variation,J,D,U,P]
    ipra_ring
  exact le_trans lifted (le_trans (add_le_add₂ (add_le_add₂ (le_refl _) room) (le_refl _)) rest)

/-- Keep the spatial and rounding budgets on the original mesh E.
Only the discarded head is charged at the separate accuracy U. -/
theorem uniform_column_of_head (C W E T H k j U₀ z r w B R : PTm n)
    (hj : Γ ⊢[PRAAx] le j one) (hU₀ : Γ ⊢[PRAAx] le one U₀)
    (head : HeadBound Γ E U₀ k j r z r w B)
    (hk : Γ ⊢[PRAAx] lt k C) (hW : Γ ⊢[PRAAx] le one W)
    (hE : Γ ⊢[PRAAx] le two E) (hT : Γ ⊢[PRAAx] le one T) (hCT : Γ ⊢[PRAAx] le C T)
    (hH : Γ ⊢[PRAAx] le (T*(E*fineStart C W)) H)
    (up : Γ ⊢[PRAAx] GaussianEulerUpperPowerCoefficients.source w R B)
    (half : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source (shifted w B) R B two)
    (right : Γ ⊢[PRAAx] zle (ComplexLogarithmRemainder.re w) (ZT.ofNat B))
    (mesh : Γ ⊢[PRAAx] le (two*T*C*piBound z) W) :
    let V := E*fineStart C W
    let D := compactDen V r r r r
    let A := compactError C E T V R r r r r z
    let F := T*U₀
    Γ ⊢[PRAAx] distanceBounded (namedQuadrature H k V j r z r w B)
      (qmul (coefficient k r w B) (compactQuadrature C W E T V j r z r w B))
      ((two*T+num 13*U₀)*D+A*F) (F*D) := by
  intro V D A F
  let K := succ k
  let N := columnLength C W E T k
  let L := columnStart C W k
  let M := cellErrorDenominator r r r r V
  let U := unit r
  let E₀ := endError U₀ T K
  let F₀ := endDen U₀ T K
  let G := (V*U)*M
  let A₀ := (N*dilationError k V R E T)*M+
    num 9*((N*(K*two))*M+((K*N)*cellError r r r r R E T (T*V) K V z)*U)
  have hFact : Γ ⊢[PRAAx] le one (fact C) := Common.one_le_of_pos (Primes.fact_pos C)
  have hE' := le_trans Common.one_le_two hE
  have hK := Common.one_le_succ (Γ := Γ) k
  have hV : Γ ⊢[PRAAx] le one V := by ipra_pos with [hE', hW, hFact] using [V, fineStart]
  have hM : Γ ⊢[PRAAx] le one M :=
    positive_product _ _ (GaussianNamedInverseRate.denominator_positive V r r hV)
      (GaussianNamedSmallPerturbationTransport.denominator_positive r r (V*V) (by ipra_pos with [hV]))
  have hG : Γ ⊢[PRAAx] le one G := by ipra_pos with [hV, hM, unit_positive (Γ := Γ) r]
  have hF₀ : Γ ⊢[PRAAx] le one F₀ := by ipra_pos with [hT,hU₀,hK] using [F₀,endDen]
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos with [hV,hM,unit_positive (Γ := Γ) r] using [D,compactDen]
  have hF : Γ ⊢[PRAAx] le one F := by ipra_pos with [hT,hU₀] using [F]
  ipra_rcases common_interval C W E T H k hk hW hE hT hH as ⟨_, _, _, _, finish, _⟩
  have hKN : Γ ⊢[PRAAx] le (K*N) (T*V) := by
    change Γ ⊢[PRAAx] K*(L+N) ≐ T*V at finish
    exact le_congr (.eqRefl _) finish (mul_le_mul_left K (le_add_left N L))
  have hN : Γ ⊢[PRAAx] le N (T*V) :=
    le_trans (le_congr (one_mul N) (.eqRefl _) (mul_le_mul_right N hK)) hKN
  have compact : Γ ⊢[PRAAx] le (A₀*V) A := compact_numerator_mono C R E T V r z N k hk hCT hN hKN
  have square := positive_product _ _ hK hK
  have cut : Γ ⊢[PRAAx] le (E₀*F) ((two*T+num 13*U₀)*F₀) := by
    let sc (a : PTm n) := Groth.ι (IPRA.Q.mk Γ a)
    ipra_le 13*sc U₀*sc T*sc U₀*sl square using
      dsimp only [E₀,F,F₀,K,endError,endDen,sc]
      ipra_simps
      ring
  have raw : Γ ⊢[PRAAx] distanceBounded (namedQuadrature H k V j r z r w B)
      (qmul (coefficient k r w B) (compactQuadrature C W E T V j r z r w B)) (E₀*G+A₀*F₀) (F₀*G) :=
    full_column C W E T H k j U₀ r r z r r w B R hj hU₀ head hk hW hE hT hCT hH up half right mesh
  apply distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hF₀ hG) (positive_product _ _ hF hD) _ raw
  have cuts := mul_le_mul_right (G*D) cut
  have crumbs := mul_le_mul_right (F*F₀*G) compact
  exact le_congr (by dsimp only [D,G,M,U,compactDen]; ipra_ring)
    (by ipra_ring) (add_le_add₂ cuts crumbs)

/-- Use the ordinary full complex column with the same uniform compact
error bound as the earlier right-edge construction. -/
theorem uniform_column (C W E T H k z r w B R : PTm n)
    (hk : Γ ⊢[PRAAx] lt k C) (hW : Γ ⊢[PRAAx] le one W)
    (hE : Γ ⊢[PRAAx] le two E) (hT : Γ ⊢[PRAAx] le one T) (hCT : Γ ⊢[PRAAx] le C T)
    (hH : Γ ⊢[PRAAx] le (T*(E*fineStart C W)) H)
    (up : Γ ⊢[PRAAx] GaussianEulerUpperPowerCoefficients.source w R B)
    (half : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source (shifted w B) R B two)
    (right : Γ ⊢[PRAAx] zle (ComplexLogarithmRemainder.re w) (ZT.ofNat B))
    (mesh : Γ ⊢[PRAAx] le (two*T*C*piBound z) W) :
    let V := E*fineStart C W
    let D := compactDen V r r r r
    let A := compactError C E T V R r r r r z
    let F := T*E
    Γ ⊢[PRAAx] distanceBounded (namedQuadrature H k V one r z r w B)
      (qmul (coefficient k r w B) (compactQuadrature C W E T V one r z r w B))
      ((two*T+num 13*E)*D+A*F) (F*D) :=
  uniform_column_of_head C W E T H k one E z r w B R (le_refl one) (le_trans Common.one_le_two hE)
    (odd_head E k r z r w R B (le_trans Common.one_le_two hE) half) hk hW hE hT hCT hH up half right mesh

/-- Uniform column comparison for any inducing parity on the enlarged window. -/
theorem uniform_square_column (C W E T H k j U z r w B R : PTm n)
    (hj : Γ ⊢[PRAAx] le j one) (hU : Γ ⊢[PRAAx] le one U)
    (paid : Γ ⊢[PRAAx] le ((num 120*U)*(num 120*U)) E)
    (hk : Γ ⊢[PRAAx] lt k C) (hW : Γ ⊢[PRAAx] le one W)
    (hE : Γ ⊢[PRAAx] le two E) (hT : Γ ⊢[PRAAx] le one T) (hCT : Γ ⊢[PRAAx] le C T)
    (hH : Γ ⊢[PRAAx] le (T*(E*fineStart C W)) H)
    (up : Γ ⊢[PRAAx] GaussianEulerUpperPowerCoefficients.source w R B)
    (half : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.source (shifted w B) R B two)
    (right : Γ ⊢[PRAAx] zle (ComplexLogarithmRemainder.re w) (ZT.ofNat B))
    (mesh : Γ ⊢[PRAAx] le (two*T*C*piBound z) W) :
    let V := E*fineStart C W
    let D := compactDen V r r r r
    let A := compactError C E T V R r r r r z
    let F := T*U
    Γ ⊢[PRAAx] distanceBounded (namedQuadrature H k V j r z r w B)
      (qmul (coefficient k r w B) (compactQuadrature C W E T V j r z r w B))
      ((two*T+num 13*U)*D+A*F) (F*D) :=
  uniform_column_of_head C W E T H k j U z r w B R hj hU
    (square_head E U k j r z r w R B hj hU paid half) hk hW hE hT hCT hH up half right mesh

#print axioms uniform_square_column
#print axioms uniform_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryMellinBudget
