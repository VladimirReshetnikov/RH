import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightCommonQuadrature

/-! Uniform column errors for the native right-edge quadrature. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightCommonBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open ComplexLogarithmRemainder (re)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (distanceBounded)
open TwistThetaGaussianShiftIdentity (piBound)
open TwistThetaRightCommonInterval (fineStart columnStart columnLength common_interval)
open TwistThetaRightCommonQuadrature (compactQuadrature native_column_against_common_quadrature)
open TwistThetaRightCompactVariation (cellError cellErrorDenominator error_mono)
open TwistThetaRightDilatedCommonClock (coefficient)
open TwistThetaRightPhase (gridPhase gridData)
open TwistThetaRightSuffixDilation (suffixError)
open TwistThetaRightTimeKernel (quadrature)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def compactError (C E T V R r t p q z : PTm n) : PTm n :=
  let J := T*V
  let D := cellErrorDenominator r t p q V
  let A := cellError r t p q R E T J C V z
  let stages := J*(two*V+num 10*J+(two+two*V)*V+(C*(two*V+num 11*J))*two)
  stages*D+(num 15*((J*two)*D+(J*A)*unit r))*V

def compactDen (V r t p q : PTm n) : PTm n :=
  (V*cellErrorDenominator r t p q V)*(V*unit r)

private theorem compact_error_mono (C E T V R r t p q z L N k : PTm n)
    (hk : Γ ⊢[PRAAx] le (succ k) C) (hJ : Γ ⊢[PRAAx] le (L+N) (T*V))
    (hEnd : Γ ⊢[PRAAx] (succ k*(L+N) ≐ T*V)) :
    let K := succ k
    let D := cellErrorDenominator r t p q V
    let A := cellError r t p q R E T (T*V) K V z
    Γ ⊢[PRAAx] le (suffixError L N k V*D+(num 15*((N*(K*two))*D+((K*N)*A)*unit r))*V)
      (compactError C E T V R r t p q z) := by
  intro K D A
  let J := T*V
  let P := cellError r t p q R E T J C V z
  have hN : Γ ⊢[PRAAx] le N J := by ipra_le! with [hJ] using [J]
  have hNK : Γ ⊢[PRAAx] le (K*N) J := by ipra_le! with [hEnd] using [K, J]
  have hJK : Γ ⊢[PRAAx] le ((L+N)*K) J := by ipra_le! with [hEnd] using [K, J]
  have hA : Γ ⊢[PRAAx] le A P := error_mono r t p q R E T J J K C V z (le_refl J) hk
  have old : Γ ⊢[PRAAx] le (suffixError L N k V)
      (J*(two*V+num 10*J+(two+two*V)*V+(C*(two*V+num 11*J))*two)) := by
    unfold suffixError
    ipra_le! with [hN, hJ, hk, hJK] using [K, J]
  have mesh : Γ ⊢[PRAAx] le (N*(K*two)) (J*two) := by ipra_le! with [hNK]
  change Γ ⊢[PRAAx] le
    (suffixError L N k V*D+(num 15*((N*(K*two))*D+((K*N)*A)*unit r))*V)
    (J*(two*V+num 10*J+(two+two*V)*V+(C*(two*V+num 11*J))*two)*D+
      (num 15*((J*two)*D+(J*P)*unit r))*V)
  exact add_le_add₂ (mul_le_mul_right _ old) (mul_le_mul_right _
    (mul_le_mul_left _ (add_le_add₂ (mul_le_mul_right _ mesh)
      (mul_le_mul_right _ (Common.mul_le_mul hNK hA)))))

/-- The original refinement and stage errors admit one bound for the entire
coefficient prefix, allowing a finite sum at a single denominator. -/
theorem native_uniform_column (C W E T H k j p q z r t w B R : PTm n)
    (hk : Γ ⊢[PRAAx] lt k C) (hW : Γ ⊢[PRAAx] le one W)
    (hE : Γ ⊢[PRAAx] le two E) (hT : Γ ⊢[PRAAx] le one T)
    (hH : Γ ⊢[PRAAx] le (T*(E*fineStart C W)) H)
    (hs : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source (shifted w B) R B E)
    (hj : Γ ⊢[PRAAx] le j one) (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B))
    (mesh : Γ ⊢[PRAAx] le (two*T*C*piBound z) W) :
    let V := E*fineStart C W
    let U := compactError C E T V R r t p q z
    let D := compactDen V r t p q
    let F := T*(E*E)
    Γ ⊢[PRAAx] distanceBounded (quadrature gridPhase H k V j p z (gridData r w B V))
      (qmul (coefficient k r w B) (compactQuadrature C W E T V j q z t w B))
      ((E*E+T)*D+U*F) (F*D) := by
  intro V U D F
  let K := succ k
  let L := columnStart C W k
  let N := columnLength C W E T k
  let G := T*(K*K)*(E*E)
  let J := T*V
  let d := cellErrorDenominator r t p q V
  let a := cellError r t p q R E T J K V z
  let Bk := suffixError L N k V*d+(num 15*((N*(K*two))*d+((K*N)*a)*unit r))*V
  ipra_rcases (common_interval C W E T H k hk hW hE hT hH) as ⟨_, _, _, _, finish, _⟩
  change Γ ⊢[PRAAx] K*(L+N) ≐ J at finish
  have hJ : Γ ⊢[PRAAx] le (L+N) J := by ipra_le! with [finish] using [K]
  have hUp : Γ ⊢[PRAAx] le Bk U := compact_error_mono C E T V R r t p q z L N k hk hJ finish
  have raw := native_column_against_common_quadrature C W E T H k j p q z r t w B R
    hk hW hE hT hH hs hj hw mesh
  have hFact : Γ ⊢[PRAAx] le one (fact C) := Common.one_le_of_pos (Primes.fact_pos C)
  have hV : Γ ⊢[PRAAx] le one V := by ipra_pos with [hE, hW, hFact] using [V, fineStart]
  have hd : Γ ⊢[PRAAx] le one d := positive_product _ _
    (GaussianNamedInverseRate.denominator_positive V r t hV)
    (GaussianNamedSmallPerturbationTransport.denominator_positive p q (V*V) (by ipra_pos with [hV]))
  have hD : Γ ⊢[PRAAx] le one D := by
    ipra_pos with [hd, hV, unit_positive (Γ := Γ) r] using [D, compactDen]
  have hG : Γ ⊢[PRAAx] le one (G*D) := by ipra_pos with [hT, hE, hD] using [G, K]
  have hF : Γ ⊢[PRAAx] le one (F*D) := by ipra_pos with [hT, hE, hD] using [F]
  have factor : Γ ⊢[PRAAx] le F G := by ipra_le! using [F, G, K]
  have pay : Γ ⊢[PRAAx] le (((E*E+T)*D+Bk*G)*(F*D)) (((E*E+T)*D+U*F)*(G*D)) := by
    exact le_congr (by ipra_ring) (by ipra_ring)
      (add_le_add₂ (mul_le_mul_left ((E*E+T)*D*D) factor) (mul_le_mul_left (F*G*D) hUp))
  exact distance_radius_mono _ _ _ _ _ _ hG hF pay raw

#print axioms native_uniform_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightCommonBudget
