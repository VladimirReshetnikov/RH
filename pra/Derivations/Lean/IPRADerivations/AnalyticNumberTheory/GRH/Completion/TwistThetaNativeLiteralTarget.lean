import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeDirichletTarget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryLiteralTargetMargin

/-! Pay the native character comparison at precisely the length,
character precision and phase clocks of the uniform right schedule. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeLiteralTarget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalMetric (distanceBounded)
open GeneratedExponentTables (count)
open PrimeRemainderTwistOrdinal (table)
open RetainedCharacterDyadicRadius (phaseClock)
open TwistChoiceCount (gammaExponent)
open TwistThetaCharacterAmplitudes (characterData rawCharacterBody)
open TwistThetaGammaStripChart (factorHeight)
open TwistThetaNativeDirichletCofinal (tail_payment)
open TwistThetaNativeDirichletTarget (prefix_to_taylor)
open TwistThetaNativePowerPrefix (rowCost)
open TwistThetaOrdinaryDirichletClockTransfer (characterInputs)
open TwistThetaOrdinaryDirichletTarget (quarterIndex quarter_band)
open TwistThetaOrdinaryLiteralTargetMargin (prefix_funding row_payment)
open TwistThetaOrdinaryMellinDirichletRow (target_coordinate)
open TwistThetaOrdinaryPrefixMargin (prefixErrorDen prefixRawDen)
open TwistThetaOrdinaryUniformRight (uniformSchedule)
open TwistThetaRightDirichletPrefix (dirichletPrefix)
open TwistThetaStripMollifierVertex (phaseNumerator phaseDenominator)
open TwistThetaTableMargin (tableErrorDen)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem row_cost : Γ ⊢[PRAAx] le (rowCost : PTm n) (num 40000) := by
  have h : Γ ⊢[PRAAx] rowCost ≐ (num 39408 : PTm n) := by
    ipra_pow_eq using [rowCost, CharacterRootPhaseCutoffs.productBudget]
  exact le_congr h.eqSymm (.eqRefl _) (by ipra_le!)

theorem prefix_error_at (q o d X k z Y h A D J r : PTm n) (B : ZT n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (cop : Γ ⊢[PRAAx] gcd q d ≐ one) (hqX : Γ ⊢[PRAAx] le q X)
    (hX : Γ ⊢[PRAAx] le (num 768) X) (hk : Γ ⊢[PRAAx] le (num 16) k)
    (heightRoom : Γ ⊢[PRAAx] le (two*(k+one)*(num 12+num 9*h)) X)
    (size : Γ ⊢[PRAAx] le d (pw X (two*k)))
    (threshold : Γ ⊢[PRAAx] le (num 100*pw two (two*gammaExponent (factorHeight h))) (X*X))
    (hD : Γ ⊢[PRAAx] le one D)
    (late : Γ ⊢[PRAAx] le (tableErrorDen one X (factorHeight h)) (unit r))
    (inputs : Γ ⊢[PRAAx] characterInputs (q*d) (entry (table q d) o) J (D+two*A)
      (phaseDenominator D) B.pos B.neg D h) :
    let t := pw X k
    let C := X*X+num 3
    let U := uniformSchedule t z Y C
    let b := phaseDenominator D
    let x := characterData q o U.characterClock U.characterPrecision
    let p := dirichletPrefix rawCharacterBody U.columns d x U.rowClock (phaseNumerator A D B) b
    let L := ap2 RetainedTaylorEvaluationName.nameF r
      (RetainedLocalEvaluatorAgreement.taylorData (q*d) (entry (table q d) o) J (D+two*A) b B.pos B.neg D)
    Γ ⊢[PRAAx] distanceBounded p L one (prefixErrorDen one X (factorHeight h)) := by
  intro t C U b x p L
  let F := prefixRawDen one X (factorHeight h)
  let N := U.columns
  have hb : Γ ⊢[PRAAx] le one b := by ipra_pos with [hD] using [b, phaseDenominator]
  have phase : Γ ⊢[PRAAx] le (phaseClock U.rowClock) U.characterClock :=
    le_trans (le_add_left _ _) (le_add_right _ _)
  ipra_rcases prefix_funding X k z Y h r hX hk heightRoom threshold late as
    ⟨hQ, hF, F₄, Ft, tc, dcut, hN, height⟩
  ipra_rcases quarter_band N hN as ⟨lo, hi⟩
  exact prefix_to_taylor N q o d U.characterClock U.characterPrecision J r U.rowClock
    (phaseNumerator A D B) b (D+two*A) b B.pos B.neg D h F _ (quarterIndex N)
    hq ho hd odd cop phase hb hF hQ (le_refl _) tc (target_coordinate A D B hD) lo hi height
    (tail_payment N q d X k h F (le_trans Common.one_le_two hd.andE₁) (le_trans (by ipra_le!) hX)
      hqX hk size heightRoom F₄ dcut)
    (row_payment t z Y C F rowCost Ft row_cost hN) inputs

#print axioms row_cost
#print axioms prefix_error_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeLiteralTarget
