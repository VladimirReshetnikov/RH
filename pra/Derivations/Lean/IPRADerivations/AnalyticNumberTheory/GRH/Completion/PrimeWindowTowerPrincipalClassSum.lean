import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerCharactersSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerPrincipalLevel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerPrincipalColumn

/-!
# The class sum near one through the logarithmic derivatives of all characters

The level is `q = M^e` with `2 ≤ M`, `4 ∣ M`, `2 ≤ e`; the vertex is
`z = centeredVertex J b H a j` on the dyadic mesh `b = 2^β`, in the disk of radius `1/N` about
`1`, with gap `g` (real part at least `1 + 1/g`).

* `class_sum_with_principal`: if the principal Euler prefix of the base level `M` is within
  `A'/D'` of a number `P`, then the von Mangoldt sum over the class one modulo `M^e`, scaled by
  the number of characters, is within the error of
  `PrimeWindowTowerCharactersSum.class_sum_near_one` plus `A'/D'` of `characterSum q J k z + P`.
  The principal prefix of the level `M^e` is that of the base
  (`PrimeWindowTowerPrincipalLevel.euler_prefix_level`).
* `class_sum_through_log_derivatives`: the same with
  `P = principalModel M J (reportStage M J u) z = 1/(z-c) - G'(z)/G(z)`, the pole minus the
  logarithmic derivative of the pole-corrected principal function of the base level, supplied by
  `PrimeWindowTowerPrincipalColumn.principal_column_at_vertex`. The cutoff is the gap cutoff
  `X = cutoff g t`.

The second statement has no hypothesis about a value of an `L`-function, of a Taylor table or of a
finite sum: its hypotheses are the conditions on the base, the geometric conditions on the vertex
(`gap`, `withinAxis`, `outsideAxis`), and inequalities between the cutoff, the mesh, the
precisions, the clocks and the stages.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerPrincipalClassSum

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GeneratedExponentTables (count)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDyadicHyperbolaTail (thresholdAt)
open GaussianDyadicRowTail (cutoff)
open GaussianNameArithmetic (sum_distance)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (positive_product qadd)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianReconstructionRoots (distance_triangle)
open PrimeRemainderEulerCharacterFubini (parameters)
open PrimeRemainderComplexFiniteEuler (weightData weightBody)
open PrimeRemainderPrincipalLogDerivative (reportStage)
open PrimeRemainderPrincipalRealDerivative (meshError)
open PrimeRemainderPrincipalRealLogDerivative (collarScale poleDenominator)
open PrincipalPrescribedCofinalComparison (length phaseFloor weightFloor)
open PrincipalRightUniformDerivative (derivativeCap)
open PrincipalRightVaryingMomentProduct (phaseClock)
open PrincipalRightVaryingMomentRetiming (eulerPrefix)
open PrincipalTaylorStageAgreement (queryStage)
open QuadraticRightBoxGrid (centeredVertex)
open RawCharacterDyadicRate (gap)
open RawCharacterFractionalLogName (tailIndex characterClock)
open RawCharacterFractionalLogTail (stage)
open RetainedAxisGridDistance (withinAxis)
open RetainedCharacterColumnCancellation (columnPrecision)
open RetainedTaylorDegreeBudget (outerNumerator magnitude)
open RetainedVaryingEulerCutoffClock (clock_accepts_floor cutoffClock cutoff_clock_valid)
open RetainedVaryingEulerLogTail (rate mass)
open RetainedVaryingEulerProduct (errorDenominator errorNumerator threshold)
open PrimeWindowTowerCharactersSum (characterSum class_sum_near_one)
open PrimeWindowTowerGuard (guardThreshold)
open PrimeWindowTowerGuardStage (uniformStage)
open PrimeWindowTowerIncrementEulerHead (clockFloor)
open PrimeWindowTowerIncrementMesh (meshPrecision)
open PrimeWindowTowerIncrementMeshThreshold (meshThreshold)
open PrimeWindowTowerOrthogonality (progressionBody)
open PrimeWindowTowerPrincipalColumn (outsideAxis principalModel principal_column_at_vertex)
open PrimeWindowTowerPrincipalLevel (euler_prefix_level)
open PrimeWindowTowerPrincipalValue (tailCost witnessLength)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The class sum with a principal comparison.** The hypothesis `principal` compares the
principal Euler prefix of the base level `M` with a number `P`; the conclusion compares the
von Mangoldt sum over the class one modulo `M^e` with `characterSum + P`. -/
theorem class_sum_with_principal (σ β X E M A e J k a g H j c l floor p N s B P A' D' : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd (two*two) M) (he : Γ ⊢[PRAAx] le two e)
    (ha : Γ ⊢[PRAAx] lt (unit β) a) (hr : Γ ⊢[PRAAx] le a (num 4*unit β))
    (hj : Γ ⊢[PRAAx] lt j (two*(unit β*H))) (hH : Γ ⊢[PRAAx] le H (num 8))
    (hE : Γ ⊢[PRAAx] le one E)
    (hg : Γ ⊢[PRAAx] le one g) (hgb : Γ ⊢[PRAAx] le g (unit β))
    (hgap : Γ ⊢[PRAAx] gap g a (unit β))
    (hXE : Γ ⊢[PRAAx] le (threshold (unit β) E) X)
    (hX0 : Γ ⊢[PRAAx] le (stage (tailIndex σ zero (unit β)) zero (unit β)) X)
    (hX1 : Γ ⊢[PRAAx] le (stage (tailIndex σ one g) one g) X)
    (hXB : Γ ⊢[PRAAx] le X (unit B))
    (hc : Γ ⊢[PRAAx] le (characterClock p) c)
    (hcs : Γ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision (pw M e) s)) c)
    (hfloor : Γ ⊢[PRAAx] le (clockFloor σ (meshPrecision σ β) (unit β)) floor)
    (hp : Γ ⊢[PRAAx] le (clockFloor σ (meshPrecision σ β) (unit β)) p)
    (hpβ : Γ ⊢[PRAAx] le (β+β) p)
    (hl : Γ ⊢[PRAAx] le (clockFloor σ (meshPrecision σ β) (unit β)) l)
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock (meshPrecision σ β)) k)
    (hkGuard : Γ ⊢[PRAAx] le (uniformStage M e J (unit β)) k)
    (large : Γ ⊢[PRAAx] le (meshThreshold σ g) β)
    (taylor : Γ ⊢[PRAAx] le
      (magnitude (pw M e) J*outerNumerator J*outerNumerator J*outerNumerator J*unit σ) (unit β))
    (level : Γ ⊢[PRAAx] le (pw M e) (pw N A))
    (hN : Γ ⊢[PRAAx] le (guardThreshold M A) N)
    (near : Γ ⊢[PRAAx] withinAxis (unit β) H a j N)
    (hs : Γ ⊢[PRAAx] le (num 8*N) (unit σ))
    (hD' : Γ ⊢[PRAAx] le one D')
    (principal : Γ ⊢[PRAAx] distanceBounded
      (eulerPrefix M l (cutoffClock X floor p a (unit β) j (unit β*H) (unit β)) p a (unit β) j
        (unit β*H) (unit β) X zero) P A' D') :
    let q := pw M e
    let b := unit β
    let K := cutoffClock X floor p a b j (b*H) b
    let z := centeredVertex J b H a j
    Γ ⊢[PRAAx] distanceBounded (qadd (characterSum q J k z) P)
      (sum (progressionBody weightBody) X (parameters q c (weightData l K p a b j (b*H) b)))
      (A'*((errorDenominator l p E*unit σ)*unit s)+
        ((count q*(((two*N)*errorNumerator X l p E)*unit σ+
            (num 7*(two*N)+RetainedTaylorUniformDerivativeBound.derivativeCap q J*
              ((two*N)*N*num 4))*errorDenominator l p E))*unit s+
          (X*(B*num 3))*(errorDenominator l p E*unit σ))*D')
      (D'*((errorDenominator l p E*unit σ)*unit s)) := by
  intro q b K z
  let CS := characterSum q J k z
  let Eq := eulerPrefix q l K p a b j (b*H) b X zero
  let EM := eulerPrefix M l K p a b j (b*H) b X zero
  let Dcs := (errorDenominator l p E*unit σ)*unit s
  have hDcs : Γ ⊢[PRAAx] le one Dcs :=
    positive_product _ _
      (positive_product _ _
        (positive_product E (unit p*unit l) hE
          (positive_product _ _ (unit_positive p) (unit_positive l)))
        (unit_positive σ))
      (unit_positive s)
  have cs := class_sum_near_one σ β X E M A e J k a g H j c l floor p N s B hM h4 he ha hr hj hH
    hE hg hgb hgap hXE hX0 hX1 hXB hc hcs hfloor hp hpβ hl hk hkGuard large taylor level hN near hs
  have same : Γ ⊢[PRAAx] Eq ≐ EM :=
    euler_prefix_level M e l K p a b j (b*H) b X zero (le_trans Common.one_le_two he)
  have swap : Γ ⊢[PRAAx] distanceBounded (qadd CS P) (qadd CS EM) (zero+A') D' :=
    sum_distance CS CS P EM zero A' D' hD' (distance_refl_zero CS D' hD')
      (distance_symmetric _ _ _ _ hD' principal)
  exact distance_congr (.eqRefl _) (.eqRefl _)
    (congrAdd (congrMul (zero_add A') (.eqRefl _)) (.eqRefl _)) (.eqRefl _)
    (distance_triangle _ _ _ _ _ _ _ hD' hDcs swap
      (distance_congr (qadd_congr (.eqRefl CS) same) (.eqRefl _) (.eqRefl _) (.eqRefl _) cs))

/-- **The class sum near one through the logarithmic derivatives of all characters.** At a vertex
of the dyadic mesh in the disk of radius `1/N` about `1`, with gap `g` and at distance at least
`1/G` from `1`, the von Mangoldt sum over the class one modulo `M^e` up to the gap cutoff
`X = cutoff g t`, scaled by the number of characters, is within the stated error of

    Σ_{o < count q} (-V_o'/V_o)(z) + 1/(z-c) - G'(z)/G(z).

All hypotheses are conditions on the base, geometric conditions on the vertex, and inequalities
between terms. -/
theorem class_sum_through_log_derivatives
    (σ β E M A e J k a g H j c floor p N s B u steps t D v w r G : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd (two*two) M) (he : Γ ⊢[PRAAx] le two e)
    (ha : Γ ⊢[PRAAx] lt (unit β) a) (h3 : Γ ⊢[PRAAx] le a (num 3*unit β))
    (hj : Γ ⊢[PRAAx] lt j (two*(unit β*H))) (hH : Γ ⊢[PRAAx] le H (num 8))
    (hE : Γ ⊢[PRAAx] le one E)
    (hg : Γ ⊢[PRAAx] le one g) (hgb : Γ ⊢[PRAAx] le g (unit β))
    (hgap : Γ ⊢[PRAAx] gap g a (unit β))
    (hXE : Γ ⊢[PRAAx] le (threshold (unit β) E) (cutoff g t))
    (hX0 : Γ ⊢[PRAAx] le (stage (tailIndex σ zero (unit β)) zero (unit β)) (cutoff g t))
    (hX1 : Γ ⊢[PRAAx] le (stage (tailIndex σ one g) one g) (cutoff g t))
    (hXB : Γ ⊢[PRAAx] le (cutoff g t) (unit B))
    (hc : Γ ⊢[PRAAx] le (characterClock p) c)
    (hcs : Γ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision (pw M e) s)) c)
    (hfloor : Γ ⊢[PRAAx] le (clockFloor σ (meshPrecision σ β) (unit β)) floor)
    (hp : Γ ⊢[PRAAx] le (clockFloor σ (meshPrecision σ β) (unit β)) p)
    (hpβ : Γ ⊢[PRAAx] le (β+β) p)
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock (meshPrecision σ β)) k)
    (hkGuard : Γ ⊢[PRAAx] le (uniformStage M e J (unit β)) k)
    (large : Γ ⊢[PRAAx] le (meshThreshold σ g) β)
    (taylor : Γ ⊢[PRAAx] le
      (magnitude (pw M e) J*outerNumerator J*outerNumerator J*outerNumerator J*unit σ) (unit β))
    (level : Γ ⊢[PRAAx] le (pw M e) (pw N A))
    (hN : Γ ⊢[PRAAx] le (guardThreshold M A) N)
    (near : Γ ⊢[PRAAx] withinAxis (unit β) H a j N)
    (hs : Γ ⊢[PRAAx] le (num 8*N) (unit σ))
    (hG : Γ ⊢[PRAAx] le one G) (apart : Γ ⊢[PRAAx] outsideAxis (unit β) H a j G)
    (hNc : Γ ⊢[PRAAx] le (collarScale M J) N)
    (hD : Γ ⊢[PRAAx] le one D) (hP : Γ ⊢[PRAAx] le (num 7) p)
    (hBD : Γ ⊢[PRAAx] le B D) (hwv : Γ ⊢[PRAAx] le w v)
    (hu₀ : Γ ⊢[PRAAx] le (queryStage M J v a j (unit β*H)) u)
    (hu₁ : Γ ⊢[PRAAx] le (queryStage M J v (a*D+unit β) (j*D) ((unit β*D)*H)) u)
    (hshell : Γ ⊢[PRAAx] le (tailCost (one+one) g*unit v) (unit t))
    (hN₀ : Γ ⊢[PRAAx] le (cutoff g t)
      (length M J (witnessLength v M J a j (unit β*H)) steps))
    (hN₁ : Γ ⊢[PRAAx] le (cutoff g t)
      (length M J (witnessLength v M J (a*D+unit β) (j*D) ((unit β*D)*H)) steps))
    (hp₀ : Γ ⊢[PRAAx] le
      (phaseFloor M J (witnessLength v M J a j (unit β*H)) steps a (unit β) j (unit β*H)
        (unit β)) p)
    (hp₁ : Γ ⊢[PRAAx] le
      (phaseFloor M J (witnessLength v M J (a*D+unit β) (j*D) ((unit β*D)*H)) steps
        (a*D+unit β) (unit β*D) (j*D) ((unit β*D)*H) (unit β*D)) p)
    (hK₀ : Γ ⊢[PRAAx] le (weightFloor M J (witnessLength v M J a j (unit β*H)) p (unit β)) floor)
    (hK₁ : Γ ⊢[PRAAx] le
      (weightFloor M J (witnessLength v M J (a*D+unit β) (j*D) ((unit β*D)*H)) p (unit β*D))
      floor)
    (hKstep : Γ ⊢[PRAAx] le (PrimeRemainderRealWeightStep.weightFloor p (unit β) D) floor)
    (payValue : Γ ⊢[PRAAx] le ((D*(num 4+num 4))*unit w) (two*unit v))
    (payDelta : Γ ⊢[PRAAx] le
      ((num 34*(D*D)*cutoff g t+(two*((B*B)*unit p+num 14*(D*D)))*(one+B))*unit w)
      (two*(D*unit p)))
    (logPay : Γ ⊢[PRAAx] le ((two*B*(one+B))*unit w) D)
    (meshPay : Γ ⊢[PRAAx] le (meshError M J*unit w) D)
    (payFloor : Γ ⊢[PRAAx] le (num 4*(two*poleDenominator M)) (unit w))
    (hXe : Γ ⊢[PRAAx] le
      (thresholdAt (rate (unit β) zero) (mass (unit β) zero) (mass (unit β) zero) (unit r))
      (cutoff g t))
    (hpe : Γ ⊢[PRAAx] le (phaseClock r (cutoff g t)) p) :
    let q := pw M e
    let b := unit β
    let X := cutoff g t
    let K := cutoffClock X floor p a b j (b*H) b
    let z := centeredVertex J b H a j
    Γ ⊢[PRAAx] distanceBounded
      (qadd (characterSum q J k z) (principalModel M J (reportStage M J u) z))
      (sum (progressionBody weightBody) X (parameters q c (weightData p K p a b j (b*H) b)))
      (((num 12*(two*poleDenominator M)+
            derivativeCap M J*((two*poleDenominator M)*poleDenominator M*num 4))*unit r+
          ((two*poleDenominator M)*num 3)*unit w)*((errorDenominator p p E*unit σ)*unit s)+
        ((count q*(((two*N)*errorNumerator X p p E)*unit σ+
            (num 7*(two*N)+RetainedTaylorUniformDerivativeBound.derivativeCap q J*
              ((two*N)*N*num 4))*errorDenominator p p E))*unit s+
          (X*(B*num 3))*(errorDenominator p p E*unit σ))*(unit w*unit r))
      ((unit w*unit r)*((errorDenominator p p E*unit σ)*unit s)) := by
  intro q b X K z
  have hb : Γ ⊢[PRAAx] le one b := unit_positive β
  have accept : Γ ⊢[PRAAx] le floor K := clock_accepts_floor X floor p a b j (b*H) b
  have hr : Γ ⊢[PRAAx] le a (num 4*b) := le_trans h3 (mul_le_mul_right b (le_succ_self (num 3)))
  have principal := principal_column_at_vertex M J u steps K p b H a j g t D B v w r N G
    (le_trans Common.one_le_two hM) hb ha h3 (le_of_lt hj) hH hg hgap hG apart hNc near hD hP hXB
    hBD hwv hu₀ hu₁ hshell hN₀ hN₁ hp₀ hp₁ (le_trans hK₀ accept) (le_trans hK₁ accept)
    (le_trans hKstep accept) payValue payDelta logPay meshPay payFloor hXe hpe
    (cutoff_clock_valid X floor p a b j (b*H) b)
  exact class_sum_with_principal σ β X E M A e J k a g H j c p floor p N s B
    (principalModel M J (reportStage M J u) z) _ (unit w*unit r) hM h4 he ha hr hj hH hE hg hgb
    hgap hXE hX0 hX1 hXB hc hcs hfloor hp hpβ hp hk hkGuard large taylor level hN near hs
    (positive_product _ _ (unit_positive w) (unit_positive r)) principal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerPrincipalClassSum
