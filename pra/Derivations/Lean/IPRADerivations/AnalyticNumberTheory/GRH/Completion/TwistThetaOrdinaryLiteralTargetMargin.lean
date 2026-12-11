import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryCompletedProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryDirichletClockTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryDirichletPayment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryTableObservation

/-! The finite Legendre prefix at the rational target has the required
margin in the actual modulus-one tested Taylor table. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryLiteralTargetMargin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den)
open GaussianRationalHorner (evaluate positive_product qmul)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr qone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count indexOfRaw)
open PrimeRemainderLegendrePacket (legendreRaw)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open TwistChoiceCount (gammaExponent)
open TwistThetaFixedMargin (marginAtWidth)
open TwistThetaGammaStripChart (factorHeight radius)
open TwistThetaOrdinaryCompletedProduct (completed_product_at_target)
open TwistThetaOrdinaryDirichletClockTransfer
  (evaluatorInputs evaluator_inputs_of_wide power_prefix_at_earlier_taylor_of_inputs)
open TwistThetaOrdinaryDirichletPayment (cubic_cutoff_height cubic_tail_payment square_le_reflect)
open TwistThetaOrdinaryDirichletPrefix (powerPrefix)
open TwistThetaOrdinaryDirichletTarget (quarterIndex quarter_band)
open TwistThetaOrdinaryMellinDirichletRow (target_coordinate)
open TwistThetaOrdinaryPrefixMargin (literal_table_after_prefix prefixErrorDen prefixRawDen)
open TwistThetaOrdinaryStoredResidual (storedResidual)
open TwistThetaOrdinaryTableObservation (ordinary_table_error primitiveObservation)
open TwistThetaOrdinaryUniformRight (uniformSchedule storedPolynomials)
open TwistThetaRightCutoffPayment (gridDemand)
open TwistThetaRightGammaUniformWindow (factorCap)
open TwistThetaRightGridSchedule (commonClock)
open TwistThetaRightStagePayment (roundingCost)
open TwistThetaStripBoundaryInputs (boundaryRadius)
open TwistThetaStripExponentCoordinates (node)
open TwistThetaStripMollifierVertex (phaseNumerator phaseDenominator)
open TwistThetaTableMargin (tableErrorDen)
open TwistThetaTruncationGrid (coefficientCutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem row_payment (t z Y C L M : PTm n)
    (paid : Γ ⊢[PRAAx] le L t) (small : Γ ⊢[PRAAx] le M (num 40000)) :
    let U := uniformSchedule t z Y C
    (Γ ⊢[PRAAx] le one U.columns) → (Γ ⊢[PRAAx] le ((U.columns*M)*L) (unit U.rowClock)) := by
  intro U hN
  let N := U.columns
  let P := U.accuracyDenominator
  let E := U.lowerTimeDenominator
  let T := U.upperTime
  let V := U.timeDenominator
  let R := radius Y
  let F := roundingCost N R E T V
  have load : Γ ⊢[PRAAx] le (num 4*gridDemand N P*F) (unit U.rowClock) := by
    have clock : Γ ⊢[PRAAx] le (commonClock N P R E T V) U.rowClock :=
      le_trans (le_add_right _ _) (le_add_right _ _)
    have later : Γ ⊢[PRAAx] le (binaryLength (num 4*gridDemand N P*F)) U.rowClock :=
      le_trans (le_add_left _ _) clock
    exact le_trans (binary_length_correct _).andE₁ (GaussianExponentialReference.unit_monotone later)
  have up : Γ ⊢[PRAAx] le t P := by
    dsimp only [P,U,uniformSchedule,TwistThetaOrdinaryRightMeshSchedule.scheduleOnWindow]
    ipra_le! using [TwistThetaOrdinaryRightMeshSchedule.accuracyDenominator,
      TwistThetaRightProductAssembly.productError]
  have hT : Γ ⊢[PRAAx] le (num 16) T :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) (le_add_right _ _))
  have lower : Γ ⊢[PRAAx] le (num 16*(two*one*(num 11*num 16)+num 10*num 16)) F := by
    have first := Common.mul_le_mul (mul_le_mul_left two hN) (mul_le_mul_left (num 11) hT)
    have step := Common.mul_le_mul hT (add_le_add₂ first (mul_le_mul_left (num 10) hT))
    exact le_trans step (by unfold F roundingCost; ipra_le!)
  have c : Γ ⊢[PRAAx] le M (num 8*F) :=
    le_trans small (le_trans (by ipra_le!) (mul_le_mul_left (num 8) lower))
  have budget := Common.mul_le_mul (mul_le_mul_left N c) (le_trans paid up)
  exact le_trans (le_congr (.eqRefl _) (by unfold gridDemand; ipra_ring) budget) load

/-- Common budgets for ordinary and retained Dirichlet prefixes at
the original report clock. The extra factor between the fourth and
sixth powers is available for the inducing conductor. -/
theorem prefix_funding (X k z Y h r : PTm n)
    (hX : Γ ⊢[PRAAx] le (num 768) X) (hk : Γ ⊢[PRAAx] le (num 16) k)
    (heightRoom : Γ ⊢[PRAAx] le (two*(k+one)*(num 12+num 9*h)) X)
    (threshold : Γ ⊢[PRAAx] le (num 100*pw two (two*gammaExponent (factorHeight h))) (X*X))
    (late : Γ ⊢[PRAAx] le (tableErrorDen one X (factorHeight h)) (unit r)) :
    let t := pw X k
    let C := X*X+num 3
    let H := factorHeight h
    let Q := prefixErrorDen one X H
    let F := prefixRawDen one X H
    let N := (uniformSchedule t z Y C).columns
    Γ ⊢[PRAAx] le one Q ⋏ le one F ⋏ le F (pw X (num 4)) ⋏ le F t ⋏
      le (num 4*Q) (num 3*unit r) ⋏ le (coefficientCutoff t) N ⋏ le one N ⋏ le h (unit (two*quarterIndex N)) := by
  intro t C H Q F N
  let G := unit (gammaExponent H)
  let T := tableErrorDen one X H
  let u := quarterIndex N
  have hX₁ : Γ ⊢[PRAAx] le one X := le_trans (by ipra_le!) hX
  have hS := positive_product X X hX₁ hX₁
  have ht : Γ ⊢[PRAAx] le one t := pw_one_le hX₁ k
  have hQ : Γ ⊢[PRAAx] le one Q := by ipra_pos using [Q,prefixErrorDen]
  have hF : Γ ⊢[PRAAx] le one F := by ipra_pos with [hQ] using [F,prefixRawDen]
  have gwidth : Γ ⊢[PRAAx] le G X := by
    have h := Common.pw_double (Γ := Γ) two (gammaExponent H)
    apply square_le_reflect G X
    have sq : Γ ⊢[PRAAx] le (pw two (two*gammaExponent H)) (num 100*pw two (two*gammaExponent H)) :=
      le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ (by ipra_le!))
    exact le_congr h (.eqRefl _) (le_trans sq threshold)
  have hC : Γ ⊢[PRAAx] le C (num 4*(X*X)) := by
    have h := mul_le_mul_left (num 3) hS
    dsimp only [C]
    ipra_le sl h using ring
  have near : Γ ⊢[PRAAx] le F (num 768*(X*(X*X))) := by
    have prod := Common.mul_le_mul gwidth hC
    exact le_congr (by dsimp only [F, prefixRawDen, Q, prefixErrorDen, G, unit, C]; ipra_ring)
      (by ipra_ring) (mul_le_mul_left (num 192) prod)
  have F₄ : Γ ⊢[PRAAx] le F (pw X (num 4)) := by
    have h := (pw_add (Γ := Γ) X two two).eqTrans
      (congrMul (Common.pw_two X) (Common.pw_two X))
    have s := le_trans near (mul_le_mul_right (X*(X*X)) hX)
    exact le_congr (.eqRefl _) (by
      have e : Γ ⊢[PRAAx] pw X (num 4) ≐ X*X*(X*X) :=
        (congrAp2 powF (by ipra_ring) (.eqRefl X)).eqTrans h
      exact (mul_assoc X X (X*X)).eqSymm.eqTrans e.eqSymm) s
  have F₆ := le_trans F₄ (pw_le_pw_exp hX₁ (show Γ ⊢[PRAAx] le (num 4 : PTm n) (num 6) by ipra_le!))
  have Ft : Γ ⊢[PRAAx] le F t := le_trans F₆ (pw_le_pw_exp hX₁ (le_trans (by ipra_le!) hk))
  have tc : Γ ⊢[PRAAx] le (num 4*Q) (num 3*unit r) := by
    have calcT : Γ ⊢[PRAAx] pw two (two*one) ≐ num 4 :=
      (congrAp2 powF (by ipra_ring) (.eqRefl two)).eqTrans (pw_numeral 2 2)
    have e : Γ ⊢[PRAAx] num 4*Q ≐ num 3*T := by
      dsimp only [Q, prefixErrorDen, T, tableErrorDen]
      have q := congrMul (.eqRefl (num 4*pw two (gammaExponent H)*((one*X)*(one*X)+num 3))) calcT
      exact (by ipra_ring : Γ ⊢[PRAAx] num 4*(num 12*pw two (gammaExponent H)*((one*X)*(one*X)+num 3)) ≐
        num 3*((num 4*pw two (gammaExponent H)*((one*X)*(one*X)+num 3))*num 4)).eqTrans
          (congrMul (.eqRefl _) q.eqSymm)
    exact le_congr e.eqSymm (.eqRefl _) (mul_le_mul_left (num 3) late)
  have dcut : Γ ⊢[PRAAx] le (coefficientCutoff t) N := le_add_right _ _
  have hN : Γ ⊢[PRAAx] le one N :=
    le_trans (by ipra_pos with [ht] using [coefficientCutoff]) dcut
  have hx : Γ ⊢[PRAAx] le h X := by
    have positive : Γ ⊢[PRAAx] le one (two*(k+one)) := by ipra_pos
    have z := mul_le_mul_right h positive
    have fits : Γ ⊢[PRAAx] le ((two*(k+one))*h) (two*(k+one)*(num 12+num 9*h)) :=
      mul_le_mul_left (two*(k+one)) (le_of_eq_add (d := num 12+num 8*h) (by ipra_ring))
    exact le_trans (le_congr (one_mul _) (.eqRefl _) z) (le_trans fits heightRoom)
  have Xle : Γ ⊢[PRAAx] le X t :=
    le_congr (pw_one X) (.eqRefl _) (pw_le_pw_exp hX₁ (le_trans (by ipra_le!) hk))
  have height : Γ ⊢[PRAAx] le h (unit (two*u)) := by
    have h₃ := mul_le_mul_left t (positive_product t t ht ht)
    have cube : Γ ⊢[PRAAx] le t (t*t*t) :=
      le_congr (Common.mul_one_right t) (mul_assoc t t t).eqSymm h₃
    have scaled : Γ ⊢[PRAAx] le (t*t*t) (num 4096*(t*t*t)) :=
      le_of_eq_add (d := num 4095*(t*t*t)) (by ipra_ring)
    exact le_trans hx (le_trans Xle (le_trans cube (le_trans scaled (cubic_cutoff_height N t ht dcut))))
  exact .andI hQ (.andI hF (.andI F₄ (.andI Ft (.andI tc (.andI dcut (.andI hN height))))))

/-- The Legendre prefix can be compared at any later Taylor clock,
including the one used for the Euler correction at a larger level. -/
theorem prefix_error_at (d X k z Y h A D J r : PTm n) (B : ZT n)
    (prime : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (hX : Γ ⊢[PRAAx] le (num 768) X) (hk : Γ ⊢[PRAAx] le (num 16) k)
    (heightRoom : Γ ⊢[PRAAx] le (two*(k+one)*(num 12+num 9*h)) X)
    (size : Γ ⊢[PRAAx] le (succ d) (pw X (two*k)))
    (threshold : Γ ⊢[PRAAx] le (num 100*pw two (two*gammaExponent (factorHeight h))) (X*X))
    (hD : Γ ⊢[PRAAx] le one D)
    (late : Γ ⊢[PRAAx] le (tableErrorDen one X (factorHeight h)) (unit r))
    (inputs : Γ ⊢[PRAAx] evaluatorInputs (succ d) J (D+two*A) (phaseDenominator D) B.pos B.neg D h) :
    let t := pw X k
    let C := X*X+num 3
    let U := uniformSchedule t z Y C
    let b := phaseDenominator D
    let p := powerPrefix U.columns (succ d) U.rowClock (phaseNumerator A D B) b
    let L := ap2 RetainedTaylorEvaluationName.nameF r
      (RetainedLocalEvaluatorAgreement.taylorData (succ d) (indexOfRaw (succ d) (legendreRaw (succ d)))
        J (D+two*A) b B.pos B.neg D)
    Γ ⊢[PRAAx] distanceBounded p L one (prefixErrorDen one X (factorHeight h)) := by
  intro t C U b p L
  let H := factorHeight h
  let Q := prefixErrorDen one X H
  let F := prefixRawDen one X H
  let N := U.columns
  let u := quarterIndex N
  have hX₁ : Γ ⊢[PRAAx] le one X := le_trans (by ipra_le!) hX
  have hb : Γ ⊢[PRAAx] le one b := by ipra_pos with [hD] using [b,phaseDenominator]
  ipra_rcases prefix_funding X k z Y h r hX hk heightRoom threshold late as
    ⟨hQ, hF, F₄, Ft, tc, dcut, hN, height⟩
  have F₆ := le_trans F₄ (pw_le_pw_exp hX₁ (show Γ ⊢[PRAAx] le (num 4 : PTm n) (num 6) by ipra_le!))
  ipra_rcases quarter_band N hN as ⟨lo,hi⟩
  exact power_prefix_at_earlier_taylor_of_inputs N (succ d) J r U.rowClock (phaseNumerator A D B) b
    (D+two*A) b B.pos B.neg D h F Q u prime odd hb hF hQ (le_refl _) tc
    (target_coordinate A D B hD) lo hi height
    (cubic_tail_payment N (succ d) X k h F (Common.one_le_succ d) hX₁ hk size heightRoom F₆ dcut)
    (row_payment t z Y C F (num 18) Ft (by ipra_le!) hN) inputs

/-- The literal modulus-one table receives the completed residual estimate,
the finite-prefix clock comparison, and the original scheduled table readback. -/
theorem literal_table_at_target_of_inputs (d o J ks X k z Y h A D : PTm n) (B : ZT n)
    (prime : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (ho : Γ ⊢[PRAAx] lt o (succ (count (one : PTm n))))
    (hX : Γ ⊢[PRAAx] le (num 768) X) (hk : Γ ⊢[PRAAx] le (num 16) k)
    (heightRoom : Γ ⊢[PRAAx] le (two*(k+one)*(num 12+num 9*h)) X)
    (size : Γ ⊢[PRAAx] le (succ d) (pw X (two*k)))
    (cap : Γ ⊢[PRAAx] le (factorCap h) X)
    (wideHeight : Γ ⊢[PRAAx] le h Y)
    (threshold : Γ ⊢[PRAAx] le (num 100*pw two (two*gammaExponent (factorHeight h))) (X*X))
    (hD : Γ ⊢[PRAAx] le one D) (hA : Γ ⊢[PRAAx] le (two*A) (num 3*D))
    (hB : Γ ⊢[PRAAx] le (zabs B) (h*D))
    (stage : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock
      (binaryLength (tableErrorDen one X (factorHeight h)))) (succ ks))
    (inputs : Γ ⊢[PRAAx] evaluatorInputs (succ d) J (D+two*A) (phaseDenominator D) B.pos B.neg D h) :
    let t := pw X k
    let C := X*X+num 3
    let x := node A B D
    let m := evaluate (storedPolynomials d t z Y C).2 x
    let w := centeredQuery J (D+two*A) (phaseDenominator D) B.pos B.neg D
    (Γ ⊢[PRAAx] bounded m C one) →
    (Γ ⊢[PRAAx] bounded (evaluate (storedResidual d t z Y C) x)
      (num 4*succ (boundaryRadius (num 33) (num 26))) (pw two (num 20)*(X*X))) →
    (Γ ⊢[PRAAx] lower
      (evaluate (FarRightSums.ownTable (one*succ d) (entry (PrimeRemainderTwistOrdinal.table one (succ d)) o) J ks) w)
      (num 4) (marginAtWidth one X (factorHeight h))) := by
  intro t C x m w hm residual
  let U := uniformSchedule t z Y C
  let p := powerPrefix U.columns (succ d) U.rowClock (phaseNumerator A D B) (phaseDenominator D)
  let g := TwistThetaStripGammaWindow.stripFactorObservation U.gammaPrecision h A D one B
  let H := factorHeight h
  let F := tableErrorDen one X H
  let r := binaryLength F
  let o' := indexOfRaw (succ d) (legendreRaw (succ d))
  let L := primitiveObservation (succ d) J X H w
  let value := evaluate (FarRightSums.ownTable (one*succ d) (entry (PrimeRemainderTwistOrdinal.table one (succ d)) o) J ks) w
  have hX₂ : Γ ⊢[PRAAx] le two X := le_trans (by ipra_le!) hX
  have hX₁ := le_trans Common.one_le_two hX₂
  have t₄ : Γ ⊢[PRAAx] le (X*X*(X*X)) t := by
    have e : Γ ⊢[PRAAx] pw X (num 4) ≐ X*X*(X*X) := by ipra_pow_eq
    exact le_congr e (.eqRefl _) (pw_le_pw_exp hX₁ (le_trans (by ipra_le!) hk))
  have product := completed_product_at_target d X t z Y h A D B prime hX₂ t₄ cap hD wideHeight hA hB hm residual
  have near := prefix_error_at d X k z Y h A D J r B prime odd hX hk heightRoom size threshold hD
    (binary_length_correct F).andE₁ inputs
  have hF : Γ ⊢[PRAAx] le one F := by ipra_pos using [F,tableErrorDen]
  have table := distance_radius_mono_den hF (binary_length_correct F).andE₁
    (ordinary_table_error (succ d) o J ks r w prime odd ho inputs.andE₂.andE₁ stage)
  have corr : Γ ⊢[PRAAx] lower (qone : PTm n) one (pw two (two*one)) :=
    LargeValueStep.lower_weaken qone one (unit (two*one)) (one+one) two
      (unit_positive (two*one)) Common.one_le_two (by ipra_le 2*sl (unit_positive (Γ := Γ) (two*one)))
      LargeValueStep.one_lower
  have tableError := distance_congr (GaussianReciprocalHorner.qmul_one_right L
    (RetainedTaylorEvaluationName.name_canonical r (succ d) o' J w)).eqSymm (.eqRefl value) (.eqRefl _) (.eqRefl _) table
  have square : Γ ⊢[PRAAx] X*X ≐ (one*X)*(one*X) := by ipra_ring
  have bound := bound_congr (.eqRefl m) (congrAdd square (.eqRefl _)) (.eqRefl _) hm
  have threshold' := le_congr (.eqRefl _) square threshold
  have completed : Γ ⊢[PRAAx] lower p one one ⋎
      distanceBounded (qmul g (qmul p m)) (qmul g g) (num 16) ((one*X)*(one*X)) := by
    ipra_rcases product.andE₂ as large | small with [square]
    · exact .orI₁ large
    · exact .orI₂ (distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) square small)
  exact literal_table_after_prefix g p L m qone value one X H
    threshold' product.andE₁ bound completed near corr tableError

/-- Specialization to the original wide-disk source interface. -/
theorem literal_table_at_target (d o J ks X k z Y h A D : PTm n) (B : ZT n)
    (prime : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (ho : Γ ⊢[PRAAx] lt o (succ (count (one : PTm n))))
    (hX : Γ ⊢[PRAAx] le (num 768) X) (hk : Γ ⊢[PRAAx] le (num 16) k)
    (heightRoom : Γ ⊢[PRAAx] le (two*(k+one)*(num 12+num 9*h)) X)
    (size : Γ ⊢[PRAAx] le (succ d) (pw X (two*k)))
    (cap : Γ ⊢[PRAAx] le (factorCap h) X)
    (wideHeight : Γ ⊢[PRAAx] le h Y)
    (threshold : Γ ⊢[PRAAx] le (num 100*pw two (two*gammaExponent (factorHeight h))) (X*X))
    (hD : Γ ⊢[PRAAx] le one D) (hA : Γ ⊢[PRAAx] le (two*A) (num 3*D))
    (hB : Γ ⊢[PRAAx] le (zabs B) (h*D))
    (stage : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock
      (binaryLength (tableErrorDen one X (factorHeight h)))) (succ ks))
    (wide : Γ ⊢[PRAAx] RetainedWideEvaluatorAgreement.source (succ d) (indexOfRaw (succ d) (legendreRaw (succ d)))
      J (D+two*A) (phaseDenominator D) B.pos B.neg D h) :
    let t := pw X k
    let C := X*X+num 3
    let x := node A B D
    let m := evaluate (storedPolynomials d t z Y C).2 x
    let w := centeredQuery J (D+two*A) (phaseDenominator D) B.pos B.neg D
    (Γ ⊢[PRAAx] bounded m C one) →
    (Γ ⊢[PRAAx] bounded (evaluate (storedResidual d t z Y C) x)
      (num 4*succ (boundaryRadius (num 33) (num 26))) (pw two (num 20)*(X*X))) →
    (Γ ⊢[PRAAx] lower
      (evaluate (FarRightSums.ownTable (one*succ d) (entry (PrimeRemainderTwistOrdinal.table one (succ d)) o) J ks) w)
      (num 4) (marginAtWidth one X (factorHeight h))) :=
  literal_table_at_target_of_inputs d o J ks X k z Y h A D B prime odd ho hX hk heightRoom size cap
    wideHeight threshold hD hA hB stage (evaluator_inputs_of_wide (succ d) J (D+two*A)
      (phaseDenominator D) B.pos B.neg D h wide)

#print axioms row_payment
#print axioms prefix_funding
#print axioms prefix_error_at
#print axioms literal_table_at_target_of_inputs
#print axioms literal_table_at_target

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryLiteralTargetMargin
