import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalActiveFoldTerminal
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalEntryCaps

/-! The actual occupied positive entry at a rational mesh vertex,
with one literal cutoff cap for the root and arithmetic payments. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalActiveMeshEntry

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr power powerF reciprocal)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
open GaussianRootSchedule (subst_binaryLength)
open GaussianNameReciprocal (reciprocal_congr)
open GaussianRationalFiniteSum (sum_index_congr)
open GeneratedExponentTables (count subst_count)
open LeanProofs.IPRA.DiophantineNumberTheory.GcdNormalize (congrGcd)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (congrEqb')
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrimeRemainderDirectTwistedColumn (twistCost signedColumn twistedColumn twistedBody)
open PrimeRemainderGeometricHinge
  (crossing lastCutoff packedGrid packedPrimeHinge packed_scale_at packed_denominator_at packed_horizon_at)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderLegendreSampleReadback (twistPhaseClock)
open PrimeRemainderObservedEntryFold (Observation sampled_mask_iff)
open PrimeRemainderRationalActiveEntry (active_entry_against_observed)
open PrimeRemainderRationalActiveFold (observedInput observedRows observed_row_at)
open PrimeRemainderRationalActiveFoldTerminal (entryInput entryRows)
open PrimeRemainderRationalEntryCaps (observed_weight_cap original_entry_caps)
open PrimeRemainderRationalEntryRoot (entry_against_sampled_weight sampledEntry)
open PrimeRemainderRationalFold (entryValue subst_entryValue)
open PrimeRemainderRationalHinge (originalHinge)
open PrimeRemainderRationalRateGap (coarseGap)
open PrimeRemainderSignedLocalMean (meanFactor)
open PrimeRemainderVariableFiniteEuler (entryWeight subst_entryWeight)
open PrimeRemainderEulerWeightReadback (natural_congr)
open RetainedCharacterColumn (characterColumn columnBody)
open RetainedCharacterColumnCancellation (relativeColumnPrecision subst_relativeColumnPrecision)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem scalar_congr (f : PTm 1) {x y : PTm n} (h : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] scalarAt f x ≐ scalarAt f y := Prf.eqCongr f fun _ => h

private theorem real_entry_at (o : Observation) (U V : PTm 1) (data : SmoothingData) (x i : PTm n) :
    let H := fact (scalarAt data.cutoff x)*fact (scalarAt data.horizon x)
    Γ ⊢[PRAAx] inst2 (entryRows o.grid o.length U V data) i (entryInput data x) ≐
      qmul (radiusPoint one H) (entryValue o.grid o.length U V data (pairT (succ i) x)) := by
  intro H
  have row := GaussianRationalFiniteSum.multiply_body_at (Γ := Γ)
    (shiftBody (PrimeRemainderRationalFold.entryBody o.grid o.length U V data)) (radiusPoint one H) i x
  rw [inst2_shiftBody] at row
  simpa only [entryRows,entryInput,H,PrimeRemainderRationalFold.entryBody,inst2,
    subst_entryValue,subst_pairT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using row

/-- The original active entry and the actual switched Euler entry at
the same integer use the same root precision and harmonic mesh. -/
theorem terminal_free_entry_on_mesh (o : Observation) (U V : PTm 1) (data : SmoothingData)
    (x i Q m E G K c l r C : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt o.grid.scale x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt o.grid.denominator x))
    (hN : Γ ⊢[PRAAx] le one (scalarAt o.length x))
    (hQ : Γ ⊢[PRAAx] le one Q)
    (hV : Γ ⊢[PRAAx] le one (scalarAt V x))
    (huv : Γ ⊢[PRAAx] lt (scalarAt U x) (scalarAt V x))
    (hG : Γ ⊢[PRAAx] le (scalarAt o.length x) (scalarAt o.grid.denominator x*G))
    (hi : Γ ⊢[PRAAx] lt i (scalarAt (lastCutoff o.grid (pred o.length)) x))
    (hX : Γ ⊢[PRAAx] le (scalarAt (lastCutoff o.grid (pred o.length)) x) (scalarAt data.cutoff x))
    (hC : Γ ⊢[PRAAx] le (scalarAt data.cutoff x) C)
    (hM : Γ ⊢[PRAAx] le one (scalarAt data.mesh x))
    (mesh : Γ ⊢[PRAAx] scalarAt data.mesh x ≐ GammaEulerConstantName.mesh l)
    (hL : Γ ⊢[PRAAx] le (scalarAt data.mesh x*C) (scalarAt data.horizon x))
    (hCheb : Γ ⊢[PRAAx] le (scalarAt data.mesh x*pw two (two*(two*C))) (scalarAt data.horizon x)) :
    let a := scalarAt o.grid.scale x
    let S := scalarAt o.grid.denominator x
    let u := scalarAt U x
    let v := scalarAt V x
    let q := scalarAt data.modulus x
    let d := scalarAt data.twist x
    let A := pw a (num 3)
    let b := A*Q
    let R := m+E
    let B := R*(Q*(Q*R))+Q*E+m*m
    let D := two*pw (unit r) b
    (Γ ⊢[PRAAx] distanceBounded (coarseGap S (radiusPoint u v)) (radiusPoint m Q) E S) →
    (Γ ⊢[PRAAx] le ((A*G*B+m*A)*D) (succ S)) →
    (Γ ⊢[PRAAx] le ((pw C b*b)*D) (unit K)) →
    (Γ ⊢[PRAAx] le (A*unit r) (succ S)) →
    (Γ ⊢[PRAAx] distanceBounded
      (radiusPoint (monus v u*pw (succ S) A) (monus (v*pw (succ S) A) (u*pw S A)))
      (radiusPoint m (b+m)) one (unit r)) →
    (Γ ⊢[PRAAx] le one q) →
    (Γ ⊢[PRAAx] Primes.prime d) → (Γ ⊢[PRAAx] par d ≐ one) → (Γ ⊢[PRAAx] gcd q d ≐ one) →
    (Γ ⊢[PRAAx] le (twistPhaseClock d r) c) →
    (Γ ⊢[PRAAx] le (phasePrecisionFloor (relativeColumnPrecision q r)) c) →
    (Γ ⊢[PRAAx] distanceBounded (inst2 (entryRows o.grid o.length U V data) i (entryInput data x))
      (inst2 observedRows i (observedInput q d c l K b m))
      (num 5*(num 8*C)+binaryLength C*(twistCost+two)) (unit r)) := by
  intro a S u v q d A b R B D close price meshRoot priceJ rate hq hd ho hc hPhase hColumn
  let t := succ i
  let y := pairT t x
  let x' := sndT y
  let p : PTm 1 := fstT (var 0)
  let grid := packedGrid o.grid
  let horizon := (packedPrimeHinge o.grid o.length).horizon
  let H := fact (scalarAt data.cutoff x)*fact (scalarAt data.horizon x)
  have ht : Γ ⊢[PRAAx] le one t := Common.one_le_succ i
  have htX : Γ ⊢[PRAAx] le t (scalarAt (lastCutoff o.grid (pred o.length)) x) := hi
  have htN := le_trans htX hX
  have htC := le_trans htN hC
  have active := (sampled_mask_iff o t x hS hN).iffMpr htX
  have ee : Γ ⊢[PRAAx] x' ≐ x := snd_pair t x
  have ce (f : PTm 1) : Γ ⊢[PRAAx] scalarAt f x' ≐ scalarAt f x := scalar_congr f ee
  have ea : Γ ⊢[PRAAx] scalarAt grid.scale y ≐ a := by
    change Γ ⊢[PRAAx] scalarAt (packedGrid o.grid).scale y ≐ a
    rw [packed_scale_at]
    exact ce _
  have eS : Γ ⊢[PRAAx] scalarAt grid.denominator y ≐ S := by
    change Γ ⊢[PRAAx] scalarAt (packedGrid o.grid).denominator y ≐ S
    rw [packed_denominator_at]
    exact ce _
  have eh : Γ ⊢[PRAAx] scalarAt horizon y ≐ scalarAt o.length x := by
    change Γ ⊢[PRAAx] scalarAt (packedPrimeHinge o.grid o.length).horizon y ≐ scalarAt o.length x
    rw [packed_horizon_at]
    exact ce _
  have readP : scalarAt p y = fstT y := by simp only [p,scalarAt,subst_fstT,Syn.subst_var]
  have ei : Γ ⊢[PRAAx] fstT y ≐ t := fst_pair t x
  have et : Γ ⊢[PRAAx] scalarAt p y ≐ t := readP ▸ ei
  have hai := le_congr (.eqRefl _) ea.eqSymm ha
  have hSi := le_congr (.eqRefl _) eS.eqSymm hS
  have hti := le_congr (.eqRefl _) et.eqSymm ht
  have eA : Γ ⊢[PRAAx] pw (scalarAt grid.scale y) (num 3) ≐ A := congrAp2 powF (.eqRefl _) ea
  have eGap : Γ ⊢[PRAAx] coarseGap (scalarAt grid.denominator y) (radiusPoint u v) ≐
      coarseGap S (radiusPoint u v) := by
    exact qmul_congr (radius_congr (congrSucc eS) (.eqRefl one)) (.eqRefl _)
  have hGi := le_congr eh.eqSymm (congrMul eS.eqSymm (.eqRefl G)) hG
  have near := distance_congr eGap.eqSymm (.eqRefl _) (.eqRefl E) eS.eqSymm close
  have root := entry_against_sampled_weight grid horizon p y Q m u v E G K r hai hSi hti active hQ hV
    (le_of_lt huv) hGi near
  let A' := pw (scalarAt grid.scale y) (num 3)
  let b' := A'*Q
  have eb : Γ ⊢[PRAAx] b' ≐ b := congrMul eA (.eqRefl Q)
  have eD : Γ ⊢[PRAAx] two*pw (unit r) b' ≐ D :=
    congrMul (.eqRefl two) (congrAp2 powF eb (.eqRefl (unit r)))
  have rootPrice := mul_le_mul_right D (mul_le_mul_right b
    (pw_le_pw b (le_congr et.eqSymm (.eqRefl C) htC)))
  have rootCost : Γ ⊢[PRAAx] (pw (scalarAt p y) b'*b')*(two*pw (unit r) b') ≐
      (pw (scalarAt p y) b*b)*D :=
    congrMul (congrMul (congrAp2 powF eb (.eqRefl _)) eb) eD
  have positiveEntry := root
    (le_congr (congrMul (congrAdd (congrMul (congrMul eA.eqSymm (.eqRefl G)) (.eqRefl B))
      (congrMul (.eqRefl m) eA.eqSymm)) eD.eqSymm) (congrSucc eS.eqSymm) price)
    (le_congr rootCost.eqSymm (.eqRefl _) (le_trans rootPrice meshRoot))
  have caps := original_entry_caps o.grid o.length data x t C ht htC hM hCheb
  have w := observed_weight_cap l K b m t (binaryLength C) (le_trans htC (binary_length_correct C).andE₁)
  have hBi : Γ ⊢[PRAAx] le one b := positive_product _ _ (pw_one_le ha (num 3)) hQ
  have phaseBound := active_entry_against_observed o.grid o.length U V data y b m c l K r
    (num 8*C) (binaryLength C) hai hSi (le_congr (.eqRefl _) ei.eqSymm ht) active
    (le_congr (.eqRefl _) (ce V).eqSymm hV) (lt_congr (ce U).eqSymm (ce V).eqSymm huv) hBi
  let q' := scalarAt data.modulus x'
  let d' := scalarAt data.twist x'
  let u' := scalarAt U x'
  let v' := scalarAt V x'
  let S' := scalarAt grid.denominator y
  let t' := fstT y
  let j := crossing (originalHinge o.grid o.length data) y
  let Z := radiusPoint u v
  let Z' := radiusPoint u' v'
  have ez : Γ ⊢[PRAAx] Z' ≐ Z := radius_congr (ce U) (ce V)
  have etP : Γ ⊢[PRAAx] scalarAt p y ≐ t' := by rw [readP]; exact .eqRefl t'
  have sampled : Γ ⊢[PRAAx] sampledEntry K b' m (scalarAt p y) ≐ sampledEntry K b m t' := by
    have eqW : Γ ⊢[PRAAx] ComplexQuarticVariation.weight K (b'+m) b' (scalarAt p y) ≐
        ComplexQuarticVariation.weight K (b+m) b t' := by
      ipra_congr (ComplexQuarticVariation.weight (var 0) (var 1) (var 2) (var 3) : PTm 4)
        with [.eqRefl K,congrAdd eb (.eqRefl m),eb,etP] using [ComplexQuarticVariation.subst_weight]
    exact qmul_congr (radius_congr etP (.eqRefl one)) eqW
  have powNear : Γ ⊢[PRAAx] distanceBounded (power Z' j) (sampledEntry K b m t') one (unit r) :=
    distance_congr (congrAp2 powerF (.eqRefl j) ez.eqSymm) sampled (.eqRefl _) (.eqRefl _) positiveEntry
  have eR : Γ ⊢[PRAAx] radiusPoint (monus v' u'*pw (succ S') A')
      (monus (v'*pw (succ S') A') (u'*pw S' A')) ≐
      radiusPoint (monus v u*pw (succ S) A) (monus (v*pw (succ S) A) (u*pw S A)) := by
    have large := congrAp2 powF eA (congrSucc eS)
    have small := congrAp2 powF eA eS
    exact radius_congr (congrMul (congrMonus (ce V) (ce U)) large)
      (congrMonus (congrMul (ce V) large) (congrMul (ce U) small))
  have eqFact (f : PTm 1) : Γ ⊢[PRAAx] fact (scalarAt f x') ≐ fact (scalarAt f x) := by
    ipra_congr (fact (var 0) : PTm 1) with [ce f] using [fact,subst_ap2,PTm.subst_zero]
  have eqH : Γ ⊢[PRAAx] fact (scalarAt data.cutoff x')*fact (scalarAt data.horizon x') ≐ H :=
    congrMul (eqFact data.cutoff) (eqFact data.horizon)
  have eqCoeff : Γ ⊢[PRAAx] inst2 (PrimeRemainderGeometricHinge.arithmeticCoefficient data) t' x' ≐
      inst2 (PrimeRemainderGeometricHinge.arithmeticCoefficient data) t x := congrInst2 _ ei ee
  have wt : Γ ⊢[PRAAx] entryWeight l K (b+m) b t' ≐ entryWeight l K (b+m) b t := by
    ipra_congr (entryWeight (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl l,.eqRefl K,.eqRefl (b+m),.eqRefl b,ei] using [subst_entryWeight]
  have hd' : Γ ⊢[PRAAx] Primes.prime d' := by
    simpa only [LeanProofs.IPRA.AnalyticNumberTheory.Fermat.subst_prime,Syn.subst_var,Matrix.cons_val_zero] using
      (Prf.eqSubst (Primes.prime (var 0 : PTm 1)) ![d] ![d']
        (fun k => by fin_cases k; exact (ce data.twist).eqSymm) (by
          simpa only [LeanProofs.IPRA.AnalyticNumberTheory.Fermat.subst_prime,Syn.subst_var,Matrix.cons_val_zero] using hd))
  have phaseEq : Γ ⊢[PRAAx] twistPhaseClock d' r ≐ twistPhaseClock d r := by
    ipra_congr (twistPhaseClock (var 0) (var 1) : PTm 2) with [ce data.twist,.eqRefl r]
      using [twistPhaseClock,subst_phasePrecisionFloor,CharacterHalfTurnReadback.halfTurnClock,
        RawExponentTableProgram.subst_totientT,CharacterCyclicRootMultiplication.cyclicProductBudget,
        CharacterRootWrappedProduct.wrapBudget,CharacterRootPhaseCutoffs.productBudget,
        CharacterRootQuarterFactors.separationFactor,CharacterRootQuarterProduct.fourthPowerBudget,
        CharacterRootQuarterSeparation.halfTurnDenominator,CharacterRootQuarterSeparation.halfTurnPrecision,
        subst_binaryLength,PTm.subst_num,PTm.subst_mul,PTm.subst_add,PTm.subst_succ,PTm.subst_zero,subst_ap2,pw]
  have columnEq : Γ ⊢[PRAAx] phasePrecisionFloor (relativeColumnPrecision q' r) ≐
      phasePrecisionFloor (relativeColumnPrecision q r) := by
    ipra_congr (phasePrecisionFloor (relativeColumnPrecision (var 0) (var 1)) : PTm 2)
      with [ce data.modulus,.eqRefl r] using [subst_phasePrecisionFloor,subst_relativeColumnPrecision]
  have ready := phaseBound
    (le_congr ei.eqSymm (ce data.cutoff).eqSymm htN)
    ((ce data.mesh).eqTrans mesh)
    (le_congr (congrMul mesh.eqSymm ei).eqSymm (ce data.horizon).eqSymm
      (le_trans (mul_le_mul_left (scalarAt data.mesh x) htC) hL))
    (le_congr (congrMul eA.eqSymm (.eqRefl (unit r))) (congrSucc eS.eqSymm) priceJ)
    (bound_congr (radius_congr eqCoeff eqH).eqSymm (.eqRefl _) (.eqRefl _) caps.andE₁) powNear
    (distance_congr eR.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) rate)
    (le_congr (.eqRefl _) (ce data.modulus).eqSymm hq) hd'
    ((congrAp1 parF (ce data.twist)).eqTrans ho)
    ((congrGcd (ce data.modulus) (ce data.twist)).eqTrans hc)
    (le_congr phaseEq.eqSymm (.eqRefl _) hPhase) (le_congr columnEq.eqSymm (.eqRefl _) hColumn)
    (bound_congr wt.eqSymm (.eqRefl _) (.eqRefl _) w)
  have countEq : Γ ⊢[PRAAx] count q' ≐ count q := by
    ipra_congr (count (var 0) : PTm 1) with [ce data.modulus] using [subst_count]
  have meanEq : Γ ⊢[PRAAx] meanFactor q' ≐ meanFactor q :=
    reciprocal_congr (natural_congr (congrAp2 (sumF LeanProofs.IPRA.AnalyticNumberTheory.Totient.totBody) (ce data.modulus) (ce data.modulus)))
  have characterEq : Γ ⊢[PRAAx] characterColumn q' c t' ≐ characterColumn q c t :=
    qadd_congr (natural_congr (congrEqb' (congrGcd ei (ce data.modulus)) (.eqRefl one)))
      (sum_index_congr columnBody countEq (congrPairT (ce data.modulus) (congrPairT (.eqRefl c) ei)))
  have twistEq : Γ ⊢[PRAAx] twistedColumn q' d' c t' ≐ twistedColumn q d c t :=
    sum_index_congr twistedBody (congrSucc countEq)
      (congrPairT (congrPairT (ce data.modulus) (ce data.twist)) (congrPairT (.eqRefl c) ei))
  have right := qmul_congr (.eqRefl (radiusPoint b (b+m)))
    (qmul_congr wt (qmul_congr meanEq (qsub_congr characterEq twistEq)))
  have left := qmul_congr (radius_congr (.eqRefl one) eqH) (.eqRefl (entryValue o.grid o.length U V data y))
  exact distance_congr (left.eqTrans (real_entry_at o U V data x i).eqSymm)
    (right.eqTrans (observed_row_at q d c l K b m i).eqSymm) (.eqRefl _) (.eqRefl _) ready

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalActiveMeshEntry
