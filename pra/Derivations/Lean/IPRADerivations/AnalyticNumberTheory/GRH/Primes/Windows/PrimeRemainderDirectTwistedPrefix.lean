import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderDirectTwistedColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderNormalizedEulerProjection

/-! The direct signed character comparison at the actual active cutoff.
Both the original sample and the projected sum are fully normalized. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderDirectTwistedPrefix

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA (shiftBody inst2_shiftBody)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum (subst_gcd')
open GaussianRationalHorner (qmul positive_product subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr qone)
open GaussianRationalMetric (qsub subst_qsub bounded distanceBounded)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalFiniteSum (sum subst_sum sum_canonical)
open GaussianRationalRiemannRefinement (termsDistance)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint radius_multiply radius_congr)
open GaussianCoefficientNameBounds (unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RetainedCharacterColumn (characterColumn columnData)
open RetainedCharacterColumnCancellation (relativeColumnPrecision subst_relativeColumnPrecision)
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor)
open CharacterHalfTurnReadback (halfTurnClock)
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open GeneratedExponentTables (count subst_count)
open StandardGaussianFiniteFolds (naturalPoint)
open NonprincipalExponentCoefficient (subst_naturalPoint)
open SignedGammaWindowSelection.Grid (scalarAt)
open PrimeRemainderHarmonicBound (SmoothingData twistedResidue)
open PrimeRemainderGeometricHinge (lastCutoff)
open PrimeRemainderObservedEntryFold (Observation)
open PrimeRemainderEulerPrefixReadback (selectedBody selected_at sampled_fold_as_euler_prefix)
open PrimeRemainderSignedEulerPrefix (observedWeight subst_observedWeight observed_weight_bounded)
open PrimeRemainderDirectTwistedColumn (twistedBody normalizedSignedColumn normalized_signed_column_comparison twistCost)
open PrimeRemainderLegendreSampleReadback (twistPhaseClock)
open PrimeRemainderNormalizedEulerProjection (normalizedSample)
open GaussianHarmonicLogarithmName (clock)
open GammaEulerConstantName (mesh)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (a : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt a x) = scalarAt a (Syn.subst σ x) := by
  simp only [scalarAt,Syn.subst_subst]

private theorem subst_characterColumn {m : ℕ} (σ : Fin n → PTm m) (q p t : PTm n) :
    Syn.subst σ (characterColumn q p t) = characterColumn (Syn.subst σ q) (Syn.subst σ p) (Syn.subst σ t) := by
  simp only [characterColumn,columnData,GaussianRationalHorner.subst_qadd,subst_naturalPoint,
    subst_eqb,subst_ex2,subst_sum,subst_count,subst_pairT,PTm.subst_succ,PTm.subst_zero]

private theorem subst_normalizedSignedColumn {m : ℕ} (σ : Fin n → PTm m) (q d p t : PTm n) :
    Syn.subst σ (normalizedSignedColumn q d p t) =
      normalizedSignedColumn (Syn.subst σ q) (Syn.subst σ d) (Syn.subst σ p) (Syn.subst σ t) := by
  change Syn.subst σ (qmul (radiusPoint one (succ (count q)))
    (qsub (characterColumn q p t) (sum twistedBody (succ (count q)) (pairT (pairT q d) (pairT p t))))) = _
  simp only [subst_qmul,subst_radiusPoint,subst_qsub,subst_characterColumn,subst_sum,subst_count,
    subst_pairT,one,PTm.subst_succ,PTm.subst_zero]
  rfl

private theorem subst_twistCost {m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ (twistCost : PTm n) = twistCost := by
  simp only [twistCost,cyclicProductBudget,CharacterRootWrappedProduct.wrapBudget,
    CharacterRootPhaseCutoffs.productBudget,pw,subst_ap2,PTm.subst_num,PTm.subst_mul,PTm.subst_add,
    two,one,PTm.subst_succ,PTm.subst_zero]

private theorem subst_twistPhaseClock {m : ℕ} (σ : Fin n → PTm m) (d s : PTm n) :
    Syn.subst σ (twistPhaseClock d s) = twistPhaseClock (Syn.subst σ d) (Syn.subst σ s) := by
  simp only [twistPhaseClock,PTm.subst_add,subst_phasePrecisionFloor,halfTurnClock,
    GaussianRootSchedule.subst_binaryLength,cyclicProductBudget,CharacterRootWrappedProduct.wrapBudget,
    CharacterRootPhaseCutoffs.productBudget,CharacterRootQuarterSeparation.halfTurnDenominator,
    CharacterRootQuarterSeparation.halfTurnPrecision,CharacterRootQuarterFactors.separationFactor,
    CharacterRootQuarterProduct.fourthPowerBudget,RawExponentTableProgram.subst_totientT,PTm.subst_mul,
    pw,subst_ap2,PTm.subst_num,one,two,PTm.subst_succ,PTm.subst_zero]

private def directRow (data : Observation) (smoothing : SmoothingData) (i x p : PTm n) : PTm n :=
  qmul (observedWeight data (succ i) x)
    (normalizedSignedColumn (scalarAt smoothing.modulus x) (scalarAt smoothing.twist x) p (succ i))

ipra_subst directRow [subst_observedWeight,subst_normalizedSignedColumn,subst_scalarAt,PTm.subst_succ]

def directBody (data : Observation) (smoothing : SmoothingData) : PTm 2 :=
  directRow data smoothing (var 0) (sndT (var 1)) (fstT (var 1))

private theorem direct_at (data : Observation) (smoothing : SmoothingData) (i x p : PTm n) :
    Γ ⊢[PRAAx] inst2 (directBody data smoothing) i (pairT p x) ≐ directRow data smoothing i x p := by
  simp only [directBody,inst2,subst_directRow,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (directRow data smoothing (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl i,snd_pair p x,fst_pair p x] using [subst_directRow]

private theorem reference_at (data : Observation) (smoothing : SmoothingData) (i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (shiftBody (selectedBody data smoothing)) i x ≐
      qmul (observedWeight data (succ i) x)
        (naturalPoint (twistedResidue (scalarAt smoothing.twist x) (scalarAt smoothing.modulus x) (succ i))) := by
  rw [inst2_shiftBody,selected_at]
  exact qmul_commutative _ _

/-- The direct normalized error numerator involves only the number of
actual terms, the logarithmic order, and an absolute character budget. -/
def errorNumerator (X b k : PTm n) : PTm n := X*((b*pw b k)*(twistCost+two))

/-- Exact active cutoff of the original window scan. -/
def activeCutoff (data : Observation) (x : PTm n) : PTm n :=
  scalarAt (lastCutoff data.grid (pred data.length)) x

/-- Actual normalized direct phase projection at the original active cutoff. -/
def directProjection (data : Observation) (smoothing : SmoothingData) (x p : PTm n) : PTm n :=
  sum (directBody data smoothing) (activeCutoff data x) (pairT p x)

private theorem selected_prefix_at (data : Observation) (smoothing : SmoothingData) (X x p s b : PTm n)
    (hX : Γ ⊢[PRAAx] le X (pw two b))
    (hq : Γ ⊢[PRAAx] le one (scalarAt smoothing.modulus x))
    (hd : Γ ⊢[PRAAx] Primes.prime (scalarAt smoothing.twist x))
    (ho : Γ ⊢[PRAAx] par (scalarAt smoothing.twist x) ≐ one)
    (hc : Γ ⊢[PRAAx] gcd (scalarAt smoothing.modulus x) (scalarAt smoothing.twist x) ≐ one)
    (hp : Γ ⊢[PRAAx] le (twistPhaseClock (scalarAt smoothing.twist x) s) p)
    (hr : Γ ⊢[PRAAx] le (phasePrecisionFloor (relativeColumnPrecision (scalarAt smoothing.modulus x) s)) p) :
    Γ ⊢[PRAAx] distanceBounded (sum (directBody data smoothing) X (pairT p x))
      (sum (shiftBody (selectedBody data smoothing)) X x) (errorNumerator X b (scalarAt data.order x)) (pw two s) := by
  let f := directBody data smoothing
  let g := shiftBody (selectedBody data smoothing)
  let A := (b*pw b (scalarAt data.order x))*(twistCost+two)
  let E := pw two s
  have rows : Γ ⊢[PRAAx] termsDistance f g X (pairT p x) x A E := by
    refine .allI (.impI ?_)
    let sh (u : PTm n) := Syn.shift u
    let i : PTm (n+1) := var 0
    let y := sh x
    let q := scalarAt smoothing.modulus y
    let d := scalarAt smoothing.twist y
    let Δ := lt i (sh X)::Γ.map Fm.shift
    have hX' : Δ ⊢[PRAAx] le (sh X) (pw two (sh b)) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,pw,subst_ap2,two,one,PTm.subst_succ,PTm.subst_zero] using hX.shift.wk
    have hq' : Δ ⊢[PRAAx] le one q := by
      simpa only [Δ,q,y,sh,Syn.shift,subst_scalarAt] using (Order.shift_one_le hq).wk
    have hd' : Δ ⊢[PRAAx] Primes.prime d := by
      simpa only [Δ,d,y,sh,Syn.shift,subst_scalarAt] using (Fermat.prime_shift hd).wk
    have ho' : Δ ⊢[PRAAx] par d ≐ one := by
      simpa only [Δ,d,y,sh,Fm.shift,Syn.shift,Fm.subst_eq,par,subst_ap1,subst_scalarAt,
        one,PTm.subst_succ,PTm.subst_zero] using ho.shift.wk
    have hc' : Δ ⊢[PRAAx] gcd q d ≐ one := by
      simpa only [Δ,q,d,y,sh,Fm.shift,Syn.shift,Fm.subst_eq,subst_gcd',subst_scalarAt,
        one,PTm.subst_succ,PTm.subst_zero] using hc.shift.wk
    have hp' : Δ ⊢[PRAAx] le (twistPhaseClock d (sh s)) (sh p) := by
      simpa only [Δ,d,y,sh,Fm.shift,Syn.shift,subst_le,subst_twistPhaseClock,subst_scalarAt] using hp.shift.wk
    have hr' : Δ ⊢[PRAAx] le (phasePrecisionFloor (relativeColumnPrecision q (sh s))) (sh p) := by
      simpa only [Δ,q,y,sh,Fm.shift,Syn.shift,subst_le,subst_phasePrecisionFloor,
        subst_relativeColumnPrecision,subst_scalarAt] using hr.shift.wk
    have ht : Δ ⊢[PRAAx] le one (succ i) := Common.one_le_succ i
    have cap : Δ ⊢[PRAAx] le (succ i) (pw two (sh b)) := le_trans Prf.hyp0 hX'
    have weight : Δ ⊢[PRAAx] bounded (observedWeight data (succ i) y)
        (sh b*pw (sh b) (scalarAt data.order y)) one := observed_weight_bounded data (succ i) y (sh b) ht cap
    have precision : Δ ⊢[PRAAx] le one (pw two (sh s)) := unit_positive (sh s)
    have row := distance_mul_left_one precision weight
      (normalized_signed_column_comparison q d (sh p) (succ i) (sh s) ht hq' hd' ho' hc' hp' hr')
    have eq := distance_congr (direct_at data smoothing i y (sh p)).eqSymm (reference_at data smoothing i y).eqSymm
      (.eqRefl _) (.eqRefl _) row
    simpa only [Δ,i,y,sh,Syn.shift,A,E,f,g,subst_pairT,subst_scalarAt,subst_twistCost,
      PTm.subst_mul,PTm.subst_add,pw,subst_ap2,one,two,PTm.subst_succ,PTm.subst_zero] using eq
  exact GaussianRationalRiemannRefinement.sum_distance f g X (pairT p x) x A E (unit_positive s) rows

/-- Direct q-level character differences approximate the original
normalized observed sample at its exact positive cutoff. -/
theorem direct_sampled_prefix (data : Observation) (smoothing : SmoothingData) (x p s b : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hH : Γ ⊢[PRAAx] le one (scalarAt data.length x))
    (hN : Γ ⊢[PRAAx] le (activeCutoff data x) (scalarAt smoothing.cutoff x))
    (hM : Γ ⊢[PRAAx] scalarAt smoothing.mesh x ≐ mesh (clock (scalarAt data.logarithmClock x)))
    (hL : Γ ⊢[PRAAx] le (scalarAt smoothing.mesh x*scalarAt smoothing.cutoff x) (scalarAt smoothing.horizon x))
    (hb : Γ ⊢[PRAAx] le (activeCutoff data x) (pw two b))
    (hq : Γ ⊢[PRAAx] le one (scalarAt smoothing.modulus x))
    (hd : Γ ⊢[PRAAx] Primes.prime (scalarAt smoothing.twist x))
    (ho : Γ ⊢[PRAAx] par (scalarAt smoothing.twist x) ≐ one)
    (hc : Γ ⊢[PRAAx] gcd (scalarAt smoothing.modulus x) (scalarAt smoothing.twist x) ≐ one)
    (hp : Γ ⊢[PRAAx] le (twistPhaseClock (scalarAt smoothing.twist x) s) p)
    (hr : Γ ⊢[PRAAx] le (phasePrecisionFloor (relativeColumnPrecision (scalarAt smoothing.modulus x) s)) p) :
    Γ ⊢[PRAAx] distanceBounded (directProjection data smoothing x p) (normalizedSample data smoothing x)
      (errorNumerator (activeCutoff data x) b (scalarAt data.order x)) (pw two s) := by
  let N := scalarAt smoothing.cutoff x
  let L := scalarAt smoothing.horizon x
  let F := fact N*fact L
  let X := activeCutoff data x
  let g := shiftBody (selectedBody data smoothing)
  let V := sum g X x
  let R := radiusPoint one F
  have hF : Γ ⊢[PRAAx] le one F := positive_product _ _ (GammaEulerMesh.factorial_positive N) (GammaEulerMesh.factorial_positive L)
  have inv : Γ ⊢[PRAAx] qmul R (naturalPoint F) ≐ qone := by
    change Γ ⊢[PRAAx] qmul (radiusPoint one F) (radiusPoint F one) ≐ qone
    exact (radius_multiply _ _ _ _ hF (le_refl one)).eqTrans
      ((radius_congr (one_mul F) (Common.mul_one_right F)).eqTrans (GaussianRationalTravelScaling.diagonal_point F hF))
  have eq : Γ ⊢[PRAAx] normalizedSample data smoothing x ≐ V :=
    (qmul_congr (.eqRefl R) (sampled_fold_as_euler_prefix data smoothing x hS hH hN hM hL)).eqTrans
      ((qmul_associative _ _ _).eqSymm.eqTrans ((qmul_congr inv (.eqRefl V)).eqTrans
        ((qmul_commutative _ _).eqTrans (qmul_one_right V (sum_canonical g X x)))))
  exact distance_congr (.eqRefl _) eq.eqSymm (.eqRefl _) (.eqRefl _)
    (selected_prefix_at data smoothing X x p s b hb hq hd ho hc hp hr)

def phaseClock (q d s : PTm n) : PTm n :=
  twistPhaseClock d s+phasePrecisionFloor (relativeColumnPrecision q s)

/-- A computed joint clock reaches any dyadic error requested of the
actual normalized signed prefix. -/
theorem computed_direct_sampled_prefix (data : Observation) (smoothing : SmoothingData) (x r : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hH : Γ ⊢[PRAAx] le one (scalarAt data.length x))
    (hN : Γ ⊢[PRAAx] le (activeCutoff data x) (scalarAt smoothing.cutoff x))
    (hM : Γ ⊢[PRAAx] scalarAt smoothing.mesh x ≐ mesh (clock (scalarAt data.logarithmClock x)))
    (hL : Γ ⊢[PRAAx] le (scalarAt smoothing.mesh x*scalarAt smoothing.cutoff x) (scalarAt smoothing.horizon x))
    (hq : Γ ⊢[PRAAx] le one (scalarAt smoothing.modulus x))
    (hd : Γ ⊢[PRAAx] Primes.prime (scalarAt smoothing.twist x))
    (ho : Γ ⊢[PRAAx] par (scalarAt smoothing.twist x) ≐ one)
    (hc : Γ ⊢[PRAAx] gcd (scalarAt smoothing.modulus x) (scalarAt smoothing.twist x) ≐ one) :
    let X := activeCutoff data x
    let b := binaryLength X
    let s := r+binaryLength (errorNumerator X b (scalarAt data.order x))
    let p := phaseClock (scalarAt smoothing.modulus x) (scalarAt smoothing.twist x) s
    Γ ⊢[PRAAx] distanceBounded (directProjection data smoothing x p) (normalizedSample data smoothing x) one (pw two r) := by
  intro X b s p
  let A := errorNumerator X b (scalarAt data.order x)
  have old := direct_sampled_prefix data smoothing x p s b hS hH hN hM hL (binary_length_correct X).andE₁
    hq hd ho hc (le_add_right _ _) (le_add_left _ _)
  exact distance_radius_mono _ _ A _ one _ (unit_positive s) (unit_positive r)
    (le_congr (.eqRefl _) (one_mul _).eqSymm (GaussianRootAdequacySchedule.binary_power_budget A r)) old

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderDirectTwistedPrefix
