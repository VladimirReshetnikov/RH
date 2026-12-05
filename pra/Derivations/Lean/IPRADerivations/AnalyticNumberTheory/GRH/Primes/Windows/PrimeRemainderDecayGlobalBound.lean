import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderDecayErrorBound
import IPRADerivations.Foundations.FiniteObservations.MetricKernel

/-! Sum the dyadically decaying entry error independently of the prime cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderDecayGlobalBound

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRootSchedule (binaryLength subst_binaryLength)
open RawCharacterFractionalLogWeight (stride)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.FiniteObservations.MetricKernel
  (meet meet_left meet_right meet_le_left meet_le_right)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt)
open SignedGammaWindowSelection.Grid (scalarAt)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderObservedEntryFold (Observation decayComponentBody decay_component_at)
open PrimeRemainderDecayErrorBound (sampled_block_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def prefixLength (r s N : PTm n) : PTm n := meet (unit (r*s)) (succ N)

ipra_subst prefixLength [meet,subst_unit,PTm.subst_mul,PTm.subst_monus,PTm.subst_succ]

private theorem meet_mono_first {x y z : PTm n} (h : Γ ⊢[PRAAx] le x y) :
    Γ ⊢[PRAAx] le (meet x z) (meet y z) := by
  refine (le_total y z).orE ?_ ?_
  · exact le_congr (.eqRefl _) (meet_left Prf.hyp0).eqSymm
      (le_trans (meet_le_left x z) h.wk)
  · exact le_congr (.eqRefl _) (meet_right Prf.hyp0).eqSymm (meet_le_right x z)

private theorem prefix_mono (r s N : PTm n) :
    Γ ⊢[PRAAx] le (prefixLength r s N) (prefixLength (succ r) s N) :=
  meet_mono_first (pw_le_pw_exp (le_succ_self one) (mul_le_mul_right s (le_succ_self r)))

private theorem succ_meet_le (B N : PTm n) :
    Γ ⊢[PRAAx] le (meet B (succ N)) (succ (meet B N)) := by
  refine (le_total B N).orE ?_ ?_
  · exact le_congr (.eqRefl _) (congrSucc (meet_left Prf.hyp0).eqSymm)
      (le_trans (meet_le_left B (succ N)) (le_succ_self B))
  · exact le_congr (.eqRefl _) (congrSucc (meet_right Prf.hyp0).eqSymm)
      (meet_le_right B (succ N))

private def stepBudget (data : Observation) (smoothing : SmoothingData) (x : PTm n) : PTm n :=
  let s := stride (scalarAt data.order x) (pw (scalarAt data.grid.scale x) (num 3))
  num 8*unit s*fact (scalarAt smoothing.horizon x)*
    (pw (s+two) (scalarAt data.order x)*unit (scalarAt data.weightClock x))

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (p : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt p x) = scalarAt p (Syn.subst σ x) := by
  simp only [scalarAt,Syn.subst_subst]

ipra_subst stepBudget [subst_scalarAt,RawCharacterFractionalLogWeight.subst_stride,subst_unit,
  fact,subst_ap2,PTm.subst_num,PTm.subst_mul,PTm.subst_add]

private theorem clipped_block (data : Observation) (smoothing : SmoothingData) (r N x : PTm n)
    (hMesh : Γ ⊢[PRAAx] le one (scalarAt smoothing.mesh x))
    (hHorizon : Γ ⊢[PRAAx] le (scalarAt smoothing.mesh x*pw two (two*(two*N))) (scalarAt smoothing.horizon x))
    (hb : Γ ⊢[PRAAx] le one (pw (scalarAt data.grid.scale x) (num 3))) :
    let f := decayComponentBody true data smoothing
    let s := stride (scalarAt data.order x) (pw (scalarAt data.grid.scale x) (num 3))
    let A := prefixLength r s N
    let B := prefixLength (succ r) s N
    Γ ⊢[PRAAx] le (unit r*ap2 (sumF (offB f)) (monus B A) (pairT A x)) (stepBudget data smoothing x) := by
  intro f s A B
  let R := unit (r*s)
  let R' := unit (succ r*s)
  let U := meet R' N
  have hR : Γ ⊢[PRAAx] le R R' :=
    pw_le_pw_exp (le_succ_self one) (mul_le_mul_right s (le_succ_self r))
  have hAB := prefix_mono (Γ := Γ) r s N
  refine (le_total R (succ N)).orE ?_ ?_
  · let Δ := le R (succ N)::Γ
    have eqA : Δ ⊢[PRAAx] A ≐ R := meet_left Prf.hyp0
    have meshAtU : Δ ⊢[PRAAx] le (scalarAt smoothing.mesh x*pw two (two*(two*U))) (scalarAt smoothing.horizon x) :=
      le_trans (mul_le_mul_left _ (pw_le_pw_exp (le_succ_self one)
        (mul_le_mul_left two (mul_le_mul_left two (meet_le_right R' N))))) hHorizon.wk
    have lengthAtU : Δ ⊢[PRAAx] le (A+monus B A) (succ U) :=
      le_congr (eq_add_of_le hAB.wk) (.eqRefl _) (succ_meet_le R' N)
    exact sampled_block_bound data smoothing r A (monus B A) U x hMesh.wk meshAtU hb.wk
      (le_congr (.eqRefl _) eqA.eqSymm (le_refl R)) lengthAtU (meet_le_left R' N)
  · let Δ := le (succ N) R::Γ
    have eqA : Δ ⊢[PRAAx] A ≐ succ N := meet_right Prf.hyp0
    have eqB : Δ ⊢[PRAAx] B ≐ succ N := meet_right (le_trans Prf.hyp0 hR.wk)
    have dz : Δ ⊢[PRAAx] monus B A ≐ zero :=
      le_congr eqB.eqSymm eqA.eqSymm (le_refl (succ N))
    have tail := (congrAp2 (sumF (offB f)) dz (.eqRefl (pairT A x))).eqTrans (sum_zero _ _)
    exact le_congr ((congrMul (.eqRefl _) tail).eqTrans (mul_zero _)).eqSymm (.eqRefl _) (zero_le _)

private theorem prefix_at_zero (data : Observation) (smoothing : SmoothingData) (s N x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (decayComponentBody true data smoothing)) (prefixLength zero s N) x ≐ zero := by
  let f := decayComponentBody true data smoothing
  have cap : Γ ⊢[PRAAx] unit (zero*s) ≐ one :=
    (congrAp2 powF (zero_mul s) (.eqRefl _)).eqTrans (pw_zero two)
  have len : Γ ⊢[PRAAx] prefixLength zero s N ≐ one :=
    (meet_left (le_congr cap.eqSymm (.eqRefl _) (Common.one_le_succ N))).eqTrans cap
  have hz : Γ ⊢[PRAAx] inst2 f zero x ≐ zero := by
    rw [decay_component_at]
    simp only [if_true]
    exact (congrMul (congrMul (congrMul (.eqRefl _)
      (HarmonicLambda.lam_d0 wt (.eqRefl zero))) (.eqRefl _)) (.eqRefl _)).eqTrans (by ipra_ring)
  exact (congrAp2 (sumF f) len (.eqRefl _)).eqTrans ((sum_succ' f zero x).eqTrans
    ((congrAdd (sum_zero f x) hz).eqTrans (zero_add zero)))

private theorem prefix_step (data : Observation) (smoothing : SmoothingData) (r N x : PTm n)
    (hMesh : Γ ⊢[PRAAx] le one (scalarAt smoothing.mesh x))
    (hHorizon : Γ ⊢[PRAAx] le (scalarAt smoothing.mesh x*pw two (two*(two*N))) (scalarAt smoothing.horizon x))
    (hb : Γ ⊢[PRAAx] le one (pw (scalarAt data.grid.scale x) (num 3))) :
    let f := decayComponentBody true data smoothing
    let s := stride (scalarAt data.order x) (pw (scalarAt data.grid.scale x) (num 3))
    let C := two*stepBudget data smoothing x
    let A := ap2 (sumF f) (prefixLength r s N) x
    let B := ap2 (sumF f) (prefixLength (succ r) s N) x
    (Γ ⊢[PRAAx] le (unit r*A+C) (unit r*C)) →
    (Γ ⊢[PRAAx] le (unit (succ r)*B+C) (unit (succ r)*C)) := by
  intro f s C A B ih
  let U := prefixLength r s N
  let V := prefixLength (succ r) s N
  let D := ap2 (sumF (offB f)) (monus V U) (pairT U x)
  have pay : Γ ⊢[PRAAx] le (two*(unit r*D)) C :=
    mul_le_mul_left two (clipped_block data smoothing r N x hMesh hHorizon hb)
  have tail := add_le_add₂ (le_refl (two*(unit r*A))) (add_le_add₂ pay (le_refl C))
  have step : Γ ⊢[PRAAx] le ((unit r*two)*(A+D)+C) (two*(unit r*C)) :=
    le_trans (le_congr (by ipra_ring) (by ipra_ring) tail) (mul_le_mul_left two ih)
  have sumEq : Γ ⊢[PRAAx] B ≐ A+D :=
    (congrAp2 (sumF f) (eq_add_of_le (prefix_mono r s N)) (.eqRefl x)).eqTrans (sum_split f U (monus V U) x)
  have rate := pw_succ (Γ := Γ) two r
  exact le_congr
    ((show Γ ⊢[PRAAx] (unit r*two)*(A+D)+C ≐ unit (succ r)*B+C by
      exact congrAdd (congrMul rate.eqSymm sumEq.eqSymm) (.eqRefl _)))
    ((show Γ ⊢[PRAAx] two*(unit r*C) ≐ unit (succ r)*C by
      exact (by ipra_ring : Γ ⊢[PRAAx] two*(unit r*C) ≐ (unit r*two)*C).eqTrans
        (congrMul rate.eqSymm (.eqRefl _))))
    step

/-- The sampled contribution to the actual rounding discrepancy has a
finite upper bound independent of the cutoff. -/
theorem sampled_sum_bound (data : Observation) (smoothing : SmoothingData) (N x : PTm n)
    (hMesh : Γ ⊢[PRAAx] le one (scalarAt smoothing.mesh x))
    (hHorizon : Γ ⊢[PRAAx] le (scalarAt smoothing.mesh x*pw two (two*(two*N))) (scalarAt smoothing.horizon x))
    (hb : Γ ⊢[PRAAx] le one (pw (scalarAt data.grid.scale x) (num 3))) :
    let F := fact (scalarAt smoothing.horizon x)
    let K := scalarAt data.weightClock x
    let s := stride (scalarAt data.order x) (pw (scalarAt data.grid.scale x) (num 3))
    Γ ⊢[PRAAx] le (ap2 (sumF (decayComponentBody true data smoothing)) (succ N) x)
      (num 16*unit s*F*(pw (s+two) (scalarAt data.order x)*unit K)) := by
  intro F K s
  let f := decayComponentBody true data smoothing
  let C := two*stepBudget data smoothing x
  let top := binaryLength (succ N)
  let P : Fm PTm (n+1) :=
    le (unit (var 0)*ap2 (sumF f) (prefixLength (var 0) (Syn.shift s) (Syn.shift N)) (Syn.shift x)+Syn.shift C)
      (unit (var 0)*Syn.shift C)
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst top) := by
    refine qfIndUpTo top (le_QF _ _) ?_ ?_
    · simp only [P,subst_le,subst_unit,subst_ap2,subst_prefixLength,PTm.subst_mul,PTm.subst_add,
        Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      have hz := prefix_at_zero (Γ := Γ) data smoothing s N x
      exact le_congr ((congrAdd (congrMul (.eqRefl _) hz) (.eqRefl _)).eqTrans (by ipra_ring)).eqSymm
        ((congrMul (pw_zero two) (.eqRefl C)).eqTrans (one_mul C)).eqSymm (le_refl C)
    · simp only [P,subst_le,subst_unit,subst_ap2,subst_prefixLength,PTm.subst_mul,PTm.subst_add,
        Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      refine .impI ?_
      let T := Syn.shift top
      let j : PTm (n+1) := var 0
      let X := Syn.shift x
      let Y := Syn.shift N
      let Δ := lt j T::P::Γ.map Fm.shift
      have mesh' : Δ ⊢[PRAAx] le one (scalarAt smoothing.mesh X) := by
        simpa only [X,Syn.shift,subst_scalarAt] using (Order.shift_one_le hMesh).wk.wk
      have horizon' : Δ ⊢[PRAAx] le (scalarAt smoothing.mesh X*pw two (two*(two*Y)))
          (scalarAt smoothing.horizon X) := by
        simpa only [X,Y,Syn.shift,subst_scalarAt,subst_ap2,PTm.subst_mul,PTm.subst_succ,
          PTm.subst_zero,one,two] using (Order.shift_le hHorizon).wk.wk
      have b' : Δ ⊢[PRAAx] le one (pw (scalarAt data.grid.scale X) (num 3)) := by
        simpa only [X,Syn.shift,subst_scalarAt,subst_ap2,PTm.subst_num] using (Order.shift_one_le hb).wk.wk
      have ih : Δ ⊢[PRAAx] P := Prf.hyp1
      have ih' : Δ ⊢[PRAAx] le
          (unit j*ap2 (sumF f) (prefixLength j
            (stride (scalarAt data.order X) (pw (scalarAt data.grid.scale X) (num 3))) Y) X+
            two*stepBudget data smoothing X)
          (unit j*(two*stepBudget data smoothing X)) := by
        simpa only [P,C,s,j,X,Y,Syn.shift,subst_stepBudget,subst_scalarAt,
          RawCharacterFractionalLogWeight.subst_stride,subst_ap2,PTm.subst_num,PTm.subst_mul,
          one,two,PTm.subst_succ,PTm.subst_zero] using ih
      have next := prefix_step (Γ := Δ) data smoothing j Y X mesh' horizon' b' ih'
      simpa only [Δ,T,P,C,s,j,X,Y,Syn.shift,subst_stepBudget,subst_scalarAt,
        RawCharacterFractionalLogWeight.subst_stride,subst_ap2,PTm.subst_num,PTm.subst_mul,
        one,two,PTm.subst_succ,PTm.subst_zero] using next
  have shown : Γ ⊢[PRAAx] le (unit top*ap2 (sumF f) (prefixLength top s N) x+C) (unit top*C) := by
    simpa only [P,subst_le,subst_unit,subst_ap2,subst_prefixLength,PTm.subst_mul,PTm.subst_add,
      Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using main
  have sPos : Γ ⊢[PRAAx] le one s :=
    le_congr (by ipra_ring) (.eqRefl _) (Common.mul_le_mul (Common.one_le_succ _) hb)
  have exp : Γ ⊢[PRAAx] le top (top*s) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left top sPos)
  have cap : Γ ⊢[PRAAx] le (succ N) (unit (top*s)) :=
    le_trans (GaussianRootSchedule.binary_length_correct (succ N)).andE₁
      (pw_le_pw_exp (le_succ_self one) exp)
  let V := ap2 (sumF f) (prefixLength top s N) x
  have hVC : Γ ⊢[PRAAx] le (unit top*V) (unit top*C) :=
    le_trans (le_add_right _ _) shown
  have eq : Γ ⊢[PRAAx] V ≐ ap2 (sumF f) (succ N) x :=
    congrAp2 (sumF f) (meet_right cap) (.eqRefl _)
  have paid := mul_le_cancel_at (Common.pos_of_one_le (unit_positive top))
    (le_congr (congrMul (.eqRefl _) eq) (.eqRefl _) hVC)
  exact le_congr (.eqRefl _) (by unfold C stepBudget; ipra_ring) paid

open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (positive_product)
open PrimeRemainderGeometricHinge (arithmeticCoefficient)
open PrimeRemainderEntryFold (weightedBody weightedErrorBody)
open PrimeRemainderObservedEntryFold (cutoffClocks geometricBody negativeBody decayErrorBody
  unscaledDecayErrorBody decay_error_split decay_error_numerator_factor decaying_negative_fold_distance)
open PrimeRemainderDecayErrorBound (rounding_sum_bound)

/-- Pay the root rounding with its own clock. The remaining radius has a
coefficient independent of how many harmonic prime-power rows are used. -/
theorem negative_fold_uniform_radius (data : Observation) (smoothing : SmoothingData) (x : PTm n)
    (hMesh : Γ ⊢[PRAAx] le one (scalarAt smoothing.mesh x))
    (hHorizon : Γ ⊢[PRAAx] le (scalarAt smoothing.mesh x*pw two (two*(two*scalarAt smoothing.cutoff x)))
      (scalarAt smoothing.horizon x))
    (hClocks : Γ ⊢[PRAAx] cutoffClocks data (scalarAt smoothing.cutoff x) x)
    (hRounding : Γ ⊢[PRAAx] le
      (scalarAt smoothing.cutoff x*pw (binaryLength (scalarAt smoothing.cutoff x)+two) (scalarAt data.order x))
      (unit (scalarAt data.weightClock x))) :
    let N := scalarAt smoothing.cutoff x
    let F := fact (scalarAt smoothing.horizon x)
    let E := pw (scalarAt data.grid.scale x) (num 3)
    let s := stride (scalarAt data.order x) E
    let W := arithmeticCoefficient smoothing
    Γ ⊢[PRAAx] distanceBounded
      (sum (weightedBody W (geometricBody data)) (succ N) x)
      (sum (weightedBody W (negativeBody data)) (succ N) x)
      (E*fact N*F*(num 16*unit s*pw (s+two) (scalarAt data.order x)+num 8))
      (succ (scalarAt data.grid.denominator x)) := by
  intro N F E s W
  let K := unit (scalarAt data.weightClock x)
  let D := succ (scalarAt data.grid.denominator x)
  let C := num 16*unit s*pw (s+two) (scalarAt data.order x)+num 8
  let B := E*fact N*F*C
  let A := ap2 (sumF (weightedErrorBody W (decayErrorBody data))) (succ N) x
  let p := ap2 (sumF (unscaledDecayErrorBody data smoothing)) (succ N) x
  have hb : Γ ⊢[PRAAx] le one E :=
    GaussianFactorBudget.power_positive (scalarAt data.grid.scale x) (num 3) hClocks.andE₂.andE₁
  have sample := sampled_sum_bound data smoothing N x hMesh hHorizon hb
  have round := rounding_sum_bound data smoothing N x hMesh hHorizon
  have payRound : Γ ⊢[PRAAx] le (ap2 (sumF (decayComponentBody false data smoothing)) (succ N) x) (num 8*F*K) :=
    le_trans round (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (num 8*F) hRounding))
  have bound : Γ ⊢[PRAAx] le p (F*C*K) :=
    le_congr (decay_error_split data smoothing (succ N) x).eqSymm (by unfold C; ipra_ring)
      (add_le_add₂ sample payRound)
  have aBound : Γ ⊢[PRAAx] le A (B*K) :=
    le_congr (decay_error_numerator_factor data smoothing x).eqSymm (by unfold B; ipra_ring)
      (mul_le_mul_left (E*fact N) bound)
  have hD : Γ ⊢[PRAAx] le one D := Common.one_le_succ _
  have hDK : Γ ⊢[PRAAx] le one (D*K) := positive_product D K hD (unit_positive _)
  exact distance_radius_mono _ _ A (D*K) B D hDK hD
    (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right D aBound))
    (decaying_negative_fold_distance data smoothing x hClocks)

open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderObservedEntryFold (sampledBody sampled_fold_distance uniformAllowance uniformDenominator
  cutoff_clocks_positive input_clocks_of_cutoff)

/-- The approximation from the actual sampled Dirichlet fold to the
original signed negative-entry fold combines the existing positive
sampling error and the cutoff-independent negative radius. -/
theorem sampled_negative_uniform_radius (data : Observation) (smoothing : SmoothingData) (x : PTm n)
    (hN : Γ ⊢[PRAAx] le one (scalarAt smoothing.cutoff x))
    (hMesh : Γ ⊢[PRAAx] le one (scalarAt smoothing.mesh x))
    (hL : Γ ⊢[PRAAx] le (scalarAt smoothing.mesh x*scalarAt smoothing.cutoff x)
      (scalarAt smoothing.horizon x))
    (hHorizon : Γ ⊢[PRAAx] le (scalarAt smoothing.mesh x*pw two (two*(two*scalarAt smoothing.cutoff x)))
      (scalarAt smoothing.horizon x))
    (hClocks : Γ ⊢[PRAAx] cutoffClocks data (scalarAt smoothing.cutoff x) x)
    (hRounding : Γ ⊢[PRAAx] le
      (scalarAt smoothing.cutoff x*pw (binaryLength (scalarAt smoothing.cutoff x)+two) (scalarAt data.order x))
      (unit (scalarAt data.weightClock x))) :
    let N := scalarAt smoothing.cutoff x
    let M := scalarAt smoothing.mesh x
    let F := fact (scalarAt smoothing.horizon x)
    let E := pw (scalarAt data.grid.scale x) (num 3)
    let s := stride (scalarAt data.order x) E
    let W := arithmeticCoefficient smoothing
    let P := uniformDenominator data x
    let D := succ (scalarAt data.grid.denominator x)
    let A := uniformAllowance data x*(two*fact N*(logNum M F N+num 4*F))
    let B := E*fact N*F*(num 16*unit s*pw (s+two) (scalarAt data.order x)+num 8)
    Γ ⊢[PRAAx] distanceBounded
      (sum (weightedBody W (sampledBody data)) (succ N) x)
      (sum (weightedBody W (negativeBody data)) (succ N) x)
      (A*D+B*P) (P*D) := by
  intro N M F E s W P D A B
  have hP : Γ ⊢[PRAAx] le one P := cutoff_clocks_positive data N x hClocks
  have hD : Γ ⊢[PRAAx] le one D := Common.one_le_succ _
  have pos := sampled_fold_distance data smoothing x hN hMesh hL hHorizon hP
    (input_clocks_of_cutoff data N x hClocks)
  have neg := negative_fold_uniform_radius data smoothing x hMesh hHorizon hClocks hRounding
  exact GaussianReconstructionRoots.distance_triangle _ _ _ A P B D hP hD pos neg

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderDecayGlobalBound
