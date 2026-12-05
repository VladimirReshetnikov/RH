import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalTerminalCharges
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalActiveFoldTerminal
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.GeometricPrimeCoefficientMass
import IPRADerivations.Core.BinderTactics

/-! The terminal error on the original active rational fold is paid by
the mass of its original harmonic coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalTerminalFold

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLogPow2 (S_pow2)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr subst_radiusPoint)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFiniteSum (sum subst_sum multiply_body_at)
open GaussianRationalHorner (positive_product qmul qzero subst_qzero)
open GaussianRationalMetric (distanceBounded subst_distanceBounded)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeometricPrimeCoefficientMass (coefficient_mass_bound)
open PrimeRemainderGeometricHinge
  (arithmeticCoefficient hingeBody lastCutoff packedGrid packed_denominator_at packed_scale_at primeHinge primeRemainderHinge)
open PrimeRemainderHarmonicBound (SmoothingData logNum)
open PrimeRemainderObservedEntryFold (Observation sampled_mask_iff)
open PrimeRemainderRationalActiveFold (originalRows originalInput original_row_at original_active_sum)
open PrimeRemainderRationalActiveFoldTerminal (entryRows entryInput subst_entryInput)
open PrimeRemainderRationalFold
  (entryBody entryValue foldBody foldData fold_row_at largeBaseAt normalizedSeries subst_entryValue
    subst_foldData subst_largeBaseAt)
open PrimeRemainderRationalHinge (originalHinge reweight)
open PrimeRemainderRationalTerminalCharges (occupied_terminal_error)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n m : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_scalarAt (σ : Fin n → PTm m) (p : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt p x) = scalarAt p (Syn.subst σ x) := by
  simp only [scalarAt,Syn.subst_subst]

private theorem large_base_at_pair (grid : Grid) (horizon : PTm 1) (data : SmoothingData) (i x : PTm n) :
    Γ ⊢[PRAAx] scalarAt (originalHinge grid horizon data).largeBase (pairT i x) ≐ largeBaseAt grid x := by
  let y := pairT i x
  have read : scalarAt (originalHinge grid horizon data).largeBase y =
      pw (succ (scalarAt (packedGrid grid).denominator y)) (pw (scalarAt (packedGrid grid).scale y) (num 3)) := by
    simp only [originalHinge,primeRemainderHinge,primeHinge,packedGrid,scalarAt,pw,PTm.subst_succ,PTm.subst_num,subst_ap2]
  change Γ ⊢[PRAAx] scalarAt (originalHinge grid horizon data).largeBase y ≐ largeBaseAt grid x
  rw [read,packed_denominator_at,packed_scale_at]
  change Γ ⊢[PRAAx] largeBaseAt grid (sndT y) ≐ largeBaseAt grid x
  ipra_congr (largeBaseAt grid (var 0) : PTm 1) with [snd_pair i x] using [subst_largeBaseAt]

private theorem shift_source_input (grid : Grid) (horizon U V : PTm 1) (data : SmoothingData) (x : PTm n) :
    Syn.shift (originalInput grid horizon U V data x) = originalInput grid horizon U V data (Syn.shift x) := by
  simp only [originalInput,Syn.shift,subst_pairT,subst_foldData,subst_scalarAt,subst_largeBaseAt,subst_radiusPoint,
    PTm.subst_monus,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,subst_ap2,fact]

private def varyingRows (f g budget : PTm 2) (N x y z D : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ distanceBounded (inst2 f (var 0) (Syn.shift x))
    (inst2 g (var 0) (Syn.shift y)) (inst2 budget (var 0) (Syn.shift z)) (Syn.shift D))

ipra_subst varyingRows [Syn.subst_shift,Syn.shift_subst]

private def sumLaw (f g budget : PTm 2) (N x y z D k : PTm n) : Fm PTm n :=
  le k N ⟶ distanceBounded (sum f k x) (sum g k y) (ap2 (sumF budget) k z) D

ipra_subst sumLaw [subst_ap2]

private theorem sum_varying (f g budget : PTm 2) (N x y z D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] varyingRows f g budget N x y z D) :
    Γ ⊢[PRAAx] distanceBounded (sum f N x) (sum g N y) (ap2 (sumF budget) N z) D := by
  have ds := Order.shift_one_le hD
  have rows : Γ.map Fm.shift ⊢[PRAAx] varyingRows f g budget (Syn.shift N) (Syn.shift x)
      (Syn.shift y) (Syn.shift z) (Syn.shift D) := by
    simpa only [Fm.shift,Syn.shift,subst_varyingRows] using h.shift
  have all : Γ ⊢[PRAAx] .all (sumLaw f g budget (Syn.shift N) (Syn.shift x) (Syn.shift y)
      (Syn.shift z) (Syn.shift D) (var 0)) := by
    ipra_qfind (⟨le_QF _ _,le_QF _ _⟩) [subst_sumLaw]
    · exact .impI (distance_congr (GaussianRationalFiniteSum.sum_zero _ _).eqSymm
        (GaussianRationalFiniteSum.sum_zero _ _).eqSymm (sum_zero _ _).eqSymm (.eqRefl _)
        (distance_refl_zero qzero D hD.wk))
    · refine .impI ?_
      let i : PTm (n+1) := var 0
      let X := Syn.shift x
      let Y := Syn.shift y
      let Z := Syn.shift z
      let B := Syn.shift D
      let M := Syn.shift N
      let Δ := lt i M::sumLaw f g budget M X Y Z B i::Γ.map Fm.shift
      have rows' : Δ ⊢[PRAAx] varyingRows f g budget M X Y Z B := rows.wk.wk
      have item : Δ ⊢[PRAAx] lt i M ⟶ distanceBounded (inst2 f i X) (inst2 g i Y) (inst2 budget i Z) B := by
        simpa only [varyingRows,Fm.subst_imp,subst_lt,subst_distanceBounded,subst_inst2,
          Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using rows'.allE i
      have row := item.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt i M)
      have ih := (Prf.hyp1 : Δ ⊢[PRAAx] sumLaw f g budget M X Y Z B i).impE
        (le_trans (le_succ_self i) (Prf.hyp0 : Δ ⊢[PRAAx] lt i M))
      exact distance_congr (GaussianRationalFiniteSum.sum_succ _ _ _).eqSymm
        (GaussianRationalFiniteSum.sum_succ _ _ _).eqSymm (sum_succ budget i Z).eqSymm (.eqRefl _)
        (GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ ds.wk.wk ih row)
  have done : Γ ⊢[PRAAx] sumLaw f g budget N x y z D N := by
    simpa only [subst_sumLaw,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE N
  exact done.impE (le_refl _)

private theorem entry_read (o : Observation) (U V : PTm 1) (data : SmoothingData) (x i : PTm n) :
    let H := fact (scalarAt data.cutoff x)*fact (scalarAt data.horizon x)
    Γ ⊢[PRAAx] inst2 (entryRows o.grid o.length U V data) i (entryInput data x) ≐
      qmul (radiusPoint one H) (entryValue o.grid o.length U V data (pairT (succ i) x)) := by
  intro H
  have row := multiply_body_at (Γ := Γ)
    (shiftBody (entryBody o.grid o.length U V data)) (radiusPoint one H) i x
  rw [inst2_shiftBody] at row
  simpa only [entryRows,entryInput,H,entryBody,inst2,subst_entryValue,subst_pairT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one] using row

private theorem active_terminal_row (o : Observation) (U V : PTm 1) (data : SmoothingData)
    (x i r : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt o.grid.denominator x))
    (hN : Γ ⊢[PRAAx] le one (scalarAt o.length x))
    (hV : Γ ⊢[PRAAx] le one (scalarAt V x))
    (huv : Γ ⊢[PRAAx] lt (scalarAt U x) (scalarAt V x))
    (gap : Γ ⊢[PRAAx] le (scalarAt V x)
      (succ (scalarAt o.grid.denominator x)*monus (scalarAt V x) (scalarAt U x)))
    (hTail : Γ ⊢[PRAAx] le (scalarAt o.grid.denominator x*r) (scalarAt o.length x))
    (hi : Γ ⊢[PRAAx] lt i (scalarAt (lastCutoff o.grid (pred o.length)) x)) :
    let H := fact (scalarAt data.cutoff x)*fact (scalarAt data.horizon x)
    Γ ⊢[PRAAx] distanceBounded (inst2 (originalRows o.grid o.length U V data) i
        (originalInput o.grid o.length U V data x))
      (inst2 (entryRows o.grid o.length U V data) i (entryInput data x))
      (two*inst2 (arithmeticCoefficient data) (succ i) x) (H*unit r) := by
  intro H
  let t := succ i
  let y := pairT t x
  let S := scalarAt o.grid.denominator x
  let u := scalarAt U x
  let v := scalarAt V x
  let A := largeBaseAt o.grid x
  let N := scalarAt o.length x
  let g := reweight (originalHinge o.grid o.length data) o.length U V
  have active := (sampled_mask_iff o t x hS hN).iffMpr hi
  have read (p : PTm 1) : Γ ⊢[PRAAx] scalarAt p (sndT y) ≐ scalarAt p x :=
    Prf.eqCongr p (fun _ => snd_pair t x)
  have u' := read U
  have v' := read V
  have N' := read o.length
  have A' := large_base_at_pair (Γ := Γ) o.grid o.length data t x
  have cost : Γ ⊢[PRAAx] inst2 (arithmeticCoefficient data) (fstT y) (sndT y) ≐
      inst2 (arithmeticCoefficient data) t x := congrInst2 _ (fst_pair t x) (snd_pair t x)
  have near := occupied_terminal_error o.grid o.length U V data y S r hS
    (le_congr (.eqRefl _) v'.eqSymm hV) (lt_congr u'.eqSymm v'.eqSymm huv)
    (le_congr v'.eqSymm (congrMul (.eqRefl _) (congrMonus v'.eqSymm u'.eqSymm)) gap)
    (le_congr (.eqRefl _) N'.eqSymm hTail) active
  have original := fold_row_at (Γ := Γ) g (radiusPoint (monus v u) v) (pw (v*A) N) N t x
  have move := qmul_congr (radius_congr (congrMonus v' u') v')
    (radius_congr (congrAp2 (sumF (hingeBody g)) N' (.eqRefl y)) (congrAp2 powF N' (congrMul v' A')))
  have p : Γ ⊢[PRAAx] le one H := positive_product _ _ (factorial_positive _) (factorial_positive _)
  have scaled := distance_mul_left p (unit_positive r) (radius_bounded one H p)
    (distance_congr (move.eqTrans original.eqSymm) (.eqRefl _) (congrMul (.eqRefl two) cost)
      (.eqRefl _) near)
  exact distance_congr (original_row_at o.grid o.length U V data i x).eqSymm
    (entry_read o U V data x i).eqSymm (one_mul _) (.eqRefl _) scaled

/-- The normalized original prime series differs from its active
terminal-free rows by the actual harmonic logarithmic mass. -/
theorem terminal_fold_bound (o : Observation) (U V : PTm 1) (data : SmoothingData) (x r : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt o.grid.denominator x))
    (hN : Γ ⊢[PRAAx] le one (scalarAt o.length x))
    (hV : Γ ⊢[PRAAx] le one (scalarAt V x))
    (huv : Γ ⊢[PRAAx] lt (scalarAt U x) (scalarAt V x))
    (gap : Γ ⊢[PRAAx] le (scalarAt V x)
      (succ (scalarAt o.grid.denominator x)*monus (scalarAt V x) (scalarAt U x)))
    (hTail : Γ ⊢[PRAAx] le (scalarAt o.grid.denominator x*r) (scalarAt o.length x))
    (hX : Γ ⊢[PRAAx] le (scalarAt (lastCutoff o.grid (pred o.length)) x) (scalarAt data.cutoff x))
    (hK : Γ ⊢[PRAAx] le one (scalarAt data.cutoff x))
    (hM : Γ ⊢[PRAAx] le one (scalarAt data.mesh x))
    (hL : Γ ⊢[PRAAx] le (scalarAt data.mesh x*scalarAt data.cutoff x) (scalarAt data.horizon x))
    (hCheb : Γ ⊢[PRAAx] le (scalarAt data.mesh x*pw two (two*(two*scalarAt data.cutoff x)))
      (scalarAt data.horizon x)) :
    let X := scalarAt (lastCutoff o.grid (pred o.length)) x
    let K := scalarAt data.cutoff x
    let H := fact K*fact (scalarAt data.horizon x)
    Γ ⊢[PRAAx] distanceBounded (qmul (radiusPoint one H) (normalizedSeries o.grid o.length U V data x))
      (sum (entryRows o.grid o.length U V data) X (entryInput data x))
      (num 4*(binaryLength K+num 4)) (unit r) := by
  intro X K H
  let U' := unit r
  let D := H*U'
  let M := scalarAt data.mesh x
  let F := fact (scalarAt data.horizon x)
  let w := arithmeticCoefficient data
  let budget := two*shiftBody w
  let src := originalInput o.grid o.length U V data x
  let dst := entryInput data x
  let f := originalRows o.grid o.length U V data
  let g := entryRows o.grid o.length U V data
  have hU := unit_positive (Γ := Γ) r
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _
    (positive_product _ _ (factorial_positive _) (factorial_positive _)) hU
  have table : Γ ⊢[PRAAx] varyingRows f g budget X src dst x D := by
    ipra_enter [hi] with [hS,hN,hV,huv,gap,hTail] using
      [varyingRows,subst_scalarAt,subst_ap2,PTm.subst_mul,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero]
    let i : PTm (n+1) := var 0
    let Δ := lt i (Syn.shift X) :: Γ.map Fm.shift
    let x' := Syn.shift x
    have readIndex : Syn.shift X = scalarAt (lastCutoff o.grid (pred o.length)) x' :=
      subst_scalarAt _ _ _
    have inside : Δ ⊢[PRAAx] lt i (scalarAt (lastCutoff o.grid (pred o.length)) x') := by
      rw [← readIndex]
      exact hi
    have h := active_terminal_row (Γ := Δ) o U V data x' i (Syn.shift r) hS hN hV huv gap hTail inside
    change Δ ⊢[PRAAx] distanceBounded (inst2 f i (Syn.shift src))
      (inst2 g i (Syn.shift dst)) (inst2 budget i x') (Syn.shift D)
    rw [show Syn.shift src = originalInput o.grid o.length U V data x' from shift_source_input _ _ _ _ _ _]
    have budgetAt : inst2 budget i x' = two*inst2 w (succ i) x' := by
      have scaled : inst2 budget i x' = two*inst2 (shiftBody w) i x' := by
        simp only [budget,inst2,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero]
      exact scaled.trans (congrArg (fun z => two*z) (inst2_shiftBody w i x'))
    rw [budgetAt]
    simpa only [Δ,i,x',dst,D,H,K,U',f,g,w,Syn.shift,subst_entryInput,subst_scalarAt,fact,subst_ap2,
      subst_unit,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero] using h
  have raw := sum_varying f g budget X src dst x D hD table
  have factor : Γ ⊢[PRAAx] ap2 (sumF budget) X x ≐ two*ap2 (sumF (shiftBody w)) X x :=
    sum_scale_bounded _ _ _ _ _ _ (.allI (.impI (by
      simp only [budget,inst2,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,Syn.shift]
      exact .eqRefl _)))
  have full : Γ ⊢[PRAAx] le (ap2 (sumF (shiftBody w)) X x) (ap2 (sumF w) (succ K) x) :=
    le_trans (SumReindex.sum_le_bound (shiftBody w) hX)
      (le_congr (.eqRefl _) (sum_shift w K x).eqSymm (le_add_left _ _))
  have coeff := le_trans (le_congr factor.eqSymm (.eqRefl _) (mul_le_mul_left two full))
    (mul_le_mul_left two (coefficient_mass_bound data x hK hM hL hCheb))
  have log : Γ ⊢[PRAAx] le (logNum M F K) (binaryLength K*F) :=
    Order.monus_le_of_le_add (le_trans
      (S_mono F (mul_le_mul_left M (binary_length_correct K).andE₁))
      (S_pow2 M F (binaryLength K)))
  have endCost : Γ ⊢[PRAAx] le (ap2 (sumF budget) X x) ((num 4*(binaryLength K+num 4))*H) :=
    le_trans coeff (le_congr (by ipra_ring) (by dsimp only [H,F]; ipra_ring)
      (mul_le_mul_left (num 4*fact K) (add_le_add_right (num 4*F) log)))
  have paid := distance_radius_mono _ _ _ _ _ _ hD hU
    (le_congr (.eqRefl _) (mul_assoc _ _ _) (mul_le_mul_right U' endCost)) raw
  exact distance_congr (original_active_sum o U V data x hS hN hV hX).eqSymm
    (.eqRefl _) (.eqRefl _) (.eqRefl _) paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalTerminalFold
