import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedPrincipalMixedPerronRetiming
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Averages.RetainedRightPerronSmoothedAverage
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedPrimePowerDenseReindex

/-! The principal Euler Perron sum compared to the sampled short-interval smoothing ramp. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalMixedPerronAverage

open_ipra
open LeanProofs.IPRA (shiftBody inst2_shiftBody)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode sequence_length subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ComplexQuarticDyadicTail (dyadic subst_dyadic)
open GaussianCoefficientNameBounds (bounded_radius_mono_one unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr radius_represents subst_radiusPoint)
open GaussianInverseBinomialRows (negative_congr negative_product)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalFiniteSum (multiplyBody multiply_body_at sum sum_canonical sum_index_congr sum_multiply sum_shift_first)
open GaussianRationalHorner
  (canonical canonical_congr canonical_unique ofGaussian_canonical positive_product qadd_canonical qmul
    qmul_canonical qzero subst_qmul zero_represents)
open GaussianRationalMatrixFiniteSums (negative_as_minusOne sum_zero_of_terms zeroTerms)
open GaussianRationalMetric (bounded distanceBounded qnegative subst_distanceBounded subst_qnegative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalQuadratureDifference (differenceBody difference_body_at finite_sum_difference)
open GaussianRationalRiemannRefinement (sum_distance)
open GaussianUniformFiniteSumBound (summandsBounded)
open GaussianRationalReciprocal (bound_congr bounded_negative bounded_product_one_left)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision
  (canonicalCoefficients qadd_congr qmul_congr qmul_zero_left qmul_zero_right qsub_congr qzero_add qzero_canonical)
open GaussianReciprocalSquareMixedTail
  (mixed_tail_bound rowDenominator rowNumerator rowsBounded subst_rowDenominator subst_rowNumerator)
open GaussianReciprocalHorner (qadd_zero_right qmul_associative)
open GaussianReconstructionRoots (distance_triangle)
open GaussianRootSchedule (binaryLength binary_length_correct subst_binaryLength)
open PrincipalTaylorCommonHead (unitSample)
open PrimePowerCutoffTable (retainedCount)
open RetainedEulerWeightedProduct (logWeight)
open RetainedPrimeAverageUnsmoothing
  (average_distance cutoff literal_average_eq rampBody rampNumerator ramp_body_at smoothed
    subst_rampNumerator subst_windowData window_at windowBody windowData)
open RetainedPrimePowerCoefficients (base exponent indicator indicator_support)
open RetainedPrimePowerConvolution (log_weight_bound)
open RetainedPrimePowerDenseReindex (sum_distance_retained)
open RetainedPrimePowerEulerName (clock shell subst_clock subst_shell)
open RetainedPrincipalMixedPerronColumns
  (coefficient coefficientBody mixed_window_eq_prime_power_fold perronData perron_summand_at subst_coefficient subst_perronData)
open RetainedPrincipalMixedPerronRetiming (mixed_scalar_against_retained)
open RetainedRightContourValueTransfer (weightNumerator weightDenominator weight_denominator_positive)
open RetainedRightPerronSmoothedAverage (scalarMixedRowErrors subst_scalarMixedRowErrors subst_scalarPerronWindow)
open StandardGaussianFiniteFolds (naturalPoint)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem coefficient_bound (q p N B : PTm n) (hN : Γ ⊢[PRAAx] le N (unit B)) :
    Γ ⊢[PRAAx] bounded (coefficient q p N) B one := by
  have character : Γ ⊢[PRAAx] bounded (unitSample q N) one one :=
    bounded_radius_mono_one (Common.eqb_le_one _ _) (radius_bounded _ _ (le_refl one))
  exact bound_congr (.eqRefl _) (Common.mul_one_right B) (.eqRefl _)
    (bounded_product_one_left (le_refl one) (log_weight_bound p N B hN) character)

private theorem coefficient_at_inactive (q p N : PTm n) (inactive : Γ ⊢[PRAAx] indicator N ≐ zero) :
    Γ ⊢[PRAAx] coefficient q p N ≐ qzero := by
  let log := ComplexPhase.logSample p (base N)
  have bit : Γ ⊢[PRAAx] naturalPoint (indicator N) ≐ naturalPoint zero := by
    ipra_congr (naturalPoint (var 0) : PTm 1) with [inactive]
      using [NonprincipalExponentCoefficient.subst_naturalPoint]
  have weight : Γ ⊢[PRAAx] logWeight p N ≐ qzero :=
    (qmul_congr bit (.eqRefl log)).eqTrans (qmul_zero_left _)
  exact (qmul_congr weight (.eqRefl _)).eqTrans (qmul_zero_left _)

private theorem coefficient_at_small (q p N : PTm n) (hN : Γ ⊢[PRAAx] lt N two) :
    Γ ⊢[PRAAx] coefficient q p N ≐ qzero := by
  have choice : Γ ⊢[PRAAx] (indicator N ≐ zero) ⋎ (indicator N ≐ one) := by
    unfold indicator
    apply LeanProofs.IPRA.Foundations.BoundedSyntax.bit_cases
  have inactive : Γ ⊢[PRAAx] indicator N ≐ zero := by
    refine choice.orE Prf.hyp0 ?_
    have hit := indicator_support (Γ := (indicator N ≐ one) :: Γ) N Prf.hyp0
    have head := hit.andE₁.andE₁
    have large := le_trans head
      (le_congr (pw_one (base N)) (.eqRefl _) (AnalyticNumberTheory.PowerCleared.pw_le_exp (Common.pos_of_one_le
        (le_trans Common.one_le_two head)) hit.andE₂.andE₁))
    exact le_lt_absurd _ (le_congr (.eqRefl _) hit.andE₂.andE₂ large) hN.wk
  exact coefficient_at_inactive q p N inactive

private def principalBody : PTm 2 := coefficient (fstT (var 1)) (sndT (var 1)) (var 0)

private theorem principal_body_at (q p N : PTm n) :
    Γ ⊢[PRAAx] inst2 principalBody N (pairT q p) ≐ coefficient q p N := by
  simp only [principalBody,inst2,subst_coefficient,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (coefficient (var 0) (var 1) (var 2) : PTm 3) with [fst_pair q p,snd_pair q p,.eqRefl N]

/-- Finite value of the short-interval smoothing ramp on the principal coefficients. -/
def sampledRampSum (q p y h X : PTm n) : PTm n :=
  sum (shiftBody (rampBody principalBody)) X (windowData y h (pairT q p))

private theorem coefficients_canonical (q p M : PTm n) :
    Γ ⊢[PRAAx] canonicalCoefficients (sequence principalBody M (pairT q p)) := by
  refine .allI (.impI ?_)
  simp only [Syn.shift,subst_sequence,subst_pairT]
  let s (u : PTm n) := Syn.shift u
  let j : PTm (n+1) := var 0
  let x := pairT (s q) (s p)
  let Δ := lt j (length (sequence principalBody (s M) x)) :: Γ.map Fm.shift
  have live : Δ ⊢[PRAAx] lt j (s M) :=
    lt_congr (.eqRefl _) (sequence_length principalBody (s M) x) Prf.hyp0
  have read := (sequence_decode principalBody (x := x) live).eqTrans (principal_body_at (s q) (s p) j)
  exact canonical_congr read (qmul_canonical _ _)

def sampledAverage (q p y h : PTm n) : PTm n := smoothed principalBody y h (pairT q p)

theorem sampled_average_canonical (q p y h : PTm n) :
    Γ ⊢[PRAAx] canonical (sampledAverage q p y h) := qadd_canonical _ _

private theorem principal_window_bound (q p y h : PTm n) :
    Γ ⊢[PRAAx] summandsBounded (windowBody principalBody) h (windowData y h (pairT q p))
      (binaryLength (y+h)) one := by
  refine .allI (.impI ?_)
  simp only [Syn.shift,subst_windowData,subst_pairT,PTm.subst_add,subst_binaryLength,
    one,PTm.subst_succ,PTm.subst_zero]
  let sh (t : PTm n) := Syn.shift t
  let j : PTm (n+1) := var 0
  let Δ := lt j (sh h) :: Γ.map Fm.shift
  let N := sh y+succ j
  let B := binaryLength (sh y+sh h)
  have live : Δ ⊢[PRAAx] lt j (sh h) := Prf.hyp0
  have hN : Δ ⊢[PRAAx] le N (unit B) :=
    le_trans (add_le_add_left (sh y) live) (binary_length_correct (sh y+sh h)).andE₁
  have read := (window_at (Γ := Δ) principalBody (sh y) (sh h) (pairT (sh q) (sh p)) j).eqTrans
    (principal_body_at (sh q) (sh p) N)
  exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) (coefficient_bound (sh q) (sh p) N B hN)

/-- Compare the actual principal ramp to any checked retiming of its
terms through the original cutoff, including the entire smoothing window. -/
theorem sampled_average_against_cutoff_sum (q p y h : PTm n) (g : PTm 2) (x A E : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hE : Γ ⊢[PRAAx] le one E)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift y)) ⟶
      distanceBounded (coefficient (Syn.shift q) (Syn.shift p) (var 0))
        (inst2 g (var 0) (Syn.shift x)) (Syn.shift A) (Syn.shift E))) :
    Γ ⊢[PRAAx] distanceBounded (sampledAverage q p y h) (sum g (succ y) x)
      ((h*binaryLength (y+h))*E+succ y*A) E := by
  have ramp := average_distance principalBody y h (pairT q p) (binaryLength (y+h)) one hh (le_refl one)
    (principal_window_bound q p y h)
  have retimed : Γ ⊢[PRAAx] distanceBounded (cutoff principalBody y (pairT q p)) (sum g (succ y) x)
      (succ y*A) E := by
    refine sum_distance principalBody g (succ y) (pairT q p) x A E hE (.allI (.impI ?_))
    simp only [Syn.shift,subst_pairT,PTm.subst_succ]
    let Δ := lt (var 0) (succ (Syn.shift y)) :: Γ.map Fm.shift
    have step : Δ ⊢[PRAAx] distanceBounded (coefficient (Syn.shift q) (Syn.shift p) (var 0))
        (inst2 g (var 0) (Syn.shift x)) (Syn.shift A) (Syn.shift E) := .impE rows.allOpen.wk Prf.hyp0
    exact distance_congr (principal_body_at (Syn.shift q) (Syn.shift p) (var 0)).eqSymm
      (.eqRefl _) (.eqRefl _) (.eqRefl _) step
  exact distance_congr (.eqRefl _) (.eqRefl _)
    (congrAdd (.eqRefl _) (Common.mul_one_right _)) (one_mul E)
    (distance_triangle _ _ _ _ _ _ _ (le_refl one) hE ramp retimed)

/-- If the retimed terms vanish off the prime powers, only active cutoff
rows contribute to the retiming cost. -/
theorem sampled_average_against_retained_cutoff_sum (q p y h : PTm n) (g : PTm 2) (x A E : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hE : Γ ⊢[PRAAx] le one E)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift y)) ⟶
      ((indicator (var 0) ≐ one) ⟶
        distanceBounded (coefficient (Syn.shift q) (Syn.shift p) (var 0))
          (inst2 g (var 0) (Syn.shift x)) (Syn.shift A) (Syn.shift E)) ⋏
      ((indicator (var 0) ≐ zero) ⟶ (inst2 g (var 0) (Syn.shift x) ≐ qzero)))) :
    Γ ⊢[PRAAx] distanceBounded (sampledAverage q p y h) (sum g (succ y) x)
      ((h*binaryLength (y+h))*E+retainedCount y*A) E := by
  have ramp := average_distance principalBody y h (pairT q p) (binaryLength (y+h)) one hh (le_refl one)
    (principal_window_bound q p y h)
  have retimed : Γ ⊢[PRAAx] distanceBounded (cutoff principalBody y (pairT q p)) (sum g (succ y) x)
      (retainedCount y*A) E := by
    refine sum_distance_retained principalBody g y (pairT q p) x A E hE (.allI (.impI ?_))
    simp only [Syn.shift,subst_pairT,PTm.subst_succ]
    let sh (t : PTm n) := Syn.shift t
    let j : PTm (n+1) := var 0
    let Δ := lt j (succ (sh y)) :: Γ.map Fm.shift
    have live : Δ ⊢[PRAAx] lt j (succ (sh y)) := Prf.hyp0
    have step := rows.allOpen.wk.impE live
    have read := principal_body_at (Γ := Δ) (sh q) (sh p) j
    refine .andI (.impI ?_) (.impI ?_)
    · exact distance_congr read.wk.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
        (step.andE₁.wk.impE Prf.hyp0)
    · exact read.wk.eqTrans ((coefficient_at_inactive (sh q) (sh p) j Prf.hyp0).eqTrans
        (step.andE₂.wk.impE Prf.hyp0).eqSymm)
  exact distance_congr (.eqRefl _) (.eqRefl _)
    (congrAdd (.eqRefl _) (Common.mul_one_right _)) (one_mul E)
    (distance_triangle _ _ _ _ _ _ _ (le_refl one) hE ramp retimed)

/-- A cutoff covering the smoothing interval gives exactly the original finite average. -/
theorem sampledRampSum_eq_average (q p y h X : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hX : Γ ⊢[PRAAx] le (y+h) X) :
    Γ ⊢[PRAAx] sampledRampSum q p y h X ≐ sampledAverage q p y h := by
  let f := rampBody principalBody
  let x := pairT q p
  let W := windowData y h x
  let N := succ (y+h)
  let r := monus (succ X) N
  have eq : Γ ⊢[PRAAx] succ X ≐ N+r := eq_add_of_le (Order.succ_le_succ hX)
  have tail : Γ ⊢[PRAAx] zeroTerms (offB f) r (pairT N W) := by
    refine .allI (.impI ?_)
    let s (u : PTm n) := Syn.shift u
    let i : PTm (n+1) := var 0
    let Y := s y+s h
    let N' := succ Y+i
    let Δ := lt i (s r) :: Γ.map Fm.shift
    have read := (offset_at (Γ := Δ) f (succ Y) i (windowData (s y) (s h) (s x))).eqTrans
      (ramp_body_at principalBody (s y) (s h) (s x) N')
    have late : Δ ⊢[PRAAx] le Y N' := le_trans (le_succ_self Y) (le_add_right _ _)
    have off : Δ ⊢[PRAAx] rampNumerator (s y) (s h) N' ≐ zero :=
      (congrMonus late (le_trans (le_add_right (s y) (s h)) late)).eqTrans (monus_zero zero)
    have hh' : Δ ⊢[PRAAx] le one (s h) := (Order.shift_one_le hh).wk
    have radiusZero : Δ ⊢[PRAAx] radiusPoint zero (s h) ≐ qzero :=
      canonical_unique _ _ _ (s h) (ofGaussian_canonical _ _ hh') qzero_canonical hh'
        (radius_represents zero (s h) hh') (zero_represents _)
    let c := inst2 principalBody N' (s x)
    have atZero : Δ ⊢[PRAAx] qmul (radiusPoint (rampNumerator (s y) (s h) N') (s h)) c ≐ qzero :=
      (qmul_congr ((radius_congr off (.eqRefl (s h))).eqTrans radiusZero) (.eqRefl c)).eqTrans (qmul_zero_left c)
    simpa only [Δ,zeroTerms,i,s,Y,N',N,W,Syn.shift,subst_pairT,subst_windowData,PTm.subst_add,PTm.subst_succ]
      using read.eqTrans atZero
  have e := (sum_index_congr f eq (.eqRefl W)).eqTrans ((GaussianRationalMatrixFiniteSums.sum_split f N r W).eqTrans
    ((qadd_congr (.eqRefl _) (sum_zero_of_terms _ _ _ tail)).eqTrans (qadd_zero_right _ (sum_canonical _ _ _))))
  have zeroRow : Γ ⊢[PRAAx] inst2 f zero W ≐ qzero := (ramp_body_at principalBody y h x zero).eqTrans
    ((qmul_congr (.eqRefl _) ((principal_body_at q p zero).eqTrans
      (coefficient_at_small q p zero Common.one_le_two))).eqTrans (qmul_zero_right _))
  have dropFirst := (sum_shift_first f X W).eqTrans ((qadd_congr zeroRow (.eqRefl _)).eqTrans
    (qzero_add _ (sum_canonical _ _ _)))
  exact dropFirst.eqSymm.eqTrans (e.eqTrans (literal_average_eq principalBody y h x hh
    (coefficients_canonical q p (succ y))))

private def targetBody : PTm 2 := multiplyBody (shiftBody (rampBody principalBody))

private def targetData (Z q p y h : PTm n) : PTm n :=
  pairT (qnegative Z) (windowData y h (pairT q p))

ipra_subst targetData [subst_qnegative,subst_windowData]

private theorem target_at (Z q p y h i : PTm n) :
    Γ ⊢[PRAAx] inst2 targetBody i (targetData Z q p y h) ≐
      qmul (qnegative (coefficient q p (succ i)))
        (qmul Z (radiusPoint (rampNumerator y h (succ i)) h)) := by
  let c := coefficient q p (succ i)
  let r := radiusPoint (rampNumerator y h (succ i)) h
  have read := multiply_body_at (Γ := Γ) (shiftBody (rampBody principalBody)) (qnegative Z) i
    (windowData y h (pairT q p))
  rw [inst2_shiftBody] at read
  have samples := (ramp_body_at (Γ := Γ) principalBody y h (pairT q p) (succ i)).eqTrans
    (qmul_congr (.eqRefl _) (principal_body_at q p (succ i)))
  have perm : Γ ⊢[PRAAx] qmul Z (qmul r c) ≐ qmul c (qmul Z r) :=
    (qmul_associative _ _ _).eqSymm.eqTrans (qmul_commutative _ _)
  exact read.eqTrans ((qmul_congr (.eqRefl _) samples).eqTrans
    ((negative_product Z (qmul r c)).eqSymm.eqTrans
      ((negative_congr perm).eqTrans (negative_product c (qmul Z r)))))

private theorem scalar_at (K s y h S H U Z A D E F i : PTm n)
    (rows : Γ ⊢[PRAAx] scalarMixedRowErrors K s y h S H U Z A D E F)
    (hi : Γ ⊢[PRAAx] lt i (dyadic (shell s))) :
    Γ ⊢[PRAAx] distanceBounded (RetainedRightPerronSeparation.scalarPerronWindow K s y h S H U (succ i))
      (qmul Z (radiusPoint (rampNumerator y h (succ i)) h))
      (rowNumerator A D E F (succ i)) (rowDenominator D F (succ i)) := by
  have actual := rows.allE i
  simp only [Fm.subst_imp,subst_lt,subst_dyadic,subst_shell,subst_distanceBounded,
    subst_scalarPerronWindow,subst_qmul,subst_radiusPoint,subst_rampNumerator,subst_rowNumerator,subst_rowDenominator,
    PTm.subst_succ,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] at actual
  exact .impE actual hi

/-- A principal weighted error row keeps the inverse-square side error and pays retiming in the uniform term. -/
theorem principal_ramp_row_error (K s y h q S H U T p Z A D E F i : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hs : Γ ⊢[PRAAx] le one S) (hu : Γ ⊢[PRAAx] le U (S*H)) (hp : Γ ⊢[PRAAx] le (clock s) p)
    (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] le one F)
    (hi : Γ ⊢[PRAAx] lt i (dyadic (shell s)))
    (rows : Γ ⊢[PRAAx] scalarMixedRowErrors K s y h S H U Z A D E F) :
    let X := dyadic (shell s)
    let B := binaryLength X
    let C := (two*U)*(weightNumerator y h*num 4)
    let G := weightDenominator h S*unit (clock s)
    let N := succ i
    Γ ⊢[PRAAx] bounded
      (inst2 (differenceBody coefficientBody targetBody) i
        (pairT (perronData K y h q S H U T X p) (targetData Z q p y h)))
      (rowNumerator (B*A) D (B*(E*G+C*F)) (F*G) N) (rowDenominator D (F*G) N) := by
  intro X B C G N
  have hG : Γ ⊢[PRAAx] le one G :=
    positive_product _ _ (weight_denominator_positive h S hh hs) (unit_positive (clock s))
  have hN : Γ ⊢[PRAAx] le one N := Common.one_le_succ i
  have dr : Γ ⊢[PRAAx] le one (rowDenominator D F N) :=
    positive_product _ _ (positive_product _ _ hD (positive_product _ _ hN hN)) hF
  have first := mixed_scalar_against_retained K s y h q S H U T X p N hy hh hs hu hN hp
  have second := scalar_at K s y h S H U Z A D E F i rows hi
  have scaled := distance_triangle _ _ _ C G _ _ hG dr first second
  have hX : Γ ⊢[PRAAx] le N (unit B) := le_trans hi (binary_length_correct X).andE₁
  have coeff := bounded_negative _ _ _ (le_refl one) (coefficient_bound q p N B hX)
  have weighted := distance_mul_left_one (positive_product _ _ hG dr) coeff scaled
  have read := (difference_body_at (Γ := Γ) coefficientBody targetBody i
    (perronData K y h q S H U T X p) (targetData Z q p y h)).eqTrans
    (qsub_congr (perron_summand_at K y h q S H U T X p i) (target_at Z q p y h i))
  exact bound_congr read.eqSymm (by dsimp only [rowNumerator,rowDenominator,N]; ipra_ring)
    (by dsimp only [rowDenominator,N]; ipra_ring) weighted

/-- The actual mixed principal Euler window reaches the principal sampled smoothing ramp.
The inverse-square tail retains its original denominator and the phase retiming is uniform. -/
theorem mixed_window_against_sampled_ramp (K s y h q S H U T p Z A D E F : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hs : Γ ⊢[PRAAx] le one S) (hu : Γ ⊢[PRAAx] le U (S*H)) (hp : Γ ⊢[PRAAx] le (clock s) p)
    (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] le one F)
    (rows : Γ ⊢[PRAAx] scalarMixedRowErrors K s y h S H U Z A D E F) :
    let X := dyadic (shell s)
    let B := binaryLength X
    let C := (two*U)*(weightNumerator y h*num 4)
    let G := weightDenominator h S*unit (clock s)
    Γ ⊢[PRAAx] distanceBounded
      (PrincipalRightRefinedBareEulerWindow.mixedWindow K y h q S H U T X p)
      (qmul (qnegative Z) (sampledRampSum q p y h X))
      ((B*A)*(F*G)+(B*(E*G+C*F))*pred X*D) (D*(F*G)) := by
  intro X B C G
  let L := pred X
  let Y := E*G+C*F
  let f := coefficientBody
  let P := perronData K y h q S H U T X p
  let Q := targetData Z q p y h
  let t := differenceBody f targetBody
  let x := pairT P Q
  have Xeq : Γ ⊢[PRAAx] X ≐ succ L := Common.pos_of_one_le (unit_positive (two*shell s))
  have hG : Γ ⊢[PRAAx] le one G :=
    positive_product _ _ (weight_denominator_positive h S hh hs) (unit_positive (clock s))
  have hFG := positive_product F G hF hG
  have range : Γ ⊢[PRAAx] rowsBounded (shiftBody t) one L (B*A) D (B*Y) (F*G) x := by
    refine .allI (.impI ?_)
    let sh (u : PTm n) := Syn.shift u
    let i : PTm (n+1) := var 0
    let N := succ (succ i)
    let Δ := lt i (sh L) :: Γ.map Fm.shift
    have len : Δ ⊢[PRAAx] dyadic (shell (sh s)) ≐ succ (sh L) := by
      simpa only [Δ,sh,X,Fm.shift,Syn.shift,Fm.subst_eq,subst_dyadic,subst_shell,PTm.subst_succ]
        using Xeq.shift.wk
    have hi : Δ ⊢[PRAAx] lt (succ i) (dyadic (shell (sh s))) :=
      lt_congr (.eqRefl _) len.eqSymm (Order.succ_le_succ Prf.hyp0)
    have hu' : Δ ⊢[PRAAx] le (sh U) (sh S*sh H) := by
      simpa only [Δ,sh,Syn.shift,PTm.subst_mul] using (Order.shift_le hu).wk
    have hp' : Δ ⊢[PRAAx] le (clock (sh s)) (sh p) := by
      simpa only [Δ,sh,Syn.shift,subst_clock] using (Order.shift_le hp).wk
    have rows' : Δ ⊢[PRAAx] scalarMixedRowErrors (sh K) (sh s) (sh y) (sh h) (sh S) (sh H) (sh U)
        (sh Z) (sh A) (sh D) (sh E) (sh F) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_scalarMixedRowErrors] using rows.shift.wk
    have err := principal_ramp_row_error
      (sh K) (sh s) (sh y) (sh h) (sh q) (sh S) (sh H) (sh U) (sh T) (sh p) (sh Z)
      (sh A) (sh D) (sh E) (sh F) (succ i)
      (Order.shift_one_le hy).wk (Order.shift_one_le hh).wk (Order.shift_one_le hs).wk hu' hp'
      (Order.shift_one_le hD).wk (Order.shift_one_le hF).wk hi rows'
    have idx : Δ ⊢[PRAAx] N ≐ succ (one+i) := by dsimp only [N]; ipra_ring
    have final := bound_congr (.eqRefl _)
      (congrAdd (.eqRefl _) (congrMul (.eqRefl _) (congrMul (.eqRefl _) (congrMul idx idx))))
      (congrMul (congrMul (.eqRefl _) (congrMul idx idx)) (.eqRefl _)) err
    simpa only [Δ,i,sh,B,C,G,Y,X,x,P,Q,t,f,rowNumerator,rowDenominator,Syn.shift,inst2_shiftBody,subst_pairT,
      subst_perronData,subst_targetData,subst_dyadic,subst_shell,subst_binaryLength,subst_clock,
      RetainedRightContourValueTransfer.subst_weightNumerator,RetainedRightContourValueTransfer.subst_weightDenominator,
      GaussianCoefficientNameBounds.subst_unit,PTm.subst_mul,PTm.subst_num,PTm.subst_add,one,two,
      PTm.subst_succ,PTm.subst_zero] using final
  have zeroCoeff : Γ ⊢[PRAAx] qnegative (coefficient q p one) ≐ qzero :=
    (negative_congr (coefficient_at_small q p one (le_refl two))).eqTrans
      ((negative_as_minusOne qzero).eqTrans (qmul_zero_right _))
  have zeroRow : Γ ⊢[PRAAx] inst2 t zero x ≐ qzero :=
    (difference_body_at f targetBody zero P Q).eqTrans
      ((qsub_congr
        ((perron_summand_at K y h q S H U T X p zero).eqTrans
          ((qmul_congr zeroCoeff (.eqRefl _)).eqTrans (qmul_zero_left _)))
        ((target_at Z q p y h zero).eqTrans
          ((qmul_congr zeroCoeff (.eqRefl _)).eqTrans (qmul_zero_left _)))).eqTrans
      (GaussianCoefficientNormOrder.qsub_self _))
  have drop := (sum_index_congr t Xeq (.eqRefl x)).eqTrans ((sum_shift_first t L x).eqTrans
    ((qadd_congr zeroRow (.eqRefl _)).eqTrans (qzero_add _ (sum_canonical _ _ _))))
  have value := finite_sum_difference (Γ := Γ) f targetBody X P Q
  have average := sum_multiply (Γ := Γ) (shiftBody (rampBody principalBody)) (qnegative Z) X (windowData y h (pairT q p))
  have target := value.eqTrans
    (qsub_congr (mixed_window_eq_prime_power_fold K y h q S H U T X p hu).eqSymm average)
  exact bound_congr (drop.eqSymm.eqTrans target)
    (by dsimp only [Y,L]; ipra_ring) (by ipra_ring)
    (mixed_tail_bound (shiftBody t) one L (B*A) D (B*Y) (F*G) x (le_refl one) hD hFG range)

theorem mixed_window_against_sampled_average (K s y h q S H U T p Z A D E F : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hs : Γ ⊢[PRAAx] le one S) (hu : Γ ⊢[PRAAx] le U (S*H)) (hp : Γ ⊢[PRAAx] le (clock s) p)
    (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] le one F)
    (hX : Γ ⊢[PRAAx] le (y+h) (dyadic (shell s)))
    (rows : Γ ⊢[PRAAx] scalarMixedRowErrors K s y h S H U Z A D E F) :
    let X := dyadic (shell s)
    let B := binaryLength X
    let C := (two*U)*(weightNumerator y h*num 4)
    let G := weightDenominator h S*unit (clock s)
    Γ ⊢[PRAAx] distanceBounded
      (PrincipalRightRefinedBareEulerWindow.mixedWindow K y h q S H U T X p)
      (qmul (qnegative Z) (sampledAverage q p y h))
      ((B*A)*(F*G)+(B*(E*G+C*F))*pred X*D) (D*(F*G)) :=
  distance_congr (.eqRefl _) (qmul_congr (.eqRefl _) (sampledRampSum_eq_average q p y h _ hh hX))
    (.eqRefl _) (.eqRefl _) (mixed_window_against_sampled_ramp K s y h q S H U T p Z A D E F
      hy hh hs hu hp hD hF rows)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalMixedPerronAverage
