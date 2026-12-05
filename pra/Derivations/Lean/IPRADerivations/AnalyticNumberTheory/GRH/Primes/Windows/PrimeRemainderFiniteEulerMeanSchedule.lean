import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderFiniteEulerMeanAlignment

/-! Pay all the retained, twisted, and principal Euler errors using a
computed finite budget over the exact original augmented ordinal list. -/

set_option autoImplicit false
set_option maxHeartbeats 760000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFiniteEulerMeanSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalMetric (distanceBounded)
open GaussianRootAdequacySchedule (binary_power_budget)
open GaussianRootSchedule (binaryLength)
open GeneratedExponentTables (count subst_count)
open PrimeRemainderCenterName (source)
open PrimeRemainderDirectTwistedPrefix (activeCutoff)
open PrimeRemainderEulerMeanRows (strictRightEulerMean)
open PrimeRemainderFiniteEulerMeanAlignment (columnBudget floors originals observed_against_named_mean)
open PrimeRemainderFiniteEulerMeanCompare (totientProjection)
open PrimeRemainderFiniteEulerRetainedName (rowError subst_rowError)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderObservedEntryFold (Observation)
open PrimeRemainderRealMeanRows (subst_table)
open PrimeRemainderTwistOrdinal (table)
open PrincipalRightVaryingMomentName (nameF input)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def rowCost (q d j b : PTm n) : PTm n :=
  rowError q j b+rowError (q*d) (entry (table q d) j) b

ipra_subst rowCost [subst_rowError,subst_table,subst_entry]

private def costBody : PTm 2 :=
  let x := var 1
  rowCost (fstT x) (fstT (sndT x)) (var 0) (sndT (sndT x))

private theorem cost_at (q d j b : PTm n) :
    Γ ⊢[PRAAx] inst2 costBody j (pairT q (pairT d b)) ≐ rowCost q d j b := by
  let x := pairT q (pairT d b)
  have tail : Γ ⊢[PRAAx] sndT x ≐ pairT d b := snd_pair _ _
  simp only [costBody,inst2,subst_rowCost,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (rowCost (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair q (pairT d b),(congrFst tail).eqTrans (fst_pair d b),.eqRefl j,
      (congrSnd tail).eqTrans (snd_pair d b)] using [subst_rowCost]

/-- The sum of every retained-row allowance and the final principal-row
allowance dominates each individual column cost. -/
def totalCost (q d b : PTm n) : PTm n :=
  ap2 (sumF costBody) (count q) (pairT q (pairT d b))+(one+rowError (q*d) (entry (table q d) (count q)) b)

ipra_subst totalCost [subst_ap2,subst_pairT,subst_count,subst_rowError,subst_entry,subst_table,
  one,PTm.subst_succ,PTm.subst_zero]

theorem computed_column_budget (q d b : PTm n) : Γ ⊢[PRAAx] columnBudget q d b (totalCost q d b) := by
  refine .andI (.allI (.impI ?_)) (le_add_left _ _)
  let sh (p : PTm n) := Syn.shift p
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh (count q)) :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i (sh (count q)) := Prf.hyp0
  have countRead : sh (count q) = count (sh q) := by simp only [sh,Syn.shift,subst_count]
  have inside : Δ ⊢[PRAAx] lt i (count (sh q)) := countRead ▸ hi
  have term := sum_term_le costBody (x := pairT (sh q) (pairT (sh d) (sh b))) inside
  have paid : Δ ⊢[PRAAx] le (rowCost (sh q) (sh d) i (sh b)) (totalCost (sh q) (sh d) (sh b)) :=
    le_trans (le_congr (cost_at (sh q) (sh d) i (sh b)) (.eqRefl _) term) (le_add_right _ _)
  change Δ ⊢[PRAAx] le (rowCost (sh q) (sh d) i (sh b)) (sh (totalCost q d b))
  simpa only [sh,Syn.shift,subst_totalCost] using paid

/-- A single named character precision that pays the complete finite
mean comparison at dyadic error `2^-r`. -/
def meanPrecision (r q d b : PTm n) : PTm n := r+binaryLength (succ (count q)*totalCost q d b)

/-- After paying the actual common cutoff and original observation
clocks, the rescaled finite observed mean is within `2^-r` of the
strict-right Euler mean. The column error certificate is computed. -/
theorem observed_against_named_mean_paid (o : Observation) (smoothing : SmoothingData) (r x b floor p t : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) :
    let q := scalarAt smoothing.modulus x
    let d := scalarAt smoothing.twist x
    let X := activeCutoff o x
    let s := meanPrecision r q d b
    (Γ ⊢[PRAAx] source q d) →
    (Γ ⊢[PRAAx] originals o x b X floor p) →
    (Γ ⊢[PRAAx] floors b X floor p s t) →
    let E := ap2 nameF t (input q (succ b) b zero zero b zero)
    (Γ ⊢[PRAAx] distanceBounded (totientProjection o smoothing x (p+num 552)) (strictRightEulerMean s q d b one E)
      one (unit r)) := by
  intro q d X s hs ha hf E
  let A := totalCost q d b
  let C := succ (count q)
  have near := observed_against_named_mean o smoothing x b floor p s t A hb hs ha hf (computed_column_budget q d b)
  have pay : Γ ⊢[PRAAx] le ((C*A)*unit r) (one*unit s) :=
    le_congr (.eqRefl _) (one_mul _).eqSymm (binary_power_budget (C*A) r)
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive s) (unit_positive r) pay near

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFiniteEulerMeanSchedule
