import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterHarmonicRows
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianCommonDenominatorSum

/-! The weighted original character column over the literal retained
prime-power cutoff compares to its exact progression numerator. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterHarmonicSum

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum (subst_gcd')
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GeneratedExponentTables (count subst_count)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRiemannRefinement (sum_distance)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianCommonDenominatorSum (radiusBody radiusData subst_radiusData radius_body_at radius_sum)
open NonprincipalExponentCoefficient (subst_naturalPoint)
open RetainedCharacterColumn (characterColumn columnData)
open RetainedCharacterColumnCancellation (columnPrecision subst_columnPrecision relativeColumnPrecision
  subst_relativeColumnPrecision)
open RetainedCharacterProgressionColumn (progressionValue)
open RetainedCharacterHarmonicRows (cutoff_fields weighted_row_error weighted_row_error_relative weighted_reference)
open RetainedComparatorHarmonicRetiming (sharedHarmonicPoint subst_sharedHarmonicPoint comparator_harmonic_geometry)
open PrimePowerCutoffTable (retainedCount cutoffTable shift_retainedCount shift_cutoffTable)
open ComparatorHarmonicProgressions (harmonicBody harmonicWeight harmonic_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_characterColumn {k : ℕ} (σ : Fin n → PTm k) (q p z : PTm n) :
    Syn.subst σ (characterColumn q p z) = characterColumn (Syn.subst σ q) (Syn.subst σ p) (Syn.subst σ z) := by
  simp only [characterColumn,columnData,GaussianRationalHorner.subst_qadd,subst_naturalPoint,subst_eqb,
    subst_gcd',subst_sum,subst_count,subst_pairT,PTm.subst_succ,PTm.subst_zero]

/-- Original column at a prime-power integer times its shared harmonic base weight. -/
def weightedEntry (q p M L b z : PTm n) : PTm n :=
  qmul (sharedHarmonicPoint b M L) (characterColumn q p z)

ipra_subst weightedEntry [subst_qmul,subst_sharedHarmonicPoint,subst_characterColumn]

def weightedData (q p M L R : PTm n) : PTm n := pairT (pairT q p) (pairT (pairT M L) R)

ipra_subst weightedData [subst_pairT]

def weightedBody : PTm 2 :=
  let x := var 1
  let qp := fstT x
  let ML := fstT (sndT x)
  let a := entry (sndT (sndT x)) (var 0)
  weightedEntry (fstT qp) (sndT qp) (fstT ML) (sndT ML) (fstT a) (sndT a)

theorem weighted_body_at (q p M L R i : PTm n) :
    Γ ⊢[PRAAx] inst2 weightedBody i (weightedData q p M L R) ≐
      weightedEntry q p M L (fstT (entry R i)) (sndT (entry R i)) := by
  let x := weightedData q p M L R
  have qp : Γ ⊢[PRAAx] fstT x ≐ pairT q p := fst_pair _ _
  have tail : Γ ⊢[PRAAx] sndT x ≐ pairT (pairT M L) R := snd_pair _ _
  have ML := tail.fstE
  have row : Γ ⊢[PRAAx] entry (sndT (sndT x)) i ≐ entry R i := by
    ipra_congr (entry (var 0) (var 1) : PTm 2) with [tail.sndE, .eqRefl i] using [subst_entry]
  simp only [weightedBody,inst2,subst_weightedEntry,subst_entry,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (weightedEntry (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [qp.fstE, qp.sndE, ML.fstE, ML.sndE, congrFst row, congrSnd row]
    using [subst_weightedEntry]

/-- Sum over the actual compact prime-power table, at the supplied mesh
and factorial horizon. -/
def weightedSum (q p y M L : PTm n) : PTm n :=
  sum weightedBody (retainedCount y) (weightedData q p M L (cutoffTable y))

private theorem reference_body_at (q M L R i : PTm n) :
    let F := fact L
    let z := pairT (pairT M F) (pairT R q)
    Γ ⊢[PRAAx] inst2 (radiusBody harmonicBody) i (radiusData (succ (count q)) F z) ≐
      qmul (sharedHarmonicPoint (fstT (entry R i)) M L) (progressionValue q (sndT (entry R i))) :=
  (radius_body_at harmonicBody (succ (count q)) (fact L) _ i).eqTrans
    ((radius_congr (congrMul (.eqRefl _) (harmonic_body_at i M (fact L) R q)) (.eqRefl (fact L))).eqTrans
      (weighted_reference q (sndT (entry R i)) (fstT (entry R i)) M L).eqSymm)

private theorem weighted_against_progression_of_rows (q p y M L s A : PTm n)
    (rows :
      let i : PTm (n+1) := var 0
      let R := cutoffTable (Syn.shift y)
      let b := fstT (entry R i)
      let z := sndT (entry R i)
      (lt i (retainedCount (Syn.shift y)) :: Γ.map Fm.shift) ⊢[PRAAx]
        distanceBounded (weightedEntry (Syn.shift q) (Syn.shift p) (Syn.shift M) (Syn.shift L) b z)
          (qmul (sharedHarmonicPoint b (Syn.shift M) (Syn.shift L)) (progressionValue (Syn.shift q) z))
          (Syn.shift A) (pw two (Syn.shift s))) :
    Γ ⊢[PRAAx] distanceBounded (weightedSum q p y M L)
      (radiusPoint (succ (count q)*harmonicWeight M (fact L) y q) (fact L))
      (retainedCount y*A) (pw two s) := by
  let F := fact L; let N := retainedCount y; let R := cutoffTable y
  let C := succ (count q); let x := weightedData q p M L R
  let z := pairT (pairT M F) (pairT R q); let w := radiusData C F z
  refine distance_congr (.eqRefl _) (radius_sum harmonicBody C F z N (factorial_positive L)) (.eqRefl _) (.eqRefl _)
    (sum_distance weightedBody (radiusBody harmonicBody) N x w A (pw two s) (unit_positive s) (.allI (.impI ?_)))
  let sh (t : PTm n) := Syn.shift t
  let R' := cutoffTable (sh y); let i : PTm (n+1) := var 0
  let Δ := lt i (retainedCount (sh y)) :: Γ.map Fm.shift
  rw [shift_retainedCount y,
    show Syn.shift x = weightedData (sh q) (sh p) (sh M) (sh L) R' by
      rw [show Syn.shift x = weightedData (sh q) (sh p) (sh M) (sh L) (Syn.shift R) by
        simp only [x, sh, Syn.shift, subst_weightedData], show Syn.shift R = R' from shift_cutoffTable y]]
  have hw : Syn.shift w = radiusData (succ (count (sh q))) (fact (sh L))
      (pairT (pairT (sh M) (fact (sh L))) (pairT R' (sh q))) := by
    rw [show Syn.shift w = radiusData (Syn.shift C) (Syn.shift F) (Syn.shift z) by
          simp only [w, Syn.shift, subst_radiusData],
      show Syn.shift z = pairT (pairT (sh M) (Syn.shift F)) (pairT (Syn.shift R) (sh q)) by
          simp only [z, shift_pairT, sh],
      show Syn.shift R = R' from shift_cutoffTable y]
    simp only [C,F,sh,Syn.shift,PTm.subst_succ,PTm.subst_zero,subst_count,fact,subst_ap2]
  rw [hw]
  simpa only [Δ,i,sh,Syn.shift,pw,subst_ap2,PTm.subst_succ,PTm.subst_zero] using
    distance_congr (weighted_body_at (Γ := Δ) (sh q) (sh p) (sh M) (sh L) R' i).eqSymm
      (reference_body_at (Γ := Δ) (sh q) (sh M) (sh L) R' i).eqSymm (.eqRefl _) (.eqRefl _) rows

/-- Finite weighted orthogonality against the exact compiled comparator
progression numerator. No uniform bounds on the individual character
sums are needed for this comparison. -/
theorem weighted_against_progression (q p y M L s : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hM : Γ ⊢[PRAAx] le (M*y) L) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision q s)) p) :
    Γ ⊢[PRAAx] distanceBounded (weightedSum q p y M L)
      (radiusPoint (succ (count q)*harmonicWeight M (fact L) y q) (fact L))
      (retainedCount y*L) (pw two s) := by
  refine weighted_against_progression_of_rows q p y M L s L ?_
  intro i R b z
  let sh (t : PTm n) := Syn.shift t
  let Δ := lt i (retainedCount (sh y)) :: Γ.map Fm.shift
  have hML' : Δ ⊢[PRAAx] le (sh M*sh y) (sh L) := by
    simpa only [Δ,sh,Syn.shift,PTm.subst_mul] using (Order.shift_le hM).wk (ψ := lt i (retainedCount (sh y)))
  have hp' : Δ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision (sh q) (sh s))) (sh p) := by
    simpa only [Δ,sh,Syn.shift,phasePrecisionFloor,subst_columnPrecision,PTm.subst_add,PTm.subst_num] using
      (Order.shift_le hp).wk (ψ := lt i (retainedCount (sh y)))
  have fields := cutoff_fields (Γ := Δ) (sh y) i Prf.hyp0
  exact weighted_row_error (sh q) (sh p) b z (sh M) (sh L) (sh s) (Order.shift_one_le hq).wk
    fields.andE₂.andE₁ (le_trans (mul_le_mul_left (sh M) fields.andE₁.andE₂) hML') hp'

/-- The exact comparator numerator is within the retained row count times
a logarithmic weight bound and the augmented character count. -/
theorem weighted_against_progression_relative (q p y M L s X : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hyX : Γ ⊢[PRAAx] le y X)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (relativeColumnPrecision q s)) p) :
    Γ ⊢[PRAAx] distanceBounded (weightedSum q p y M L)
      (radiusPoint (succ (count q)*harmonicWeight M (fact L) y q) (fact L))
      (retainedCount y*(succ (blog X)*succ (count q))) (pw two s) := by
  refine weighted_against_progression_of_rows q p y M L s (succ (blog X)*succ (count q)) ?_
  intro i R b z
  let sh (t : PTm n) := Syn.shift t
  let Δ := lt i (retainedCount (sh y)) :: Γ.map Fm.shift
  have hp' : Δ ⊢[PRAAx] le (phasePrecisionFloor (relativeColumnPrecision (sh q) (sh s))) (sh p) := by
    simpa only [Δ,sh,Syn.shift,phasePrecisionFloor,subst_relativeColumnPrecision,PTm.subst_add,PTm.subst_num] using
      (Order.shift_le hp).wk (ψ := lt i (retainedCount (sh y)))
  have fields := cutoff_fields (Γ := Δ) (sh y) i Prf.hyp0
  rw [show Syn.shift (succ (blog X)*succ (count q)) = succ (blog (sh X))*succ (count (sh q)) by
    simp only [sh,Syn.shift,blog,subst_ap1,PTm.subst_mul,PTm.subst_succ,subst_count]]
  exact weighted_row_error_relative (sh q) (sh p) b z (sh M) (sh L) (sh s) (sh X) (Order.shift_one_le hq).wk
    fields.andE₂.andE₁ (le_trans fields.andE₁.andE₂ (Order.shift_le hyX).wk) hp'

/-- Weighted orthogonality on the same mesh and factorial used by the
original comparator bounds. -/
theorem comparator_against_progression (q p y X D s : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hy : Γ ⊢[PRAAx] le one y) (hyX : Γ ⊢[PRAAx] le y X) (hD : Γ ⊢[PRAAx] le one D)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision q s)) p) :
    let M := harmonicDyadicMesh X D
    let L := harmonicDyadicHorizon X D
    Γ ⊢[PRAAx] distanceBounded (weightedSum q p y M L)
      (radiusPoint (succ (count q)*harmonicWeight M (fact L) y q) (fact L))
      (retainedCount y*L) (pw two s) :=
  weighted_against_progression q p y _ _ s hq (comparator_harmonic_geometry y X D hy hyX hD).andE₂ hp

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterHarmonicSum
