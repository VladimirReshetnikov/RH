import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderFiniteEulerMeanCompare
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderFiniteEulerRetainedName
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderTwistValidity
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCenterName

/-! Compare the original direct zeroth finite character mean to the
complete strict-right named mean at one common actual cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFiniteEulerMeanAlignment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (prime_two)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianNamedDifference (difference_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalFubini (column columnSumBody column_sum_at)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianRationalRiemannRefinement (termsDistance)
open GeneratedExponentTables (count subst_count)
open PrimeRemainderCenterName (source)
open PrimeRemainderDirectTwistedFubini (matrix parameters subst_parameters observedBody)
open PrimeRemainderDirectTwistedPrefix (activeCutoff)
open PrimeRemainderEulerMeanRows (strictRightEulerMean)
open PrimeRemainderFiniteEulerMean (rateDenominator logPrecision rootPrecision subst_rateDenominator subst_logPrecision
  subst_rootPrecision retained_column_readback principal_column_readback)
open PrimeRemainderFiniteEulerMeanCompare (totientProjection projection_against_named_mean)
open PrimeRemainderFiniteEulerRetainedName (rowError subst_rowError retained_head_against_name)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderObservedEntryFold (Observation)
open PrimeRemainderRealMeanRows (retained rowBody row_at base_retained subst_table)
open PrimeRemainderTwistOrdinal (table)
open PrimeRemainderTwistValidity (twist_table_live)
open PrincipalRightVaryingMomentName (nameF input momentClock momentCutoff subst_momentClock subst_momentCutoff
  prefix_against_name)
open PrincipalRightVaryingMomentRetiming (eulerPrefix subst_eulerPrefix)
open RetainedMobiusRightStripLower (denominatorLinear)
open RetainedVaryingEulerCutoffClock (cutoffClock subst_cutoffClock)
open RetainedVaryingEulerLogRecurrence (namedClock namedCutoff subst_namedClock subst_namedCutoff)
open RetainedVaryingEulerProduct (eulerHead)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (a : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt a x) = scalarAt a (Syn.subst σ x) := by simp only [scalarAt,Syn.subst_subst]

def realRootClock (X floor p b : PTm n) : PTm n := cutoffClock X (floor+p) p (succ b) b zero zero b

ipra_subst realRootClock [subst_cutoffClock,PTm.subst_succ,PTm.subst_zero]

def originals (o : Observation) (x b X floor p : PTm n) : Fm PTm n :=
  (rateDenominator o x ≐ b) ⋏ (logPrecision o x ≐ p) ⋏
    (rootPrecision o x ≐ realRootClock X floor p b) ⋏ (scalarAt o.order x ≐ zero)

ipra_subst originals [subst_rateDenominator,subst_logPrecision,subst_rootPrecision,subst_realRootClock,
  subst_scalarAt,PTm.subst_zero]

/-- All retained columns and the principal column share these cutoff and
observation floors, independent of their character moduli and ordinals. -/
def floors (b X floor p s t : PTm n) : Fm PTm n :=
  le (namedCutoff s b zero) X ⋏ le (namedClock s X b zero) p ⋏ le (two*denominatorLinear b) (unit s) ⋏
  le (momentCutoff s b zero) X ⋏ le (momentClock s b zero) p ⋏
  le (momentClock s b zero) (realRootClock X floor p b) ⋏ le s t

ipra_subst floors [subst_le,subst_namedCutoff,subst_namedClock,subst_unit,subst_momentClock,subst_momentCutoff,
  subst_realRootClock,denominatorLinear,GaussianDyadicPrefixBounds.subst_capLinear,PTm.subst_succ,PTm.subst_zero,PTm.subst_num,two,one]

private def twist (q d j : PTm n) : PTm n := entry (table q d) j

ipra_subst twist [subst_table,subst_entry]

private def retainedCost (q d j b : PTm n) : PTm n := rowError q j b+rowError (q*d) (twist q d j) b

ipra_subst retainedCost [subst_rowError,subst_twist]

/-- A common per-column error cap, including the single principal
column and its retained twist. -/
def columnBudget (q d b A : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (count q)) ⟶ le (retainedCost (Syn.shift q) (Syn.shift d) (var 0) (Syn.shift b)) (Syn.shift A)) ⋏
    le (one+rowError (q*d) (twist q d (count q)) b) A

private theorem retained_read {q j c l K p b X l' K' b' : PTm n}
    (hl : Γ ⊢[PRAAx] l ≐ l') (hK : Γ ⊢[PRAAx] K ≐ K') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] eulerHead q j c l K p (succ b) b zero zero b X ≐
      eulerHead q j c l' K' p (succ b') b' zero zero b' X := by
  ipra_congr (eulerHead (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (succ (var 6)) (var 6) zero zero (var 6) (var 7) : PTm 8)
    with [.eqRefl q,.eqRefl j,.eqRefl c,hl,hK,.eqRefl p,hb,.eqRefl X]
    using [eulerHead,GaussianRationalFiniteSum.subst_sum,RetainedVaryingEulerCutoff.subst_data,PTm.subst_succ,PTm.subst_zero]

private theorem principal_read {q l K p b X l' K' b' : PTm n}
    (hl : Γ ⊢[PRAAx] l ≐ l') (hK : Γ ⊢[PRAAx] K ≐ K') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] eulerPrefix q l K p (succ b) b zero zero b X zero ≐
      eulerPrefix q l' K' p (succ b') b' zero zero b' X zero := by
  ipra_congr (eulerPrefix (var 0) (var 1) (var 2) (var 3) (succ (var 4)) (var 4) zero zero (var 4) (var 5) zero : PTm 6)
    with [.eqRefl q,hl,hK,.eqRefl p,hb,.eqRefl X] using [subst_eulerPrefix,PTm.subst_succ,PTm.subst_zero]

private theorem retained_source (q j b : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hj : Γ ⊢[PRAAx] lt j (count q))
    (hb : Γ ⊢[PRAAx] le one b) : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q j (succ b) b b :=
  .andI hq (.andI hj (.andI hb (.andI (le_refl _) hb)))

private theorem twist_head (q d j b X floor p s t : PTm n)
    (hs : Γ ⊢[PRAAx] source q d) (hj : Γ ⊢[PRAAx] lt j (succ (count q))) (hb : Γ ⊢[PRAAx] le one b)
    (hf : Γ ⊢[PRAAx] floors b X floor p s t) :
    Γ ⊢[PRAAx] distanceBounded (eulerHead (q*d) (twist q d j) (p+num 552) p (realRootClock X floor p b) p
      (succ b) b zero zero b X) (retained s (q*d) (twist q d j) b one) (rowError (q*d) (twist q d j) b) (unit s) := by
  have hqd : Γ ⊢[PRAAx] le one (q*d) := positive_product _ _ hs.andE₁ (le_trans Common.one_le_two (prime_two hs.andE₂.andE₁))
  have ho := (twist_table_live q d j hs.andE₁ hs.andE₂.andE₁ hs.andE₂.andE₂.andE₁ hs.andE₂.andE₂.andE₂ hj).andE₁
  exact retained_head_against_name s (q*d) (twist q d j) b floor X p (retained_source _ _ _ hqd ho hb)
    hf.andE₁ hf.andE₂.andE₁ hf.andE₂.andE₂.andE₁

private theorem retained_column_against_name (o : Observation) (q d j b X x floor p s t : PTm n)
    (hs : Γ ⊢[PRAAx] source q d) (hj : Γ ⊢[PRAAx] lt j (count q)) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] originals o x b X floor p) (hf : Γ ⊢[PRAAx] floors b X floor p s t) :
    Γ ⊢[PRAAx] distanceBounded (column (matrix (observedBody o)) j X (parameters q d (p+num 552) x))
      (qsub (retained s q j b one) (retained s (q*d) (twist q d j) b one)) (retainedCost q d j b) (unit s) := by
  have origDen := le_congr (.eqRefl one) ha.andE₁.eqSymm hb
  have read := retained_column_readback o q d (p+num 552) p X x j hj ha.andE₂.andE₂.andE₂ origDen
  have left := retained_head_against_name s q j b floor X p (retained_source _ _ _ hs.andE₁ hj hb)
    hf.andE₁ hf.andE₂.andE₁ hf.andE₂.andE₂.andE₁
  have right := twist_head q d j b X floor p s t hs (lt_of_lt_of_le hj (le_succ_self _)) hb hf
  have move := qsub_congr
    (retained_read (q := q) (j := j) (c := p+num 552) (p := p) (X := X) ha.andE₂.andE₁ ha.andE₂.andE₂.andE₁ ha.andE₁)
    (retained_read (q := q*d) (j := twist q d j) (c := p+num 552) (p := p) (X := X)
      ha.andE₂.andE₁ ha.andE₂.andE₂.andE₁ ha.andE₁)
  exact distance_congr (read.eqTrans move).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (difference_distance _ _ _ _ _ _ _ (unit_positive s) left right)

private theorem principal_column_against_name (o : Observation) (q d b X x floor p s t : PTm n)
    (hs : Γ ⊢[PRAAx] source q d) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] originals o x b X floor p) (hf : Γ ⊢[PRAAx] floors b X floor p s t) :
    let E := ap2 nameF t (input q (succ b) b zero zero b zero)
    Γ ⊢[PRAAx] distanceBounded (column (matrix (observedBody o)) (count q) X (parameters q d (p+num 552) x))
      (qsub E (retained s (q*d) (twist q d (count q)) b one)) (one+rowError (q*d) (twist q d (count q)) b) (unit s) := by
  intro E
  have origDen := le_congr (.eqRefl one) ha.andE₁.eqSymm hb
  have read := principal_column_readback o q d (p+num 552) p X x ha.andE₂.andE₂.andE₂ origDen
  have hMain := hf.andE₂.andE₂.andE₂
  have left := prefix_against_name s t q p (realRootClock X floor p b) p (succ b) b zero zero b X zero hb (le_refl _) hb
    hMain.andE₂.andE₂.andE₂ hMain.andE₁ hMain.andE₂.andE₁ hMain.andE₂.andE₂.andE₁ hMain.andE₂.andE₁
  have right := twist_head q d (count q) b X floor p s t hs (le_refl _) hb hf
  have move := qsub_congr (principal_read (q := q) (p := p) (X := X) ha.andE₂.andE₁ ha.andE₂.andE₂.andE₁ ha.andE₁)
    (retained_read (q := q*d) (j := twist q d (count q)) (c := p+num 552) (p := p) (X := X)
      ha.andE₂.andE₁ ha.andE₂.andE₂.andE₁ ha.andE₁)
  exact distance_congr (read.eqTrans move).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (difference_distance _ _ _ _ _ _ _ (unit_positive s) left right)

/-- A common late cutoff and clocks compare the original rescaled direct
zeroth projection to the normalized strict-right Euler mean. The
comparison keeps the original twist ordinal and principal row. -/
theorem observed_against_named_mean (o : Observation) (smoothing : SmoothingData) (x b floor p s t A : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) :
    let q := scalarAt smoothing.modulus x
    let d := scalarAt smoothing.twist x
    let X := activeCutoff o x
    (Γ ⊢[PRAAx] source q d) →
    (Γ ⊢[PRAAx] originals o x b X floor p) →
    (Γ ⊢[PRAAx] floors b X floor p s t) →
    (Γ ⊢[PRAAx] columnBudget q d b A) →
    let E := ap2 nameF t (input q (succ b) b zero zero b zero)
    (Γ ⊢[PRAAx] distanceBounded (totientProjection o smoothing x (p+num 552)) (strictRightEulerMean s q d b one E)
      (succ (count q)*A) (unit s)) := by
  intro q d X hs ha hf hA E
  let c := p+num 552
  let m := matrix (observedBody o)
  let v := parameters q d c x
  let y := PrimeRemainderRealMeanRows.parameters s zero q d zero b one
  have first : Γ ⊢[PRAAx] termsDistance (columnSumBody m) rowBody (count q) (pairT X v) y A (unit s) := by
    refine .allI (.impI ?_)
    let sh (z : PTm n) := Syn.shift z
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh (count q))::Γ.map Fm.shift
    have hs' : Δ ⊢[PRAAx] source (sh q) (sh d) := .andI (Order.shift_one_le hs.andE₁).wk
      (.andI (AnalyticNumberTheory.Fermat.prime_shift hs.andE₂.andE₁).wk
        (.andI (qc_shift_odd hs.andE₂.andE₂.andE₁).wk (Gcd.shift_coprime hs.andE₂.andE₂.andE₂).wk))
    have ha' : Δ ⊢[PRAAx] originals o (sh x) (sh b) (sh X) (sh floor) (sh p) := by
      simpa only [sh,Syn.shift,Fm.shift,subst_originals] using ha.shift.wk
    have hf' : Δ ⊢[PRAAx] floors (sh b) (sh X) (sh floor) (sh p) (sh s) (sh t) := by
      simpa only [sh,Syn.shift,Fm.shift,subst_floors] using hf.shift.wk
    have hi : Δ ⊢[PRAAx] lt i (count (sh q)) := by
      have start : Δ ⊢[PRAAx] lt i (sh (count q)) := Prf.hyp0
      have same : sh (count q) = count (sh q) := by simp only [sh,Syn.shift,subst_count]
      exact same ▸ start
    have budget : Δ ⊢[PRAAx] le (retainedCost (sh q) (sh d) i (sh b)) (sh A) := by
      simpa only [Δ,i,sh,Syn.shift,subst_le,subst_retainedCost,Syn.subst_var,Syn.subst_inst_shift]
        using Prf.impE hA.andE₁.allOpen.wk (Prf.hyp0 : Δ ⊢[PRAAx] lt i (sh (count q)))
    have near := retained_column_against_name o (sh q) (sh d) i (sh b) (sh X) (sh x) (sh floor) (sh p) (sh s) (sh t)
      hs' hi (Order.shift_one_le hb).wk ha' hf'
    let vv := parameters (sh q) (sh d) (sh p+num 552) (sh x)
    let yy := PrimeRemainderRealMeanRows.parameters (sh s) zero (sh q) (sh d) zero (sh b) one
    have read := (row_at (Γ := Δ) (sh s) zero (sh q) (sh d) zero (sh b) one i).eqTrans
      (qsub_congr (base_retained (sh s) zero (sh q) i zero (sh b) one hi) (.eqRefl _))
    have point := distance_congr (column_sum_at (Γ := Δ) m i (sh X) vv).eqSymm read.eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same (unit_positive (sh s)) budget near)
    simpa only [i,sh,Δ,Syn.shift,c,v,vv,y,yy,subst_pairT,subst_parameters,PrimeRemainderRealMeanRows.subst_parameters,
      subst_unit,PTm.subst_num,PTm.subst_add,PTm.subst_succ,PTm.subst_zero,one] using point
  have last := distance_radius_mono_same (unit_positive s) hA.andE₂
    (principal_column_against_name o q d b X x floor p s t hs hb ha hf)
  exact projection_against_named_mean o smoothing x c s b E A (unit s) (unit_positive s) hs.andE₁ first last

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFiniteEulerMeanAlignment
