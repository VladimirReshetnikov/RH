import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPrincipalRealLogDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderTwistValidity
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedEulerLogarithmicDerivative
import IPRADerivations.Analysis.Names.Differences.GaussianNamedDifference

/-! At a variable rational point strictly right of one, use the original
Dirichlet progression quotient for each retained character and the original
pole-regularized Taylor quotient for the base principal character. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRealMeanRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry subst_sequence)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianNamedDifference (difference_distance negative_distance)
open GaussianNameEquivalence (point_at_later)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same distance_symmetric distance_triangle_same)
open GaussianRationalMetric (distanceBounded qnegative qsub subst_qnegative subst_qsub)
open GeneratedExponentTables (count subst_count)
open PrimeRemainderPrincipalLogDerivative (reportStage reportLength)
open PrimeRemainderPrincipalRealLogDerivative
  (collarScale logDerivative quotientClock logarithmic_derivatives_at_precision)
open PrimeRemainderTwistOrdinal (table)
open RetainedEulerLogarithmicDerivative (quotientF quotientData quotient_pointCN)

variable {n m : ℕ}

def retained (s q o b g : PTm n) : PTm n := ap2 quotientF s (quotientData q o (b+g) b zero zero b)

private theorem subst_retained {n m : ℕ} (σ : Fin n → PTm m) (s q o b g : PTm n) :
    Syn.subst σ (retained s q o b g) =
      retained (Syn.subst σ s) (Syn.subst σ q) (Syn.subst σ o) (Syn.subst σ b) (Syn.subst σ g) := by
  simp only [retained,quotientData,subst_ap2,GaussianNameArithmetic.subst_multiplyData,
    GaussianNameReciprocal.subst_nameData,RawCharacterFractionalLogName.subst_data,
    RetainedFractionalNameInverse.witness,RetainedMobiusRightStripLower.denominatorLinear,
    GaussianDyadicPrefixBounds.subst_capLinear,GaussianRootSchedule.subst_binaryLength,
    PTm.subst_num,PTm.subst_zero,PTm.subst_succ,PTm.subst_add,PTm.subst_mul,one,two]

def principal (u q J b g : PTm n) : PTm n := qnegative (logDerivative q J (reportStage q J u) (b+g) b)

private theorem subst_principal {n m : ℕ} (σ : Fin n → PTm m) (u q J b g : PTm n) :
    Syn.subst σ (principal u q J b g) =
      principal (Syn.subst σ u) (Syn.subst σ q) (Syn.subst σ J) (Syn.subst σ b) (Syn.subst σ g) := by
  simp [principal,logDerivative,PrimeRemainderPrincipalRealDerivative.derivative,
    PrimeRemainderPrincipalRealLogDerivative.value,reportStage,reportLength,
    PrincipalTaylorSplit.source,CountedDiskPrincipalSplitChart.reportSplitStage,
    PrincipalTaylorPrescribedBudget.prescribedStage,CountedGridResolutionTerm.resolutionT,
    CountedGridResolutionTerm.precisionExponentT,CountedGridResolutionTerm.majorantT,
    PrincipalRightGridFormula.samplingPrecisionT,ChangedLevelGridMesh.subst_centeredVertex,
    PTm.subst_num]

def base (s u q o J b g : PTm n) : PTm n :=
  sel (eqb o (count q)) (principal u q J b g) (retained s q o b g)

ipra_subst base [LeanProofs.IPRA.Foundations.GuardedTotalization.sel,subst_principal,subst_retained,subst_count,one]

def parameters (s u q d J b g : PTm n) : PTm n :=
  pairT (pairT s u) (pairT (pairT q d) (pairT J (pairT b g)))

ipra_subst parameters [subst_pairT]

theorem subst_table (σ : Fin n → PTm m) (q d : PTm n) :
    Syn.subst σ (table q d) = table (Syn.subst σ q) (Syn.subst σ d) := by
  simp only [table,subst_sequence,subst_pairT,subst_count,PTm.subst_succ]

/-- Both rows use the sign of the positive logarithmic Dirichlet moment.
Subtracting the twisted row from the untwisted row yields the original
twisted minus untwisted logarithmic derivative. -/
def rowBody : PTm 2 :=
  let x := var 1
  let clocks := fstT x
  let mods := fstT (sndT x)
  let chart := sndT (sndT x)
  let rate := sndT chart
  let s := fstT clocks
  let u := sndT clocks
  let q := fstT mods
  let d := sndT mods
  let J := fstT chart
  let b := fstT rate
  let g := sndT rate
  let i := var 0
  qsub (base s u q i J b g) (retained s (q*d) (entry (table q d) i) b g)

variable {Γ : List (Fm PTm n)}

theorem base_retained (s u q o J b g : PTm n) (ho : Γ ⊢[PRAAx] lt o (count q)) :
    Γ ⊢[PRAAx] base s u q o J b g ≐ retained s q o b g := sel_zero (eqb_of_ne (Common.ne_of_lt ho))

theorem base_principal (s u q o J b g : PTm n) (ho : Γ ⊢[PRAAx] o ≐ count q) :
    Γ ⊢[PRAAx] base s u q o J b g ≐ principal u q J b g := sel_one (eqb_of_eq ho)

theorem row_at (s u q d J b g i : PTm n) :
    Γ ⊢[PRAAx] inst2 rowBody i (parameters s u q d J b g) ≐
      qsub (base s u q i J b g) (retained s (q*d) (entry (table q d) i) b g) := by
  let x := parameters s u q d J b g
  have clocks : Γ ⊢[PRAAx] fstT x ≐ pairT s u := fst_pair _ _
  have tail : Γ ⊢[PRAAx] sndT x ≐ pairT (pairT q d) (pairT J (pairT b g)) := snd_pair _ _
  have mods := (congrFst tail).eqTrans (fst_pair (Γ := Γ) (pairT q d) (pairT J (pairT b g)))
  have chart := (congrSnd tail).eqTrans (snd_pair (Γ := Γ) (pairT q d) (pairT J (pairT b g)))
  have rates := (congrSnd chart).eqTrans (snd_pair (Γ := Γ) J (pairT b g))
  have hs := (congrFst clocks).eqTrans (fst_pair (Γ := Γ) s u)
  have hu := (congrSnd clocks).eqTrans (snd_pair (Γ := Γ) s u)
  have hq := (congrFst mods).eqTrans (fst_pair (Γ := Γ) q d)
  have hd := (congrSnd mods).eqTrans (snd_pair (Γ := Γ) q d)
  have hJ := (congrFst chart).eqTrans (fst_pair (Γ := Γ) J (pairT b g))
  have hb := (congrFst rates).eqTrans (fst_pair (Γ := Γ) b g)
  have hg := (congrSnd rates).eqTrans (snd_pair (Γ := Γ) b g)
  simp only [rowBody,inst2,subst_base,subst_retained,subst_qsub,subst_entry,subst_table,subst_fstT,subst_sndT,
    PTm.subst_mul,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (qsub (base (var 0) (var 1) (var 2) (var 7) (var 4) (var 5) (var 6))
    (retained (var 0) (var 2*var 3) (entry (table (var 2) (var 3)) (var 7)) (var 5) (var 6)) : PTm 8)
    with [hs,hu,hq,hd,hJ,hb,hg,.eqRefl i]
    using [subst_qsub,subst_base,subst_retained,subst_entry,subst_table]

theorem retained_later (p s t q o b g : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hg : Γ ⊢[PRAAx] le one g)
    (ho : Γ ⊢[PRAAx] lt o (count q))
    (hs : Γ ⊢[PRAAx] le p s) (ht : Γ ⊢[PRAAx] le p t) :
    Γ ⊢[PRAAx] distanceBounded (retained s q o b g) (retained t q o b g) (num 4) (unit p) := by
  let x := quotientData q o (b+g) b zero zero b
  have strict : Γ ⊢[PRAAx] lt b (b+g) :=
    le_congr (succ_eq_add_one b).eqSymm (.eqRefl _) (add_le_add_left b hg)
  have cn := quotient_pointCN q o (b+g) b zero zero b (.andI hq (.andI ho (.andI hb (.andI strict hb))))
  have a := point_at_later quotientF x p s cn hs
  have b' := point_at_later quotientF x p t cn ht
  have hp := unit_positive (Γ := Γ) p
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hp a (distance_symmetric _ _ _ _ hp b'))

theorem base_later (p s t u v q o J b g : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hg : Γ ⊢[PRAAx] le one g)
    (h3 : Γ ⊢[PRAAx] le (b+g) (num 3*b)) (near : Γ ⊢[PRAAx] le (collarScale q J*g) b)
    (ho : Γ ⊢[PRAAx] lt o (succ (count q))) (hs : Γ ⊢[PRAAx] le p s) (ht : Γ ⊢[PRAAx] le p t)
    (hu : Γ ⊢[PRAAx] le (quotientClock p q J (b+g) b) u)
    (hv : Γ ⊢[PRAAx] le (quotientClock p q J (b+g) b) v) :
    Γ ⊢[PRAAx] distanceBounded (base s u q o J b g) (base t v q o J b g) (num 4) (unit p) := by
  apply (lt_or_le o (count q)).orE
  · have h : (lt o (count q)::Γ) ⊢[PRAAx] lt o (count q) := Prf.hyp0
    exact distance_congr (base_retained s u q o J b g h).eqSymm (base_retained t v q o J b g h).eqSymm
      (.eqRefl _) (.eqRefl _) (retained_later p s t q o b g hq.wk hb.wk hg.wk h hs.wk ht.wk)
  · have e := le_antisymm (Order.le_of_lt_succ ho).wk Prf.hyp0
    have cmp := logarithmic_derivatives_at_precision (Γ := le (count q) o :: Γ) p q J b g u v
      hq.wk hb.wk h3.wk near.wk hu.wk hv.wk
    have neg := negative_distance _ _ _ _ (unit_positive p) cmp
    exact distance_congr (base_principal s u q o J b g e).eqSymm (base_principal t v q o J b g e).eqSymm
      (.eqRefl _) (.eqRefl _) (distance_radius_mono_same (unit_positive p) (Common.one_le_succ (num 3)) neg)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRealMeanRows
