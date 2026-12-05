import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRetainedRealLogDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRealMeanRows
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.PolynomialFactors.GaussianRationalLinearProduct

/-! Read the finite original Taylor logarithmic quotients at the physical
point 1+g/b, in the original augmented character order. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderTaylorMeanRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open CountedDiskPrincipalPoleCollar (polePoint)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalHorner (canonical canonical_pair qadd)
open GaussianRationalLinearProduct (add_sub_right)
open GaussianRationalMetric (distanceBounded qnegative qsub subst_qnegative subst_qsub)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr)
open GeneratedExponentTables (count subst_count)
open PrimeRemainderPrincipalRealLogDerivative (center_on_mesh from_pole_increment)
open PrimeRemainderRealMeanRows (base parameters retained subst_base subst_table)
open PrimeRemainderRetainedRealChart (vertex)
open PrimeRemainderRetainedRealLogDerivative
  (logDerivative logarithmic_derivative_against_progression progressionPrecision subst_logDerivative taylorStage)
open PrimeRemainderTwistOrdinal (table)
open RationalNormalForm (normalize_well_formed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The translated original Taylor coordinate is literally the variable
physical real mesh point used by the progression comparison. -/
theorem pole_shift_at_vertex (J b g : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] qadd (polePoint J) (radiusPoint g b) ≐ vertex J (b+g) b := by
  let w := vertex J (b+g) b
  have hw : Γ ⊢[PRAAx] canonical w :=
    canonical_pair _ _ (normalize_well_formed _ _ hb) (normalize_well_formed _ _ hb)
  have step : Γ ⊢[PRAAx] qsub w (polePoint J) ≐ radiusPoint g b :=
    (qsub_congr (.eqRefl w) (center_on_mesh J b hb)).eqTrans (from_pole_increment J b g hb)
  exact (qadd_congr (.eqRefl _) step.eqSymm).eqTrans (add_sub_right _ _ hw)

def retainedChart (k q o J b g : PTm n) : PTm n := qnegative (logDerivative q o J k (b+g) b)

ipra_subst retainedChart [subst_logDerivative,subst_qnegative]

def baseChart (k u q o J b g : PTm n) : PTm n :=
  sel (eqb o (count q)) (base zero u q o J b g) (retainedChart k q o J b g)

ipra_subst baseChart [LeanProofs.IPRA.Foundations.GuardedTotalization.sel,subst_base,subst_count,subst_retainedChart,one]

/-- Both terms use the negative logarithmic derivative convention,
so their difference has the original twisted-minus-base sign. -/
def rowBody : PTm 2 :=
  let x := var 1
  let clocks := fstT x
  let mods := fstT (sndT x)
  let chart := sndT (sndT x)
  let rate := sndT chart
  let k := fstT clocks
  let u := sndT clocks
  let q := fstT mods
  let d := sndT mods
  let J := fstT chart
  let b := fstT rate
  let g := sndT rate
  let i := var 0
  qsub (baseChart k u q i J b g) (retainedChart k (q*d) (entry (table q d) i) J b g)

theorem row_at (k u q d J b g i : PTm n) :
    Γ ⊢[PRAAx] inst2 rowBody i (parameters k u q d J b g) ≐
      qsub (baseChart k u q i J b g) (retainedChart k (q*d) (entry (table q d) i) J b g) := by
  let x := parameters k u q d J b g
  have clocks : Γ ⊢[PRAAx] fstT x ≐ pairT k u := fst_pair _ _
  have tail : Γ ⊢[PRAAx] sndT x ≐ pairT (pairT q d) (pairT J (pairT b g)) := snd_pair _ _
  have mods := (congrFst tail).eqTrans (fst_pair (Γ := Γ) (pairT q d) (pairT J (pairT b g)))
  have chart := (congrSnd tail).eqTrans (snd_pair (Γ := Γ) (pairT q d) (pairT J (pairT b g)))
  have rates := (congrSnd chart).eqTrans (snd_pair (Γ := Γ) J (pairT b g))
  have hk := (congrFst clocks).eqTrans (fst_pair (Γ := Γ) k u)
  have hu := (congrSnd clocks).eqTrans (snd_pair (Γ := Γ) k u)
  have hq := (congrFst mods).eqTrans (fst_pair (Γ := Γ) q d)
  have hd := (congrSnd mods).eqTrans (snd_pair (Γ := Γ) q d)
  have hJ := (congrFst chart).eqTrans (fst_pair (Γ := Γ) J (pairT b g))
  have hb := (congrFst rates).eqTrans (fst_pair (Γ := Γ) b g)
  have hg := (congrSnd rates).eqTrans (snd_pair (Γ := Γ) b g)
  simp only [rowBody,inst2,subst_baseChart,subst_retainedChart,subst_qsub,subst_entry,subst_table,subst_fstT,subst_sndT,
    PTm.subst_mul,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (qsub (baseChart (var 0) (var 1) (var 2) (var 7) (var 4) (var 5) (var 6))
    (retainedChart (var 0) (var 2*var 3) (entry (table (var 2) (var 3)) (var 7)) (var 4) (var 5) (var 6)) : PTm 8)
    with [hk,hu,hq,hd,hJ,hb,hg,.eqRefl i]
    using [subst_qsub,subst_baseChart,subst_retainedChart,subst_entry,subst_table]

theorem retained_against_progression (r t k q o J b g : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hg : Γ ⊢[PRAAx] le one g)
    (h3 : Γ ⊢[PRAAx] le (b+g) (num 3*b)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hk : Γ ⊢[PRAAx] le (taylorStage r q o J (b+g) b) k)
    (ht : Γ ⊢[PRAAx] le (progressionPrecision r q o (b+g) b) t) :
    Γ ⊢[PRAAx] distanceBounded (retainedChart k q o J b g) (retained t q o b g) one (unit r) :=
  logarithmic_derivative_against_progression r q o J k t (b+g) b hq ho hb
    (le_congr (succ_eq_add_one b).eqSymm (.eqRefl _) (add_le_add_left b hg)) h3 hk ht

theorem base_against_progression (r t k u q o J b g : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hg : Γ ⊢[PRAAx] le one g)
    (h3 : Γ ⊢[PRAAx] le (b+g) (num 3*b)) (ho : Γ ⊢[PRAAx] lt o (succ (count q)))
    (hk : Γ ⊢[PRAAx] le (taylorStage r q o J (b+g) b) k)
    (ht : Γ ⊢[PRAAx] le (progressionPrecision r q o (b+g) b) t) :
    Γ ⊢[PRAAx] distanceBounded (baseChart k u q o J b g) (base t u q o J b g) one (unit r) := by
  apply (lt_or_le o (count q)).orE
  · have h : (lt o (count q) :: Γ) ⊢[PRAAx] lt o (count q) := Prf.hyp0
    have read : (lt o (count q) :: Γ) ⊢[PRAAx] baseChart k u q o J b g ≐ retainedChart k q o J b g :=
      sel_zero (eqb_of_ne (Common.ne_of_lt h))
    exact distance_congr read.eqSymm (PrimeRemainderRealMeanRows.base_retained t u q o J b g h).eqSymm
      (.eqRefl _) (.eqRefl _) (retained_against_progression r t k q o J b g hq.wk hb.wk hg.wk h3.wk h hk.wk ht.wk)
  · let Δ := le (count q) o :: Γ
    have exactOrdinal : Δ ⊢[PRAAx] o ≐ count q := le_antisymm (Order.le_of_lt_succ ho).wk Prf.hyp0
    have read : Δ ⊢[PRAAx] baseChart k u q o J b g ≐ base zero u q o J b g :=
      sel_one (eqb_of_eq exactOrdinal)
    have new := read.eqTrans (PrimeRemainderRealMeanRows.base_principal zero u q o J b g exactOrdinal)
    have old := PrimeRemainderRealMeanRows.base_principal t u q o J b g exactOrdinal
    have hU := unit_positive (Γ := Δ) r
    exact distance_congr new.eqSymm old.eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same hU (zero_le _) (distance_refl_zero _ _ hU))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderTaylorMeanRows
