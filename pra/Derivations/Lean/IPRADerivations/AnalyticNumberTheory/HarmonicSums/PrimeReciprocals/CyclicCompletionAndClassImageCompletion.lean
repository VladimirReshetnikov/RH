import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.VoronoiSplittingPrimeAndCyclicImage
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassDivisionReader
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassCancellation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalProjectorComposition
import IPRADerivations.Combinatorics.FiniteQuotients.CompletedLabelModels

/-! # Pure-arithmetic cyclic completion and general `ClassImage` completion

1. **Section 1 (`PureArithmeticCyclicCompletionAndVoronoiDiagonal`)**:
   - `graphCovered_of_on_graph`, `graphCovered_congr_param`
   - `cyclicCompletionOp`, `cyclicLabelMap`, `cyclicCompletionOp_at`, `cyclicLabelMap_at`
   - `cyclicCompletionOp_lt`, `cyclicCompletionOp_balance`, `cyclicCompletionOp_step`,
     `cyclicCompletion_law`, `readerOp_cyclicCompletionOp`
   - `cyclicLabelMap_origin`, `cyclicLabelMap_preservesAdd`, `cyclicLabelMap_period`
   - `pw_lt_pw_succ`, `splitFamily_primeZeros_of_cyclicPairLabels`,
     `Conductor.primeZeros_of_cyclicPairLabels`,
     `Conductor.dvd_term_mul_succ_of_cyclicPairLabels`,
     `Conductor.dvd_term_mul_dichotomy_of_cyclicPairLabels`

2. **Section 2 (`ClassImageInverseAndGeneralCompletion`)**:
   - `classInverse`, `subst_classInverse`
   - `ClassPresentations.classInverse_spec`, `classInverse_active`,
     `times_classInverse_right`, `times_classInverse_left`,
     `eq_classInverse_of_times_eq_principal`, `classInverse_involutive`
   - `ClassImage.label_principal`, `ClassImage.ProductCongruence.times_congr`,
     `ClassImage.ProductCongruence.label_classInverse_congr`
   - `ClassImage.completionOp`, `ClassImage.completionOp_at`
   - `ClassImage.ProductCongruence.completionOp_mul_inv`,
     `ClassImage.ProductCongruence.completionOp_step`,
     `ClassImage.ProductCongruence.completion`,
     `ClassImage.ProductCongruence.readerOp_completionOp_eq_times`

Placed outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.RationalBoundedInputs
  (PairLabels capacity readerOp readerOp_at store)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
  (ClassImage ClassPresentations classBit classDivide classIndex classTimes
   orderData order_ideal class_list unit_row)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (identityMat subst_identityMat)
open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder)
open LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder (RowGenerator)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (representative)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ScalarCocycle (conjugates step)
open LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix (term)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
  (SplitFamily imageScale placeData placeReader primeZeros)
open LeanProofs.IPRA.AnalyticNumberTheory.VoronoiFactors (multiplier)
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.BoundedClasses (graphCovered)
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation theory)
open LeanProofs.IPRA.Foundations.MaximalContexts (Uses)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SumLabelFold (preservesAdd preservesAt)
open LeanProofs.IPRA.IntOrder (zabs)

-- ============================================================================
-- Section 1: Pure-arithmetic cyclic completion and Voronoi diagonal cover
-- ============================================================================

section PureArithmeticCyclicCompletionAndVoronoiDiagonal

/-- Any point `(r, V(r, w))` with `r < M` is already covered by the graph of `V` on `[0, M)`. -/
theorem graphCovered_of_on_graph {D : PRAModel} {x : D.V}
    (V : PTm 2) {M w y r : PTm 1}
    (hr : lt r M ∈ theory D x)
    (hy : (y ≐ inst2 V r w) ∈ theory D x) :
    graphCovered D x V M w y r := by
  have cap : le (BoundedClasses.size (BoundedClasses.joint V (var 0)) M w) M ∈ theory D x :=
    BoundedClasses.size_le_of_labels (var 0) zero
      (of_derivation Uses.nil (BoundedClasses.joint_laws V (var 0) M w))
      (fun _ hi => hi)
      (fun _ _ _ _ eq => ipra_fact [eq] =>
        BoundedClasses.joint_of_eq (congrInst2 V eq (.eqRefl w)) eq)
  refine ⟨V, var 0, M, w, cap, ?_, ⟨r, hr, hy, of_derivation Uses.nil (.eqRefl _)⟩⟩
  intro i hi
  exact ⟨i, hi, of_derivation Uses.nil (.eqRefl _), of_derivation Uses.nil (.eqRefl _)⟩

/-- Transport `graphCovered` across an equality of the parameter `w`. -/
theorem graphCovered_congr_param {D : PRAModel} {x : D.V}
    {V : PTm 2} {M w₁ w₂ y r : PTm 1}
    (hw : (w₁ ≐ w₂) ∈ theory D x)
    (hcov : graphCovered D x V M w₁ y r) :
    graphCovered D x V M w₂ y r := by
  obtain ⟨F, G, N, z, cap, rows, last⟩ := hcov
  refine ⟨F, G, N, z, cap, ?_, last⟩
  intro i hi
  exact (rows i hi).congr (ipra_fact [hw] => congrInst2 V (.eqRefl i) hw.eqSymm)
    (of_derivation Uses.nil (.eqRefl i))

/-- Pure-arithmetic cyclic completion operation `(i, j, R) ↦ (2R - (i mod R + j mod R)) mod R`. -/
def cyclicCompletionOp : PTm 3 :=
  rem (monus (var 2 + var 2) (rem (var 0) (var 2) + rem (var 1) (var 2))) (var 2)

/-- Pure-arithmetic cyclic label map `(n, ⟨o, R⟩) ↦ n mod R`. -/
def cyclicLabelMap : PTm 2 :=
  rem (var 0) (sndT (var 1))

theorem cyclicCompletionOp_at {n : ℕ} {Γ : List (Fm PTm n)} (a b R : PTm n) :
    Γ ⊢[PRAAx] inst3 cyclicCompletionOp a b R ≐
      rem (monus (R + R) (rem a R + rem b R)) R := by
  ipra_eval! [cyclicCompletionOp]

theorem cyclicLabelMap_at {n : ℕ} {Γ : List (Fm PTm n)} (a o R : PTm n) :
    Γ ⊢[PRAAx] inst2 cyclicLabelMap a (pairT o R) ≐ rem a R := by
  ipra_eval! [cyclicLabelMap]

/-- For `1 ≤ R`, `cyclicCompletionOp a b R < R`. -/
theorem cyclicCompletionOp_lt {n : ℕ} {Γ : List (Fm PTm n)} {a b R : PTm n}
    (hR : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] lt (inst3 cyclicCompletionOp a b R) R := by
  have hlt := (div_mod_at (x := monus (R + R) (rem a R + rem b R))
    (Common.pos_of_one_le hR)).andE₂
  exact lt_congr (cyclicCompletionOp_at a b R).eqSymm (.eqRefl R) hlt

/-- Exact linear balance identity for `cyclicCompletionOp` without case splits. -/
theorem cyclicCompletionOp_balance {n : ℕ} {Γ : List (Fm PTm n)} {R : PTm n}
    (hR : Γ ⊢[PRAAx] le one R) (a b : PTm n) :
    Γ ⊢[PRAAx] rem a R + rem b R + inst3 cyclicCompletionOp a b R +
      R * quo (monus (R + R) (rem a R + rem b R)) R ≐ R + R := by
  have hRpos := Common.pos_of_one_le hR
  have ha := (div_mod_at (x := a) hRpos).andE₂
  have hb := (div_mod_at (x := b) hRpos).andE₂
  have hle : Γ ⊢[PRAAx] le (rem a R + rem b R) (R + R) :=
    Common.add_le_add (le_of_lt ha) (le_of_lt hb)
  have hsub := eq_add_of_le hle
  let m := monus (R + R) (rem a R + rem b R)
  have hdiv := div_mod_eq (Γ := Γ) m R
  have heval := cyclicCompletionOp_at (Γ := Γ) a b R
  refine (add_assoc _ _ _).eqTrans ?_
  refine (congrAdd (.eqRefl (rem a R + rem b R)) ?_).eqTrans hsub.eqSymm
  exact (congrAdd heval (.eqRefl (R * quo m R))).eqTrans ((add_comm _ _).eqTrans hdiv.eqSymm)

/-- Cyclic completion law at a single pair `(i, j)` below `R`. -/
theorem cyclicCompletionOp_step {n : ℕ} {Γ : List (Fm PTm n)} {i j R : PTm n}
    (hR : Γ ⊢[PRAAx] le one R) (_hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j R) :
    let z := inst3 cyclicCompletionOp i j R
    Γ ⊢[PRAAx] lt z R ⋏ (inst3 cyclicCompletionOp z i R ≐ j) := by
  intro z
  have hRpos := Common.pos_of_one_le hR
  have hz : Γ ⊢[PRAAx] lt z R := cyclicCompletionOp_lt hR
  let w := inst3 cyclicCompletionOp z i R
  have hw : Γ ⊢[PRAAx] lt w R := cyclicCompletionOp_lt hR
  have b1 := cyclicCompletionOp_balance hR i j
  have b2 := cyclicCompletionOp_balance hR z i
  let q1 := quo (monus (R + R) (rem i R + rem j R)) R
  let q2 := quo (monus (R + R) (rem z R + rem i R)) R
  have hrem_eq : Γ ⊢[PRAAx] rem w R ≐ rem j R := by
    have hbal : Γ ⊢[PRAAx] w + R * q2 ≐ j + R * q1 := by
      have rz := (Division.div_mod_of_lt hRpos hz).andE₂
      have rj := (Division.div_mod_of_lt hRpos hj).andE₂
      ipra_lc natEq b2 - natEq b1 + natEq rj - natEq rz
    exact Division.rem_eq_of_add_mul_eq hbal
  have rw_eq := (Division.div_mod_of_lt hRpos hw).andE₂
  have rj_eq := (Division.div_mod_of_lt hRpos hj).andE₂
  exact .andI hz (rw_eq.eqSymm.eqTrans (hrem_eq.eqTrans rj_eq))

/-- Full `TranslationLabels.completion` law for `cyclicCompletionOp` whenever `1 ≤ R`. -/
theorem cyclicCompletion_law {n : ℕ} {Γ : List (Fm PTm n)} {R : PTm n}
    (hR : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] Combinatorics.TranslationLabels.completion cyclicCompletionOp R R := by
  unfold Combinatorics.TranslationLabels.completion Combinatorics.TranslationLabels.completionRow
  ipra_enter [hi] with [hR] using [subst_le, subst_lt, subst_inst3]
  ipra_enter [hj] with [hR, hi] using [subst_le, subst_lt, subst_inst3]
  exact cyclicCompletionOp_step hR hi hj

/-- `readerOp cyclicCompletionOp` recovers ordinary addition modulo `R` for all inputs. -/
theorem readerOp_cyclicCompletionOp {n : ℕ} {Γ : List (Fm PTm n)} {R : PTm n}
    (hR : Γ ⊢[PRAAx] le one R) (i j : PTm n) :
    Γ ⊢[PRAAx] inst3 (readerOp cyclicCompletionOp) i j (pairT zero R) ≐ rem (i + j) R := by
  have hRpos := Common.pos_of_one_le hR
  let z1 := inst3 cyclicCompletionOp zero i R
  let z2 := inst3 cyclicCompletionOp zero j R
  let w := inst3 cyclicCompletionOp z1 z2 R
  have hz1 : Γ ⊢[PRAAx] lt z1 R := cyclicCompletionOp_lt hR
  have hz2 : Γ ⊢[PRAAx] lt z2 R := cyclicCompletionOp_lt hR
  have hw : Γ ⊢[PRAAx] lt w R := cyclicCompletionOp_lt hR
  have rz1 := (Division.div_mod_of_lt hRpos hz1).andE₂
  have rz2 := (Division.div_mod_of_lt hRpos hz2).andE₂
  have rw_eq := (Division.div_mod_of_lt hRpos hw).andE₂
  have r0 : Γ ⊢[PRAAx] rem zero R ≐ zero := rem_zero R
  have b1 := cyclicCompletionOp_balance hR zero i
  have b2 := cyclicCompletionOp_balance hR zero j
  have b3 := cyclicCompletionOp_balance hR z1 z2
  have di := div_mod_eq (Γ := Γ) i R
  have dj := div_mod_eq (Γ := Γ) j R
  let q1 := quo (monus (R + R) (rem zero R + rem i R)) R
  let q2 := quo (monus (R + R) (rem zero R + rem j R)) R
  let q3 := quo (monus (R + R) (rem z1 R + rem z2 R)) R
  have hbal : Γ ⊢[PRAAx] w + R * (quo i R + quo j R + two + q3) ≐ (i + j) + R * (q1 + q2) := by
    have htwo : Γ ⊢[PRAAx] R * two ≐ R + R :=
      (congrMul (.eqRefl R) (by ipra_ring : Γ ⊢[PRAAx] two ≐ one + one)).eqTrans
        ((mul_add R one one).eqTrans (congrAdd (Common.mul_one_right R) (Common.mul_one_right R)))
    ipra_lc natEq b3 - natEq b1 - natEq b2 - natEq di - natEq dj + natEq r0 + natEq r0
      - natEq rz1 - natEq rz2 + natEq htwo
  have hrem := rw_eq.eqSymm.eqTrans (Division.rem_eq_of_add_mul_eq hbal)
  exact (readerOp_at cyclicCompletionOp i j zero R).eqTrans hrem

theorem cyclicLabelMap_origin {n : ℕ} {Γ : List (Fm PTm n)} (R : PTm n) :
    Γ ⊢[PRAAx] inst2 cyclicLabelMap zero (pairT zero R) ≐ zero :=
  (cyclicLabelMap_at zero zero R).eqTrans (rem_zero R)

theorem cyclicLabelMap_preservesAdd {n : ℕ} {Γ : List (Fm PTm n)} {R : PTm n}
    (hR : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] preservesAdd cyclicLabelMap (readerOp cyclicCompletionOp) (pairT zero R) := by
  unfold preservesAdd preservesAt
  have hshift1 : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift R) := by
    have hs := Prf.shift hR
    simpa only [Fm.shift, subst_le, InductTactics.subst_one, Syn.shift] using hs
  have hR' : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] le one (Syn.shift (Syn.shift R)) := by
    have hs := Prf.shift hshift1
    simpa only [Fm.shift, subst_le, InductTactics.subst_one, Syn.shift] using hs
  refine .allI (.allI ?_)
  simp only [subst_pairT, Syn.subst_var, Syn.shift, ConciseIPRA.PTm.subst_zero]
  have hRpos' := Common.pos_of_one_le hR'
  have h1 := cyclicLabelMap_at (Γ := (Γ.map Fm.shift).map Fm.shift)
    (var 1 + var 0) zero (Syn.shift (Syn.shift R))
  have h2 := Division.rem_add_congr_all (x := var 1) (x' := rem (var 1) (Syn.shift (Syn.shift R)))
    (y := var 0) (y' := rem (var 0) (Syn.shift (Syn.shift R)))
    (Division.rem_idempotent hRpos').eqSymm (Division.rem_idempotent hRpos').eqSymm
  have h3 := (readerOp_cyclicCompletionOp hR'
    (rem (var 1) (Syn.shift (Syn.shift R))) (rem (var 0) (Syn.shift (Syn.shift R)))).eqSymm
  have h4 := congrInst3 (Γ := (Γ.map Fm.shift).map Fm.shift) (readerOp cyclicCompletionOp)
    (cyclicLabelMap_at (var 1) zero (Syn.shift (Syn.shift R))).eqSymm
    (cyclicLabelMap_at (var 0) zero (Syn.shift (Syn.shift R))).eqSymm
    (.eqRefl (pairT zero (Syn.shift (Syn.shift R))))
  exact h1.eqTrans (h2.eqTrans (h3.eqTrans h4))

theorem cyclicLabelMap_period {n : ℕ} {Γ : List (Fm PTm n)} (o R : PTm n) :
    Γ ⊢[PRAAx] inst2 cyclicLabelMap R (pairT o R) ≐ inst2 cyclicLabelMap zero (pairT o R) := by
  have hR : Γ ⊢[PRAAx] rem R R ≐ rem zero R := by
    have h := Division.rem_add_mul (Γ := Γ) zero R one
    have heq : Γ ⊢[PRAAx] zero + R * one ≐ R :=
      (zero_add (R * one)).eqTrans (Common.mul_one_right R)
    exact (rem_of_eq heq.eqSymm).eqTrans h
  exact (cyclicLabelMap_at R o R).eqTrans (hR.eqTrans (cyclicLabelMap_at zero o R).eqSymm)

/-- For `2 ≤ p`, `p^k < p^(k + 1)`. -/
theorem pw_lt_pw_succ {n : ℕ} {Γ : List (Fm PTm n)} {p k : PTm n}
    (hp2 : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] lt (pw p k) (pw p (succ k)) := by
  have hp1 : Γ ⊢[PRAAx] le one p := le_trans Common.one_le_two hp2
  have hk1 : Γ ⊢[PRAAx] le one (pw p k) := pw_one_le hp1 k
  have hps : Γ ⊢[PRAAx] p ≐ two + monus p two := eq_add_of_le hp2
  have hs : Γ ⊢[PRAAx] pw p (succ k) ≐ pw p k * p := pw_succ p k
  have hle : Γ ⊢[PRAAx] pw p k * two + pw p k * monus p two ≐ pw p (succ k) :=
    ((mul_add (pw p k) two (monus p two)).eqSymm.eqTrans (congrMul (.eqRefl _) hps.eqSymm)).eqTrans
      hs.eqSymm
  have h2 : Γ ⊢[PRAAx] pw p k * two ≐ pw p k + pw p k :=
    (congrMul (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] two ≐ one + one)).eqTrans
      ((mul_add (pw p k) one one).eqTrans
        (congrAdd (Common.mul_one_right _) (Common.mul_one_right _)))
  have hstep : Γ ⊢[PRAAx] le (succ (pw p k)) (pw p k + pw p k) :=
    le_congr (succ_eq_add_one _).eqSymm (.eqRefl _) (Common.add_le_add (le_refl _) hk1)
  exact le_trans hstep (le_of_eq_add (d := pw p k * monus p two) (hle.eqSymm.eqTrans
    (congrAdd h2 (.eqRefl _))))

/-- Split-prime-free `Voronoi.primeZeros` from `PairLabels` using `cyclicCompletionOp` and
`cyclicLabelMap`: all six auxiliary hypotheses (`origin`, `law`, `period`, `ht`, `witness_cov`,
and `miss`) are discharged automatically. -/
theorem splitFamily_primeZeros_of_cyclicPairLabels
    {D : PRAModel} {x : D.V} {M : PTm 1} {A : TraceOrder 1} {G : RowGenerator 1}
    (f : SplitFamily D x M A G) (hM2 : le two M ∈ theory D x)
    {p k v c : PTm 1} {f_lbl : PTm 2} {L : PTm 1 → PTm 1 → PTm 1 → Prop} (F_v : ZB)
    (labels : PairLabels D x A.E A.a A.dim (capacity A.dim one) f_lbl cyclicCompletionOp
      (pw p (succ k)) L)
    (hp : prime p ∈ theory D x)
    (hunit : (inst2 f_lbl (store A.dim (capacity A.dim one) one A.a) (pw p (succ k)) ≐ zero)
      ∈ theory D x)
    (unit_cov : ∀ i : PTm 1, lt i M ∈ theory D x → (gcd i M ≐ one) ∈ theory D x →
      graphCovered D x cyclicLabelMap (pw p (succ k)) (pairT zero (pw p (succ k)))
        (inst2 (placeReader f_lbl) i
          (placeData (canonicalSplitPrime M A) (canonicalSplitQuotient M A) G.T A.dim
            A.E (capacity A.dim one) (pw p (succ k))))
        (rem (representative (pw p (succ k)) (F_v.val i v)) (pw p (succ k)))) :
    primeZeros F_v (canonicalSplitPrime M A) (canonicalSplitQuotient M A) M
      (pw p (succ k)) c v ∈ theory D x := by
  let R := pw p (succ k)
  let o := inst2 f_lbl (store A.dim (capacity A.dim one) one A.a) R
  let w := pairT o R
  have hR1 : le one R ∈ theory D x :=
    ipra_fact [hp] => pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ k)
  have hw_eq : (pairT zero R ≐ w) ∈ theory D x :=
    ipra_fact [hunit] => Common.congrPairT hunit.eqSymm (.eqRefl R)
  have origin : (inst2 cyclicLabelMap zero w ≐ o) ∈ theory D x :=
    ipra_fact [hunit] => (cyclicLabelMap_origin R |> fun h =>
      (congrInst2 cyclicLabelMap (.eqRefl zero) (Common.congrPairT hunit (.eqRefl R))).eqTrans h).eqTrans
      hunit.eqSymm
  have law : preservesAdd cyclicLabelMap (readerOp cyclicCompletionOp) w ∈ theory D x := by
    have h0 : preservesAdd cyclicLabelMap (readerOp cyclicCompletionOp) (pairT zero R) ∈ theory D x :=
      ipra_fact [hR1] => cyclicLabelMap_preservesAdd hR1
    ipra_derive [h0, hw_eq]
    ipra_rw [hw_eq] at h0 using [Foundations.SumLabelFold.subst_preservesAdd]
    exact h0
  have period : (inst2 cyclicLabelMap R w ≐ inst2 cyclicLabelMap zero w) ∈ theory D x :=
    of_derivation Uses.nil (cyclicLabelMap_period o R)
  have ht : dvd (pw p k) (pw p k) ∈ theory D x := of_derivation Uses.nil (dvd_refl _)
  have hlt : lt (pw p k) R ∈ theory D x := ipra_fact [hp] => pw_lt_pw_succ hp.andE₁
  have hrem_pk : (pw p k ≐ inst2 cyclicLabelMap (pw p k) w) ∈ theory D x :=
    ipra_fact [hR1, hlt] =>
      (Division.div_mod_of_lt (Common.pos_of_one_le hR1) hlt).andE₂.eqSymm.eqTrans
        (cyclicLabelMap_at (pw p k) o R).eqSymm
  have witness_cov : graphCovered D x cyclicLabelMap R w (pw p k) (pw p k) :=
    graphCovered_of_on_graph cyclicLabelMap hlt hrem_pk
  have miss : neg (pw p k ≐ inst2 cyclicLabelMap zero w) ∈ theory D x := by
    have hpk1 : le one (pw p k) ∈ theory D x :=
      ipra_fact [hp] => pw_one_le (le_trans Common.one_le_two hp.andE₁) k
    have h0 : (inst2 cyclicLabelMap zero w ≐ zero) ∈ theory D x :=
      ipra_fact [origin, hunit] => origin.eqTrans hunit
    ipra_derive [hpk1, h0]
    refine Prf.impI ?_
    have hz : ((pw p k ≐ inst2 cyclicLabelMap zero w) :: _) ⊢[PRAAx] pw p k ≐ zero :=
      Prf.hyp0.eqTrans h0.wk
    have hpos := Common.pos_of_one_le (hpk1.wk (ψ := pw p k ≐ inst2 cyclicLabelMap zero w))
    exact succ_ne_zero' Fm.bot (hpos.eqSymm.eqTrans hz)
  have unit_cov' := fun i hi hg => graphCovered_congr_param hw_eq (unit_cov i hi hg)
  exact splitFamily_primeZeros_of_graphCovers f hM2 F_v labels hp origin law period ht
    witness_cov miss unit_cov'

/-- Conductor-level existence of `(q, h)` with `Voronoi.primeZeros` from cyclic `PairLabels`. -/
theorem Conductor.primeZeros_of_cyclicPairLabels
    {D : PRAModel} {x : D.V} {M p k v c : PTm 1} (F_v : ZB)
    (cM : Conductor D x M) (hp : prime p ∈ theory D x)
    (hw : ∀ (A : TraceOrder 1) (G : RowGenerator 1), SplitFamily D x M A G →
      let q := canonicalSplitPrime M A
      let h := canonicalSplitQuotient M A
      ∃ (f_lbl : PTm 2) (L : PTm 1 → PTm 1 → PTm 1 → Prop),
        PairLabels D x A.E A.a A.dim (capacity A.dim one) f_lbl cyclicCompletionOp
          (pw p (succ k)) L ∧
        (inst2 f_lbl (store A.dim (capacity A.dim one) one A.a) (pw p (succ k)) ≐ zero)
          ∈ theory D x ∧
        (∀ i : PTm 1, lt i M ∈ theory D x → (gcd i M ≐ one) ∈ theory D x →
          graphCovered D x cyclicLabelMap (pw p (succ k)) (pairT zero (pw p (succ k)))
            (inst2 (placeReader f_lbl) i
              (placeData q h G.T A.dim A.E (capacity A.dim one) (pw p (succ k))))
            (rem (representative (pw p (succ k)) (F_v.val i v)) (pw p (succ k))))) :
    ∃ q h : PTm 1, prime q ∈ theory D x ∧ le one h ∈ theory D x ∧
      (pred q ≐ h * M) ∈ theory D x ∧
      primeZeros F_v q h M (pw p (succ k)) c v ∈ theory D x := by
  obtain ⟨A, G, f⟩ := Voronoi.split_family cM
  obtain ⟨hq, _, hh, hlev, _⟩ := canonicalSplitPrime_spec A
    (ipra_fact [h2 := cM.two_le] => le_trans Common.one_le_two h2)
  obtain ⟨f_lbl, L, labels, hunit, uc⟩ := hw A G f
  exact ⟨canonicalSplitPrime M A, canonicalSplitQuotient M A, hq, hh, hlev,
    splitFamily_primeZeros_of_cyclicPairLabels f cM.two_le F_v labels hp hunit uc⟩

/-- Split-prime-free prime-power divisibility of `term N e * u` from cyclic `PairLabels`
with all six Voronoi graph-test side conditions discharged automatically. -/
theorem Conductor.dvd_term_mul_succ_of_cyclicPairLabels
    {D : PRAModel} {x : D.V} {N e p k : PTm 1} {z u v s b : ZT 1}
    (cN : Conductor D x N)
    (large : le (num 6) N ∈ theory D x)
    (he : le one e ∈ theory D x)
    (hp : prime p ∈ theory D x)
    {A : TraceOrder 1} {G : RowGenerator 1}
    (f : SplitFamily D x (N * pw p (succ k)) A G)
    (F_v r_zb t_zb : ZB)
    {w_v : PTm 1} {f_lbl : PTm 2} {L : PTm 1 → PTm 1 → PTm 1 → Prop}
    (labels : PairLabels D x A.E A.a A.dim (capacity A.dim one) f_lbl cyclicCompletionOp
      (pw p (succ k)) L)
    (hunit : (inst2 f_lbl (store A.dim (capacity A.dim one) one A.a) (pw p (succ k)) ≐ zero)
      ∈ theory D x)
    (unit_cov : let M := N * pw p (succ k)
      ∀ i : PTm 1, lt i M ∈ theory D x → (gcd i M ≐ one) ∈ theory D x →
        graphCovered D x cyclicLabelMap (pw p (succ k)) (pairT zero (pw p (succ k)))
          (inst2 (placeReader f_lbl) i
            (placeData (canonicalSplitPrime M A) (canonicalSplitQuotient M A) G.T A.dim
              A.E (capacity A.dim one) (pw p (succ k))))
          (rem (representative (pw p (succ k)) (F_v.val i w_v)) (pw p (succ k))))
    (conj : conjugates F_v r_zb t_zb N (pw p (succ k)) e w_v ∈ theory D x)
    (atOne : dvd (pw p (succ k))
      (zabs (F_v.val one w_v - ZT.ofNat (imageScale N p e) * s)) ∈ theory D x)
    (atNeg : dvd (pw p (succ k))
      (zabs (F_v.val (monus (N * pw p (succ k)) one) w_v + F_v.val one w_v)) ∈ theory D x)
    (gen : dvd (pw p (succ k))
      (zabs (ZT.ofNat (imageScale N p e) * z - b * (ZT.ofNat (imageScale N p e) * s))) ∈ theory D x)
    (prod : step (pw p (succ k)) one z u v ∈ theory D x)
    (odd : dvd (pw p (succ k)) (zabs (v + u)) ∈ theory D x) :
    dvd (pw p (succ k)) (zabs (ZT.ofNat (term N e) * u)) ∈ theory D x := by
  let M := N * pw p (succ k)
  have hM2 : le two M ∈ theory D x := (cN.mul_power (succ k) hp).two_le
  have hM1 : le one M ∈ theory D x := ipra_fact [hM2] => le_trans Common.one_le_two hM2
  obtain ⟨hq, _, hh, hlev, _⟩ := canonicalSplitPrime_spec A hM1
  have htests := splitFamily_primeZeros_of_cyclicPairLabels (c := multiplier N p) f hM2 F_v labels
    hp hunit unit_cov
  ipra_derive [large, he, hp, hq, hh, hlev, conj, atOne, atNeg, htests, gen, prod, odd]
  exact Voronoi.term_of_generator F_v r_zb t_zb w_v (succ k) large he hp hq hh hlev conj atOne
    atNeg htests gen prod odd

/-- Dichotomy for `pw p (succ k) ∣ zabs (term N e * u)` using cyclic `PairLabels`. -/
theorem Conductor.dvd_term_mul_dichotomy_of_cyclicPairLabels
    {D : PRAModel} {x : D.V} {N e p k : PTm 1} {z u v : ZT 1}
    (cN : Conductor D x N)
    (large : le (num 6) N ∈ theory D x)
    (he : le one e ∈ theory D x)
    (hp : prime p ∈ theory D x)
    (prod : step (pw p (succ k)) one z u v ∈ theory D x)
    (odd : dvd (pw p (succ k)) (zabs (v + u)) ∈ theory D x)
    (hcase :
      dvd (pw p (succ k)) (zabs (ZT.ofNat (imageScale N p e) * z)) ∈ theory D x ∨
      ∃ (A : TraceOrder 1) (G : RowGenerator 1) (F_v r_zb t_zb : ZB)
        (s b : ZT 1) (w_v : PTm 1) (f_lbl : PTm 2)
        (L : PTm 1 → PTm 1 → PTm 1 → Prop),
        SplitFamily D x (N * pw p (succ k)) A G ∧
        PairLabels D x A.E A.a A.dim (capacity A.dim one) f_lbl cyclicCompletionOp
          (pw p (succ k)) L ∧
        (inst2 f_lbl (store A.dim (capacity A.dim one) one A.a) (pw p (succ k)) ≐ zero)
          ∈ theory D x ∧
        (let M := N * pw p (succ k)
          ∀ i : PTm 1, lt i M ∈ theory D x → (gcd i M ≐ one) ∈ theory D x →
            graphCovered D x cyclicLabelMap (pw p (succ k)) (pairT zero (pw p (succ k)))
              (inst2 (placeReader f_lbl) i
                (placeData (canonicalSplitPrime M A) (canonicalSplitQuotient M A) G.T A.dim
                  A.E (capacity A.dim one) (pw p (succ k))))
              (rem (representative (pw p (succ k)) (F_v.val i w_v)) (pw p (succ k)))) ∧
        conjugates F_v r_zb t_zb N (pw p (succ k)) e w_v ∈ theory D x ∧
        dvd (pw p (succ k))
          (zabs (F_v.val one w_v - ZT.ofNat (imageScale N p e) * s)) ∈ theory D x ∧
        dvd (pw p (succ k))
          (zabs (F_v.val (monus (N * pw p (succ k)) one) w_v + F_v.val one w_v)) ∈ theory D x ∧
        dvd (pw p (succ k))
          (zabs (ZT.ofNat (imageScale N p e) * z - b * (ZT.ofNat (imageScale N p e) * s)))
          ∈ theory D x) :
    dvd (pw p (succ k)) (zabs (ZT.ofNat (term N e) * u)) ∈ theory D x := by
  rcases hcase with hzero |
    ⟨A, G, F_v, r_zb, t_zb, s, b, w_v, f_lbl, L, f, labels, hunit, uc, conj, atOne, atNeg, gen⟩
  · have hm : le one (pw p (succ k)) ∈ theory D x :=
      ipra_fact [hp] => pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ k)
    ipra_derive [hm, hzero, prod, odd]
    exact Voronoi.term_of_zero_image N p e hm hzero prod odd
  · exact cN.dvd_term_mul_succ_of_cyclicPairLabels large he hp f F_v r_zb t_zb labels hunit uc
      conj atOne atNeg gen prod odd

end PureArithmeticCyclicCompletionAndVoronoiDiagonal

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors

-- ============================================================================
-- Section 2: Closed-form active class inverse and general ClassImage completion
-- ============================================================================

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_pair_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Analysis.RationalBoundedInputs (readerOp readerOp_at)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (identityMat subst_identityMat)
open LeanProofs.IPRA.Combinatorics.TranslationLabels (completion completionRow)

/-- Closed-form inverse of an active class address `a` via `classDivide`. -/
def classInverse {n : ℕ} (E e d D k a : PTm n) : PTm n :=
  classDivide E e d D k a (classIndex E e d D (identityMat d))

ipra_subst classInverse [subst_classDivide, subst_classIndex, subst_identityMat]

section ClassInverseLaws

variable {M : PRAModel} {x : M.V} {E e d D k a u : PTm 1}

theorem ClassPresentations.classInverse_spec (c : ClassPresentations M x E e d D k)
    (ord : orderData E e d D ∈ theory M x)
    (ha : (classBit E e d D a ≐ one) ∈ theory M x) :
    let v := classInverse E e d D k a
    (classBit E e d D v ≐ one) ∈ theory M x ∧
      (classTimes E e d D k a v ≐ classIndex E e d D (identityMat d)) ∈ theory M x := by
  have hunit : (classBit E e d D (classIndex E e d D (identityMat d)) ≐ one) ∈ theory M x :=
    ipra_fact [ord] => (class_list ord (order_ideal ord)).andE₂.andE₁
  exact c.divide_spec ord ha hunit

theorem ClassPresentations.classInverse_active (c : ClassPresentations M x E e d D k)
    (ord : orderData E e d D ∈ theory M x)
    (ha : (classBit E e d D a ≐ one) ∈ theory M x) :
    (classBit E e d D (classInverse E e d D k a) ≐ one) ∈ theory M x :=
  (c.classInverse_spec ord ha).1

theorem ClassPresentations.times_classInverse_right (c : ClassPresentations M x E e d D k)
    (ord : orderData E e d D ∈ theory M x)
    (ha : (classBit E e d D a ≐ one) ∈ theory M x) :
    (classTimes E e d D k a (classInverse E e d D k a) ≐
      classIndex E e d D (identityMat d)) ∈ theory M x :=
  (c.classInverse_spec ord ha).2

theorem ClassPresentations.times_classInverse_left (c : ClassPresentations M x E e d D k)
    (ord : orderData E e d D ∈ theory M x)
    (ha : (classBit E e d D a ≐ one) ∈ theory M x) :
    (classTimes E e d D k (classInverse E e d D k a) a ≐
      classIndex E e d D (identityMat d)) ∈ theory M x :=
  ipra_fact [h1 := c.comm ord (c.classInverse_active ord ha) ha,
             h2 := c.times_classInverse_right ord ha] => h1.eqTrans h2

theorem ClassPresentations.eq_classInverse_of_times_eq_principal
    (c : ClassPresentations M x E e d D k)
    (ord : orderData E e d D ∈ theory M x)
    (ha : (classBit E e d D a ≐ one) ∈ theory M x)
    (hu : (classBit E e d D u ≐ one) ∈ theory M x)
    (hrel : (classTimes E e d D k a u ≐ classIndex E e d D (identityMat d)) ∈ theory M x) :
    (u ≐ classInverse E e d D k a) ∈ theory M x := by
  let p : OrderProgram := ⟨E, e, d, D⟩
  exact ClassPresentations.cancel_left (p := p) c ord ha hu (c.classInverse_active ord ha)
    (ipra_fact [hrel, hr := c.times_classInverse_right ord ha] => hrel.eqTrans hr.eqSymm)

theorem ClassPresentations.classInverse_involutive (c : ClassPresentations M x E e d D k)
    (ord : orderData E e d D ∈ theory M x)
    (ha : (classBit E e d D a ≐ one) ∈ theory M x) :
    (classInverse E e d D k (classInverse E e d D k a) ≐ a) ∈ theory M x := by
  have hi := c.classInverse_active ord ha
  have h := c.eq_classInverse_of_times_eq_principal ord hi ha (c.times_classInverse_left ord ha)
  exact ipra_fact [h] => h.eqSymm

end ClassInverseLaws

section ClassImageCompletion

variable {M : PRAModel} {x : M.V} {b : ClassImage} {k a a' u u' v w i j : PTm 1}

theorem ClassImage.ProductCongruence.times_congr (c : b.ProductCongruence M x k)
    (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (p : ClassPresentations M x b.E b.e b.d b.D k)
    (ha : b.Live M x a) (ha' : b.Live M x a')
    (hu : b.Live M x u) (hu' : b.Live M x u')
    (ea : (b.label a ≐ b.label a') ∈ theory M x)
    (eu : (b.label u ≐ b.label u') ∈ theory M x) :
    (b.label (b.times k a u) ≐ b.label (b.times k a' u')) ∈ theory M x := by
  have h1 := c ha hu hu' eu
  have h2 := b.label_congr (p.comm ord ha hu')
  have h3 := c hu' ha ha' ea
  have h4 := b.label_congr (p.comm ord hu' ha')
  exact ipra_fact [h1, h2, h3, h4] => h1.eqTrans (h2.eqTrans (h3.eqTrans h4))

theorem ClassImage.ProductCongruence.label_classInverse_congr (c : b.ProductCongruence M x k)
    (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (p : ClassPresentations M x b.E b.e b.d b.D k)
    (hu : b.Live M x u) (hv : b.Live M x v)
    (heq : (b.label u ≐ b.label v) ∈ theory M x) :
    (b.label (classInverse b.E b.e b.d b.D k u) ≐
      b.label (classInverse b.E b.e b.d b.D k v)) ∈ theory M x := by
  let u' := classInverse b.E b.e b.d b.D k u
  let v' := classInverse b.E b.e b.d b.D k v
  have hu' : b.Live M x u' := p.classInverse_active ord hu
  have hv' : b.Live M x v' := p.classInverse_active ord hv
  have h1 : (b.label b.principal ≐ b.label (b.times k u' v)) ∈ theory M x := by
    have ha := b.label_congr (p.times_classInverse_left ord hu)
    have hb := c hu' hu hv heq
    exact ipra_fact [ha, hb] => ha.eqSymm.eqTrans hb
  have h2 : (b.label (b.times k v' b.principal) ≐
      b.label (b.times k v' (b.times k u' v))) ∈ theory M x :=
    c hv' (ClassImage.principal_live ord) (p.active ord hu' hv) h1
  have hlhs : (b.times k v' b.principal ≐ v') ∈ theory M x := p.unit ord hv'
  have hrhs : (b.times k v' (b.times k u' v) ≐ u') ∈ theory M x := by
    let P : OrderProgram := ⟨b.E, b.e, b.d, b.D⟩
    have s1 : (b.times k v' (b.times k u' v) ≐ b.times k v' (b.times k v u')) ∈ theory M x :=
      P.times_congr k (Foundations.GeneratedModels.of_derivation .nil (.eqRefl v'))
        (p.comm ord hu' hv)
    have s2 : (b.times k (b.times k v' v) u' ≐ b.times k v' (b.times k v u')) ∈ theory M x :=
      p.assoc ord hv' hv hu'
    have s3 : (b.times k (b.times k v' v) u' ≐ b.times k b.principal u') ∈ theory M x :=
      P.times_congr k (p.times_classInverse_left ord hv)
        (Foundations.GeneratedModels.of_derivation .nil (.eqRefl u'))
    have s4 : (b.times k b.principal u' ≐ u') ∈ theory M x :=
      ClassImage.left_unit ord p hu'
    exact ipra_fact [s1, s2, s3, s4] => s1.eqTrans (s2.eqSymm.eqTrans (s3.eqTrans s4))
  exact ipra_fact [h2, l := b.label_congr hlhs, r := b.label_congr hrhs] =>
    (l.eqSymm.eqTrans (h2.eqTrans r)).eqSymm

/-- Closed-form completion operation on any `ClassImage`: `(i, j) ↦ label ((decode i · decode j)⁻¹)`. -/
def ClassImage.completionOp (b : ClassImage) (k : PTm 1) : PTm 3 :=
  let up (t : PTm 1) := inst1 t (var 2)
  let di : PTm 3 := inst2 b.decoder (var 0) (var 2)
  let dj : PTm 3 := inst2 b.decoder (var 1) (var 2)
  inst2 b.encoder
    (classInverse (up b.E) (up b.e) (up b.d) (up b.D) (up k)
      (classTimes (up b.E) (up b.e) (up b.d) (up b.D) (up k) di dj))
    (var 2)

theorem ClassImage.completionOp_at (b : ClassImage) (k i j : PTm 1) :
    inst3 (b.completionOp k) i j (var 0) =
      b.label (classInverse b.E b.e b.d b.D k (b.times k (b.decode i) (b.decode j))) := by
  change Syn.subst ![i, j, var 0] (b.completionOp k) = _
  simp only [ClassImage.completionOp, ClassImage.times, subst_inst2, subst_classInverse,
    subst_classTimes, subst_inst1, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, inst1_var,
    ClassImage.encoder_at, ClassImage.decoder_at]

theorem ClassImage.ProductCongruence.completionOp_mul_inv (c : b.ProductCongruence M x k)
    (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (p : ClassPresentations M x b.E b.e b.d b.D k)
    (ha : b.Live M x a) (hu : b.Live M x u) (hw : b.Live M x w)
    (hrel : (b.times k (b.times k a u) w ≐ b.principal) ∈ theory M x) :
    (b.label w ≐ inst3 (b.completionOp k) (b.label a) (b.label u) (var 0)) ∈ theory M x := by
  rw [b.completionOp_at]
  have hw_eq : (w ≐ classInverse b.E b.e b.d b.D k (b.times k a u)) ∈ theory M x :=
    p.eq_classInverse_of_times_eq_principal ord (p.active ord ha hu) hw hrel
  have hla : lt (b.label a) b.card ∈ theory M x := ipra_fact [ord, ha] => ClassImage.label_lt ord ha
  have hlu : lt (b.label u) b.card ∈ theory M x := ipra_fact [ord, hu] => ClassImage.label_lt ord hu
  have dsa := ipra_fact [ord, hla] => ClassImage.decode_spec ord hla
  have dsu := ipra_fact [ord, hlu] => ClassImage.decode_spec ord hlu
  have hta : b.Live M x (b.decode (b.label a)) := ipra_fact [dsa] => dsa.andE₁
  have htu : b.Live M x (b.decode (b.label u)) := ipra_fact [dsu] => dsu.andE₁
  have hea : (b.label a ≐ b.label (b.decode (b.label a))) ∈ theory M x :=
    ipra_fact [dsa] => dsa.andE₂.eqSymm
  have heu : (b.label u ≐ b.label (b.decode (b.label u))) ∈ theory M x :=
    ipra_fact [dsu] => dsu.andE₂.eqSymm
  have hmul := c.times_congr ord p ha hta hu htu hea heu
  have hinv := c.label_classInverse_congr ord p (p.active ord ha hu) (p.active ord hta htu) hmul
  exact ipra_fact [hwl := b.label_congr hw_eq, hinv] => hwl.eqTrans hinv

theorem ClassImage.ProductCongruence.completionOp_step (c : b.ProductCongruence M x k)
    (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (p : ClassPresentations M x b.E b.e b.d b.D k)
    (hi : lt i b.card ∈ theory M x) (hj : lt j b.card ∈ theory M x) :
    let z := inst3 (b.completionOp k) i j (var 0)
    lt z b.card ∈ theory M x ∧ (inst3 (b.completionOp k) z i (var 0) ≐ j) ∈ theory M x := by
  intro z
  have dsi := ipra_fact [ord, hi] => ClassImage.decode_spec ord hi
  have dsj := ipra_fact [ord, hj] => ClassImage.decode_spec ord hj
  have hdi : b.Live M x (b.decode i) := ipra_fact [dsi] => dsi.andE₁
  have hdj : b.Live M x (b.decode j) := ipra_fact [dsj] => dsj.andE₁
  have hei : (b.label (b.decode i) ≐ i) ∈ theory M x := ipra_fact [dsi] => dsi.andE₂
  have hej : (b.label (b.decode j) ≐ j) ∈ theory M x := ipra_fact [dsj] => dsj.andE₂
  let prod := b.times k (b.decode i) (b.decode j)
  let inv := classInverse b.E b.e b.d b.D k prod
  have hprod : b.Live M x prod := p.active ord hdi hdj
  have hinv : b.Live M x inv := p.classInverse_active ord hprod
  have hz_def : z = b.label inv := b.completionOp_at k i j
  have hz_lt : lt z b.card ∈ theory M x := by
    rw [hz_def]
    exact ipra_fact [ord, hinv] => ClassImage.label_lt ord hinv
  have hrel : (b.times k (b.times k inv (b.decode i)) (b.decode j) ≐ b.principal) ∈ theory M x :=
    ipra_fact [h1 := p.assoc ord hinv hdi hdj,
               h2 := p.times_classInverse_left ord hprod] => h1.eqTrans h2
  have hstep := c.completionOp_mul_inv ord p hinv hdi hdj hrel
  have heq : (inst3 (b.completionOp k) z i (var 0) ≐ j) ∈ theory M x := by
    rw [hz_def]
    have hcongr : (inst3 (b.completionOp k) (b.label inv) (b.label (b.decode i)) (var 0) ≐
        inst3 (b.completionOp k) (b.label inv) i (var 0)) ∈ theory M x :=
      ipra_fact [hei] => congrInst3 (b.completionOp k) (.eqRefl _) hei (.eqRefl _)
    exact ipra_fact [hcongr, hstep, hej] => hcongr.eqSymm.eqTrans (hstep.eqSymm.eqTrans hej)
  exact ⟨hz_lt, heq⟩

/-- Full `TranslationLabels.completion` law for `b.completionOp k` on `[0, b.card)`. -/
theorem ClassImage.ProductCongruence.completion (c : b.ProductCongruence M x k)
    (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (p : ClassPresentations M x b.E b.e b.d b.D k) :
    Combinatorics.TranslationLabels.completion (b.completionOp k) b.card (var 0) ∈ theory M x := by
  unfold Combinatorics.TranslationLabels.completion Combinatorics.TranslationLabels.completionRow
  let z : PTm 3 := inst3 (b.completionOp k) (var 1) (var 0) (var 2)
  let φ : Fm PTm 3 := lt z (Syn.shift (Syn.shift b.card)) ⋏
    (inst3 (b.completionOp k) z (var 1) (var 2) ≐ var 0)
  refine (bounded_pair_iff M x φ ⟨trivial, trivial⟩ b.card b.card).mpr ?_
  intro i j hi hj
  have hs := c.completionOp_step ord p hi hj
  have h1 : Syn.subst (Syn.inst j) (Syn.up (Syn.inst i) (1 : Fin 3)) = i := by
    change Syn.subst (Syn.inst j) (Syn.shift i) = i
    exact Syn.subst_inst_shift j i
  have h2 : Syn.subst (Syn.inst j) (Syn.up (Syn.inst i) (2 : Fin 3)) = var 0 := by
    change Syn.subst (Syn.inst j) (Syn.shift (var 0)) = var 0
    exact Syn.subst_inst_shift j (var 0)
  have hsub : (φ.subst (Syn.up (Syn.inst i))).subst (Syn.inst j) =
      (lt (inst3 (b.completionOp k) i j (var 0)) b.card ⋏
        (inst3 (b.completionOp k) (inst3 (b.completionOp k) i j (var 0)) i (var 0) ≐ j)) := by
    simp only [φ, z, Fm.subst_and, Fm.subst_eq, subst_lt, subst_inst3, Syn.subst_var,
      Syn.up_zero, Syn.subst_up_shift, Syn.subst_inst_shift, Syn.inst_zero, h1, h2]
  rw [hsub]
  exact Foundations.GeneratedModels.mem_and_iff.mpr hs

/-- `readerOp (b.completionOp k)` recovers the label of the class product `decode i · decode j`. -/
theorem ClassImage.ProductCongruence.readerOp_completionOp_eq_times
    (c : b.ProductCongruence M x k)
    (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (p : ClassPresentations M x b.E b.e b.d b.D k)
    (hi : lt i b.card ∈ theory M x) (hj : lt j b.card ∈ theory M x) :
    (inst3 (readerOp (b.completionOp k)) i j (pairT zero (var 0)) ≐
      b.label (b.times k (b.decode i) (b.decode j))) ∈ theory M x := by
  have dsi := ipra_fact [ord, hi] => ClassImage.decode_spec ord hi
  have dsj := ipra_fact [ord, hj] => ClassImage.decode_spec ord hj
  have hdi : b.Live M x (b.decode i) := ipra_fact [dsi] => dsi.andE₁
  have hdj : b.Live M x (b.decode j) := ipra_fact [dsj] => dsj.andE₁
  have hei : (b.label (b.decode i) ≐ i) ∈ theory M x := ipra_fact [dsi] => dsi.andE₂
  have hej : (b.label (b.decode j) ≐ j) ∈ theory M x := ipra_fact [dsj] => dsj.andE₂
  have h0 : (b.label b.principal ≐ zero) ∈ theory M x :=
    ipra_fact [ord] => ClassImage.label_principal ord
  have hpr : b.Live M x b.principal := ClassImage.principal_live ord
  have hinv_eq (a : PTm 1) (ha : b.Live M x a) :
      (b.label (classInverse b.E b.e b.d b.D k a) ≐
        inst3 (b.completionOp k) zero (b.label a) (var 0)) ∈ theory M x := by
    have hrel : (b.times k (b.times k b.principal a)
        (classInverse b.E b.e b.d b.D k a) ≐ b.principal) ∈ theory M x := by
      let P : OrderProgram := ⟨b.E, b.e, b.d, b.D⟩
      have s1 := P.times_congr k (ClassImage.left_unit ord p ha)
        (Foundations.GeneratedModels.of_derivation .nil
          (.eqRefl (classInverse b.E b.e b.d b.D k a)))
      exact ipra_fact [s1, s2 := p.times_classInverse_right ord ha] => s1.eqTrans s2
    have h := c.completionOp_mul_inv ord p hpr ha (p.classInverse_active ord ha) hrel
    have hc : (inst3 (b.completionOp k) (b.label b.principal) (b.label a) (var 0) ≐
        inst3 (b.completionOp k) zero (b.label a) (var 0)) ∈ theory M x :=
      ipra_fact [h0] => congrInst3 (b.completionOp k) h0 (.eqRefl _) (.eqRefl _)
    exact ipra_fact [h, hc] => h.eqTrans hc
  let a' := classInverse b.E b.e b.d b.D k (b.decode i)
  let u' := classInverse b.E b.e b.d b.D k (b.decode j)
  have ha' : b.Live M x a' := p.classInverse_active ord hdi
  have hu' : b.Live M x u' := p.classInverse_active ord hdj
  have hi_inv : (b.label a' ≐ inst3 (b.completionOp k) zero i (var 0)) ∈ theory M x :=
    ipra_fact [h := hinv_eq (b.decode i) hdi, hei] =>
      h.eqTrans (congrInst3 (b.completionOp k) (.eqRefl zero) hei (.eqRefl (var 0)))
  have hj_inv : (b.label u' ≐ inst3 (b.completionOp k) zero j (var 0)) ∈ theory M x :=
    ipra_fact [h := hinv_eq (b.decode j) hdj, hej] =>
      h.eqTrans (congrInst3 (b.completionOp k) (.eqRefl zero) hej (.eqRefl (var 0)))
  have hrel : (b.times k (b.times k a' u') (b.times k (b.decode i) (b.decode j)) ≐
      b.principal) ∈ theory M x := by
    let P : OrderProgram := ⟨b.E, b.e, b.d, b.D⟩
    have s1 := p.assoc ord ha' hu' (p.active ord hdi hdj)
    have s3 := p.times_classInverse_left ord hdi
    have hstep1 := P.times_congr k (Foundations.GeneratedModels.of_derivation .nil (.eqRefl u'))
      (p.comm ord hdi hdj)
    have hstep2 := p.assoc ord hu' hdj hdi
    have hstep3 := P.times_congr k (p.times_classInverse_left ord hdj)
      (Foundations.GeneratedModels.of_derivation .nil (.eqRefl (b.decode i)))
    have hstep4 := ClassImage.left_unit ord p hdi
    have hu'_cancel : (b.times k u' (b.times k (b.decode i) (b.decode j)) ≐
        b.decode i) ∈ theory M x :=
      ipra_fact [hstep1, hstep2, hstep3, hstep4] =>
        hstep1.eqTrans (hstep2.eqSymm.eqTrans (hstep3.eqTrans hstep4))
    have hs2 := P.times_congr k (Foundations.GeneratedModels.of_derivation .nil (.eqRefl a'))
      hu'_cancel
    exact ipra_fact [s1, hs2, s3] => s1.eqTrans (hs2.eqTrans s3)
  have hfinal := c.completionOp_mul_inv ord p ha' hu' (p.active ord hdi hdj) hrel
  have hr := Foundations.GeneratedModels.of_derivation (M := M) (x := x) .nil
    (readerOp_at (b.completionOp k) i j zero (var 0))
  exact ipra_fact [hr, hfinal, hi_inv, hj_inv] =>
    hr.eqTrans ((congrInst3 (b.completionOp k) hi_inv.eqSymm hj_inv.eqSymm
      (.eqRefl (var 0))).eqTrans hfinal.eqSymm)

end ClassImageCompletion

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
