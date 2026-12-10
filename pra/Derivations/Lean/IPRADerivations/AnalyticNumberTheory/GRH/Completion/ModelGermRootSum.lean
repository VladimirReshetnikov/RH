import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ModelGermPole
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TubeMarksNodes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerModelTableSum
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianRationalRootLogDerivative
import IPRADerivations.Analysis.Exponential.FiniteSeries.Products.GaussianScalarExponentialProductTail

/-!
# The Taylor germ of the sum of the simple poles of a root list

Let `R` be a list of Gaussian rationals (the roots), `N ≤ length R`, and `c` a centre at distance at
least `δ = e/F` from every entry of `R` (`TubeMarksNodes.factorsApart R c e F`), `e, F ≥ 1`. The
root sum is `GaussianRationalRootLogDerivative.rootSum R N z = Σ_{i<N} 1/(z − R_i)`.

`rootSumGerm R N c d` is the coefficient table, in the chart variable `w = z − c`, of the sum over
`i < N` of the Taylor tables `ModelGermPole.poleGerm R_i c d` of the single poles
(`PrimeWindowTowerModelTableSum.tableSum` of the family `poleRowF`).

Proved, as object derivations for arbitrary terms in an arbitrary context:

* `root_sum_germ_length`: the length is `d + 1`;
* `root_sum_germ_canonical`: canonical coefficients in the format of the continuation, with no
  hypothesis;
* `root_sum_germ_error`: for every `w` with `|w| ≤ δ/2 = e/(2F)`,

      `|Σ_{i<N} 1/((c + w) − R_i) − rootSumGerm R N c d (w)| ≤ N·2F/(e·2^(d+1)) = N·(2/δ)·2^-(d+1)`;

* `root_sum_germ_cap_point`, `root_sum_germ_cap`: `|rootSumGerm R N c d (w)| ≤ N·3F/e = 3N/δ`
  on `|w| ≤ δ/2` (`diskCap … e (2F) (N·(3F)) e`);
* `root_sum_germ`: the four statements together, the approximation as the formula
  `rootSumApproximation`.

Not proved here: the separation `factorsApart R c e F` (`far`), `N ≤ length R` and `1 ≤ e`, `1 ≤ F`
are hypotheses. The cap is `3N/δ`, not the sharp `2N/δ`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ModelGermRootSum

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry entry_congr subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (canonical canonical_congr evaluate positive_product qadd
  qadd_canonical)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded qsub subst_bounded)
open GaussianRationalPolynomialBuffers (added_lookup zeros_lookup)
open GaussianRationalReciprocal (reciprocal bound_congr)
open GaussianRationalRootLogDerivative (rootBody rootSum subst_rootSum term_at)
open GaussianRationalSyntheticDivision (qzero_canonical)
open GaussianRationalTranslation (evaluate_congr)
open GaussianScalarExponentialProductTail (termsBounded sum_bound)
open FinitePolePilotChain (diskCap subst_diskCap)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeWindowTowerModelTableSum (tableSum subst_tableSum stageF table_sum_zero table_sum_succ
  table_sum_length table_sum_evaluation table_sum_distance valueBody value_body_at)
open TubeMarksNodes (factorsApart subst_factorsApart factor_at)
open ModelGermPole (poleGerm subst_poleGerm pole_germ_length pole_germ_entry_canonical
  pole_germ_error pole_germ_cap_point)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The family of pole germs of a list -/

/-- The parameter of the family: the list, the centre and the degree. -/
def germData (R c d : PTm n) : PTm n := pairT R (pairT c d)

/-- The pole germ of the entry `i` of the list, at a packed parameter `y`. -/
def poleRow (i y : PTm n) : PTm n :=
  poleGerm (entry (fstT y) i) (fstT (sndT y)) (sndT (sndT y))

ipra_subst germData
ipra_subst poleRow

/-- The family of pole germs as a primitive recursive function of the index and the parameter. -/
def poleRowF : PR 2 := PTm.toPR (poleRow (var 0) (var 1))

theorem row_program (i y : PTm n) : Γ ⊢[PRAAx] ap2 poleRowF i y ≐ poleRow i y := by
  simpa [poleRowF, ap2] using toPR_eq (Γ := Γ) (poleRow (var 0) (var 1) : PTm 2) ![i,y]

theorem pole_germ_congr {r r' c c' d d' : PTm n} (hr : Γ ⊢[PRAAx] r ≐ r')
    (hc : Γ ⊢[PRAAx] c ≐ c') (hd : Γ ⊢[PRAAx] d ≐ d') :
    Γ ⊢[PRAAx] poleGerm r c d ≐ poleGerm r' c' d' := by
  ipra_congr (poleGerm (var 0) (var 1) (var 2) : PTm 3) with [hr, hc, hd]

/-- The row with the index `i` at the parameter `germData R c d`. -/
theorem row_at (R c d i : PTm n) :
    Γ ⊢[PRAAx] ap2 poleRowF i (germData R c d) ≐ poleGerm (entry R i) c d :=
  have e1 : Γ ⊢[PRAAx] sndT (germData R c d) ≐ pairT c d := snd_pair _ _
  (row_program i _).eqTrans
    (pole_germ_congr (entry_congr (fst_pair _ _) (.eqRefl i)) ((congrFst e1).eqTrans (fst_pair _ _))
      ((congrSnd e1).eqTrans (snd_pair _ _)))

theorem row_length (o y : PTm n) :
    Γ ⊢[PRAAx] length (ap2 poleRowF o y) ≐ succ (sndT (sndT y)) :=
  (congrFst (row_program o y)).eqTrans (pole_germ_length _ _ _)

/-- All rows at one parameter have the same length. -/
theorem row_lengths {m : ℕ} {Δ : List (Fm PTm m)} (o y : PTm m) :
    Δ ⊢[PRAAx] length (ap2 poleRowF o y) ≐ length (ap2 poleRowF zero y) :=
  (row_length o y).eqTrans (row_length zero y).eqSymm

theorem row_zero_length (R c d : PTm n) :
    Γ ⊢[PRAAx] length (ap2 poleRowF zero (germData R c d)) ≐ succ d :=
  (congrFst (row_at R c d zero)).eqTrans (pole_germ_length _ _ _)

/-! ### The germ of the root sum -/

/-- The Taylor table of degree `d` of `Σ_{i<N} 1/(z − R_i)` about `c`, in the variable
`w = z − c`. -/
def rootSumGerm (R N c d : PTm n) : PTm n := tableSum poleRowF (germData R c d) N

ipra_subst rootSumGerm

theorem root_sum_germ_length (R N c d : PTm n) :
    Γ ⊢[PRAAx] length (rootSumGerm R N c d) ≐ succ d :=
  (table_sum_length poleRowF _ N).eqTrans (row_zero_length R c d)

/-- Every stored entry of the germ is canonical. -/
theorem root_sum_germ_entry_canonical (R N c d i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ d)) :
    Γ ⊢[PRAAx] canonical (entry (rootSumGerm R N c d) i) := by
  have hi' : Γ ⊢[PRAAx] lt i (length (ap2 poleRowF zero (germData R c d))) :=
    lt_congr (.eqRefl _) (row_zero_length R c d).eqSymm hi
  refine .orE (zero_or_succ N) ?_ ?_
  · exact canonical_congr
      ((entry_congr ((congrAp2 (stageF poleRowF) Prf.hyp0 (.eqRefl _)).eqTrans
        (table_sum_zero poleRowF _)) (.eqRefl i)).eqTrans (zeros_lookup _ i hi'.wk)) qzero_canonical
  · exact canonical_congr
      ((entry_congr ((congrAp2 (stageF poleRowF) Prf.hyp0 (.eqRefl _)).eqTrans
        (table_sum_succ poleRowF _ (pred N))) (.eqRefl i)).eqTrans
          (added_lookup _ _ _ i hi'.wk)) (qadd_canonical _ _)

/-- The germ has canonical coefficients, in the format of the continuation. -/
theorem root_sum_germ_canonical (R N c d J : PTm n) :
    Γ ⊢[PRAAx] canonicalCoefficients (rootSumGerm R N c d) d J := by
  unfold canonicalCoefficients
  ipra_enter [_hj] using [subst_rootSumGerm]
  exact root_sum_germ_entry_canonical _ _ _ _ _
    (Common.lt_succ_of_le (Common.monus_le_self _ (var 0)))

/-! ### The error and the cap -/

/-- **The error of the germ of the root sum.** If every entry of `R` is at distance at least
`e/F` from `c`, then for `|w| ≤ e/(2F)` the germ is within `N·2F/(e·2^(d+1))` of
`Σ_{i<N} 1/((c + w) − R_i)`. -/
theorem root_sum_germ_error (R N c d e F w : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hF : Γ ⊢[PRAAx] le one F) (hN : Γ ⊢[PRAAx] le N (length R))
    (far : Γ ⊢[PRAAx] factorsApart R c e F) (hw : Γ ⊢[PRAAx] bounded w e (two*F)) :
    Γ ⊢[PRAAx] distanceBounded (rootSum R N (qadd c w)) (evaluate (rootSumGerm R N c d) w)
      (N*(two*F)) (e*unit (succ d)) := by
  refine table_sum_distance poleRowF row_lengths rootBody N (pairT R (qadd c w)) (germData R c d) w
    (two*F) (e*unit (succ d)) (positive_product _ _ he (unit_positive _)) ?_
  exact distance_congr (term_at R (qadd c w) _).eqSymm
    (evaluate_congr (row_at R c d _) (.eqRefl w)).eqSymm (.eqRefl _) (.eqRefl _)
    (pole_germ_error (entry R _) c d e F w he.wk hF.wk
      (factor_at R c e F _ far.wk (le_trans Prf.hyp0 hN.wk)) hw.wk)

/-- One summand of the value of the germ is at most `3F/e` on the disk. -/
theorem row_value_bound (R c d e F w i : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hF : Γ ⊢[PRAAx] le one F) (far : Γ ⊢[PRAAx] factorsApart R c e F)
    (hi : Γ ⊢[PRAAx] lt i (length R)) (hw : Γ ⊢[PRAAx] bounded w e (two*F)) :
    Γ ⊢[PRAAx] bounded (inst2 (valueBody poleRowF) i (pairT (germData R c d) w)) (num 3*F) e :=
  bound_congr ((value_body_at poleRowF i (germData R c d) w).eqTrans
      (evaluate_congr (row_at R c d i) (.eqRefl w))).eqSymm (.eqRefl _) (.eqRefl _)
    (pole_germ_cap_point (entry R i) c d e F w he hF (factor_at R c e F i far hi) hw)

/-- **The cap of the germ of the root sum at a point.** `|rootSumGerm R N c d (w)| ≤ N·3F/e` for
`|w| ≤ e/(2F)`. -/
theorem root_sum_germ_cap_point (R N c d e F w : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hF : Γ ⊢[PRAAx] le one F) (hN : Γ ⊢[PRAAx] le N (length R))
    (far : Γ ⊢[PRAAx] factorsApart R c e F) (hw : Γ ⊢[PRAAx] bounded w e (two*F)) :
    Γ ⊢[PRAAx] bounded (evaluate (rootSumGerm R N c d) w) (N*(num 3*F)) e := by
  refine bound_congr (table_sum_evaluation poleRowF row_lengths (germData R c d) N w).eqSymm
    (.eqRefl _) (.eqRefl _)
    (sum_bound (valueBody poleRowF) N (pairT (germData R c d) w) (num 3*F) e he ?_)
  unfold termsBounded
  ipra_enter [hi] with [he, hF, hN, far, hw] using [subst_length, subst_factorsApart,
    subst_germData, subst_pairT, subst_bounded, PTm.subst_num]
  exact row_value_bound _ _ _ _ _ _ (var 0) he hF far (le_trans hi hN) hw

/-- **The cap of the germ of the root sum**: at most `N·3F/e` on the disk `|w| ≤ e/(2F)`. -/
theorem root_sum_germ_cap (R N c d e F : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hF : Γ ⊢[PRAAx] le one F) (hN : Γ ⊢[PRAAx] le N (length R))
    (far : Γ ⊢[PRAAx] factorsApart R c e F) :
    Γ ⊢[PRAAx] diskCap (rootSumGerm R N c d) e (two*F) (N*(num 3*F)) e := by
  unfold diskCap
  ipra_enter [hw] with [he, hF, hN, far] using [subst_length, subst_factorsApart,
    subst_rootSumGerm, PTm.subst_num]
  exact root_sum_germ_cap_point _ _ _ _ _ _ (var 0) he hF hN far hw

/-- `|Σ_{i<N} 1/((c + w) − R_i) − G(w)| ≤ A/B` for every `w` with `|w| ≤ ρ/S`. -/
def rootSumApproximation (G R N c ρ S A B : PTm n) : Fm PTm n := .all
  (bounded (var 0) (Syn.shift ρ) (Syn.shift S) ⟶
    distanceBounded (rootSum (Syn.shift R) (Syn.shift N) (qadd (Syn.shift c) (var 0)))
      (evaluate (Syn.shift G) (var 0)) (Syn.shift A) (Syn.shift B))
ipra_subst rootSumApproximation [Syn.shift_subst,Syn.subst_shift]

theorem root_sum_approximation_at (G R N c ρ S A B w : PTm n)
    (h : Γ ⊢[PRAAx] rootSumApproximation G R N c ρ S A B) (hw : Γ ⊢[PRAAx] bounded w ρ S) :
    Γ ⊢[PRAAx] distanceBounded (rootSum R N (qadd c w)) (evaluate G w) A B := by
  ipra_elim h at w with [hw] using [rootSumApproximation]

theorem root_sum_germ_approximation (R N c d e F : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hF : Γ ⊢[PRAAx] le one F) (hN : Γ ⊢[PRAAx] le N (length R))
    (far : Γ ⊢[PRAAx] factorsApart R c e F) :
    Γ ⊢[PRAAx] rootSumApproximation (rootSumGerm R N c d) R N c e (two*F) (N*(two*F))
      (e*unit (succ d)) := by
  unfold rootSumApproximation
  ipra_enter [hw] with [he, hF, hN, far] using [subst_length, subst_factorsApart,
    subst_rootSumGerm, subst_unit]
  exact root_sum_germ_error _ _ _ _ _ _ (var 0) he hF hN far hw

/-- **The germ of the root sum.** If every entry of `R` is at distance at least `e/F` from `c`,
the table `rootSumGerm R N c d` has length `d + 1`, canonical coefficients, approximates
`Σ_{i<N} 1/(z − R_i)` at `z = c + w` within `N·2F/(e·2^(d+1))` on `|w| ≤ e/(2F)`, and is capped
by `N·3F/e` there. -/
theorem root_sum_germ (R N c d e F : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hF : Γ ⊢[PRAAx] le one F) (hN : Γ ⊢[PRAAx] le N (length R))
    (far : Γ ⊢[PRAAx] factorsApart R c e F) :
    Γ ⊢[PRAAx] (length (rootSumGerm R N c d) ≐ succ d) ⋏
      canonicalCoefficients (rootSumGerm R N c d) d (succ d) ⋏
      rootSumApproximation (rootSumGerm R N c d) R N c e (two*F) (N*(two*F)) (e*unit (succ d)) ⋏
      diskCap (rootSumGerm R N c d) e (two*F) (N*(num 3*F)) e :=
  .andI (root_sum_germ_length R N c d) (.andI (root_sum_germ_canonical R N c d (succ d))
    (.andI (root_sum_germ_approximation R N c d e F he hF hN far)
      (root_sum_germ_cap R N c d e F he hF hN far)))

#print axioms root_sum_germ_error
#print axioms root_sum_germ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ModelGermRootSum
