import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PoleSumAlgebra
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ModelJoinSharp

/-!
# The Taylor germ of a weighted pole sum

Let `P` be a list of Gaussian rationals (the poles), `W` a list of weights, `N ≤ length P`, and
`poleSum P W N z = Σ_{i<N} W_i/(z − P_i)` (`PoleSumAlgebra`). Let `c` be a centre at distance at
least `δ = e/F` from every entry of `P` (`TubeMarksNodes.factorsApart P c e F`), and `|W_i| ≤ M` for
`i < N` (`weightsBounded W N M`, a natural bound, uniform in `i`).

`poleSumGerm P W N c d` is the coefficient table, in the chart variable `w = z − c`, of the sum over
`i < N` of the tables `W_i·poleGerm P_i c d` (`ModelGermPole.poleGerm`, scaled by the weight;
`PrimeWindowTowerModelTableSum.tableSum` of the family `weightedRowF`).

Proved, as object derivations for arbitrary terms in an arbitrary context:

* `pole_sum_germ_length`: the length is `d + 1`;
* `pole_sum_germ_canonical`: canonical coefficients in the format of the continuation, with no
  hypothesis;
* `pole_sum_germ_error`: **the error in the sharp form.** For a natural `J ≥ 2` and every `w` with
  `|w| ≤ δ/J = e/(J·F)`,

      `|Σ_{i<N} W_i/((c + w) − P_i) − poleSumGerm P W N c d (w)| ≤ N·M·2F/(e·J^(d+1))`

  (`J = 2` is the whole disk `|w| ≤ δ/2` with the factor `1/2` per degree);
* `pole_sum_germ_cap_point`, `pole_sum_germ_cap`: `|poleSumGerm P W N c d (w)| ≤ N·M·3F/e` on
  `|w| ≤ δ/2` (`diskCap … e (2F) (N·(M·(3F))) e`).

Not proved here: the separation `factorsApart P c e F` (`far`), the bound of the weights
(`hW`), `N ≤ length P`, `1 ≤ e`, `1 ≤ F`, `2 ≤ J` are hypotheses. The error carries `N·M` (the
number of poles times a uniform bound of the weights), not the sum of the moduli of the weights.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PoleSumGerm

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry entry_congr subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalCoefficientScaling (scaled subst_scaled scaled_length evaluation_linearity)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (canonical canonical_congr evaluate positive_product qadd qmul
  qadd_canonical)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded qsub subst_bounded)
open GaussianRationalPolynomialBuffers (added_lookup zeros_lookup)
open GaussianRationalReciprocal (reciprocal bound_congr bounded_product_one_left)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qzero_canonical)
open GaussianRationalTranslation (evaluate_congr)
open GaussianScalarExponentialProductTail (termsBounded sum_bound)
open FinitePolePilotChain (diskCap subst_diskCap)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeWindowTowerModelTableSum (tableSum subst_tableSum stageF table_sum_zero table_sum_succ
  table_sum_length table_sum_evaluation table_sum_distance valueBody value_body_at)
open TubeMarksNodes (factorsApart subst_factorsApart factor_at)
open ModelGermPole (poleGerm subst_poleGerm pole_germ_length pole_germ_cap_point)
open ModelJoinSharp (pole_germ_error_sharp)
open PoleSumAlgebra (weightBody poleSum subst_poleSum pole_term_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The bound of the weights -/

/-- `|W_i| ≤ M` for every `i < N`. -/
def weightsBounded (W N M : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶ bounded (entry (Syn.shift W) (var 0)) (Syn.shift M) one)

ipra_subst weightsBounded [Syn.shift_subst, Syn.subst_shift]

theorem weight_bound_at (W N M i : PTm n) (h : Γ ⊢[PRAAx] weightsBounded W N M)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] bounded (entry W i) M one := by
  ipra_elim h at i with [hi] using [weightsBounded]

/-! ### The family of weighted pole germs of a list -/

/-- The parameter of the family: the poles, the weights, the centre and the degree. -/
def sumData (P W c d : PTm n) : PTm n := pairT (pairT P W) (pairT c d)

/-- The weighted pole germ of the entry `i`, at a packed parameter `y`. -/
def weightedRow (i y : PTm n) : PTm n :=
  scaled (poleGerm (entry (fstT (fstT y)) i) (fstT (sndT y)) (sndT (sndT y))) (entry (sndT (fstT y)) i)

ipra_subst sumData
ipra_subst weightedRow

/-- The family as a primitive recursive function of the index and the parameter. -/
def weightedRowF : PR 2 := PTm.toPR (weightedRow (var 0) (var 1))

theorem row_program (i y : PTm n) : Γ ⊢[PRAAx] ap2 weightedRowF i y ≐ weightedRow i y := by
  simpa [weightedRowF, ap2] using toPR_eq (Γ := Γ) (weightedRow (var 0) (var 1) : PTm 2) ![i,y]

theorem weighted_germ_congr {r r' c c' d d' a a' : PTm n} (hr : Γ ⊢[PRAAx] r ≐ r')
    (hc : Γ ⊢[PRAAx] c ≐ c') (hd : Γ ⊢[PRAAx] d ≐ d') (ha : Γ ⊢[PRAAx] a ≐ a') :
    Γ ⊢[PRAAx] scaled (poleGerm r c d) a ≐ scaled (poleGerm r' c' d') a' := by
  ipra_congr (scaled (poleGerm (var 0) (var 1) (var 2)) (var 3) : PTm 4) with [hr, hc, hd, ha]

/-- The row with the index `i` at the parameter `sumData P W c d`. -/
theorem row_at (P W c d i : PTm n) :
    Γ ⊢[PRAAx] ap2 weightedRowF i (sumData P W c d) ≐ scaled (poleGerm (entry P i) c d) (entry W i) :=
  have e0 : Γ ⊢[PRAAx] fstT (sumData P W c d) ≐ pairT P W := fst_pair _ _
  have e1 : Γ ⊢[PRAAx] sndT (sumData P W c d) ≐ pairT c d := snd_pair _ _
  (row_program i _).eqTrans
    (weighted_germ_congr (entry_congr ((congrFst e0).eqTrans (fst_pair _ _)) (.eqRefl i))
      ((congrFst e1).eqTrans (fst_pair _ _)) ((congrSnd e1).eqTrans (snd_pair _ _))
      (entry_congr ((congrSnd e0).eqTrans (snd_pair _ _)) (.eqRefl i)))

theorem row_length (o y : PTm n) :
    Γ ⊢[PRAAx] length (ap2 weightedRowF o y) ≐ succ (sndT (sndT y)) :=
  (congrFst (row_program o y)).eqTrans ((scaled_length _ _).eqTrans (pole_germ_length _ _ _))

/-- All rows at one parameter have the same length. -/
theorem row_lengths {m : ℕ} {Δ : List (Fm PTm m)} (o y : PTm m) :
    Δ ⊢[PRAAx] length (ap2 weightedRowF o y) ≐ length (ap2 weightedRowF zero y) :=
  (row_length o y).eqTrans (row_length zero y).eqSymm

theorem row_zero_length (P W c d : PTm n) :
    Γ ⊢[PRAAx] length (ap2 weightedRowF zero (sumData P W c d)) ≐ succ d :=
  (congrFst (row_at P W c d zero)).eqTrans ((scaled_length _ _).eqTrans (pole_germ_length _ _ _))

/-! ### The germ of the weighted pole sum -/

/-- The Taylor table of degree `d` of `Σ_{i<N} W_i/(z − P_i)` about `c`, in the variable
`w = z − c`. -/
def poleSumGerm (P W N c d : PTm n) : PTm n := tableSum weightedRowF (sumData P W c d) N

ipra_subst poleSumGerm

theorem pole_sum_germ_length (P W N c d : PTm n) :
    Γ ⊢[PRAAx] length (poleSumGerm P W N c d) ≐ succ d :=
  (table_sum_length weightedRowF _ N).eqTrans (row_zero_length P W c d)

/-- Every stored entry of the germ is canonical. -/
theorem pole_sum_germ_entry_canonical (P W N c d i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ d)) :
    Γ ⊢[PRAAx] canonical (entry (poleSumGerm P W N c d) i) :=
  let hi' : Γ ⊢[PRAAx] lt i (length (ap2 weightedRowF zero (sumData P W c d))) :=
    lt_congr (.eqRefl _) (row_zero_length P W c d).eqSymm hi
  .orE (zero_or_succ N)
    (canonical_congr
      ((entry_congr ((congrAp2 (stageF weightedRowF) Prf.hyp0 (.eqRefl _)).eqTrans
        (table_sum_zero weightedRowF _)) (.eqRefl i)).eqTrans (zeros_lookup _ i hi'.wk)) qzero_canonical)
    (canonical_congr
      ((entry_congr ((congrAp2 (stageF weightedRowF) Prf.hyp0 (.eqRefl _)).eqTrans
        (table_sum_succ weightedRowF _ (pred N))) (.eqRefl i)).eqTrans (added_lookup _ _ _ i hi'.wk))
      (qadd_canonical _ _))

/-- The germ has canonical coefficients, in the format of the continuation. -/
theorem pole_sum_germ_canonical (P W N c d J : PTm n) :
    Γ ⊢[PRAAx] canonicalCoefficients (poleSumGerm P W N c d) d J := by
  unfold canonicalCoefficients
  ipra_enter [_hj]
  exact pole_sum_germ_entry_canonical _ _ _ _ _ _
    (Common.lt_succ_of_le (Common.monus_le_self _ (var 0)))

/-! ### The error -/

/-- **The error of the germ of a weighted pole sum, in the sharp form.** If every entry of `P` is
at distance at least `e/F` from `c` and `|W_i| ≤ M`, then for `|w| ≤ e/(J·F)`, `J ≥ 2`, the germ is
within `N·M·2F/(e·J^(d+1))` of `Σ_{i<N} W_i/((c + w) − P_i)`. -/
theorem pole_sum_germ_error (P W N c d e F M J w : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J) (hN : Γ ⊢[PRAAx] le N (length P))
    (hW : Γ ⊢[PRAAx] weightsBounded W N M) (far : Γ ⊢[PRAAx] factorsApart P c e F)
    (hw : Γ ⊢[PRAAx] bounded w e (J*F)) :
    Γ ⊢[PRAAx] distanceBounded (poleSum P W N (qadd c w)) (evaluate (poleSumGerm P W N c d) w)
      (N*(M*(two*F))) (e*pw J (succ d)) :=
  let hden : Γ ⊢[PRAAx] le one (e*pw J (succ d)) :=
    positive_product _ _ he (pw_one_le (le_trans Common.one_le_two hJ) _)
  table_sum_distance weightedRowF row_lengths weightBody N (pairT (pairT P W) (qadd c w))
    (sumData P W c d) w (M*(two*F)) (e*pw J (succ d)) hden
    (distance_congr (pole_term_at P W (qadd c w) _).eqSymm
      ((evaluate_congr (row_at P W c d _) (.eqRefl w)).eqTrans (evaluation_linearity _ _ w)).eqSymm
      (.eqRefl _) (.eqRefl _)
      (distance_mul_left_one hden.wk (weight_bound_at W N M _ hW.wk Prf.hyp0)
        (pole_germ_error_sharp (entry P _) c d e F J w he.wk hF.wk hJ.wk
          (factor_at P c e F _ far.wk (le_trans Prf.hyp0 hN.wk)) hw.wk)))

/-! ### The cap -/

/-- One summand of the value of the germ is at most `M·3F/e` on the disk. -/
theorem row_value_bound (P W c d e F M w i : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hF : Γ ⊢[PRAAx] le one F) (far : Γ ⊢[PRAAx] factorsApart P c e F)
    (hWi : Γ ⊢[PRAAx] bounded (entry W i) M one) (hi : Γ ⊢[PRAAx] lt i (length P))
    (hw : Γ ⊢[PRAAx] bounded w e (two*F)) :
    Γ ⊢[PRAAx] bounded (inst2 (valueBody weightedRowF) i (pairT (sumData P W c d) w))
      (M*(num 3*F)) e :=
  bound_congr ((value_body_at weightedRowF i (sumData P W c d) w).eqTrans
      ((evaluate_congr (row_at P W c d i) (.eqRefl w)).eqTrans (evaluation_linearity _ _ w))).eqSymm
    (.eqRefl _) (.eqRefl _)
    (bounded_product_one_left he hWi
      (pole_germ_cap_point (entry P i) c d e F w he hF (factor_at P c e F i far hi) hw))

/-- **The cap of the germ at a point.** `|poleSumGerm P W N c d (w)| ≤ N·M·3F/e` for
`|w| ≤ e/(2F)`. -/
theorem pole_sum_germ_cap_point (P W N c d e F M w : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hF : Γ ⊢[PRAAx] le one F) (hN : Γ ⊢[PRAAx] le N (length P))
    (hW : Γ ⊢[PRAAx] weightsBounded W N M) (far : Γ ⊢[PRAAx] factorsApart P c e F)
    (hw : Γ ⊢[PRAAx] bounded w e (two*F)) :
    Γ ⊢[PRAAx] bounded (evaluate (poleSumGerm P W N c d) w) (N*(M*(num 3*F))) e := by
  refine bound_congr (table_sum_evaluation weightedRowF row_lengths (sumData P W c d) N w).eqSymm
    (.eqRefl _) (.eqRefl _)
    (sum_bound (valueBody weightedRowF) N (pairT (sumData P W c d) w) (M*(num 3*F)) e he ?_)
  unfold termsBounded
  ipra_enter [hi] with [he, hF, hN, hW, far, hw]
  exact row_value_bound _ _ _ _ _ _ _ _ (var 0) he hF far (weight_bound_at _ _ _ (var 0) hW hi)
    (le_trans hi hN) hw

/-- **The cap of the germ**: at most `N·M·3F/e` on the disk `|w| ≤ e/(2F)`. -/
theorem pole_sum_germ_cap (P W N c d e F M : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hF : Γ ⊢[PRAAx] le one F) (hN : Γ ⊢[PRAAx] le N (length P))
    (hW : Γ ⊢[PRAAx] weightsBounded W N M) (far : Γ ⊢[PRAAx] factorsApart P c e F) :
    Γ ⊢[PRAAx] diskCap (poleSumGerm P W N c d) e (two*F) (N*(M*(num 3*F))) e := by
  unfold diskCap
  ipra_enter [hw] with [he, hF, hN, hW, far]
  exact pole_sum_germ_cap_point _ _ _ _ _ _ _ _ (var 0) he hF hN hW far hw

#print axioms pole_sum_germ_length
#print axioms pole_sum_germ_canonical
#print axioms pole_sum_germ_error
#print axioms pole_sum_germ_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PoleSumGerm
