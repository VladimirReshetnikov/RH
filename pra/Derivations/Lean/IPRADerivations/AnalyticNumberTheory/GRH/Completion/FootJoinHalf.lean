import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FootJoinTruncation

/-!
# The half of the inner disk: lowering the degree with a cap on the inner disk only, and a turn `|v| ≤ 1/2`

## Why a smaller disk

The real continuation concludes an agreement of the window polynomial `F_d` with the model `Q_d` on
the inner disk `|ζ| ≤ 1/8` and nothing on a larger disk; in particular it gives no cap of `F_d` on
`|ζ| ≤ 2` (the hypothesis of `FootJoinTruncation.buffer_degree_down`). What it does give is a cap
of `F_d` on the inner disk (`|F_d| ≤ |Q_d| + 2^-p` there). A cap on `|ζ| ≤ 1/8` bounds the
coefficient of the order `j` by `A·8^j`, so the truncation to the degree `K` is controlled on the
half `|ζ| ≤ 1/16` of the inner disk, with the factor `2^-(K+1)`. A chart read in a direction `v`
with `|v| ≤ 1/2` is read only there: `(u/8)·v = (u·2v)/16`.

## Notation

* `halfAgreement F C p`: `|F(u/16) − C(u/16)| ≤ 2^-p` for every `u` with `|u| ≤ 1`;
* `innerCap P A B`: `|P(u/8)| ≤ A/B` for every `u` with `|u| ≤ 1`.

## Results (arbitrary terms, arbitrary context)

* `half_of_inner`, `half_symm`, `half_congr`, `half_bridge`: the agreement on the inner disk gives
  the one on its half; symmetry, congruence, and the three-step triangle inequality
  (`p+2`, `p+1`, `p+2` give `p`);
* `inner_cap_of_disk`: a cap on `|ζ| ≤ 1/8` in the form `FinitePolePilotChain.diskCap` is an
  `innerCap`; `cap_of_inner`: **`innerAgreement F C p` and `innerCap C A 1` give
  `innerCap F (1 + A) 1`**;
* `truncated_dilated`: for `d ≤ D`, `truncatedTable (dilated P D t) D d ≐
  dilated (truncatedTable P D d) d t` (truncation commutes with dilation, as coefficient lists);
* `half_truncation`: **`innerCap P A B`, `d ≤ D` and `(D ∸ d)·A·2^e ≤ B·2^(d+1)` give
  `halfAgreement P (truncatedTable P D d) e`** (`AnchorGermTruncation.truncation_close_unit` for
  the table dilated by `1/16`);
* `buffer_half_down`: **for `K ≤ d`, `innerCap (buffer w a d N x) A B` and the guard
  `(d ∸ K)·A·2^e ≤ B·2^(K+1)` give `halfAgreement (buffer w a K N x) (buffer w a d N x) e`**;
* `turned_half_close`: **the turning lemma for `|v| ≤ 1/2`**: `halfAgreement F C (p+1)`,
  `turnedChart F' F v` and `turnedClose C' C v (p+1)` give `innerAgreement F' C' p`.

Not proved here (named hypotheses): the caps, `d ≤ D`, `1 ≤ B`, the guards, `|v| ≤ 1/2`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FootJoinHalf

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open LeanProofs.IPRA.Foundations.SequenceEquality (agree sequence_equal)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_bounded subst_radiusPoint)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same
  distance_radius_mono distance_radius_mono_den norm_from_distance_same)
open GaussianRationalHorner (evaluate qmul subst_qmul)
open GaussianRationalMetric (bounded distanceBounded subst_bounded)
open GaussianRationalPolynomialDilation (dilated subst_dilated dilated_length dilated_canonical
  dilation_evaluation)
open GaussianRationalReciprocal (bound_congr bounded_product power powerF)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalTranslation (evaluate_congr)
open PrimeRemainderLaplaceCoefficientBuffer (buffer buffer_length)
open FinitePolePilotChain (diskCap subst_diskCap disk_cap_at)
open FinitePolePilotDisk (innerAgreement subst_innerAgreement inner_at)
open AnchorGermTruncation (truncatedTable subst_truncatedTable truncated_length close_at
  truncation_close_unit three_step)
open VerticalAgreementTurn (turnedChart subst_turnedChart turned_at turnedClose subst_turnedClose
  turned_close_at unit_product)
open FootJoinAgreement (unit_succ)
open FootJoinTruncation (truncated_buffer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Points -/

/-- `w/16 ≐ ((1/2)·w)/8`. -/
theorem half_point (w : PTm n) :
    Γ ⊢[PRAAx] qmul (radiusPoint one (num 16)) w ≐
      qmul (radiusPoint one (num 8)) (qmul (radiusPoint one two) w) := by
  ipra_gauss_eq using [radiusPoint, radiusNumerator]

/-- `(u/8)·v ≐ (u·(2·v))/16`. -/
theorem turned_half_point (u v : PTm n) :
    Γ ⊢[PRAAx] qmul (qmul (radiusPoint one (num 8)) u) v ≐
      qmul (radiusPoint one (num 16)) (qmul u (qmul (radiusPoint two one) v)) := by
  ipra_gauss_eq using [radiusPoint, radiusNumerator]

/-- `|(1/2)·w| ≤ 1` for `|w| ≤ 2`. -/
theorem halved_unit (w : PTm n) (hw : Γ ⊢[PRAAx] bounded w two one) :
    Γ ⊢[PRAAx] bounded (qmul (radiusPoint one two) w) one one :=
  bounded_radius_mono _ (one*two) (two*one) one one (by ipra_pos) (le_refl one) (by ipra_le!)
    (bounded_product _ w one two two one Common.one_le_two (le_refl one)
      (radius_bounded one two Common.one_le_two) hw)

/-- `|2·v| ≤ 1` for `|v| ≤ 1/2`. -/
theorem doubled_unit (v : PTm n) (hv : Γ ⊢[PRAAx] bounded v one two) :
    Γ ⊢[PRAAx] bounded (qmul (radiusPoint two one) v) one one :=
  bounded_radius_mono _ (two*one) (one*two) one one (by ipra_pos) (le_refl one) (by ipra_le!)
    (bounded_product _ v two one one two (le_refl one) Common.one_le_two
      (radius_bounded two one (le_refl one)) hv)

/-! ### The agreement on the half of the inner disk -/

/-- `|F(u/16) − C(u/16)| ≤ 2^-p` for every `u` with `|u| ≤ 1`. -/
def halfAgreement (F C p : PTm n) : Fm PTm n := .all
  (bounded (var 0) one one ⟶
    distanceBounded (evaluate (Syn.shift F) (qmul (radiusPoint one (num 16)) (var 0)))
      (evaluate (Syn.shift C) (qmul (radiusPoint one (num 16)) (var 0))) one (unit (Syn.shift p)))
ipra_subst halfAgreement [Syn.shift_subst, Syn.subst_shift]

theorem half_at (F C p u : PTm n) (h : Γ ⊢[PRAAx] halfAgreement F C p)
    (hu : Γ ⊢[PRAAx] bounded u one one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate F (qmul (radiusPoint one (num 16)) u))
      (evaluate C (qmul (radiusPoint one (num 16)) u)) one (unit p) := by
  ipra_elim h at u with [hu] using [halfAgreement]

/-- The agreement on the inner disk gives the agreement on its half. -/
theorem half_of_inner (F C p : PTm n) (h : Γ ⊢[PRAAx] innerAgreement F C p) :
    Γ ⊢[PRAAx] halfAgreement F C p := by
  unfold halfAgreement
  ipra_enter [hu] with [h] using [subst_bounded, subst_innerAgreement, subst_radiusPoint, subst_unit]
  exact distance_congr (evaluate_congr (.eqRefl _) (half_point (var 0)).eqSymm)
    (evaluate_congr (.eqRefl _) (half_point (var 0)).eqSymm) (.eqRefl _) (.eqRefl _)
    (inner_at _ _ _ _ h
      (halved_unit (var 0) (bounded_radius_mono _ one one two one (le_refl one) (le_refl one)
        (by ipra_le!) hu)))

theorem half_symm (F C p : PTm n) (h : Γ ⊢[PRAAx] halfAgreement F C p) :
    Γ ⊢[PRAAx] halfAgreement C F p := by
  unfold halfAgreement
  ipra_enter [hu] with [h] using [subst_bounded, subst_halfAgreement, subst_radiusPoint, subst_unit]
  exact distance_symmetric _ _ _ _ (unit_positive _) (half_at _ _ _ (var 0) h hu)

/-- The two charts may be replaced by equal coefficient lists. -/
theorem half_congr (F C p F' C' : PTm n) (hF : Γ ⊢[PRAAx] F ≐ F') (hC : Γ ⊢[PRAAx] C ≐ C')
    (h : Γ ⊢[PRAAx] halfAgreement F C p) : Γ ⊢[PRAAx] halfAgreement F' C' p := by
  unfold halfAgreement
  ipra_enter [hu] with [hF, hC, h] using [subst_bounded, subst_halfAgreement, subst_radiusPoint,
    subst_unit]
  exact distance_congr (evaluate_congr hF (.eqRefl _)) (evaluate_congr hC (.eqRefl _)) (.eqRefl _)
    (.eqRefl _) (half_at _ _ _ (var 0) h hu)

/-- **A change of both charts on the half of the inner disk**: `p+2`, `p+1`, `p+2` give `p`. -/
theorem half_bridge (F' F C C' p : PTm n)
    (hF : Γ ⊢[PRAAx] halfAgreement F' F (succ (succ p)))
    (h : Γ ⊢[PRAAx] halfAgreement F C (succ p))
    (hC : Γ ⊢[PRAAx] halfAgreement C C' (succ (succ p))) :
    Γ ⊢[PRAAx] halfAgreement F' C' p := by
  unfold halfAgreement
  ipra_enter [hu] with [hF, h, hC] using [subst_bounded, subst_halfAgreement, subst_radiusPoint,
    subst_unit]
  exact three_step _ _ _ _ _ (half_at _ _ _ (var 0) hF hu) (half_at _ _ _ (var 0) h hu)
    (half_at _ _ _ (var 0) hC hu)

/-! ### Caps on the inner disk -/

/-- `|P(u/8)| ≤ A/B` for every `u` with `|u| ≤ 1`. -/
def innerCap (P A B : PTm n) : Fm PTm n := .all
  (bounded (var 0) one one ⟶
    bounded (evaluate (Syn.shift P) (qmul (radiusPoint one (num 8)) (var 0))) (Syn.shift A)
      (Syn.shift B))
ipra_subst innerCap [Syn.shift_subst, Syn.subst_shift]

theorem inner_cap_at (P A B u : PTm n) (h : Γ ⊢[PRAAx] innerCap P A B)
    (hu : Γ ⊢[PRAAx] bounded u one one) :
    Γ ⊢[PRAAx] bounded (evaluate P (qmul (radiusPoint one (num 8)) u)) A B := by
  ipra_elim h at u with [hu] using [innerCap]

/-- A cap on the disk `|ζ| ≤ 1/8` is a cap on the inner disk. -/
theorem inner_cap_of_disk (P A B : PTm n) (h : Γ ⊢[PRAAx] diskCap P one (num 8) A B) :
    Γ ⊢[PRAAx] innerCap P A B := by
  unfold innerCap
  ipra_enter [hu] with [h] using [subst_bounded, subst_diskCap, subst_radiusPoint]
  exact disk_cap_at _ _ _ _ _ _ h
    (bound_congr (.eqRefl _) (one_mul one) (Common.mul_one_right (num 8))
      (bounded_product _ (var 0) one (num 8) one one (by ipra_pos) (le_refl one)
        (radius_bounded one (num 8) (by ipra_pos)) hu))

/-- **A chart that agrees on the inner disk with a capped chart is capped there.** -/
theorem cap_of_inner (F C p A : PTm n) (h : Γ ⊢[PRAAx] innerAgreement F C p)
    (cap : Γ ⊢[PRAAx] innerCap C A one) : Γ ⊢[PRAAx] innerCap F (one+A) one := by
  unfold innerCap
  ipra_enter [hu] with [h, cap] using [subst_bounded, subst_innerAgreement, subst_innerCap,
    subst_radiusPoint]
  exact norm_from_distance_same (le_refl one)
    (distance_radius_mono_den (le_refl one) (unit_positive _) (inner_at _ _ _ (var 0) h hu))
    (inner_cap_at _ _ _ (var 0) cap hu)

/-! ### Truncation commutes with dilation -/

/-- **The truncation of a dilated table is the dilated truncation**, as coefficient lists. -/
theorem truncated_dilated (P D d t : PTm n) (hd : Γ ⊢[PRAAx] le d D) :
    Γ ⊢[PRAAx] truncatedTable (dilated P D t) D d ≐ dilated (truncatedTable P D d) d t := by
  show Γ ⊢[PRAAx] sequence GaussianPolynomialLowPrefix.body (succ d)
      (GaussianPolynomialLowPrefix.data (dilated P D t) D d) ≐
    sequence GaussianRationalPolynomialDilation.body (succ d)
      (GaussianRationalPolynomialDilation.data (truncatedTable P D d) d t)
  refine sequence_equal _ _ _ _ _ ?_
  unfold agree
  ipra_enter [hi] with [hd] using [GaussianPolynomialLowPrefix.subst_data,
    GaussianRationalPolynomialDilation.subst_data, subst_dilated, subst_truncatedTable]
  have hi' := Order.le_of_lt_succ hi
  have hj := le_trans (Common.monus_le_self _ (var 0)) hd
  refine (GaussianPolynomialLowPrefix.body_at _ _ _ (var 0)).eqTrans
    ((GaussianRationalPolynomialDilation.dilated_lookup _ _ _ _ (Common.monus_le_self _ _)).eqTrans
      (.eqTrans ?_ (GaussianRationalPolynomialDilation.body_at _ _ _ (var 0)).eqSymm))
  exact qmul_congr (GaussianPolynomialLowPrefix.polynomial_lookup _ _ _ (var 0) hi').eqSymm
    (congrAp2 powerF (GaussianRationalMonicReconstruction.complement _ _ hj) (.eqRefl _))

/-! ### The truncation tail on the half of the inner disk -/

/-- The table dilated by `1/16` is capped on `|w| ≤ 2` if the table is capped on the inner disk. -/
theorem dilated_wide (P D A B : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ D)
    (cap : Γ ⊢[PRAAx] innerCap P A B) :
    Γ ⊢[PRAAx] diskCap (dilated P D (radiusPoint one (num 16))) two one A B := by
  unfold diskCap
  ipra_enter [hw] with [hP, cap] using [subst_bounded, subst_length, subst_innerCap, subst_dilated,
    subst_radiusPoint]
  exact bound_congr
    ((dilation_evaluation _ _ _ (var 0) hP).eqTrans
      (evaluate_congr (.eqRefl _) (half_point (var 0)))).eqSymm (.eqRefl _) (.eqRefl _)
    (inner_cap_at _ _ _ _ cap (halved_unit (var 0) hw))

theorem half_truncation_point (P D d A B e u : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ D)
    (hd : Γ ⊢[PRAAx] le d D) (hB : Γ ⊢[PRAAx] le one B)
    (cap : Γ ⊢[PRAAx] innerCap P A B)
    (guard : Γ ⊢[PRAAx] le (monus D d*A*unit e) (B*unit (succ d)))
    (hu : Γ ⊢[PRAAx] bounded u one one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate P (qmul (radiusPoint one (num 16)) u))
      (evaluate (truncatedTable P D d) (qmul (radiusPoint one (num 16)) u)) one (unit e) :=
  let t : PTm n := radiusPoint one (num 16)
  distance_congr (dilation_evaluation P D t u hP)
    ((evaluate_congr (truncated_dilated P D d t hd) (.eqRefl u)).eqTrans
      (dilation_evaluation (truncatedTable P D d) d t u (truncated_length P D d)))
    (.eqRefl _) (.eqRefl _)
    (close_at _ _ _ _ u
      (truncation_close_unit (dilated P D t) D d A B two e (dilated_length P D t)
        (dilated_canonical P D t) hd hB (by ipra_le!) (dilated_wide P D A B hP cap) guard) hu)

/-- **The truncation tail on the half of the inner disk from a cap on the inner disk.** -/
theorem half_truncation (P D d A B e : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ D)
    (hd : Γ ⊢[PRAAx] le d D) (hB : Γ ⊢[PRAAx] le one B)
    (cap : Γ ⊢[PRAAx] innerCap P A B)
    (guard : Γ ⊢[PRAAx] le (monus D d*A*unit e) (B*unit (succ d))) :
    Γ ⊢[PRAAx] halfAgreement P (truncatedTable P D d) e := by
  unfold halfAgreement
  ipra_enter [hu] with [hP, hd, hB, cap, guard] using [subst_bounded, subst_length, subst_innerCap,
    subst_truncatedTable, subst_radiusPoint, subst_unit]
  exact half_truncation_point _ _ _ _ _ _ (var 0) hP hd hB cap guard hu

/-- **Lowering the degree of a quadrature polynomial from `d` to `K ≤ d`, with a cap of the
polynomial of the degree `d` on the inner disk only**: the two polynomials agree within `2^-e` on
the half of the inner disk if `(d ∸ K)·A·2^e ≤ B·2^(K+1)`. -/
theorem buffer_half_down (w a : PTm 2) (d K N x A B e : PTm n)
    (hK : Γ ⊢[PRAAx] le K d) (hB : Γ ⊢[PRAAx] le one B)
    (cap : Γ ⊢[PRAAx] innerCap (buffer w a d N x) A B)
    (guard : Γ ⊢[PRAAx] le (monus d K*A*unit e) (B*unit (succ K))) :
    Γ ⊢[PRAAx] halfAgreement (buffer w a K N x) (buffer w a d N x) e :=
  half_symm _ _ _
    (half_congr _ _ _ _ _ (.eqRefl _) (truncated_buffer w a d K N x hK)
      (half_truncation _ d K A B e (buffer_length w a d N x) hK hB cap guard))

/-! ### The turn `|v| ≤ 1/2` -/

theorem turned_half_point_close (F C F' C' v p u : PTm n)
    (hv : Γ ⊢[PRAAx] bounded v one two)
    (hF : Γ ⊢[PRAAx] turnedChart F' F v) (hC : Γ ⊢[PRAAx] turnedClose C' C v (succ p))
    (h : Γ ⊢[PRAAx] halfAgreement F C (succ p)) (hu : Γ ⊢[PRAAx] bounded u one one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate F' (qmul (radiusPoint one (num 8)) u))
      (evaluate C' (qmul (radiusPoint one (num 8)) u)) one (unit p) :=
  let hk := unit_positive (Γ := Γ) (succ p)
  distance_radius_mono _ _ (one+one) (unit (succ p)) one (unit p) hk (unit_positive p)
    (le_congr (by ipra_ring : Γ ⊢[PRAAx] two*unit p ≐ (one+one)*unit p)
      ((one_mul _).eqTrans (unit_succ p)).eqSymm (le_refl (two*unit p)))
    (distance_triangle_same _ _ _ one one (unit (succ p)) hk
      (distance_congr
        ((turned_at F' F v _ hF).eqTrans (evaluate_congr (.eqRefl _) (turned_half_point u v))).eqSymm
        (evaluate_congr (.eqRefl _) (turned_half_point u v)).eqSymm
        (.eqRefl _) (.eqRefl _)
        (half_at F C (succ p) (qmul u (qmul (radiusPoint two one) v)) h
          (unit_product u _ hu (doubled_unit v hv))))
      (distance_symmetric _ _ _ _ hk (turned_close_at C' C v (succ p) u hC hu)))

/-- **The turning lemma for a direction `|v| ≤ 1/2`**: an agreement `2^-(p+1)` on the half of the
inner disk gives the agreement `2^-p` on the inner disk of the charts read in the direction `v`
(the second one approximately, `turnedClose` at `p+1`). -/
theorem turned_half_close (F C F' C' v p : PTm n)
    (hv : Γ ⊢[PRAAx] bounded v one two)
    (hF : Γ ⊢[PRAAx] turnedChart F' F v) (hC : Γ ⊢[PRAAx] turnedClose C' C v (succ p))
    (h : Γ ⊢[PRAAx] halfAgreement F C (succ p)) : Γ ⊢[PRAAx] innerAgreement F' C' p := by
  unfold innerAgreement
  ipra_enter [hu] with [hv, hF, hC, h] using [subst_bounded, subst_turnedChart, subst_turnedClose,
    subst_halfAgreement, subst_radiusPoint, subst_unit]
  exact turned_half_point_close _ _ _ _ _ _ (var 0) hv hF hC h hu

#print axioms half_of_inner
#print axioms half_bridge
#print axioms cap_of_inner
#print axioms truncated_dilated
#print axioms half_truncation
#print axioms buffer_half_down
#print axioms turned_half_close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FootJoinHalf
