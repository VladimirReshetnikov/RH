import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourCountSum

/-!
# The rectangle count identity for a list of rational roots

The rectangle has the real part between `L/S` and `2` and the imaginary part between `−U/S` and
`U/S` in the chart with Taylor anchor `J` (`RetainedRectangleRootSelection.crossingBit`). `R` is a
list of Gaussian rationals. On the mesh refined by `commonMesh F R = F · ∏ rawDen R_i`, the rows
`listF horizontalF`, `listF verticalF` with the datum
`pairT (length R) (meshData J (A·S) (A·U) R)` sample `Σ_i 1/(z − R_i)` with the mesh weights
(`ContourCountRows`).

* `bit_of_strict`: the crossing bit of a strictly interior point is one.
* `interior_root_fold`, `exterior_root_fold`: the existing single-pole folds
  (`RetainedInteriorRootFold.constant_rectangle_against_turn`,
  `RetainedExteriorRootFold.exterior_box_tolerance`) for the `k`-th entry of the list, residue `1`,
  on the common mesh: the rectangle sum is within `5/T` of the full turn, respectively within
  `1/T` of zero.
* `root_fold`: both cases as one statement: within `5/T` of `crossingBit · fullTurn`.
* `rectangle_root_count`: the rectangle sum of `Σ_{i<length R} 1/(z − R_i)` is within
  `5 · length R / T` of `crossingCount J S L U R · fullTurn`, where
  `fullTurn = ap2 fullTurnName t z` is the sample of `2πi` at precision `t`.

Hypotheses of `rectangle_root_count` (all explicit arguments; none is proved here):

* `1 ≤ S`, `L ≤ 2S`, `U ≤ S · Rheight`, `1 ≤ F`, `1 ≤ T`;
* `offSides J S L U R`: every entry of `R` is outside the closed rectangle (crossing bit zero) or
  strictly inside it (`strictInterior`); that is, no entry lies on a side line;
* `capped J S U R H Q`: `H` bounds `cap J S U R_i` and `Q` bounds `S · rawDen R_i` for every entry;
* the costs of the single-pole folds at residue bound `1`:
  `minDegree H Q (perimeterBound Rheight) 1 T ≤ N`, `minMesh N (perimeterBound Rheight) 1 T ≤ F`,
  `36 · T ≤ F`, `30 · T ≤ 2 ^ t`.

The error `5 · length R / T` charges `5/T` to every entry, also to the exterior ones (whose fold
costs `1/T`). The module does not prove that a given list satisfies `offSides` or `capped`, and it
does not relate the rows to a logarithmic derivative.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourCountRoots

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (qzero qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (qone qone_bounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalL1 (rawDen)
open GaussianRationalNaturalScale (natScale natScale_zero natScale_congr natScale_as_product natural_point_one)
open GaussianCoefficientNameBounds (unit subst_unit)
open RetainedRectangleSubdivision (rectangle rectangle_congr)
open RetainedHorizontalContourGeometry (rowCount subst_rowCount)
open RetainedInteriorWeightedPole (horizontalF verticalF data)
open RetainedInteriorRootSquare (strictInterior realPositive realNegative imagPositive imagNegative)
open RetainedInteriorRootFold (constant_rectangle_against_turn)
open RetainedExteriorRootFold (exterior_box_tolerance factor_ge)
open RetainedInteriorCommonMesh (commonDenominator localFactor local_factor_correct)
open RetainedRectangleRootSelection (crossingBit crossingCount crossing_bit_iff)
open RetainedPoleStripGeometry (cap)
open RetainedRotatedPoleTolerance (minDegree minMesh)
open RetainedExteriorPoleTolerance (perimeterBound)
open RetainedPerronTwoPoleWinding (poleRectangle rectangle_mesh_congr)
open CharacterMachinFullTurnName (fullTurnName)
open ContourCountRows (listF meshData poleData subst_meshData pole_data_at)
open ContourCountSum (poleFolds rectangle_list_count)
open scoped Fm

open private countBody countData count_body_at from
  IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedRectangleRootSelection

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst minDegree [RetainedHalfPlanePoleDisk.contractionNumerator,
  RetainedHalfPlanePoleDisk.scaleDenominator]
ipra_subst minMesh
ipra_subst perimeterBound

theorem subst_commonDenominator {m : ℕ} (σ : Fin n → PTm m) (R : PTm n) :
    Syn.subst σ (commonDenominator R) = commonDenominator (Syn.subst σ R) := by
  simp only [commonDenominator, subst_ap2, subst_length]

/-- The common refinement of the mesh: `F` times the product of the raw denominators of `R`. -/
abbrev commonMesh (F R : PTm n) : PTm n := F*commonDenominator R

/-- The crossing bit of a strictly interior point is one. -/
theorem bit_of_strict (J S L U r : PTm n) (hi : Γ ⊢[PRAAx] strictInterior J S L U r) :
    Γ ⊢[PRAAx] crossingBit J S L U r ≐ one :=
  (crossing_bit_iff J S L U r).andE₂.impE
    (.andI (le_of_lt hi.andE₁) (.andI (le_of_lt hi.andE₂.andE₁)
      (.andI (le_of_lt hi.andE₂.andE₂.andE₁) (le_of_lt hi.andE₂.andE₂.andE₂))))

private theorem grid (F R k x : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (live : Γ ⊢[PRAAx] lt k (length R)) :
    Γ ⊢[PRAAx] localFactor F R k*(x*rawDen (entry R k)) ≐ commonMesh F R*x :=
  (by ipra_ring : Γ ⊢[PRAAx] localFactor F R k*(x*rawDen (entry R k)) ≐
      (localFactor F R k*rawDen (entry R k))*x).eqTrans
    (congrMul (local_factor_correct F R k hF live).andE₂.eqSymm (.eqRefl x))

/-- A strictly interior entry of the list, with residue `1`, on the common mesh: the rectangle sum
is within `5/T` of the full turn. -/
theorem interior_root_fold (J S L U Rheight R F H Q N t z T k : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le U (S*Rheight))
    (hF : Γ ⊢[PRAAx] le one F) (hT : Γ ⊢[PRAAx] le one T)
    (live : Γ ⊢[PRAAx] lt k (length R))
    (hi : Γ ⊢[PRAAx] strictInterior J S L U (entry R k))
    (hH : Γ ⊢[PRAAx] le (cap J S U (entry R k)) H)
    (hQ : Γ ⊢[PRAAx] le (S*rawDen (entry R k)) Q)
    (hN : Γ ⊢[PRAAx] le (minDegree H Q (perimeterBound Rheight) one T) N)
    (hM : Γ ⊢[PRAAx] le (minMesh N (perimeterBound Rheight) one T) F)
    (hm : Γ ⊢[PRAAx] le (num 36*T) F) (hp : Γ ⊢[PRAAx] le (num 30*T) (unit t)) :
    Γ ⊢[PRAAx] distanceBounded
      (poleRectangle J (commonMesh F R*S) (commonMesh F R*L) (commonMesh F R*U) (entry R k) qone)
      (qmul qone (ap2 fullTurnName t z)) (num 5) T := by
  have grow := factor_ge F R k live
  exact distance_congr (rectangle_mesh_congr J _ qone (grid F R k S hF live)
    (grid F R k L hF live) (grid F R k U hF live)) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (constant_rectangle_against_turn J S L U Rheight (entry R k) qone (localFactor F R k) H Q N one one t z T
      hS (local_factor_correct F R k hF live).andE₁ hU hi hH hQ (le_refl one) qone_bounded hT hN
      (le_trans hM grow) (le_trans (le_congr (by ipra_ring) (.eqRefl _) hm) grow)
      (le_congr (by ipra_ring) (.eqRefl _) hp))

/-- An entry of the list outside the closed rectangle, with residue `1`, on the common mesh: the
rectangle sum is within `1/T` of zero. -/
theorem exterior_root_fold (J S L U Rheight R F H Q N T k : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S)) (hU : Γ ⊢[PRAAx] le U (S*Rheight))
    (hF : Γ ⊢[PRAAx] le one F) (hT : Γ ⊢[PRAAx] le one T)
    (live : Γ ⊢[PRAAx] lt k (length R))
    (miss : Γ ⊢[PRAAx] crossingBit J S L U (entry R k) ≐ zero)
    (hH : Γ ⊢[PRAAx] le (cap J S U (entry R k)) H)
    (hQ : Γ ⊢[PRAAx] le (S*rawDen (entry R k)) Q)
    (hN : Γ ⊢[PRAAx] le (minDegree H Q (perimeterBound Rheight) one T) N)
    (hM : Γ ⊢[PRAAx] le (minMesh N (perimeterBound Rheight) one T) F) :
    Γ ⊢[PRAAx] distanceBounded
      (poleRectangle J (commonMesh F R*S) (commonMesh F R*L) (commonMesh F R*U) (entry R k) qone)
      qzero one T :=
  distance_congr (rectangle_mesh_congr J _ qone (grid F R k S hF live) (grid F R k L hF live)
    (grid F R k U hF live)) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (exterior_box_tolerance H Q N J S L U Rheight (entry R k) (localFactor F R k) qone one one T
      hS (local_factor_correct F R k hF live).andE₁ hL hU hH hQ (le_refl one) qone_bounded hT hN
      (le_trans hM (factor_ge F R k live)) miss)

/-- An entry of the list that is not on a side line: its rectangle sum on the common mesh is within
`5/T` of its crossing bit times the full turn. -/
theorem root_fold (J S L U Rheight R F H Q N t z T k : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S)) (hU : Γ ⊢[PRAAx] le U (S*Rheight))
    (hF : Γ ⊢[PRAAx] le one F) (hT : Γ ⊢[PRAAx] le one T)
    (live : Γ ⊢[PRAAx] lt k (length R))
    (avoid : Γ ⊢[PRAAx] (crossingBit J S L U (entry R k) ≐ zero) ⋎ strictInterior J S L U (entry R k))
    (hH : Γ ⊢[PRAAx] le (cap J S U (entry R k)) H)
    (hQ : Γ ⊢[PRAAx] le (S*rawDen (entry R k)) Q)
    (hN : Γ ⊢[PRAAx] le (minDegree H Q (perimeterBound Rheight) one T) N)
    (hM : Γ ⊢[PRAAx] le (minMesh N (perimeterBound Rheight) one T) F)
    (hm : Γ ⊢[PRAAx] le (num 36*T) F) (hp : Γ ⊢[PRAAx] le (num 30*T) (unit t)) :
    Γ ⊢[PRAAx] distanceBounded
      (rectangle horizontalF verticalF (commonMesh F R*L) zero
        (poleData (meshData J (commonMesh F R*S) (commonMesh F R*U) R) k)
        (rowCount (commonMesh F R*S) (commonMesh F R*L)) (two*(commonMesh F R*U)))
      (natScale (crossingBit J S L U (entry R k)) (ap2 fullTurnName t z)) (num 5) T := by
  let A := commonMesh F R
  let turn := ap2 fullTurnName t z
  have dat := rectangle_congr (Γ := Γ) horizontalF verticalF (.eqRefl (A*L)) (.eqRefl zero)
    (pole_data_at J (A*S) (A*U) R k) (.eqRefl (rowCount (A*S) (A*L))) (.eqRefl (two*(A*U)))
  refine .orE avoid ?_ ?_
  · exact distance_radius_mono_same hT.wk (le_of_eq_add (d := num 4) (by ipra_ring))
      (distance_congr dat.wk.eqSymm ((natScale_congr
        (Prf.hyp0 (φ := crossingBit J S L U (entry R k) ≐ zero)) (.eqRefl turn)).eqTrans
        (natScale_zero turn)).eqSymm (.eqRefl _) (.eqRefl _)
        (exterior_root_fold J S L U Rheight R F H Q N T k hS.wk hL.wk hU.wk hF.wk hT.wk live.wk
          Prf.hyp0 hH.wk hQ.wk hN.wk hM.wk))
  · exact distance_congr dat.wk.eqSymm ((natScale_congr (bit_of_strict J S L U (entry R k) Prf.hyp0)
        (.eqRefl turn)).eqTrans ((natScale_as_product one turn).eqTrans
          (qmul_congr natural_point_one (.eqRefl turn)))).eqSymm (.eqRefl _) (.eqRefl _)
      (interior_root_fold J S L U Rheight R F H Q N t z T k hS.wk hU.wk hF.wk hT.wk live.wk
        Prf.hyp0 hH.wk hQ.wk hN.wk hM.wk hm.wk hp.wk)

/-- No entry of `R` lies on a side line of the rectangle: every entry is outside the closed
rectangle or strictly inside it. -/
def offSides (J S L U R : PTm n) : Fm PTm n :=
  .all (lt (var 0) (length (Syn.shift R)) ⟶
    ((crossingBit (Syn.shift J) (Syn.shift S) (Syn.shift L) (Syn.shift U) (entry (Syn.shift R) (var 0)) ≐ zero) ⋎
      strictInterior (Syn.shift J) (Syn.shift S) (Syn.shift L) (Syn.shift U) (entry (Syn.shift R) (var 0))))

/-- `H` bounds the height cap and `Q` the scaled denominator of every entry of `R`. -/
def capped (J S U R H Q : PTm n) : Fm PTm n :=
  .all (lt (var 0) (length (Syn.shift R)) ⟶
    (le (cap (Syn.shift J) (Syn.shift S) (Syn.shift U) (entry (Syn.shift R) (var 0))) (Syn.shift H) ⋏
      le (Syn.shift S*rawDen (entry (Syn.shift R) (var 0))) (Syn.shift Q)))

/-- The rectangle sum of `Σ_i 1/(z − R_i)` on the common mesh is within `5 · length R / T` of the
number of entries inside the rectangle times the full turn, if no entry lies on a side line. -/
theorem rectangle_root_count (J S L U Rheight R F H Q N t z T : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S)) (hU : Γ ⊢[PRAAx] le U (S*Rheight))
    (hF : Γ ⊢[PRAAx] le one F) (hT : Γ ⊢[PRAAx] le one T)
    (off : Γ ⊢[PRAAx] offSides J S L U R) (caps : Γ ⊢[PRAAx] capped J S U R H Q)
    (hN : Γ ⊢[PRAAx] le (minDegree H Q (perimeterBound Rheight) one T) N)
    (hM : Γ ⊢[PRAAx] le (minMesh N (perimeterBound Rheight) one T) F)
    (hm : Γ ⊢[PRAAx] le (num 36*T) F) (hp : Γ ⊢[PRAAx] le (num 30*T) (unit t)) :
    Γ ⊢[PRAAx] distanceBounded
      (rectangle (listF horizontalF) (listF verticalF) (commonMesh F R*L) zero
        (pairT (length R) (meshData J (commonMesh F R*S) (commonMesh F R*U) R))
        (rowCount (commonMesh F R*S) (commonMesh F R*L)) (two*(commonMesh F R*U)))
      (natScale (crossingCount J S L U R) (ap2 fullTurnName t z)) (num 5*length R) T := by
  refine rectangle_list_count horizontalF verticalF countBody _ _ _ _ _ _ _ _ _ _ hT ?_
  unfold poleFolds
  rw [show Syn.shift (length R) = length (Syn.shift R) by simp only [Syn.shift, subst_length]]
  ipra_enter [live] with [hS, hL, hU, hF, hT, hN, hM, hm, hp] using
    [subst_minDegree, subst_minMesh, subst_perimeterBound, subst_unit, PTm.subst_mul,
      LeanProofs.IPRA.PTm.subst_num, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  have capsAt := Prf.impE caps.allOpen.wk live
  simpa only [Syn.shift, commonMesh, PTm.subst_mul, subst_meshData, subst_rowCount,
    subst_commonDenominator, subst_ap2, LeanProofs.IPRA.PTm.subst_num, countData, subst_pairT,
    one, two, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using
    distance_congr (.eqRefl _)
      (natScale_congr (count_body_at _ _ _ _ _ (var 0)).eqSymm (.eqRefl _))
      (.eqRefl _) (.eqRefl _)
      (root_fold _ _ _ _ _ _ _ _ _ _ _ _ _ (var 0) hS hL hU hF hT live (.impE off.allOpen.wk live)
        capsAt.andE₁ capsAt.andE₂ hN hM hm hp)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourCountRoots
