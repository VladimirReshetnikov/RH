import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourListsAppend
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SideMarksCount

/-!
# A marked rectangle around a given one, on a refined mesh

A rectangle `[L/S, 2] × [−U/S, U/S]` of the family of the count identity
(`RetainedRectangleRootSelection.crossingBit J S L U`) and a list `R` of Gaussian rationals with
`M = length R` entries are given. The side marks of `SideMarksLines` choose a left numerator among
`M + 1` consecutive candidates *from a base upward*. To keep a prescribed point strictly inside,
the selected left side has to be strictly to the left of `L/S` and the selected half-height at
least `U/S`. On the mesh `S` the next candidate to the left is `(L − 1)/S`, which is too coarse (for
the cut rectangle of `RHContourCut` it may cross the critical line). The mesh is therefore refined
by the factor `m = fine R = M + 2`:

  `S' = markS S R = S · m`,
  `L' = markL J S L R = leftSide J S' (L · m − (M + 1)) R ∈ {L m − (M + 1), …, L m − 1}`,
  `U' = markU S U R = heightSide S' (U · m) R ∈ {U m, …, U m + M}`.

So the marked rectangle `[L'/S', 2] × [−U'/S', U'/S']` contains the given one; its left side is to
the left of the given one by `i/(S m)` for some `1 ≤ i ≤ M + 1`, that is, by less than `1/S`; its
half-height exceeds the given one by `j/(S m)` for some `0 ≤ j ≤ M`.

* `interior_scale`, `interior_widen`: `strictInterior` is invariant under a common factor of
  `S`, `L`, `U`, and is kept when `L` decreases and `U` increases.
* `mark_left_lt`, `mark_left_ge`, `mark_height_range`: the ranges of `L'` and `U'` above (`1 ≤ L`).
* `marked_rectangle`: from `1 ≤ S`, `1 ≤ L`, `U ≤ S · Rheight` and a point `r` strictly inside the
  given rectangle: `1 ≤ S'`, `L' ≤ 2 S'`, `U' ≤ S' · (Rheight + 1)`, and `r` is strictly inside the
  marked rectangle.
* `mark_left_right_of_half`: if `S + 2K ≤ 2L` with `1 ≤ K` (the given left side is at least
  `1/2 + K/S`), then `S' < 2 L'`: the marked left side is strictly to the right of `1/2`.
* `cut_half`: the instance `16T · S + 2 S ≤ 2 (8T + 1) S` for the cut rectangle.
* `marked_off_sides`: `offSides J S' L' U' R` from `offRight J R`.
* `capped_of_marked`: caps of any list `R'` at the largest candidate half-height `U m + M` are
  caps of `R'` at `U'`.

Hypotheses: those in the signatures (`1 ≤ S`, `1 ≤ L`, `U ≤ S · Rheight`, the interior point,
`S + 2K ≤ 2L`, `offRight J R`, the caps). Nothing else is assumed. The module does not prove
`offRight` or `capped` for any list.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourListsMarks

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalL1 (rawDen)
open RetainedInteriorRootSquare (strictInterior realPositive realNegative imagPositive imagNegative)
open ContourCountRoots (offSides capped)
open SideMarksLines (leftSide heightSide left_side_range height_side_range)
open SideMarksOffSides (offRight off_sides_of_mark)
open SideMarksCount (capped_of_le)
open RHContourCount (left_le_of_interior)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Scaling and widening a rectangle around an interior point -/

/-- A point strictly inside a rectangle is strictly inside the same rectangle written on a mesh
refined by a positive factor. -/
theorem interior_scale (J S L U r m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] strictInterior J S L U r) :
    Γ ⊢[PRAAx] strictInterior J (S*m) (L*m) (U*m) r := by
  refine .andI ?_ (.andI h.andE₂.andE₁ (.andI ?_ ?_))
  · exact lt_congr (by ipra_ring) (by ipra_ring) (Order.mul_lt_mul_left hm h.andE₁)
  · exact lt_congr (by ipra_ring) (by ipra_ring) (Order.mul_lt_mul_left hm h.andE₂.andE₂.andE₁)
  · exact lt_congr (by ipra_ring) (by ipra_ring) (Order.mul_lt_mul_left hm h.andE₂.andE₂.andE₂)

/-- A point strictly inside a rectangle is strictly inside every rectangle with a smaller left
numerator and a larger height numerator. -/
theorem interior_widen (J S L L' U U' r : PTm n) (hL : Γ ⊢[PRAAx] le L' L)
    (hU : Γ ⊢[PRAAx] le U U') (h : Γ ⊢[PRAAx] strictInterior J S L U r) :
    Γ ⊢[PRAAx] strictInterior J S L' U' r := by
  refine .andI ?_ (.andI h.andE₂.andE₁ (.andI ?_ ?_))
  · exact lt_of_le_of_lt
      (add_le_add_right (S*realNegative r) (mul_le_mul_right (rawDen r) hL)) h.andE₁
  · exact lt_of_lt_of_le h.andE₂.andE₂.andE₁
      (add_le_add_right (S*imagPositive r) (mul_le_mul_right (rawDen r) hU))
  · exact lt_of_lt_of_le h.andE₂.andE₂.andE₂
      (add_le_add_right (S*imagNegative r) (mul_le_mul_right (rawDen r) hU))

/-! ### The marked rectangle -/

/-- The refinement factor of the mesh: the number of entries of the list plus two. -/
def fine (R : PTm n) : PTm n := succ (succ (length R))

/-- The mesh denominator of the marked rectangle. -/
def markS (S R : PTm n) : PTm n := S*fine R

/-- The left numerator of the marked rectangle: selected among the `length R + 1` candidates
`L · fine R − (length R + 1), …, L · fine R − 1`. -/
def markL (J S L R : PTm n) : PTm n :=
  leftSide J (S*fine R) (monus (L*fine R) (succ (length R))) R

/-- The height numerator of the marked rectangle: selected among the `length R + 1` candidates
`U · fine R, …, U · fine R + length R`. -/
def markU (S U R : PTm n) : PTm n := heightSide (S*fine R) (U*fine R) R

theorem fine_positive (R : PTm n) : Γ ⊢[PRAAx] le one (fine R) :=
  Common.one_le_succ (succ (length R))

theorem mark_mesh_positive (S R : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] le one (markS S R) :=
  Common.one_le_mul S (fine R) hS (fine_positive R)

/-- The base of the left candidates: `L m = (L m ∸ (M + 1)) + (M + 1)` for `1 ≤ L`. -/
theorem left_base (L R : PTm n) (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] L*fine R ≐ monus (L*fine R) (succ (length R))+succ (length R) := by
  have small : Γ ⊢[PRAAx] le (succ (length R)) (fine R) := le_succ_self (succ (length R))
  have grow : Γ ⊢[PRAAx] le (fine R) (L*fine R) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right (fine R) hL)
  exact (eq_add_of_le (le_trans small grow)).eqTrans (add_comm _ _)

/-- The marked left side is strictly to the left of the given one. -/
theorem mark_left_lt (J S L R : PTm n) (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] lt (markL J S L R) (L*fine R) :=
  lt_congr (.eqRefl _)
    ((add_succ (monus (L*fine R) (succ (length R))) (length R)).eqSymm.eqTrans
      (left_base L R hL).eqSymm)
    (Order.lt_succ_of_le
      (left_side_range J (S*fine R) (monus (L*fine R) (succ (length R))) R).andE₂)

/-- The marked left side is at most `length R + 1` candidate steps to the left of the given one. -/
theorem mark_left_ge (J S L R : PTm n) (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] le (L*fine R) (markL J S L R+succ (length R)) :=
  le_congr (left_base L R hL).eqSymm (.eqRefl _)
    (add_le_add_right (succ (length R))
      (left_side_range J (S*fine R) (monus (L*fine R) (succ (length R))) R).andE₁)

/-- The marked half-height is at least the given one and at most `length R` candidate steps
above it. -/
theorem mark_height_range (S U R : PTm n) :
    Γ ⊢[PRAAx] le (U*fine R) (markU S U R) ⋏ le (markU S U R) (U*fine R+length R) :=
  height_side_range (S*fine R) (U*fine R) R

/-- **The marked rectangle contains the given one and keeps its interior point.** -/
theorem marked_rectangle (J S L U Rheight r R : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hL : Γ ⊢[PRAAx] le one L) (hU : Γ ⊢[PRAAx] le U (S*Rheight))
    (inside : Γ ⊢[PRAAx] strictInterior J S L U r) :
    Γ ⊢[PRAAx] le one (markS S R) ⋏ (le (markL J S L R) (two*markS S R) ⋏
      (le (markU S U R) (markS S R*succ Rheight) ⋏
        strictInterior J (markS S R) (markL J S L R) (markU S U R) r)) := by
  have strict : Γ ⊢[PRAAx] strictInterior J (markS S R) (markL J S L R) (markU S U R) r :=
    interior_widen J (S*fine R) (L*fine R) (markL J S L R) (U*fine R) (markU S U R) r
      (le_of_lt (mark_left_lt J S L R hL)) (mark_height_range S U R).andE₁
      (interior_scale J S L U r (fine R) (fine_positive R) inside)
  have a : Γ ⊢[PRAAx] le (U*fine R) ((S*Rheight)*fine R) := mul_le_mul_right (fine R) hU
  have b₁ : Γ ⊢[PRAAx] le (length R) (fine R) :=
    le_trans (le_succ_self (length R)) (le_succ_self (succ (length R)))
  have b₂ : Γ ⊢[PRAAx] le (fine R) (S*fine R) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right (fine R) hS)
  have sum : Γ ⊢[PRAAx] le (U*fine R+length R) ((S*Rheight)*fine R+S*fine R) :=
    Common.add_le_add a (le_trans b₁ b₂)
  have tall : Γ ⊢[PRAAx] le (markU S U R) (markS S R*succ Rheight) :=
    le_trans (mark_height_range S U R).andE₂
      (le_congr (.eqRefl _)
        (show Γ ⊢[PRAAx] (S*Rheight)*fine R+S*fine R ≐ (S*fine R)*succ Rheight by ipra_ring) sum)
  exact .andI (mark_mesh_positive S R hS)
    (.andI (left_le_of_interior J (markS S R) (markL J S L R) (markU S U R) r strict)
      (.andI tall strict))

/-- **The marked left side stays to the right of `1/2`**, if the given left side is at least
`1/2 + K/S` with `1 ≤ K`. -/
theorem mark_left_right_of_half (J S L K R : PTm n) (hL : Γ ⊢[PRAAx] le one L)
    (hK : Γ ⊢[PRAAx] le one K) (h : Γ ⊢[PRAAx] le (S+two*K) (two*L)) :
    Γ ⊢[PRAAx] lt (markS S R) (two*markL J S L R) := by
  have c : Γ ⊢[PRAAx] le (fine R) (K*fine R) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right (fine R) hK)
  have s₁ : Γ ⊢[PRAAx] le (S*fine R+two*fine R) (S*fine R+two*(K*fine R)) :=
    add_le_add_left (S*fine R) (mul_le_mul_left two c)
  have s₂ : Γ ⊢[PRAAx] le (S*fine R+two*(K*fine R)) (two*(L*fine R)) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (fine R) h)
  have s₃ : Γ ⊢[PRAAx] le (two*(L*fine R)) (two*markL J S L R+two*succ (length R)) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left two (mark_left_ge J S L R hL))
  have e : Γ ⊢[PRAAx] S*fine R+two*fine R ≐ succ (succ (S*fine R))+two*succ (length R) := by
    unfold fine
    ipra_ring
  have s₄ : Γ ⊢[PRAAx] le (succ (succ (S*fine R))+two*succ (length R))
      (two*markL J S L R+two*succ (length R)) :=
    le_congr e (.eqRefl _) (le_trans s₁ (le_trans s₂ s₃))
  exact le_trans (le_succ_self (succ (S*fine R))) (le_of_add_le_add_right s₄)

/-- The left side `(8T + 1)/(16T)` of the cut rectangle is `1/2 + S/(16T · S)`. -/
theorem cut_half (S T : PTm n) :
    Γ ⊢[PRAAx] le ((num 16*T)*S+two*S) (two*((num 8*T+one)*S)) :=
  le_congr (.eqRefl _)
    (show Γ ⊢[PRAAx] (num 16*T)*S+two*S ≐ two*((num 8*T+one)*S) by ipra_ring) (le_refl _)

/-! ### The entries of the list and the marked sides -/

/-- **No entry of the list lies on a side of the marked rectangle**, if no entry has real part
exactly `2`. -/
theorem marked_off_sides (J S L U R : PTm n) (right : Γ ⊢[PRAAx] offRight J R) :
    Γ ⊢[PRAAx] offSides J (markS S R) (markL J S L R) (markU S U R) R :=
  off_sides_of_mark J (S*fine R) (monus (L*fine R) (succ (length R))) (U*fine R) R right

/-- Caps of a list `R'` at the largest candidate half-height are caps at the marked one. -/
theorem capped_of_marked (J S U R R' H Q : PTm n)
    (caps : Γ ⊢[PRAAx] capped J (markS S R) (U*fine R+length R) R' H Q) :
    Γ ⊢[PRAAx] capped J (markS S R) (markU S U R) R' H Q :=
  capped_of_le J (markS S R) (markU S U R) (U*fine R+length R) R' H Q
    (mark_height_range S U R).andE₂ caps

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourListsMarks
