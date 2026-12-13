import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithTernaryAction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithTernaryDifference

/-! The finite list of inverse pairs is invariant under the quotient
of any two of its forward maps. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale zabs_tri zabs_neg subst_zabs)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm)
open RationalSupMetric (numeratorOf subst_numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}


open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalHorner (qmul qadd subst_qmul subst_qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qsub_congr)
open SpreadCodedKroneckerDeterminant (isIntCell isIntCell_congr integerCells integerRow integerCells_at
  subst_integerCells subst_integerRow subst_isIntCell isIntCell_signed eq_signed_of_isIntCell)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SpreadCodedMatrixAlgebra
open SourceCoefficientReductionSignedScalar (signed signed_add signed_mul signed_neg signed_congr subst_signed)
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)

variable {A B D N X Y U V i j a b : PTm n}
local notation "triple" => signed (num 3) zero
open SpreadNeighborSplitChart (halfRank)
open SpreadNeighborSplitWeak (width)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

variable {p k q l t : PTm n}

def listF : PTm 2 :=
  let a := fstT (fstT (var 1))
  let c := sndT (fstT (sndT (var 1)))
  let d := sndT (fstT (var 1))
  forward (fstT a) (sndT a) (fstT c) (sndT c) (fstT d) (sndT d) (var 0)

theorem listF_at (s e p k q l X Y i : PTm n) :
    Γ ⊢[PRAAx] inst2 listF i (moveArgs s e p k p k q l X Y) ≐ forward s e p k q l i := by
  ipra_eval [listF,moveArgs,subst_forward]

def shiftBy (s e p k q l i j : PTm n) :=
  let N := width s e
  rightMap (forward s e p k q l i) (backward s e p k q l j) N N N

ipra_subst shiftBy [subst_rightMap,subst_width,subst_forward,subst_backward]

theorem nextF_at (s e p k q l X Y t : PTm n) :
    let z := moveArgs s e p k p k q l X Y
    Γ ⊢[PRAAx] inst2 listF (inst2 moveF t z) z ≐
      forward s e p k q l (move s e p k p k q l X Y t) :=
  (congrInst2 listF (moveF_at _ _ _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans (listF_at _ _ _ _ _ _ _ _ _)

private theorem incline_copy {P Q : PTm n}
    (u : Γ ⊢[PRAAx] P ≐ X) (v : Γ ⊢[PRAAx] Q ≐ Y)
    (a : Γ ⊢[PRAAx] integerCells X N) (h : Γ ⊢[PRAAx] incline D N Y X) :
    Γ ⊢[PRAAx] integerCells P N ⋏ incline D N Q P := by
  ipra_rw [u,v] using [subst_integerCells,subst_incline]
  exact .andI a h

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k (halfRank s e))
  (hq : Γ ⊢[PRAAx] prime q) (hl : Γ ⊢[PRAAx] le l (halfRank s e))
include hp hk hq hl

theorem shifted_iso (hi : Γ ⊢[PRAAx] lt i (isoCount s e p k q l))
    (hj : Γ ⊢[PRAAx] lt j (isoCount s e p k q l)) :
    Γ ⊢[PRAAx] isometry s e p k p k (shiftBy s e p k q l i j) (shiftBy s e p k q l j i) :=
  iso_compose s e (iso_sound s e hp hk hq hl hi) (iso_flip s e (iso_sound s e hp hk hq hl hj))

theorem move_one (h : Γ ⊢[PRAAx] isometry s e p k p k X Y)
    (d : Γ ⊢[PRAAx] diff (width s e) D X (matId (width s e)))
    (ht : Γ ⊢[PRAAx] lt t (isoCount s e p k q l)) :
    let z := moveArgs s e p k p k q l X Y
    let u := inst2 moveF t z
    Γ ⊢[PRAAx] lt u (isoCount s e p k q l) ⋏ integerCells (inst2 listF t z) (width s e) ⋏
      incline D (width s e) (inst2 listF u z) (inst2 listF t z) := by
  have a := move_spec s e hp hk hp hk hq hl h ht
  have f := (iso_sound s e hp hk hq hl ht).andE₁.andE₁
  exact .andI (lt_congr (moveF_at _ _ _ _ _ _ _ _ _ _ _).eqSymm (.eqRefl _) a.andE₁)
    (incline_copy (listF_at _ _ _ _ _ _ _ _ _) (nextF_at _ _ _ _ _ _ _ _ _) f
      (incline_of_diff d f a.andE₂))

set_option maxHeartbeats 200000 in
theorem move_family (hi : Γ ⊢[PRAAx] lt i (isoCount s e p k q l))
    (hj : Γ ⊢[PRAAx] lt j (isoCount s e p k q l))
    (d : Γ ⊢[PRAAx] diff (width s e) D (shiftBy s e p k q l i j) (matId (width s e))) :
    let z := moveArgs s e p k p k q l (shiftBy s e p k q l i j) (shiftBy s e p k q l j i)
    Γ ⊢[PRAAx] moves listF moveF z (isoCount s e p k q l) (width s e) D := by
  dsimp only [moves]
  ipra_enter [ht] with [hp,hk,hq,hl,hi,hj,d] using [subst_prime,subst_halfRank,subst_width,subst_diff,
    subst_matId,subst_isoCount,subst_moveArgs,subst_shiftBy,subst_inst2,subst_integerCells,subst_incline]
  exact move_one _ _ hp hk hq hl (shifted_iso _ _ hp hk hq hl hi hj) d ht

#print axioms listF_at
#print axioms shifted_iso
#print axioms move_one
#print axioms move_family

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary
