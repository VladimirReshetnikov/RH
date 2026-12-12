import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselMidpoint

/-! Sum the midpoint estimate over the square table. If the
two separate errors at scale t cost at most d in squared
norm, then the combined error at scale 2t does too. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul qadd subst_qmul subst_qadd canonical)
open GaussianRationalMetric (bounded distanceBounded qsub subst_qsub subst_bounded)
open GaussianPositiveRealArithmetic (positive positive_congr positive_add subst_positive)
open GaussianRationalConjugation (point subst_point)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianRationalFiniteSum (sum sum_canonical)
open SpreadGramError (centered quotient centered_at sub_congr subst_centered subst_quotient)
open SpreadMatrixCompression renaming energy → massSq, subst_energy → subst_massSq
open SpreadPairingFlat (slot data body expand body_at subst_slot subst_data)
open SpreadClassMass (price add_prices pay subst_price)
open SpreadProjectionPairing (gap sum_gap subst_gap)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point_congr point_sub point_add)
open SpreadGramError (unitFraction)
open GaussianRationalHorner (qmul_canonical)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem change_gap {a b c x y z : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ x) (hb : Γ ⊢[PRAAx] b ≐ y) (hc : Γ ⊢[PRAAx] c ≐ z) :
    Γ ⊢[PRAAx] gap a c c b ≐ gap x z z y :=
  sub_congr (qadd_congr ha hb) (qadd_congr hc hc)

private theorem at_index (A B d t i : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hi : Γ ⊢[PRAAx] lt i (d*d)) :
    Γ ⊢[PRAAx] inst2 body i (SpreadPairingFlat.data (centered A B d t) (centered A B d t) d) ≐
      square (quotient t (slot A d i) (slot B d i)) := by
  have h := Common.pos_of_one_le hd
  have cellEq := centered_at A B d t _ _ (div_mod_at (x := i) h).andE₂ (Division.quo_lt_of_lt_mul h hi)
  exact (SpreadPairingFlat.body_at _ _ _ _).eqTrans (qmul_congr (point_congr cellEq) cellEq)

theorem convex (A B C d t : PTm n) (hd : Γ ⊢[PRAAx] le one d) (ht : Γ ⊢[PRAAx] le one t) :
    let X := centered A B d t
    let Y := centered B C d t
    let Z := centered A C d (t+t)
    Γ ⊢[PRAAx] positive (gap (massSq X d d) (massSq Z d d) (massSq Z d d) (massSq Y d d)) := by
  intro X Y Z
  refine positive_congr (change_gap (expand X X d hd) (expand Y Y d hd) (expand Z Z d hd)) ?_
  unfold X Y Z
  refine sum_gap _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hi] with [hd,ht] using [SpreadPairingFlat.subst_data,subst_gap,subst_centered]
  exact positive_congr (change_gap (at_index _ _ _ _ _ hd hi) (at_index _ _ _ _ _ hd hi)
    (at_index _ _ _ _ _ hd hi)).eqSymm (midpoint_quotient _ _ _ _ ht)

private theorem settle (a b c d : PTm n)
    (ha : Γ ⊢[PRAAx] positive (qsub (naturalPoint d) a))
    (hb : Γ ⊢[PRAAx] positive (qsub (naturalPoint d) b))
    (hc : Γ ⊢[PRAAx] canonical c)
    (h : Γ ⊢[PRAAx] positive (gap a c c b)) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint d) c) := by
  have twice : Γ ⊢[PRAAx] positive (qsub (qadd (naturalPoint d) (naturalPoint d)) (qadd c c)) := by
    refine positive_congr ?_ (positive_add _ _ h (positive_add _ _ ha hb))
    unfold gap
    ipra_gauss_eq
  exact pay _ _ _ _ (by ipra_le! : Γ ⊢[PRAAx] le one (one+one)) hc
    (SpreadGramError.twice one d c twice) (by ipra_le!)

theorem combine (A B C d t : PTm n) (hd : Γ ⊢[PRAAx] le one d) (ht : Γ ⊢[PRAAx] le one t)
    (first : Γ ⊢[PRAAx] positive (qsub (naturalPoint d) (massSq (centered A B d t) d d)))
    (second : Γ ⊢[PRAAx] positive (qsub (naturalPoint d) (massSq (centered B C d t) d d))) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint d) (massSq (centered A C d (t+t)) d d)) :=
  settle _ _ _ _ first second (sum_canonical _ _ _) (convex A B C d t hd ht)

#print axioms convex
#print axioms combine

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
