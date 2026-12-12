import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselAdjoint

/-! Bounding one orientation of the error suffices. The Hermitian
part is the midpoint of that error and its adjoint, which have equal
squared norms. -/

set_option autoImplicit false
set_option maxHeartbeats 310000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd subst_qadd canonical)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianPositiveRealArithmetic (positive positive_congr positive_add subst_positive)
open GaussianRationalConjugation (point_canonical)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianRationalFiniteSum (sum_canonical)
open SpreadGramError (sub_congr)
open SpreadMatrixCompression renaming energy → massSq
open SpreadPairingFlat (slot body expand subst_slot)
open SpreadProjectionPairing (gap sum_gap subst_gap)
open SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def balances (Y C d : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift d*Syn.shift d) ⟶
  let a := slot (Syn.shift Y) (Syn.shift d) (var 0)
  let b := slot (adjoint (Syn.shift Y) (Syn.shift d) (Syn.shift d)) (Syn.shift d) (var 0)
  let c := slot (Syn.shift C) (Syn.shift d) (var 0)
  qadd a b ≐ qadd c c)

private theorem gap_congr {a b c x y z : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ x) (hb : Γ ⊢[PRAAx] b ≐ y) (hc : Γ ⊢[PRAAx] c ≐ z) :
    Γ ⊢[PRAAx] gap a c c b ≐ gap x z z y :=
  sub_congr (qadd_congr ha hb) (qadd_congr hc hc)

private theorem canonical_slot (Y d t : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (ht : Γ ⊢[PRAAx] lt t (d*d)) :
    Γ ⊢[PRAAx] canonical (slot (adjoint Y d d) d t) := by
  have h := Common.pos_of_one_le hd
  exact GaussianRationalHorner.canonical_congr
    (adjoint_at Y d d _ _ (Division.quo_lt_of_lt_mul h ht) (div_mod_at (x := t) h).andE₂)
    (point_canonical _)

theorem averaged (Y C d : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] balances Y C d) :
    let a := massSq Y d d
    let c := massSq C d d
    Γ ⊢[PRAAx] positive (gap a c c a) := by
  intro a c
  have b := (expand (Γ := Γ) (adjoint Y d d) (adjoint Y d d) d hd).eqTrans (adjoint_energy Y d d)
  refine positive_congr (gap_congr (expand Y Y d hd) b (expand C C d hd)) ?_
  refine sum_gap _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [ht] with [hd] using [SpreadPairingFlat.subst_data,subst_gap,subst_adjoint]
  have e := h.allOpen.wk.impE ht
  refine positive_congr (gap_congr (SpreadPairingFlat.body_at _ _ _ _)
    (SpreadPairingFlat.body_at _ _ _ _) (SpreadPairingFlat.body_at _ _ _ _)).eqSymm ?_
  exact midpoint _ _ _ (canonical_slot _ _ _ hd ht) e

theorem hermitian_budget (Y C d : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] balances Y C d)
    (bound : Γ ⊢[PRAAx] positive (qsub (naturalPoint d) (massSq Y d d))) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint d) (massSq C d d)) := by
  let c := massSq C d d
  have twice : Γ ⊢[PRAAx] positive (qsub (qadd (naturalPoint d) (naturalPoint d)) (qadd c c)) := by
    refine positive_congr ?_ (positive_add _ _ (averaged Y C d hd h) (positive_add _ _ bound bound))
    unfold gap c
    ipra_gauss_eq
  exact SpreadClassMass.pay _ _ _ _ (by ipra_le! : Γ ⊢[PRAAx] le one (one+one))
    (sum_canonical _ _ _) (SpreadGramError.twice one d c twice) (by ipra_le!)

#print axioms averaged
#print axioms hermitian_budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
