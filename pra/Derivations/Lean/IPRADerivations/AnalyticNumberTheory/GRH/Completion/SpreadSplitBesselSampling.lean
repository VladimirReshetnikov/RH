import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselCovariance

/-! Evaluate one restricted row of Q F by sampling F before
applying the coefficients. The row identity involves Q and the
two restrictions alone. It is independent of the error table F. -/

set_option autoImplicit false
set_option maxHeartbeats 256000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalRightMapComposition (right_map_assoc_at)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadPairingFlat (slot subst_slot)
open SpreadRepeatedEnergy (flattened subst_flattened translated)
open SpreadClassPairing (combination subst_combination)
open SpreadTranslatedUnitary (isometry subst_isometry)
open SpreadMatrixTrace (read pre same subst_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coincide (A B N i : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶
    cell (Syn.shift A) (Syn.shift i) (var 0) ≐
    cell (Syn.shift B) zero (var 0))

ipra_subst coincide [Syn.subst_shift,Syn.shift_subst]

def convolution (Q R W S N J G i : PTm n) :=
  coincide (rightMap R Q J N N) (rightMap W S one G N) N i

ipra_subst convolution

theorem coincide_at {A B N i a : PTm n}
    (h : Γ ⊢[PRAAx] coincide A B N i) (ha : Γ ⊢[PRAAx] lt a N) :
    Γ ⊢[PRAAx] cell A i a ≐ cell B zero a := by
  ipra_elim h at a with [ha] using [coincide,subst_cell]

theorem sample_cell (Q R W S F N J G i k t : PTm n)
    (hi : Γ ⊢[PRAAx] lt i J) (ht : Γ ⊢[PRAAx] lt t k)
    (h : Γ ⊢[PRAAx] convolution Q R W S N J G i) :
    Γ ⊢[PRAAx] cell (rightMap R (rightMap Q F N N k) J N k) i t ≐
      cell (rightMap W (rightMap S F G N k) one G k) zero t := by
  have hz : Γ ⊢[PRAAx] lt zero one := le_refl _
  refine (right_map_assoc_at R Q F J N N k i t hi ht).eqSymm.eqTrans (Prf.eqTrans ?_
    (right_map_assoc_at W S F one G N k zero t hz ht))
  refine (right_map_cell _ _ _ _ _ _ _ hi ht).eqTrans (Prf.eqTrans ?_
    (right_map_cell _ _ _ _ _ _ _ hz ht).eqSymm)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  unfold convolution at h
  ipra_enter [ha] with [h] using [subst_scalarData,subst_rightMap,subst_coincide]
  have e := coincide_at h ha
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr e (.eqRefl _)).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

theorem sample_row (X T : PTm 2) (Q R S F V N J G d i x y Y : PTm n)
    (hi : Γ ⊢[PRAAx] lt i J) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] convolution Q R (weights X G x) S N J G i)
    (hc : Γ ⊢[PRAAx] covariance T (rightMap S F G N (d*d)) V G d y)
    (hy : Γ ⊢[PRAAx] same (combination X T G d x y) Y d d) :
    Γ ⊢[PRAAx] flattened (rightMap R (rightMap Q F N N (d*d)) J N (d*d))
      (rightMap V Y d d d) d i := by
  have he := pre V d hy
  unfold flattened
  ipra_enter [ht] with [hi,hd,h,hc,he] using [subst_rightMap,subst_slot,subst_same,
    subst_combination,subst_covariance,subst_convolution,subst_weights]
  have pos := Common.pos_of_one_le hd
  have hr := (div_mod_at (x := var 0) pos).andE₂
  have hj := Division.quo_lt_of_lt_mul pos ht
  exact (sample_cell _ _ _ _ _ _ _ _ _ _ _ hi ht h).eqTrans
    ((sweep_row X T _ _ _ _ _ _ _ hd ht hc).eqTrans (read he hr hj))

#print axioms sample_cell
#print axioms sample_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
