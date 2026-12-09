import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalMultiples

/-!
# Exact reindexing of positive multiples up to an arbitrary cutoff

Extends `GaussianRationalMultiples.sum_multiples` from aligned ranges `d * L`
to an arbitrary cutoff `X = d * quo X d + rem X d`, by splitting off the
remainder tail of nonmultiples and stripping the canonicalizing `qadd qzero`
wrapper from `GaussianRationalMultiples.strideBody`.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Analysis.GaussianRationalMultiplesRange

open_ipra
open LeanProofs.IPRA (shiftBody inst2_shiftBody)
open GaussianRationalHorner (qzero qadd)
open GaussianRationalSyntheticDivision (qadd_congr qzero_add)
open GaussianReciprocalHorner (qadd_commutative)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianRationalFiniteSum (sum sum_canonical sum_index_congr sum_congr_bounded)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalMatrixFiniteSums (sum_zero_of_terms)
open GaussianRationalBlockSums (mask_zero mask_kept)
open GaussianRationalMultiples (multipleBit multipleBody strideBody bit_at stride_at
  successor_stride sum_multiples)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (d X y : PTm n) : PTm n := pairT d (pairT X y)

ipra_subst data [subst_pairT]

/-- Quotient-side row at positive index `d * (i + 1)`. -/
def multiplesBody (t : PTm 2) : PTm 2 :=
  Syn.subst ![fstT (var 1)*succ (var 0), sndT (sndT (var 1))] t

/-- Dividend-side row, masking nonmultiples of `d` to `qzero` via `multipleBody`. -/
def maskedBody (t : PTm 2) : PTm 2 :=
  inst2 (multipleBody (shiftBody t)) (var 0) (pairT (fstT (var 1)) (sndT (sndT (var 1))))

theorem multiples_body_at (t : PTm 2) (d X y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (multiplesBody t) i (data d X y) ≐ inst2 t (d*succ i) y := by
  have h : inst2 (multiplesBody t) i (data d X y) =
      inst2 t (fstT (data d X y)*succ i) (sndT (sndT (data d X y))) := by
    simp only [multiplesBody,inst2,Syn.subst_subst]
    congr 1
    funext v
    fin_cases v <;> simp [PTm.subst_mul,subst_fstT,subst_sndT]
  rw [h]
  exact congrInst2 t (congrMul (fst_pair d (pairT X y)) (.eqRefl _))
    ((congrSnd (snd_pair d (pairT X y))).eqTrans (snd_pair X y))

private theorem masked_body_at (t : PTm 2) (d X y j : PTm n) :
    Γ ⊢[PRAAx] inst2 (maskedBody t) j (data d X y) ≐
      inst2 (multipleBody (shiftBody t)) j (pairT d y) := by
  have h : inst2 (maskedBody t) j (data d X y) =
      inst2 (multipleBody (shiftBody t)) j
        (pairT (fstT (data d X y)) (sndT (sndT (data d X y)))) := by
    simp only [maskedBody,inst2,Syn.subst_subst]
    congr 1
    funext v
    fin_cases v <;> simp [subst_pairT,subst_fstT,subst_sndT]
  rw [h]
  exact congrInst2 (multipleBody (shiftBody t)) (.eqRefl j)
    (congrPairT (fst_pair d (pairT X y)) ((congrSnd (snd_pair d (pairT X y))).eqTrans (snd_pair X y)))

theorem masked_at_multiple (t : PTm 2) (d X y j : PTm n)
    (_hd : Γ ⊢[PRAAx] le one d) (_hj : Γ ⊢[PRAAx] lt j X) (hm : Γ ⊢[PRAAx] dvd d (succ j)) :
    Γ ⊢[PRAAx] inst2 (maskedBody t) j (data d X y) ≐ inst2 t (succ j) y := by
  have bit : Γ ⊢[PRAAx] inst2 multipleBit j d ≐ one := by rw [bit_at]; exact eqb_of_eq hm
  have nz : Γ ⊢[PRAAx] neg (inst2 multipleBit j d ≐ zero) :=
    .impI (succ_ne_zero' _ (bit.wk.eqSymm.eqTrans Prf.hyp0))
  have kept := mask_kept multipleBit (shiftBody t) d y j nz
  rw [inst2_shiftBody] at kept
  exact (masked_body_at t d X y j).eqTrans kept

theorem masked_at_nonmultiple (t : PTm 2) (d X y j : PTm n)
    (_hd : Γ ⊢[PRAAx] le one d) (hn : Γ ⊢[PRAAx] neg (dvd d (succ j))) :
    Γ ⊢[PRAAx] inst2 (maskedBody t) j (data d X y) ≐ qzero := by
  have bit : Γ ⊢[PRAAx] inst2 multipleBit j d ≐ zero := by rw [bit_at]; exact eqb_of_ne hn
  exact (masked_body_at t d X y j).eqTrans (mask_zero multipleBit (shiftBody t) d y j bit)

private theorem qadd_qzero_right_cancel (a b : PTm n) (ha : Γ ⊢[PRAAx] GaussianRationalHorner.canonical a) :
    Γ ⊢[PRAAx] qadd a (qadd qzero b) ≐ qadd a b :=
  (qadd_associative a qzero b).eqSymm.eqTrans
    (qadd_congr ((qadd_commutative a qzero).eqTrans (qzero_add a ha)) (.eqRefl b))

private theorem sum_strip_qzero (t : PTm 2) (d X y L : PTm n) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) :
    Γ ⊢[PRAAx] sum (strideBody (shiftBody t)) L (pairT d y) ≐ sum (multiplesBody t) L (data d X y) := by
  let I : Fm PTm (n+1) :=
    sum (strideBody (shiftBody t)) (var 0) (pairT (Syn.shift d) (Syn.shift y)) ≐
      sum (multiplesBody t) (var 0) (data (Syn.shift d) (Syn.shift X) (Syn.shift y))
  have all : Γ ⊢[PRAAx] .all I := by
    ipra_qfind [I, GaussianRationalFiniteSum.subst_sum, subst_pairT, subst_data]
    · exact (GaussianRationalFiniteSum.sum_zero _ _).eqTrans (GaussianRationalFiniteSum.sum_zero _ _).eqSymm
    · let sh (u : PTm n) := Syn.shift u
      let k : PTm (n+1) := var 0
      let Δ := (sum (strideBody (shiftBody t)) k (pairT (sh d) (sh y)) ≐
        sum (multiplesBody t) k (data (sh d) (sh X) (sh y))) :: Γ.map Fm.shift
      have hd' : Δ ⊢[PRAAx] sh d ≐ succ (pred (sh d)) := by
        simpa only [Δ,sh,Fm.shift,Syn.shift,Fm.subst_eq,ConciseIPRA.PTm.subst_succ,PTm.subst_pred] using hd.shift.wk
      have sRead := stride_at (Γ := Δ) (shiftBody t) (sh d) k (sh y)
      rw [inst2_shiftBody] at sRead
      have termEq : Δ ⊢[PRAAx] inst2 (strideBody (shiftBody t)) k (pairT (sh d) (sh y)) ≐
          qadd qzero (inst2 (multiplesBody t) k (data (sh d) (sh X) (sh y))) :=
        sRead.eqTrans (qadd_congr (.eqRefl _)
          ((congrInst2 t (successor_stride (sh d) k hd') (.eqRefl _)).eqTrans
            (multiples_body_at t (sh d) (sh X) (sh y) k).eqSymm))
      exact (GaussianRationalFiniteSum.sum_succ _ k _).eqTrans
        ((qadd_congr (Prf.hyp0 : Δ ⊢[PRAAx] _) termEq).eqTrans
          ((qadd_qzero_right_cancel _ _ (sum_canonical _ k _)).eqTrans
            (GaussianRationalFiniteSum.sum_succ _ k _).eqSymm))
  simpa only [I, Fm.subst_eq, GaussianRationalFiniteSum.subst_sum, subst_pairT, subst_data,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE L

/-- The finite sum over dividend positions 1 through `X` masked by `d`
equals the finite sum at `d, 2d, ..., floor(X/d)d`. -/
theorem sum_positive_multiples (t : PTm 2) (d X y : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] sum (maskedBody t) X (data d X y) ≐
      sum (multiplesBody t) (quo X d) (data d X y) := by
  have hpos : Γ ⊢[PRAAx] d ≐ succ (pred d) := Common.pos_of_one_le hd
  have dm := div_mod_at (x := X) hpos
  let q := quo X d
  let r := rem X d
  have split : Γ ⊢[PRAAx] sum (maskedBody t) X (data d X y) ≐
      qadd (sum (maskedBody t) (d*q) (data d X y))
        (sum (offB (maskedBody t)) r (pairT (d*q) (data d X y))) :=
    (sum_index_congr (maskedBody t) dm.andE₁ (.eqRefl _)).eqTrans
      (GaussianRationalMatrixFiniteSums.sum_split (maskedBody t) (d*q) r (data d X y))
  have tailZero : Γ ⊢[PRAAx] sum (offB (maskedBody t)) r (pairT (d*q) (data d X y)) ≐ qzero := by
    apply sum_zero_of_terms
    refine .allI (.impI ?_)
    simp only [r,q,Syn.shift,subst_pairT,subst_data,PTm.subst_mul,subst_ap2]
    let sh (u : PTm n) := Syn.shift u
    let i : PTm (n+1) := var 0
    let Δ := lt i (rem (sh X) (sh d)) :: Γ.map Fm.shift
    have hd' : Δ ⊢[PRAAx] le one (sh d) := (Order.shift_one_le hd).wk
    have hpos' : Δ ⊢[PRAAx] sh d ≐ succ (pred (sh d)) := Common.pos_of_one_le hd'
    have hrlt : Δ ⊢[PRAAx] lt (rem (sh X) (sh d)) (sh d) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_lt,subst_ap2] using dm.andE₂.shift.wk
    have hi : Δ ⊢[PRAAx] lt (succ i) (sh d) := lt_of_le_of_lt (Prf.hyp0 : Δ ⊢[PRAAx] le (succ i) _) hrlt
    have hrem : Δ ⊢[PRAAx] rem (succ (sh d*quo (sh X) (sh d)+i)) (sh d) ≐ succ i :=
      (div_mod_unique_at hpos'
        (by ipra_ring : Δ ⊢[PRAAx] succ (sh d*quo (sh X) (sh d)+i) ≐ sh d*quo (sh X) (sh d)+succ i) hi).andE₂
    have hndvd : Δ ⊢[PRAAx] neg (dvd (sh d) (succ (sh d*quo (sh X) (sh d)+i))) :=
      .impI (succ_ne_zero' _ (hrem.wk.eqSymm.eqTrans Prf.hyp0))
    exact (offset_at (maskedBody t) (sh d*quo (sh X) (sh d)) i (data (sh d) (sh X) (sh y))).eqTrans
      (masked_at_nonmultiple t (sh d) (sh X) (sh y) (sh d*quo (sh X) (sh d)+i) hd' hndvd)
  have dropTail : Γ ⊢[PRAAx] sum (maskedBody t) X (data d X y) ≐
      sum (maskedBody t) (d*q) (data d X y) :=
    split.eqTrans ((qadd_congr (.eqRefl _) tailZero).eqTrans
      ((qadd_commutative _ qzero).eqTrans (qzero_add _ (sum_canonical _ _ _))))
  have headCongr : Γ ⊢[PRAAx] sum (maskedBody t) (d*q) (data d X y) ≐
      sum (multipleBody (shiftBody t)) (d*q) (pairT d y) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    simp only [q,Syn.shift,subst_pairT,subst_data,PTm.subst_mul,subst_ap2]
    exact masked_body_at t (Syn.shift d) (Syn.shift X) (Syn.shift y) (var 0)
  exact dropTail.eqTrans
    (headCongr.eqTrans ((sum_multiples (shiftBody t) d q y hpos).eqTrans
      (sum_strip_qzero t d X y q hpos)))

end LeanProofs.IPRA.Analysis.GaussianRationalMultiplesRange
