import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameRowShear
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLeftPermutation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FramePathCount

/-! # Transport of a return count to an incidence slice

For each normalized form U the explicit shear takes the slice UZ = 1
bijectively to the standard slice. A pointwise agreement of destinations
on that slice suffices to compute the entire return row. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations
open NaturalHistogram (fiber subst_fiber fiber_sum routed_at)
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (identifies_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)} {g h : PTm 2} {p t i U Z y z : PTm n}

def sliceAgrees (g h : PTm 2) (p t i U y z : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift p) (Syn.shift t)) ⟶
    mul (Syn.shift p) one (Syn.shift t) one (Syn.shift U) (var 0) ≐ unit (Syn.shift p) one ⟶
    inst2 h (mul (Syn.shift p) (Syn.shift t) (Syn.shift t) one
      (rowShear (Syn.shift p) (Syn.shift t) (Syn.shift i) (Syn.shift U)) (var 0)) (Syn.shift z) ≐
    inst2 g (var 0) (Syn.shift y))

ipra_subst sliceAgrees [Syn.subst_shift,Syn.shift_subst,subst_mul,subst_unit,subst_inst2,subst_rowShear]

theorem sliceAgrees_at (agree : Γ ⊢[PRAAx] sliceAgrees g h p t i U y z)
    (hz : Γ ⊢[PRAAx] lt Z (pw p t))
    (hit : Γ ⊢[PRAAx] mul p one t one U Z ≐ unit p one) :
    Γ ⊢[PRAAx] inst2 h (mul p t t one (rowShear p t i U) Z) z ≐ inst2 g Z y := by
  ipra_elim agree at Z with [hz,hit] using [sliceAgrees,subst_mul,subst_unit,subst_inst2,subst_rowShear]

theorem slice_ne_zero (hp : Γ ⊢[PRAAx] le two p)
    (hit : Γ ⊢[PRAAx] mul p one t one U Z ≐ unit p one) :
    Γ ⊢[PRAAx] neg (Z ≐ zero) := by
  refine .impI ((unit_ne_zero hp.wk (le_refl one)).impE (hit.wk.eqSymm.eqTrans ?_))
  exact (mul_eq _ _ _ _ (.eqRefl _) Prf.hyp0).eqTrans (mul_zero _ _ _ _ (le_trans Common.one_le_two hp.wk))

private theorem slice_term (k : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i t) (hu : Γ ⊢[PRAAx] lt U (pw p t))
    (agree : Γ ⊢[PRAAx] sliceAgrees g h p t i U y z) (hz : Γ ⊢[PRAAx] lt Z (pw p t)) :
    Γ ⊢[PRAAx] inst2 rowIncidence Z (rowIncidenceData p t U) *
      inst2 (destinationBit g) Z (pairT y k) ≐
      eqb (inst2 h (mul p t t one (rowShear p t i U) Z) z) k *
        inst2 rowIncidence (mul p t t one (rowShear p t i U) Z)
          (rowIncidenceData p t (coordinateRow p t i)) := by
  have e := (rowIncidence_at p t (coordinateRow p t i) (mul p t t one (rowShear p t i U) Z) (Γ := Γ)).eqTrans
    (Common.congrEqb (coordinateRow_shear_image _ hp hi hu) (.eqRefl _))
  refine ((congrMul (rowIncidence_at _ _ _ _) (.eqRefl _)).eqTrans (IPRA.mul_comm _ _)).eqTrans
    (Prf.eqTrans ?_ (congrMul (.eqRefl _) e.eqSymm))
  ipra_cases eq_or_ne (mul p one t one U Z) (unit p one) as [hit,off] with [hp,agree,hz]
  · exact congrMul ((destinationBit_nonzero g _ _ (slice_ne_zero hp hit)).eqTrans
      (Common.congrEqb (sliceAgrees_at agree hz hit).eqSymm (.eqRefl _))) (.eqRefl _)
  · exact (mul_eq_zero_of_right (eqb_of_ne off)).eqTrans (mul_eq_zero_of_right (eqb_of_ne off)).eqSymm

def returnCount (h : PTm 2) (p t i z k : PTm n) :=
  fiber rowIncidence h (pw p t) (rowIncidenceData p t (coordinateRow p t i)) z k

ipra_subst returnCount [subst_fiber,subst_rowIncidenceData,subst_coordinateRow]

theorem returnCount_slice (k : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i t) (hu : Γ ⊢[PRAAx] lt U (pw p t))
    (hit : Γ ⊢[PRAAx] mul p one t one U (basisColumn p t i one) ≐ unit p one)
    (agree : Γ ⊢[PRAAx] sliceAgrees g h p t i U y z) :
    Γ ⊢[PRAAx] returnCount h p t i z k ≐
      NaturalGram.dot rowIncidence (destinationBit g) (pw p t) (rowIncidenceData p t U) (pairT y k) := by
  unfold returnCount NaturalGram.dot
  refine (fiber_sum _ _ _ _ _ _).eqTrans (Prf.eqSymm ?_)
  have emb := left_embeds one hp (rowShear_left hp hi hu hit)
  unfold size at emb
  ipra_rw [Common.pw_one (pw p t)] at emb using [Combinatorics.FiniteRetraction.subst_embeds]
  refine identifies_sum (.andI emb ?_)
  ipra_enter [hz] with [hp,hi,hu,agree] using [subst_rowIncidenceData,subst_coordinateRow,
    subst_leftData,subst_rowShear,subst_rowShearInv,subst_sliceAgrees,subst_inst2]
  refine (NaturalGram.terms_at _ _ _ _ _).eqTrans ((slice_term _ hp hi hu agree hz).eqTrans ?_)
  exact ipra_chain [← routed_at _ _ _ _ _ _, ← Fubini.row_pt _ _ _ _,
    congrInst2 _ (leftPerm_at _ _ _ _ _ _).eqSymm (.eqRefl _)]

#print axioms sliceAgrees_at
#print axioms slice_ne_zero
#print axioms returnCount_slice

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
