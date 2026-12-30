import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRelativeSum
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRelativeContraction
import IPRADerivations.Core.SumLemmas

/-! # A weighted sum relative to a peak value

Each translated value is at most twice the reference magnitude.
The other factor has a pointwise bound with common denominator L.
Only the sum of its numerators enters the final comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 1290000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalRelativeNormAlgebra

open_ipra

open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (bounded subst_bounded qnormSq)
open RationalArgmin (rationalLE)
open RationalArithmetic (add)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P Q g : PTm 2} {M x L y : PTm n}

def pieces (P Q g : PTm 2) (M x L y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    relative (inst2 P (var 0) (Syn.shift x)) two one (Syn.shift y) ⋏
    bounded (inst2 Q (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift x)) (Syn.shift L))

ipra_subst pieces [Syn.subst_shift,Syn.shift_subst,subst_relative,subst_inst2,subst_bounded,
  InductTactics.subst_two]

theorem weighted_sum (hl : Γ ⊢[PRAAx] le one L)
    (h : Γ ⊢[PRAAx] pieces P Q g M x L y) :
    Γ ⊢[PRAAx] relative (sum (qmul P Q) M x) (two * ap2 (sumF g) M x) L y := by
  have e : Γ ⊢[PRAAx] ap2 (sumF (g*two)) M x ≐ two * ap2 (sumF g) M x := by
    apply sum_scale_bounded
    ipra_enter [_hi] using [subst_inst2,PTm.subst_mul,InductTactics.subst_two]
    simp only [inst2,PTm.subst_mul,InductTactics.subst_two]
    exact mul_comm _ _
  refine relative_congr (.eqRefl _) e (.eqRefl _) (.eqRefl _) ?_
  apply sum_relative
  ipra_enter [hi] with [hl] using [subst_relative,subst_inst2]
  have at_i := h.allOpen.wk.impE hi
  simp only [inst2,subst_qmul,PTm.subst_mul,InductTactics.subst_two]
  exact relative_congr (.eqRefl _) (.eqRefl _) (Common.mul_one_right _) (.eqRefl _)
    (relative_trans _ _ _ _ _ _ _ (product_relative _ _ _ _ hl at_i.andE₂) at_i.andE₁)

theorem slice_bound (hl : Γ ⊢[PRAAx] le one L)
    (h : Γ ⊢[PRAAx] pieces P Q g M x L y)
    (room : Γ ⊢[PRAAx] le (two * (two * ap2 (sumF g) M x)) L) :
    let v := qnormSq (sum (qmul P Q) M x)
    Γ ⊢[PRAAx] rationalLE (add v v) (qnormSq y) := by
  intro v
  let W := two * ap2 (sumF g) M x
  have cap : Γ ⊢[PRAAx] le (W*W + W*W) (L*L) := by
    have a := le_add_right (Γ := Γ) (W*W + W*W) (W*W + W*W)
    have room' : Γ ⊢[PRAAx] le (two * W) L := room
    exact le_trans (le_congr (.eqRefl _) (by ipra_ring) a) (sq_le_sq room')
  exact half_norm hl cap (weighted_sum hl h)

#print axioms weighted_sum
#print axioms slice_bound

end LeanProofs.IPRA.Analysis.GaussianRationalRelativeNormAlgebra
