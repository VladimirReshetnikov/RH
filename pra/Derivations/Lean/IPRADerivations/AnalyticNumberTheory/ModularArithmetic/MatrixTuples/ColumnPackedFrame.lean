import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPackedProduct
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnFixedSuffix
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameSearch
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameRetraction

/-! # Independent prefixes and bounded rectangular left inverses

Complete the prefix to a basis and read the corresponding rows of
the inverse. Conversely, a left inverse recovers every input vector
supported in the prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (word_ext)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
  (field subst_field belongs subst_belongs reciprocal reciprocal_lt subst_reciprocal
   vanishes subst_vanishes kernel_image)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open PackedRectangle (mul subst_mul mul_eq column_mul mul_lt mul_unit unit subst_unit unit_lt
  column_lt frameTest subst_frameTest frameInverse_spec frame_recovers)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N i M u : PTm n}

theorem packed_restore (hf : Γ ⊢[PRAAx] field p N)
    (hm : Γ ⊢[PRAAx] belongs p N one (matrix p N M)) (hu : Γ ⊢[PRAAx] lt u (pw p N)) :
    Γ ⊢[PRAAx] mul p N N one (code p N (reciprocal p N one (matrix p N M))) (mul p N N one M u) ≐ u := by
  have hp := hf.andE₁
  have hn := hf.andE₂.andE₁
  exact (mul_eq _ _ _ _ (.eqRefl _) (packed_act _ _ _ hp).eqSymm).eqTrans
    ((act_code _ hp hn (reciprocal_lt _ _ _ _ hp hn)).eqSymm.eqTrans
      (inverse_on_image hf hm (le_refl one) hu))

theorem packed_reciprocal (hf : Γ ⊢[PRAAx] field p N)
    (hm : Γ ⊢[PRAAx] belongs p N one (matrix p N M)) :
    Γ ⊢[PRAAx] mul p N N N (code p N (reciprocal p N one (matrix p N M))) M ≐ unit p N := by
  let L := code p N (reciprocal p N one (matrix p N M))
  have h := le_trans Common.one_le_two hf.andE₁
  have e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      digit (Syn.shift (pw p N)) (Syn.shift (mul p N N N L (mul p N N N M (unit p N)))) (var 0) ≐
      digit (Syn.shift (pw p N)) (Syn.shift (unit p N)) (var 0)) := by
    unfold L
    ipra_enter [hj] with [hf,hm,h] using
      [subst_digit,subst_mul,subst_unit,subst_reciprocal,subst_matrix,subst_code,subst_field,subst_belongs]
    exact (column_mul _ _ _ _ h hj).eqTrans ((mul_eq _ _ _ _ (.eqRefl _) (column_mul _ _ _ _ h hj)).eqTrans
      (packed_restore hf hm (column_lt _ _ _ h)))
  refine (mul_unit hf.andE₁ (mul_lt _ _ _ _ _ h)).eqSymm.eqTrans ?_
  refine (PackedRectangle.mul_assoc _ _ _ _ _ _ _ h).eqTrans ?_
  exact word_ext (pw_one_le h _) (mul_lt _ _ _ _ _ h) (unit_lt _ h) (e.allOpen.wk.impE .hyp0)

theorem frame_of_independent (hf : Γ ⊢[PRAAx] field p N) (hi : Γ ⊢[PRAAx] le i N)
    (hm : Γ ⊢[PRAAx] lt M (pw (pw p N) i))
    (ha : Γ ⊢[PRAAx] independent p N (matrix p N M) zero i) :
    Γ ⊢[PRAAx] frameTest p N i M ≐ one := by
  have hp := hf.andE₁
  have hb := basisAt_spec hf.andE₂.andE₂ hi hm ha (completion_positive hp hi)
  have e := packed_reciprocal hf (matrix_belongs hf hb.andE₂)
  have t := PackedRectangle.frameTest_of (code_lt _ hp hf.andE₂.andE₁) e
  exact (PackedRectangle.horizontal_frame_parts hp (eq_add_of_le hi) hm hb.andE₁ t).andE₁

theorem independent_of_frame (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] le i N)
    (h : Γ ⊢[PRAAx] frameTest p N i M ≐ one) :
    Γ ⊢[PRAAx] independent p N (matrix p N M) zero i := by
  unfold independent
  ipra_enter [hu,hz] with [hp,hi,h] using [subst_matrix,subst_frameTest,subst_vanishes]
  ipra_scope u sh Δ shifting [p,i,N,M]
  have a := le_trans Common.one_le_two hp
  have hl := (frameInverse_spec h).andE₂
  have b : Δ ⊢[PRAAx] lt u (PackedRectangle.size p' i' one) :=
    lt_congr (.eqRefl _) (Common.pw_one _).eqSymm hu
  have e := (PackedRectangle.mul_short N' M' a hi hu).eqSymm.eqTrans
    ((packed_act _ _ _ hp).eqSymm.eqTrans ((kernel_image _ _ _ _ _ hp hz).eqTrans
      ((packed_act _ _ _ hp).eqTrans (PackedRectangle.mul_short _ _ a hi (pw_one_le a i')))))
  exact (frame_recovers hp hl b).eqSymm.eqTrans ((mul_eq _ _ _ _ (.eqRefl _) e).eqTrans
    (frame_recovers hp hl (PackedRectangle.zero_lt _ _ a)))

#print axioms frame_of_independent
#print axioms independent_of_frame

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
