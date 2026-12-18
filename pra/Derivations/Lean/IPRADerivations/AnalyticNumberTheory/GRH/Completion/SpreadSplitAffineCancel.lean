import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitWordMotion
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitPairSum
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitLayoutInverse

/-! Cancel the identity tuple from equal affine images. The
bounds on both inputs are needed because the stored columns
only see the low digits of each tuple. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem remove (p N x u : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hu : Γ ⊢[PRAAx] lt u (pw p N)) :
    Γ ⊢[PRAAx] plusWord p N (plusWord p N x u) (pneg p N x) ≐ u := by
  have pos := le_trans Common.one_le_two hp
  refine (plus_congr p N (padd_comm p N pos x u) (.eqRefl _)).eqTrans ?_
  exact (padd_assoc p N pos u x (pneg p N x)).eqTrans
    ((plus_congr p N (.eqRefl u) (padd_neg p N pos x)).eqTrans (padd_zero_right p N pos hu))

private theorem cancel_column (p N x u v : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hu : Γ ⊢[PRAAx] lt u (pw p N)) (hv : Γ ⊢[PRAAx] lt v (pw p N))
    (e : Γ ⊢[PRAAx] plusWord p N x u ≐ plusWord p N x v) :
    Γ ⊢[PRAAx] u ≐ v :=
  (remove p N x u hp hu).eqSymm.eqTrans
    ((plus_congr p N e (.eqRefl _)).eqTrans (remove p N x v hp hv))

theorem affine_cancel (p N s a b : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] lt a (volume p N s)) (hb : Γ ⊢[PRAAx] lt b (volume p N s))
    (e : Γ ⊢[PRAAx] affine p N s a ≐ affine p N s b) :
    Γ ⊢[PRAAx] a ≐ b := by
  have hp := f.andE₁
  refine columns_ext _ _ _ _ _ hp f.andE₂.andE₁ ha hb ?_
  unfold columnsAgree
  ipra_enter [hl,hj] with [hp,e] using [subst_affine,subst_column]
  have h := (add_column _ _ _ _ _ _ _ hp hl hj).eqSymm.eqTrans
    ((column_congr _ _ _ _ e).eqTrans (add_column _ _ _ _ _ _ _ hp hl hj))
  exact cancel_column _ _ _ _ _ hp (column_lt _ _ _ _ _ hp) (column_lt _ _ _ _ _ hp) h

theorem recover_argument (D : PTm 3) (E : PTm 2) (p N s m z a : PTm n)
    (f : Γ ⊢[PRAAx] field p N) (ha : Γ ⊢[PRAAx] lt a (volume p N s)) :
    let i := locate D E p N s m z (affine p N s a)
    (Γ ⊢[PRAAx] lt i (pw p m)) → (Γ ⊢[PRAAx] layout D p N s i z ≐ a) := by
  intro i hi
  exact affine_cancel _ _ _ _ _ f (layout_lt _ _ _ _ _ _ f.andE₁ f.andE₂.andE₁) ha
    (image_locate D E p N s m z _ hi)

#print axioms affine_cancel
#print axioms recover_argument

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
