import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSplitPullback

/-! # A factored point test in one chart

Keep the five tests as separate factors so that the record mark,
unit test and signature can be used independently in a weighted sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1040000
set_option maxRecDepth 23600

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra

open LeanProofs.IPRA.Foundations.BooleanBits (Bit band band_bit band_iff)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (isEq subst_isEq isEq_cases
  eq_of_isEq_one isEq_of_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def chartBit (F G B : PTm 2) (p a m L x X i w j : PTm n) :=
  let z := fstT w
  let b := splitData G B p a m L x i
  band (splitMark G p a m L x i w)
    (band (frameTest (pieceModulus p a) m m j)
      (band (eqb (liftedSignature p (a+pieceDepth a) (pieceDepth a) m (m+a) j) (splitKey G p a m x i))
        (band (pieceBit F p a m (fstT b) (fstT (sndT b)) z (fstT (sndT w)) (sndT (sndT w)) j)
          (isEq (pieceResidue p a m z j) X))))

ipra_subst chartBit [band,subst_splitMark,subst_frameTest,subst_pieceModulus,subst_eqb,
  subst_liftedSignature,subst_pieceDepth,subst_splitKey,subst_pieceBit,subst_splitData,
  subst_isEq,subst_pieceResidue,subst_fstT,subst_sndT]

theorem chartBit_cases (F G B : PTm 2) (p a m L x X i w j : PTm n) :
    Γ ⊢[PRAAx] Bit (chartBit F G B p a m L x X i w j) := by
  dsimp only [chartBit,splitMark]
  exact band_bit (Common.eqb_zero_or_one _ _) (band_bit (frameTest_cases _ _ _ _)
    (band_bit (Common.eqb_zero_or_one _ _) (band_bit (pieceBit_cases F _ _ _ _ _ _ _ _ _)
      (isEq_cases _ _))))

private theorem factors_iff (M U s t P y X : PTm n)
    (hm : Γ ⊢[PRAAx] Bit M) (hu : Γ ⊢[PRAAx] Bit U) (hp : Γ ⊢[PRAAx] Bit P) :
    Γ ⊢[PRAAx] Fm.iff (band M (band U (band (eqb s t) (band P (isEq y X)))) ≐ one)
      (M ≐ one ⋏ U ≐ one ⋏ s ≐ t ⋏ P ≐ one ⋏ y ≐ X) := by
  have e := isEq_cases (Γ := Γ) y X
  have k := Common.eqb_zero_or_one (Γ := Γ) s t
  have a := band_iff hp e
  have b := band_iff k (band_bit hp e)
  have c := band_iff hu (band_bit k (band_bit hp e))
  have d := band_iff hm (band_bit hu (band_bit k (band_bit hp e)))
  refine .andI ?_ ?_
  · ipra_enter [on] with [a,b,c,d]
    ipra_obtain ⟨mark,r⟩ := d.iffMp on
    ipra_obtain ⟨good,r'⟩ := c.iffMp r
    ipra_obtain ⟨key,r''⟩ := b.iffMp r'
    ipra_obtain ⟨piece,point⟩ := a.iffMp r''
    exact ipra_and [mark,good,Common.eq_of_eqb key,piece,eq_of_isEq_one point]
  ipra_enter [hit] with [a,b,c,d]
  ipra_obtain ⟨mark,good,key,piece,point⟩ := hit
  have last := a.iffMpr (.andI piece (isEq_of_eq point))
  have rest := b.iffMpr (.andI (eqb_of_eq key) last)
  exact d.iffMpr (.andI mark (c.iffMpr (.andI good rest)))

theorem chartBit_iff (F G B : PTm 2) (p a m L x X i w j : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (chartBit F G B p a m L x X i w j ≐ one)
      (chartHit F G B p a m L x X i w j) := by
  dsimp only [chartBit,chartHit,splitMark]
  exact factors_iff _ _ _ _ _ _ _ (Common.eqb_zero_or_one _ _) (frameTest_cases _ _ _ _)
    (pieceBit_cases F _ _ _ _ _ _ _ _ _)

#print axioms chartBit_cases
#print axioms chartBit_iff

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
