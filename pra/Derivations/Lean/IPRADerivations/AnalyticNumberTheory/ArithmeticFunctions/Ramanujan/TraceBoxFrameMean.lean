import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxFrame
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxLevelMean

/-! # A finite character mean for a rational frame

The frame has two signed matrices, each with L φ(P) rows and W
columns. Evaluate the character mean using any representatives
of the matrices and input modulo P H D. Its target refers to the
original data. The guard tests integrality at P H, whereas the
conductor conditions on the input use the exact quotient by H. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Algebra
open QuadraticPrincipalIdeal (norm_square)
open LeanProofs.IPRA.Analysis
open FiniteFourier (fractionMean fraction_projection)
open GaussianRationalMetric (distanceBounded)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalNaturalScale (naturalPoint)
open LeanProofs.IPRA.ZB
  (blockAction blockArgs block_mod digitMatrix digitVector digit_matrix digit_vector)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem LevelData.modulus_positive {T P H M l : PTm n} {π : QT n}
    (data : LevelData Γ T P M l π) (hh : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] le one (P*(H*(M*M))) :=
  Common.one_le_mul _ _ data.conductor
    (Common.one_le_mul _ _ hh (Common.one_le_mul _ _ data.positive data.positive))

theorem associate_level (f g : ZB) (N T P H D x : PTm n) (η : QT n) :
    Γ ⊢[PRAAx] Fm.iff (levelAt f g N T (P*(H*D)) x η.re η.im)
      (levelAt f g N T (P*H*D) x η.re η.im) := by
  ipra_rw [mul_assoc P H D] using [Fm.iff,subst_levelAt]
  exact .iffRefl _

def frameEstimate (f g : ZB) (L T P H D x t z : PTm n) (η : QT n) :=
  let N := L*phi P
  let w := arrayArgs T P (H*D) x
  distanceBounded (fractionMean (mixedRe f g) (mixedIm f g) η D (P*H) N w t)
    (naturalPoint z) one (pw D N * unit t)

def frameLaw (f g r s : ZB) (L T P H M l x y t : PTm n) (π : QT n) :=
  let D := M*M
  let η := QT.mul (-ZT.ofNat T) (ZT.ofNat one) π π
  let z := mixedBit f g L T P (H*D) x η
  let b := levelBit f g L T P (H*D) x η
  let C := quotientConditions f g L T P H l x
  Fm.iff (le one z) (C ⋏ levelCondition f g L T P H D x η) ⋏
    frameEstimate r s L T P H D y t z η ⋏
    (C ⟶ frameEstimate r s L T P H D y t b η)

theorem frame_mean (f g r s : ZB) (L T P H M l x y t : PTm n) (π : QT n)
    (hh : Γ ⊢[PRAAx] le one H) (data : LevelData Γ T P M l π)
    (hr : Γ ⊢[PRAAx] ZB.blockMod f r L (phi P) x y (P*(H*(M*M))))
    (hi : Γ ⊢[PRAAx] ZB.blockMod g s L (phi P) x y (P*(H*(M*M)))) :
    Γ ⊢[PRAAx] frameLaw f g r s L T P H M l x y t π := by
  obtain ⟨hp,hm,hn,⟨A,B,hb⟩,⟨e,h,hd⟩,hc,ht⟩ := data
  let η := QT.mul (-ZT.ofNat T) (ZT.ofNat one) π π
  have a := Common.one_le_mul _ _ hm hm
  have b := Common.one_le_mul _ _ hp hh
  have d := norm_square _ _ _ _ hn
  have c := cleared_iff f g L T P H _ l x η hp hh a d hc ht
  have u := (mixedBit_mod f g r s L T P _ x y η hp (Common.one_le_mul _ _ hh a) hr hi).iffTrans
    (associate_level (mixedRe r s) (mixedIm r s) (L*phi P) T P H (M*M) (arrayArgs T P (H*(M*M)) y) η)
  refine .andI (c.iffTrans (.iffAnd (.iffRefl _) (level_condition f g L T P H _ x η hh a d))) ?_
  refine .andI (fraction_projection _ _ _ _ π M (P*H) _ _ t _ A B e h hm b hn hb hd
    (Common.eqb_le_one _ _) u) (.impI ?_)
  refine fraction_projection _ _ _ _ π M (P*H) _ _ t _ A B e h hm.wk b.wk hn.wk hb.wk hd.wk
    (Common.eqb_le_one _ _) (Prf.iffTrans ?_ (c.iffSymm.iffTrans u).wk)
  exact .iffI (.impI (.andI Prf.hyp1 Prf.hyp0)) (.impI Prf.hyp0.andE₂)

def matrixLaw (R S U V f g : ZB) (L W T P H M l p q x y t : PTm n) (π : QT n) :=
  frameLaw (blockAction R f) (blockAction S f) (blockAction U g) (blockAction V g)
    L T P H M l (blockArgs (phi P) W p x) (blockArgs (phi P) W q y) t π

theorem matrix_mean (R S U V f g : ZB) (L W T P H M l p q x y t : PTm n)
    (π : QT n) (hh : Γ ⊢[PRAAx] le one H) (data : LevelData Γ T P M l π)
    (hr : Γ ⊢[PRAAx] ZB.matrixMod R U (L*phi P) W p q (P*(H*(M*M))))
    (hi : Γ ⊢[PRAAx] ZB.matrixMod S V (L*phi P) W p q (P*(H*(M*M))))
    (hv : Γ ⊢[PRAAx] ZB.sameMod f g W x y (P*(H*(M*M)))) :
    Γ ⊢[PRAAx] matrixLaw R S U V f g L W T P H M l p q x y t π := by
  have hk := data.modulus_positive hh
  exact frame_mean _ _ _ _ L T P H M l _ _ t π hh data
    (block_mod R U f g L (phi P) W p q x y _ hk hr hv)
    (block_mod S V f g L (phi P) W p q x y _ hk hi hv)

def digitLaw (R S f : ZB) (L W T P H M l p x t : PTm n) (π : QT n) :=
  let K := P*(H*(M*M))
  matrixLaw R S (digitMatrix R) (digitMatrix S) f (digitVector f) L W T P H M l
    p (pairT K p) x (pairT K x) t π

theorem digit_mean (R S f : ZB) (L W T P H M l p x t : PTm n)
    (π : QT n) (hh : Γ ⊢[PRAAx] le one H) (data : LevelData Γ T P M l π) :
    Γ ⊢[PRAAx] digitLaw R S f L W T P H M l p x t π := by
  have hk := data.modulus_positive hh
  exact matrix_mean R S _ _ f _ L W T P H M l p _ x _ t π hh data
    (digit_matrix R _ W p _ hk) (digit_matrix S _ W p _ hk) (digit_vector f W x _ hk)

#print axioms LevelData.modulus_positive
#print axioms associate_level
#print axioms frame_mean
#print axioms matrix_mean
#print axioms digit_mean

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
