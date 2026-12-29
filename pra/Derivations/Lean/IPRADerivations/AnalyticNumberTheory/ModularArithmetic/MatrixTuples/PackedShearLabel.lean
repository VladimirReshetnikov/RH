import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadical
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameProjection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHorizontalIntertwining
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedReduction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTriangularProduct

/-! # Lifting a radical parameter to a shear label

Use the least representatives of R at modulus P and multiply on the
left by W. At a divisor q of P the label reduces to w R, the upper
right block of the diagonal matrix times the radical element. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open ColumnFrames (radicalCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q P m t W R S L N b w T : PTm n}

def shearLabel (q P m t W R : PTm n) := mul P m m t W (changeBase q P m t R)

ipra_subst shearLabel [subst_mul,subst_changeBase]

theorem shearLabel_lt (q m t W R : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] lt (shearLabel q P m t W R) (size P m t) := mul_lt _ _ _ _ _ hP

theorem shearLabel_reduce (W : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] dvd q P)
    (hr : Γ ⊢[PRAAx] lt R (size q m t)) :
    Γ ⊢[PRAAx] changeBase P q m t (shearLabel q P m t W R) ≐
      mul q m m t (changeBase P q m m W) R := by
  have h := le_trans Common.one_le_two hq
  have bound := dvd_le_of_pos hd (Common.pos_of_one_le hP)
  exact (changeBase_mul m m t W (changeBase q P m t R) h hP hd).eqTrans
    (mul_eq _ _ _ _ (.eqRefl _) (changeBase_section h bound hr))

theorem shearLabel_injective (hq : Γ ⊢[PRAAx] le two q)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] dvd q P)
    (hl : Γ ⊢[PRAAx] mul q m m m L (changeBase P q m m W) ≐ unit q m)
    (hr : Γ ⊢[PRAAx] lt R (size q m t)) (hs : Γ ⊢[PRAAx] lt S (size q m t))
    (e : Γ ⊢[PRAAx] changeBase P q m t (shearLabel q P m t W R) ≐
      changeBase P q m t (shearLabel q P m t W S)) :
    Γ ⊢[PRAAx] R ≐ S :=
  frame_cancel hq hl hr hs ((shearLabel_reduce W hq hP hd hr).eqSymm.eqTrans
    (e.eqTrans (shearLabel_reduce W hq hP hd hs)))

theorem diagonal_mul_radicalCode (R : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hb : Γ ⊢[PRAAx] le b N) (hw : Γ ⊢[PRAAx] lt w (size q b b))
    (ht : Γ ⊢[PRAAx] lt T (size q (monus N b) (monus N b))) :
    Γ ⊢[PRAAx] mul q N N N (diagonal q N b (monus N b) w T) (radicalCode q N b R) ≐
      triangular q N b (monus N b) w (mul q b b (monus N b) w R) T := by
  have h := le_trans Common.one_le_two hq
  refine (triangular_product w zero T (unit q b) R (unit q (monus N b)) hq
    (eq_add_of_le hb)).eqTrans ?_
  exact triangular_eq _ _ _ _ (mul_unit hq hw)
    ((add_eq _ _ _ (.eqRefl _) (zero_mul_matrix _ _ _ _ h)).eqTrans
      (add_zero h (mul_lt _ _ _ _ _ h))) (mul_unit hq ht)

theorem diagonal_radical_shearLabel (W : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] dvd q P)
    (hb : Γ ⊢[PRAAx] le b N) (ht : Γ ⊢[PRAAx] lt T (size q (monus N b) (monus N b)))
    (hr : Γ ⊢[PRAAx] lt R (size q b (monus N b))) :
    Γ ⊢[PRAAx] mul q N N N (diagonal q N b (monus N b) (changeBase P q b b W) T)
        (radicalCode q N b R) ≐
      triangular q N b (monus N b) (changeBase P q b b W)
        (changeBase P q b (monus N b) (shearLabel q P b (monus N b) W R)) T := by
  have hw := changeBase_lt (Γ := Γ) P b b W (le_trans Common.one_le_two hq)
  exact (diagonal_mul_radicalCode R hq hb hw ht).eqTrans
    (triangular_eq _ _ _ _ (.eqRefl _) (shearLabel_reduce W hq hP hd hr).eqSymm (.eqRefl _))

#print axioms shearLabel_lt
#print axioms shearLabel_reduce
#print axioms shearLabel_injective
#print axioms diagonal_mul_radicalCode
#print axioms diagonal_radical_shearLabel

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
