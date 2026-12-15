import IPRADerivations.Algebra.FiniteSeries.EvaluationFixed
import IPRADerivations.Algebra.FiniteSeries.ProductNormalization
import IPRADerivations.Algebra.FiniteSeries.Redilation
import IPRADerivations.Algebra.FiniteSeries.UnitAction

/-! # Extract a dilated factor by multiplying by an inverse

The inverse need only be supported. Divisibility is tested on the
product, which is automatically normalized. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem eval_jet_unit_right (q F R S d N Y A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let V := evalJet q F R S d N Y A
    Γ ⊢[PRAAx] jetMul q F R S N V (jetUnit q F R S N) ≐ V := by
  have pos := le_trans Common.one_le_two hq
  exact (jet_mul_comm _ _ _ _ _ _ _ pos hF).eqTrans
    ((jet_const_mul _ _ _ _ _ _ _ pos).eqTrans (eval_jet_fixed _ _ _ _ _ _ _ _ hq hF hR))

theorem jet_cancel_inverse (q F R S N Y B C : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (unit : Γ ⊢[PRAAx] jetMul q F R S N Y (jetUnit q F R S N) ≐ Y)
    (inv : Γ ⊢[PRAAx] jetMul q F R S N B C ≐ jetUnit q F R S N) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetMul q F R S N Y B) C ≐ Y :=
  (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqTrans
    ((jet_mul_congr _ _ _ _ _ (.eqRefl _) inv).eqTrans unit)

theorem quotient_factor [CoordinateCoefficients] (q F R S p d L Y B C : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le two q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) Y)
    (suppB : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) B)
    (unit : Γ ⊢[PRAAx] jetMul q F R S (wordLength d L) Y (jetUnit q F R S (wordLength d L)) ≐ Y)
    (inv : Γ ⊢[PRAAx] jetMul q F R S (wordLength d L) B C ≐ jetUnit q F R S (wordLength d L))
    (div : Γ ⊢[PRAAx] degreeDivisible p F d L (jetMul q F R S (wordLength d L) Y B)) :
    let N := wordLength d L
    let W := quotientWords p F d L (jetMul q F R S N Y B)
    Γ ⊢[PRAAx] Y ≐ jetMul q F R S N (wordDilation q F d L p (wordTable d L q F W)) C := by
  refine (jet_cancel_inverse _ _ _ _ _ _ _ _ hq hF hR unit inv).eqSymm.eqTrans ?_
  refine jet_mul_congr _ _ _ _ _ (Prf.eqSymm ?_) (.eqRefl _)
  exact redilation _ _ _ _ _ _ _ hp
    (jet_support_mul _ _ _ _ _ _ _ _ _ (word_support_closed _ _) supp suppB)
    (jet_scale_one_product _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)) div

#print axioms eval_jet_unit_right
#print axioms jet_cancel_inverse
#print axioms quotient_factor

end LeanProofs.IPRA.Algebra.FiniteSeries
