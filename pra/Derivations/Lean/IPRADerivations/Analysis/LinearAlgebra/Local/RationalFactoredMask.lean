import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixAlgebra
import IPRADerivations.Foundations.BooleanBits

/-! # Combining Boolean masks in rational products

A nested selection multiplies the two bits. The same rule holds for
a product of separately selected factors. This allows a rational
coefficient, an indicator and a weight to share a single mask. -/

set_option autoImplicit false
set_option maxHeartbeats 770000
set_option maxRecDepth 14800

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra

open LeanProofs.IPRA.Foundations.BooleanBits (Bit band band_bit)
open LeanProofs.IPRA.Foundations.BoundedFormulas (and_both)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply)
open RationalDivision (multiply_zero_left multiply_zero_right multiply_rationalEq_congr
  rationalEq_refl rationalEq_multiply_one_left)
open RationalGaussianEmbedding (scalarZero scalarOne)

variable {n : ℕ} {Γ : List (Fm PTm n)} {b u k t x : PTm n}

theorem condVal_band (C x : PTm n) (bb : Γ ⊢[PRAAx] Bit b) :
    Γ ⊢[PRAAx] condVal b (condVal x C scalarZero) scalarZero ≐ condVal (band b x) C scalarZero := by
  ipra_cases bb as [off,on]
  · exact ipra_chain [condVal_zero off,← condVal_zero (mul_eq_zero_of_left off)]
  exact ipra_chain [condVal_one on,← condVal_congr (mul_eq_of_left_one on) (.eqRefl C) (.eqRefl scalarZero)]

theorem multiply_condVal_pair (C D : PTm n) (bb : Γ ⊢[PRAAx] Bit b) (bu : Γ ⊢[PRAAx] Bit u) :
    Γ ⊢[PRAAx] multiply (condVal b C scalarZero) (condVal u D scalarZero) ≐
      condVal (band b u) (multiply C D) scalarZero := by
  ipra_cases bb as [off,on] with [bu]
  · exact ipra_chain [multiply_congr (condVal_zero off) (.eqRefl _),multiply_zero_left _,
      ← condVal_zero (mul_eq_zero_of_left off)]
  ipra_cases bu as [no,yes] with [on]
  · exact ipra_chain [multiply_congr (.eqRefl _) (condVal_zero no),multiply_zero_right _,
      ← condVal_zero (mul_eq_zero_of_right no)]
  exact ipra_chain [multiply_congr (condVal_one on) (condVal_one yes),← condVal_one (and_both on yes)]

theorem factored_mask (C D : PTm n)
    (bb : Γ ⊢[PRAAx] Bit b) (bu : Γ ⊢[PRAAx] Bit u) (bk : Γ ⊢[PRAAx] Bit k)
    (bt : Γ ⊢[PRAAx] Bit t) (bx : Γ ⊢[PRAAx] Bit x) :
    Γ ⊢[PRAAx] multiply (condVal b C scalarZero)
      (multiply (condVal t (condVal x scalarOne scalarZero) scalarZero)
        (condVal u (condVal k D scalarZero) scalarZero)) ≐
      (condVal (band b (band u (band k (band t x)))) (multiply C D) scalarZero) := by
  have tx := band_bit bt bx
  have uk := band_bit bu bk
  have inner := (multiply_congr (condVal_band scalarOne x bt) (condVal_band D k bu)).eqTrans
    (multiply_condVal_pair scalarOne D tx uk)
  have order := (mul_comm (Γ := Γ) (t*x) (u*k)).eqTrans (mul_assoc u k (t*x))
  have val := multiply_rationalEq_congr (rationalEq_refl (Γ := Γ) C) (rationalEq_multiply_one_left D)
  exact ipra_chain [multiply_congr (.eqRefl _) inner,
    multiply_condVal_pair C (multiply scalarOne D) bb (band_bit tx uk),
    condVal_congr (congrMul (.eqRefl b) order) val (.eqRefl scalarZero)]

#print axioms condVal_band
#print axioms multiply_condVal_pair
#print axioms factored_mask

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
