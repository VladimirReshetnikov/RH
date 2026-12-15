import IPRADerivations.Algebra.FiniteSeries.DoubleEmbedding
import IPRADerivations.Algebra.FiniteSeries.ShiftedEmbedding
import IPRADerivations.Algebra.FiniteSeries.LinearChain
import IPRADerivations.Algebra.FiniteSeries.SplitChain

/-! # Two successive quadratic extensions of a weighted packet

Write X = Y² + 1 and Y = Z² + 1. Compute the second relation from
the first, then evaluate in order and retract in reverse order.
No irreducibility assumption is needed for these identities. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (doubled_degree)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot subst_weightedRoot)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def quarticEmbedding := coeffChain packedEvalBody packedEvalBody
def quarticRetraction := coeffChain evenRetraction evenRetraction

def quarticData (q p D s t u : PTm n) :=
  pairT (shiftedData q p D s u) (doubleData q (two*D) (shiftedRelation q p D u) s t)
omit [Coefficients] in
ipra_subst quarticData [subst_shiftedData,subst_doubleData,subst_shiftedRelation]

def quarticReturn (q p D S s u : PTm n) :=
  pairT (evenShiftData q (two*D) (shiftedRelation q p D u) s)
    (evenShiftData q D (weightedRoot q p u) S)
omit [Coefficients] in
ipra_subst quarticReturn [subst_evenShiftData,subst_shiftedRelation,subst_weightedRoot]

theorem quartic_split_linear [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients] (q p D S s t u : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D) :
    let R := weightedRoot q p u
    let J := two*D
    let r := shiftedRelation q p D u
    let T := doublePacket q J r s
    let x := quarticData q p D s t u
    let y := quarticReturn q p D S s u
    Γ ⊢[PRAAx] splitCoeffMap quarticEmbedding quarticRetraction q D R S (two*J) T t x y ⋏
      coeffLinear quarticEmbedding quarticRetraction q D R S (two*J) T t x y ⋏
      homNatScale quarticEmbedding q D q (two*J) x := by
  intro R J r T x y
  have pos := le_trans Common.one_le_two hq
  have hJ := doubled_degree D (le_trans Common.one_le_two hD)
  have a := shifted_split_linear q p D S u s hq hD
  have b := double_split_linear q J r s t hq hJ (shifted_relation_lt _ _ _ _ pos)
  have c := monic_eval_scales q J r s (shiftedParameter q p D s u) D pos
  have e := monic_eval_scales q (two*J) T t (doubleParameter q J T t) J pos
  exact .andI (split_coeff_chain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a.andE₁ b.andE₁
    (hom_nat_scale_at _ _ _ _ _ _ one c))
    (.andI (coeff_chain_linear _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a.andE₂ b.andE₂)
      (coeff_chain_scale _ _ _ _ _ _ _ _ _ _ c e))

#print axioms quartic_split_linear

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
