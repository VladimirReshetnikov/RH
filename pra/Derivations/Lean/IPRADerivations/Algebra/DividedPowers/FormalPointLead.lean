import IPRADerivations.Algebra.DividedPowers.OrdinaryMultipleIteration
import IPRADerivations.Algebra.FiniteSeries.CubicSquareOrder
import IPRADerivations.Algebra.FiniteSeries.CubicFixed
import IPRADerivations.Algebra.FiniteSeries.CubicOrder

/-! # The x-coordinate of the formal point starts with T²

The formal point `(x(T), T)` of `y² + a x y = x + x³` has `x(T)` vanishing
below two (`cubic_iteration_order`) and, by row two of the curve relation,
`x₂ = T₁² = 1`: the terms `a·x·T` and `x³` vanish below three and six. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Coefficients
open TableRing (atLength)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

/-- The formal point satisfies the cubic relation. -/
theorem formal_point_cubic (a : PTm n) :
    Γ ⊢[PRAAx] cubicRelation c.q c.F c.R c.S (succ c.N) (jetConst c.q c.F (succ c.N) a)
      (cubicIteration c.q c.F c.R c.S c.N a c.N) (indeterminateJet c.q c.F c.R c.S (succ c.N)) := by
  have m := multiple_motion c a zero
  ipra_rw [point_iteration_zero,fst_pair,snd_pair] at m using [subst_motionFm]
  exact m.andE₁

/-- Row two of the x-coordinate of the formal point is the unit. -/
theorem formal_x_lead (a : PTm n) (h2 : Γ ⊢[PRAAx] lt two (succ c.N)) :
    Γ ⊢[PRAAx] entry (cubicIteration c.q c.F c.R c.S c.N a c.N) two ≐ coeffUnit c.q c.F c.R c.S := by
  have pos := table_modulus_pos c
  let N := succ c.N
  let mul := jetMul c.q c.F c.R c.S N
  let u := coeffUnit c.q c.F c.R c.S
  let A := jetConst c.q c.F N a
  let U := cubicIteration c.q c.F c.R c.S c.N a c.N
  let T := indeterminateJet c.q c.F c.R c.S N
  have row := cubic_row c.q c.F c.R c.S N A U T two pos (formal_point_cubic c a) h2
  have lowU : Γ ⊢[PRAAx] jetVanish c.q c.F N U two := cubic_iteration_order _ _ _ _ _ _ _ pos
  have lowT : Γ ⊢[PRAAx] jetVanish c.q c.F N T one := jet_monomial_vanish _ _ _ _ _
  have A0 : Γ ⊢[PRAAx] jetVanish c.q c.F N A zero := by
    unfold jetVanish
    ipra_enter [_hi,h0] using [subst_entry,subst_coeffZero]
    exact lt_zero_absurd _ h0
  have h11 : Γ ⊢[PRAAx] one + one ≐ two := by ipra_ring
  have T1 : Γ ⊢[PRAAx] entry T one ≐ u :=
    jet_monomial_hit _ _ _ _ _ _ (lt_of_le_of_lt Common.one_le_two h2) (.eqRefl _)
  have tt : Γ ⊢[PRAAx] entry (mul T T) two ≐ u :=
    (entry_congr (.eqRefl _) h11.eqSymm).eqTrans
      ((jet_mul_leading c.q c.F c.R c.S N T T one one pos lowT lowT (lt_congr h11.eqSymm (.eqRefl _) h2)).eqTrans
        ((mul_pair_congr _ _ _ _ T1 T1).eqTrans (unit_square _ _ _ _ c.hq c.hF c.hR)))
  have aut := jet_vanish_at c.q c.F N (mul (mul A U) T) ((zero + two) + one) two
    (jet_vanish_mul c.q c.F c.R c.S N (mul A U) T (zero + two) one
      (jet_vanish_mul c.q c.F c.R c.S N A U zero two A0 lowU) lowT) h2
    (lt_congr (.eqRefl _) (congrAdd (zero_add two).eqSymm (.eqRefl one)) (lt_self_add two one (le_refl _)))
  have uuu := jet_vanish_at c.q c.F N (mul U (mul U U)) (two + (two + two)) two
    (jet_vanish_mul c.q c.F c.R c.S N U (mul U U) two (two + two) lowU
      (jet_vanish_mul c.q c.F c.R c.S N U U two two lowU lowU)) h2
    (lt_self_add two _ (le_trans Common.one_le_two (le_add_right two two)))
  have lhs : Γ ⊢[PRAAx] coeffAdd c.q c.F (coeffMul c.q c.F c.R c.S u (entry (mul T T) two))
      (coeffMul c.q c.F c.R c.S u (entry (mul (mul A U) T) two)) ≐ u :=
    (sum_congr _ _ ((mul_pair_congr _ _ _ _ (.eqRefl _) tt).eqTrans (unit_square _ _ _ _ c.hq c.hF c.hR))
      (mul_pair_congr _ _ _ _ (.eqRefl _) aut)).eqTrans
      ((sum_congr _ _ (unit_square _ _ _ _ c.hq c.hF c.hR).eqSymm (.eqRefl _)).eqTrans
        ((unit_add_zero _ _ _ _ _ pos).eqTrans (unit_square _ _ _ _ c.hq c.hF c.hR)))
  have fixU := cubic_iteration_fixed c.q c.F c.R c.S c.N a c.N c.hq c.hF c.hR
  have rhs : Γ ⊢[PRAAx] coeffAdd c.q c.F (coeffMul c.q c.F c.R c.S u (entry U two))
      (coeffMul c.q c.F c.R c.S u (entry (mul U (mul U U)) two)) ≐ entry U two :=
    (sum_congr _ _ (.eqRefl _) (mul_pair_congr _ _ _ _ (.eqRefl _) uuu)).eqTrans
      ((unit_add_zero _ _ _ _ _ pos).eqTrans
        ((jet_act_at _ _ _ _ _ _ _ _ h2).eqSymm.eqTrans (entry_congr fixU (.eqRefl _))))
  exact rhs.eqSymm.eqTrans (row.eqSymm.eqTrans lhs)

#print axioms formal_point_cubic
#print axioms formal_x_lead

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
