import IPRADerivations.Algebra.DividedPowers.CurveIntegerRescale

/-! # Read a rescaled integer theta identity at any derivative

Multiplication by a coefficient power and reduction of a signed pair
both give codes fixed by the coefficient unit. The equality of classes
therefore gives equality of the computed entries. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

theorem integer_rescale_entry (b : ℕ) (z C H i : PTm n)
    (hi : Γ ⊢[PRAAx] le i c.N)
    (eq : let d := atLength c (succ c.N)
      rescaleHom d z (ofTable d (sequence readT (succ c.N) H)) =
        ofTable d (integerColumn b readT c.q c.F c.R c.S c.N C)) :
    Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S (coeffPower c.q c.F c.R c.S z i) (inst2 readT i H) ≐
      pairImage c.q c.F c.R c.S (entry (integerTheta b C c.N) i) := by
  let d := atLength c (succ c.N)
  have live := Common.lt_succ_of_le hi
  have e := (of_table_eq d).mp eq
  have row := (jet_act_at _ _ _ _ _ _ _ _ live).eqSymm.eqTrans
    ((entry_congr e (.eqRefl _)).eqTrans (jet_act_at _ _ _ _ _ _ _ _ live))
  have left := (jet_rescale_at c.q c.F c.R c.S _ z _ _ live).eqTrans
    (mul_pair_congr _ _ _ _ (.eqRefl _) (sequence_decode readT (x := H) live))
  have right := (integer_column_at b readT c.q c.F c.R c.S c.N C i hi).eqTrans
    (pair_image_congr _ _ _ _ (sequence_decode readT live).eqSymm)
  refine ((FixedCoefficient.power c z i).mul _).eqSymm.eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) left.eqSymm).eqTrans (row.eqTrans ?_)
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) right).eqTrans (pair_image_fixed c _)

#print axioms integer_rescale_entry

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
