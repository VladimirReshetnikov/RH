import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.ControlledVariation
import IPRADerivations.Core.SumTactics

/-! # Combining variation bounds for indicator terms

The change of a product is bounded by changing one factor at a time.
A conjunction therefore spends at most the two allowances together.
Complementation preserves the same allowance. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RowVariation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open NaturalDistance

theorem product_change {n : ℕ} {Γ : List (Fm PTm n)} (a d : PTm n) {b c : PTm n}
    (hb : Γ ⊢[PRAAx] le b one) (hc : Γ ⊢[PRAAx] le c one) :
    Γ ⊢[PRAAx] le (absd (a*c) (b*d)) (absd a b + absd c d) := by
  refine le_trans (absd_triangle _ (b*c) _) (Common.add_le_add ?_ ?_)
  · exact le_congr ((absd_scale_eq c a b).eqSymm.eqTrans
      (absd_congr (mul_comm c a) (mul_comm c b))) (one_mul _) (mul_le_mul_right _ hc)
  · exact le_congr (absd_scale_eq b c d).eqSymm (one_mul _) (mul_le_mul_right _ hb)

variable {M : PRAModel} {x : M.V} {f g a b : PTm 2} {N y : PTm 1}

theorem controls.mul (hf : controls M x f g N y) (ha : controls M x a b N y)
    (bf : ∀ i, le i N ∈ theory M x → le (inst2 f i y) one ∈ theory M x)
    (ba : ∀ i, le i N ∈ theory M x → le (inst2 a i y) one ∈ theory M x) :
    controls M x (f * a) (g + b) N y := by
  intro i hi
  have fit : le i N ∈ theory M x := ipra_fact [hi] => le_of_lt (a := i) hi
  simp only [SumTactics.inst2_mul,SumTactics.inst2_add]
  ipra_derive [sf := hf i hi,sa := ha i hi,right := bf (succ i) hi,left := ba i fit]
  refine le_trans (add_le_add_right _ (product_change _ _ right left))
    (le_congr ?_ (.eqRefl _) (Common.add_le_add sf sa))
  ipra_ring

theorem controls.complement (hf : controls M x f g N y) :
    controls M x (monus one f) g N y := by
  intro i hi
  simp only [SumTactics.inst2_monus,SumTactics.inst2_one]
  ipra_derive [step := hf i hi]
  exact le_trans (add_le_add_right _ (absd_monus_left one _ _)) step

#print axioms product_change
#print axioms controls.mul
#print axioms controls.complement

end LeanProofs.IPRA.Analysis.RowVariation
