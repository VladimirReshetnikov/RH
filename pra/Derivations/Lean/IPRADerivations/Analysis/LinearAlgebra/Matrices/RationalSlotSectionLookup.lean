import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalShiftedTraceEntry
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotImage
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotSection

/-! # Shifted trace differences along one tensor slot

Fix the digits on either side of the slot. Each column of the resulting
section reads a trace difference at the corresponding simultaneous index. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open GaussianPolynomialDeterminantTerms (cell)
open RationalArgmin (rationalEq)
open RationalDivision (rationalEq_trans)
open RationalTensorPower (slotSection slotSection_at tensorSlot_size)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f j r t v : PTm n}

theorem slotSection_total (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f) :
    let M := Tuple.total q d one
    let a := pw M j
    let b := pw M (monus f (succ j))*Tuple.total p d f
    Γ ⊢[PRAAx] Simultaneous.total q p d f ≐ a*(M*b) :=
  ipra_chain [Simultaneous.total_product d f hq hp,
    congrMul (Tuple.total_power d f hq) (.eqRefl (Tuple.total p d f)),
    tensorSlot_size (Tuple.total q d one) (Tuple.total p d f) hj]

theorem shiftedSection_at (l s X Y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (hv : Γ ⊢[PRAAx] lt v (Tuple.total q d one)) :
    let M := Tuple.total q d one
    let a := pw M j
    let b := pw M (monus f (succ j))*Tuple.total p d f
    let D := leftSlotRows q p d f (shiftedColumn q p d f l X) (shiftedColumn q p d f s Y) one
    Γ ⊢[PRAAx] rationalEq (cell (slotSection D one a M b r t) zero v)
      (shiftedTraceDifference q p d f l s X Y (leftSlotIndex q p d f (r*(M*b)+(v*b+t)))) := by
  intro M a b D
  have idx := lt_congr (.eqRefl _) (slotSection_total (d := d) hq hp hj).eqSymm
    (Order.mul_add_lt_mul hr (Order.mul_add_lt_mul hv ht))
  exact rationalEq_trans (slotSection_at D hr ht (le_refl one) hv)
    (leftSlotRows_shifted l s X Y hq hp idx)

#print axioms slotSection_total
#print axioms shiftedSection_at

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
