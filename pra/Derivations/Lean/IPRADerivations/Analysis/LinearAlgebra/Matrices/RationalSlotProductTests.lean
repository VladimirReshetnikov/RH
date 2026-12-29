import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotOperators
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTransportedAction

/-! # Mixed trace tests from products on the original action spaces

Test the powers on each action space before transporting its mark.
Intertwining the two inclusions suffices to identify the products
with the compressions of the common operators. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open RationalArgmin (rationalEq_congr subst_rationalEq)
open RationalCyclicAction (sameProjectedTraces subst_projectedTrace power subst_power)
open RationalEqualizerTrace (mixedOperator mixedOperator_of_intertwining mixedTests transport
  subst_transport compare_mixedOperators)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c U V : PTm 2}
  {q p d f w H J r s x y Z B A T C D E F A₁ T₁ A₂ T₂ m N K i j : PTm n}

def lifts (A T C D A₁ T₁ m r : PTm n) :=
  matEq (matMul D C r m r) (identityMat r) r r ⋏
  matEq (matMul A C m m r) (matMul C A₁ m r r) m r ⋏
  matEq (matMul T C m m r) (matMul C T₁ m r r) m r

def slotProductAt (U V : PTm 2) (q p d f Z A₁ T₁ A₂ T₂ r s x y i K : PTm n) :=
  let product (L R k : PTm n) :=
    let b := Syn.shift k
    matMul (power (Syn.shift L) b (Syn.shift i)) (power (Syn.shift R) b (succ (var 0))) b b b
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    slotOperatorRows U V (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (Syn.shift Z)
      (product A₁ T₁ r) (product A₂ T₂ s) (Syn.shift r) (Syn.shift s) (Syn.shift x) (Syn.shift y))

def slotProductRows (U V : PTm 2) (q p d f Z A₁ T₁ A₂ T₂ r s x y N K : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    slotProductAt U V (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (Syn.shift Z)
      (Syn.shift A₁) (Syn.shift T₁) (Syn.shift A₂) (Syn.shift T₂)
      (Syn.shift r) (Syn.shift s) (Syn.shift x) (Syn.shift y) (var 0) (Syn.shift K))

ipra_subst lifts [subst_matEq,subst_matMul,subst_identityMat]
ipra_subst slotProductAt [Syn.subst_shift,Syn.shift_subst,subst_slotOperatorRows,subst_matMul,subst_power]
ipra_subst slotProductRows [Syn.subst_shift,Syn.shift_subst,subst_slotProductAt]

theorem slotProductRows_at
    (rows : Γ ⊢[PRAAx] slotProductRows U V q p d f Z A₁ T₁ A₂ T₂ r s x y N K)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] slotOperatorRows U V q p d f Z
      (matMul (power A₁ r i) (power T₁ r (succ j)) r r r)
      (matMul (power A₂ s i) (power T₂ s (succ j)) s s s) r s x y := by
  ipra_elim rows at i with [hi] using [slotProductRows,subst_slotProductAt]
    at j with [hj] using [slotProductAt,subst_slotOperatorRows,subst_matMul,subst_power]

theorem lifted_product_trace (H i j : PTm n)
    (h : Γ ⊢[PRAAx] lifts A T C D A₁ T₁ m r) :
    Γ ⊢[PRAAx] matTrace (matMul (matMul (power A₁ r i) (power T₁ r j) r r r) H r r r) r ≐
      matTrace (matMul (mixedOperator A T C D m r i j) H r r r) r := by
  ipra_obtain ⟨ret,ac,tc⟩ := h
  exact (matTrace_congr_matEq (matMul_congr_left H r r r
    (mixedOperator_of_intertwining i j ret ac tc))).eqSymm

theorem mixedTests_of_slotProducts
    (data : Γ ⊢[PRAAx] slotComparison c U V q p d f w H J r s x y Z B)
    (rows : Γ ⊢[PRAAx] slotProductRows U V q p d f Z A₁ T₁ A₂ T₂ r s x y N K)
    (left : Γ ⊢[PRAAx] lifts A T C D A₁ T₁ m r)
    (right : Γ ⊢[PRAAx] lifts A T E F A₂ T₂ m s) :
    Γ ⊢[PRAAx] mixedTests A T (transport C H D m r) (transport E J F m s) m N K := by
  unfold mixedTests sameProjectedTraces
  ipra_enter [hi,hj] with [data,rows,left,right] using [subst_slotComparison,subst_slotProductRows,
    subst_lifts,subst_rationalEq,subst_projectedTrace,subst_matMul,subst_transport,subst_power]
  have eq := compare_slot_operators data (slotProductRows_at rows hi hj)
  exact compare_mixedOperators (rationalEq_congr (lifted_product_trace _ _ _ left)
    (lifted_product_trace _ _ _ right) eq)

#print axioms slotProductRows_at
#print axioms lifted_product_trace
#print axioms mixedTests_of_slotProducts

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
