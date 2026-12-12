import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumTorusCycles
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRationalFiniteUpperProduct
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianUniformFiniteSumBound
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootSchedule
import IPRADerivations.Foundations.PowerTactics

/-! One nonzero frequency supplies the quantitative cancellation in
the finite torsion Fourier grid. Every other coordinate retains its
literal, unnormalized finite cycle. -/

set_option autoImplicit false
set_option maxHeartbeats 920000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTorusOffDiagonal

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalFiniteProduct (qprod product_split product_succ offset_at)
open GaussianRationalFiniteUpperProduct (factorsBounded uniform_product_bound)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bounded_product_one_left bounded_product_one_right bound_congr)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianUniformFiniteSumBound (summandsBounded uniform_sum_bound)
open CharacterAdditiveCycleCancellation (additiveCycle nonidentity_additive_cycle_bound)
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootSeparation (separationDenominator separationPrecision)
open TerminalVacuumTorusCycles (cycle data axisBody axis_at factor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def axisCap (P : PTm n) := P*pw (num 3) (num 8)
def charge (P D : PTm n) := P*cyclicProductBudget*separationDenominator P*pw (axisCap P) (pred D)
def precision (P D t : PTm n) := separationPrecision P+(binaryLength (charge P D)+t)

private theorem axis_bound (p P k : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] bounded (additiveCycle p P k) (axisCap P) one := by
  refine uniform_sum_bound CharacterAdditiveCycleCancellation.body P
    (CharacterAdditiveCycleCancellation.data p P k) (pw (num 3) (num 8)) one (le_refl _) ?_
  unfold summandsBounded
  ipra_enter [_panel] with [hP] using [CharacterAdditiveCycleCancellation.subst_data,one]
  let S (a : PTm n) := Syn.shift a
  let j : PTm (n+1) := var 0
  have remBound := le_of_lt (div_mod_at (x := S k*j) (Common.pos_of_one_le hP)).andE₂
  exact bound_congr (CharacterAdditiveCycleCancellation.row_at (S p) (S P) (S k) j).eqSymm
    (.eqRefl _) (.eqRefl _) (CharacterRootWrappedProduct.root_sample_bounded _ _ _ hP remBound)

private theorem body_bound (p P w j : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] bounded (inst2 axisBody j (data p P w)) (axisCap P) one :=
  bound_congr (axis_at p P w j).eqSymm (.eqRefl _) (.eqRefl _) (axis_bound p P (entry w j) hP)

theorem off_diagonal (p P D w i s : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hi : Γ ⊢[PRAAx] lt i D)
    (nonzero : Γ ⊢[PRAAx] le one (rem (entry w i) P))
    (hs : Γ ⊢[PRAAx] le (separationPrecision P) s)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) :
    Γ ⊢[PRAAx] bounded (cycle p P D w) (charge P D) (unit s) := by
  let x := data p P w
  let C := axisCap P
  let m := monus D (succ i)
  let E := P*cyclicProductBudget*separationDenominator P
  have split : Γ ⊢[PRAAx] D ≐ succ i+m := eq_add_of_le hi
  have count : Γ ⊢[PRAAx] pred D ≐ i+m := by
    have tail : Γ ⊢[PRAAx] succ i+m ≐ succ (i+m) := by ipra_ring
    exact (congrPred (split.eqTrans tail)).eqTrans (pred_succ _)
  have unitPower (k : PTm n) : Γ ⊢[PRAAx] pw one k ≐ one := by ipra_pow_eq
  have headRows : Γ ⊢[PRAAx] factorsBounded axisBody i x C one := by
    unfold factorsBounded
    ipra_enter [_index] with [hP] using [C,axisCap,x,TerminalVacuumTorusCycles.subst_data,one]
    exact body_bound (Syn.shift p) (Syn.shift P) (Syn.shift w) (var 0) hP
  have tailRows : Γ ⊢[PRAAx] factorsBounded (offB axisBody) m (pairT (succ i) x) C one := by
    unfold factorsBounded
    ipra_enter [_index] with [hP] using [C,axisCap,x,TerminalVacuumTorusCycles.subst_data,one]
    let S (a : PTm n) := Syn.shift a
    let y := data (S p) (S P) (S w)
    let j : PTm (n+1) := var 0
    exact bound_congr (offset_at axisBody (succ (S i)) j y).eqSymm (.eqRefl _) (.eqRefl _)
      (body_bound (S p) (S P) (S w) (succ (S i)+j) hP)
  have headBound := bound_congr (.eqRefl _) (.eqRefl _) (unitPower i)
    (uniform_product_bound axisBody i x C one (le_refl one) headRows)
  have tailBound := bound_congr (.eqRefl _) (.eqRefl _) (unitPower m)
    (uniform_product_bound (offB axisBody) m (pairT (succ i) x) C one (le_refl one) tailRows)
  have axis : Γ ⊢[PRAAx] bounded (inst2 axisBody i x) E (unit s) :=
    bound_congr (axis_at p P w i).eqSymm (.eqRefl _) (.eqRefl _)
      (nonidentity_additive_cycle_bound p P (entry w i) s hP nonzero hs hp)
  have hU := unit_positive (Γ := Γ) s
  have first := bounded_product_one_left hU headBound axis
  have mid := bound_congr (product_succ axisBody i x).eqSymm (.eqRefl _) (.eqRefl _) first
  have full := bounded_product_one_right hU mid tailBound
  have read := (factor (Γ := Γ) p P D w).eqTrans
    ((GaussianRationalFiniteProduct.product_index_congr axisBody split (.eqRefl _)).eqTrans
      (product_split axisBody (succ i) m x))
  have cost : Γ ⊢[PRAAx] (pw C i*E)*pw C m ≐ charge P D := by
    have e : Γ ⊢[PRAAx] pw C i*pw C m ≐ pw C (pred D) :=
      (pw_add C i m).eqSymm.eqTrans (congrAp2 powF count.eqSymm (.eqRefl C))
    exact (by ipra_ring : Γ ⊢[PRAAx] (pw C i*E)*pw C m ≐ E*(pw C i*pw C m)).eqTrans
      (congrMul (.eqRefl E) e)
  exact bound_congr read.eqSymm cost (.eqRefl _) full

/-- The explicit phase clock makes the off-diagonal torsion cycle
smaller than any prescribed dyadic tolerance. -/
theorem paid (P D w i t p : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hi : Γ ⊢[PRAAx] lt i D)
    (nonzero : Γ ⊢[PRAAx] le one (rem (entry w i) P))
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (precision P D t)) p) :
    Γ ⊢[PRAAx] bounded (cycle p P D w) one (unit t) := by
  let s := precision P D t
  let A := charge P D
  let b := binaryLength A
  have lower : Γ ⊢[PRAAx] le (separationPrecision P) s := le_add_right _ _
  have raw := off_diagonal p P D w i s hP hi nonzero lower hp
  have pay : Γ ⊢[PRAAx] le (A*unit t) (unit s) := by
    have a := mul_le_mul_right (unit t) (binary_length_correct (Γ := Γ) A).andE₁
    exact le_trans (le_congr (.eqRefl _) (pw_add two b t).eqSymm a)
      (GaussianExponentialReference.unit_monotone (le_add_left _ _))
  exact bounded_radius_mono _ _ _ _ _ (unit_positive s) (unit_positive t)
    (le_congr (.eqRefl _) (one_mul _).eqSymm pay) raw

#print axioms off_diagonal
#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTorusOffDiagonal
