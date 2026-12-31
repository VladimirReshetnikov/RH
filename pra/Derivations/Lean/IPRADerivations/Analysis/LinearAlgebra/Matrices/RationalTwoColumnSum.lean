import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScalarOrder
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixAlgebra
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSingleRaw

/-! # Change in a rational sum when two columns change

With a fixed term program F, replacing the matrix parameter from x
to y can affect just two columns i,j. The difference between sums is
then the difference between the two corresponding pairs. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalTwoColumnSum

open_ipra
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (add subst_add)
open RationalDivision (subtract subst_subtract rationalEq_of_eq rationalEq_trans)
open RationalFiniteSum (subst_sum)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalGaussianRealPart (rational_sum_zero)
open RationalMatrixAlgebra (isEq isEq_of_eq isEq_of_ne condVal condVal_one condVal_zero subst_isEq subst_condVal)
open RationalScalarRing
open RationalSumSingle (supportedAt sum_single_raw)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {N i j r x y : PTm n}

def away (F : PTm 2) (N i j x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (Syn.shift i ≐ var 0) ⟶
    neg (Syn.shift j ≐ var 0) ⟶ rationalEq (inst2 F (var 0) (Syn.shift x)) (inst2 F (var 0) (Syn.shift y)))

ipra_subst away [Syn.shift_subst,Syn.subst_shift,subst_rationalEq,subst_inst2]

theorem away_at (h : Γ ⊢[PRAAx] away F N i j x y) (hr : Γ ⊢[PRAAx] lt r N)
    (hi : Γ ⊢[PRAAx] neg (i ≐ r)) (hj : Γ ⊢[PRAAx] neg (j ≐ r)) :
    Γ ⊢[PRAAx] rationalEq (inst2 F r x) (inst2 F r y) := by
  ipra_elim h at r with [hr,hi,hj] using [away,subst_rationalEq,subst_inst2]

def delta (F : PTm 2) (x y r : PTm n) := subtract (inst2 F r y) (inst2 F r x)
def spike (F : PTm 2) : PTm 2 :=
  let xy := sndT (var 1)
  condVal (isEq (fstT (var 1)) (var 0)) (delta F (fstT xy) (sndT xy) (var 0)) scalarZero

def offsetSum (F : PTm 2) (N i x y : PTm n) :=
  RationalFiniteSum.sum (spike F) N (pairT i (pairT x y))

ipra_subst delta [subst_subtract,subst_inst2]
ipra_subst offsetSum [subst_sum]

theorem spike_at (F : PTm 2) (x y i r : PTm n) :
    Γ ⊢[PRAAx] inst2 (spike F) r (pairT i (pairT x y)) ≐
      condVal (isEq i r) (delta F x y r) scalarZero := by
  change Γ ⊢[PRAAx] Syn.subst ![r,pairT i (pairT x y)] (spike F) ≐ _
  simp only [spike,subst_condVal,subst_isEq,subst_delta,subst_scalarZero,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_condVal,subst_isEq,subst_delta]

theorem offsetSum_at (F : PTm 2) (x y : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rationalEq (offsetSum F N i x y) (delta F x y i) := by
  refine rationalEq_trans (sum_single_raw _ _ _ _ hi ?_)
    (rationalEq_of_eq ((spike_at _ _ _ _ _).eqTrans (condVal_one (isEq_of_eq (.eqRefl _)))))
  unfold supportedAt
  ipra_enter [_hr,ne] using [subst_inst2,subst_scalarZero]
  exact (spike_at _ _ _ _ _).eqTrans (condVal_zero (isEq_of_ne (Order.ne_symm ne)))

theorem contribution (h : Γ ⊢[PRAAx] away F N i j x y)
    (hne : Γ ⊢[PRAAx] neg (i ≐ j)) (hr : Γ ⊢[PRAAx] lt r N) :
    Γ ⊢[PRAAx] rationalEq (delta F x y r)
      (add (inst2 (spike F) r (pairT i (pairT x y))) (inst2 (spike F) r (pairT j (pairT x y)))) := by
  ipra_rw [spike_at F x y i r,spike_at F x y j r] using [subst_rationalEq,subst_add]
  ipra_cases (eq_or_ne i r) as [hit,miss] with [h,hne,hr]
  · have off : _ ⊢[PRAAx] neg (j ≐ r) := .impI (hne.wk.impE (hit.wk.eqTrans Prf.hyp0.eqSymm))
    apply derive
    rw [value_add,exactEq (condVal_one (isEq_of_eq hit)),exactEq (condVal_zero (isEq_of_ne off)),
      value_zero,_root_.add_zero]
  ipra_cases (eq_or_ne j r) as [hit,other] with [h,miss,hr]
  · apply derive
    rw [value_add,exactEq (condVal_zero (isEq_of_ne miss)),exactEq (condVal_one (isEq_of_eq hit)),
      value_zero,_root_.zero_add]
  · apply derive
    rw [value_add,exactEq (condVal_zero (isEq_of_ne miss)),exactEq (condVal_zero (isEq_of_ne other))]
    ipra_scalar_norm [delta]
    rw [sound (away_at h hr miss other)]
    ring

theorem value_sum_succ (F : PTm 2) (r x : PTm n) :
    value Γ (RationalFiniteSum.sum F (succ r) x) =
      value Γ (RationalFiniteSum.sum F r x) + value Γ (inst2 F r x) :=
  exactEq (RationalFiniteSum.sum_succ F r x)

theorem offsetSum_step
    (prev : Γ ⊢[PRAAx] rationalEq (subtract (RationalFiniteSum.sum F r y) (RationalFiniteSum.sum F r x))
      (add (offsetSum F r i x y) (offsetSum F r j x y)))
    (last : Γ ⊢[PRAAx] rationalEq (delta F x y r)
      (add (inst2 (spike F) r (pairT i (pairT x y))) (inst2 (spike F) r (pairT j (pairT x y))))) :
    Γ ⊢[PRAAx] rationalEq (subtract (RationalFiniteSum.sum F (succ r) y) (RationalFiniteSum.sum F (succ r) x))
      (add (offsetSum F (succ r) i x y) (offsetSum F (succ r) j x y)) := by
  have ha := sound prev
  have hb := sound last
  apply derive
  ipra_scalar_norm [offsetSum,delta,value_sum_succ] at ha hb ⊢
  linear_combination ha + hb

theorem offsetSum_difference (h : Γ ⊢[PRAAx] away F N i j x y) (hne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] rationalEq (subtract (RationalFiniteSum.sum F N y) (RationalFiniteSum.sum F N x))
      (add (offsetSum F N i x y) (offsetSum F N j x y)) := by
  ipra_induct_upto N (trivial) using [subst_rationalEq,subst_subtract,subst_add,subst_sum,subst_offsetSum]
  · apply derive
    unfold offsetSum
    ipra_scalar_norm
    simp only [exactEq (rational_sum_zero (Γ := Γ) _ _),value_zero,_root_.sub_self,_root_.add_zero]
  · ipra_step [ih,hr] with [h,hne] using [subst_rationalEq,subst_subtract,subst_add,subst_sum,subst_offsetSum,subst_away]
    exact offsetSum_step ih (contribution h hne hr)

theorem difference (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (hne : Γ ⊢[PRAAx] neg (i ≐ j)) (h : Γ ⊢[PRAAx] away F N i j x y) :
    Γ ⊢[PRAAx] rationalEq (subtract (RationalFiniteSum.sum F N y) (RationalFiniteSum.sum F N x))
      (subtract (add (inst2 F i y) (inst2 F j y)) (add (inst2 F i x) (inst2 F j x))) := by
  apply derive
  rw [sound (offsetSum_difference h hne),value_add,sound (offsetSum_at _ _ _ hi),sound (offsetSum_at _ _ _ hj)]
  ipra_scalar_norm [delta]
  ring

#print axioms subst_away
#print axioms subst_delta
#print axioms subst_offsetSum
#print axioms away_at
#print axioms spike_at
#print axioms offsetSum_at
#print axioms contribution
#print axioms value_sum_succ
#print axioms offsetSum_step
#print axioms offsetSum_difference
#print axioms difference

end LeanProofs.IPRA.Analysis.RationalTwoColumnSum
