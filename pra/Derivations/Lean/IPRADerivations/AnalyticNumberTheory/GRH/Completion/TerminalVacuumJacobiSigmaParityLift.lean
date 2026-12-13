import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityLinear

/-! Read a common finite family at several projections of a packed parameter without changing its represented sum. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityLift

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast addF addData add_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm cross_refl cross_data_congr)
open GaussianNameRingLaws (negativeF negativeData negative_fast)
open GaussianNamedFiniteProductFamily (regularRows regular_at)
open GaussianNamedFiniteProductFamilyCongruence (equalRows)
open GaussianNamedFiniteSumFamily (nameF data regular)
open GaussianNamedFiniteSumFamilyCongruence (family_sum_cross)
open TerminalVacuumJacobiSigmaParityMinor (minorF minor)
open GaussianNamedFiniteSumFamilyMultiply (subst_inst1)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def liftRow (t : PTm 2) (p : PTm 1) : PTm 2 :=
  inst2 t (var 0) (inst1 p (var 1))

theorem lift_at (t : PTm 2) (p : PTm 1) (i z : PTm n) :
    inst2 (liftRow t p) i z = inst2 t i (inst1 p z) := by
  simp only [liftRow,inst2,Syn.subst_subst]
  congr 1
  funext j
  fin_cases j
  · rfl
  · exact subst_inst1 ![i,z] p (var 1)

theorem inst_congr (t : PTm 2) (i : PTm n) {x y : PTm n} (e : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] inst2 t i x ≐ inst2 t i y :=
  (toPR_eq t ![i,x]).eqSymm.eqTrans
    ((congrAp2 (PTm.toPR t) (.eqRefl i) e).eqTrans (toPR_eq t ![i,y]))

theorem lift_code (t : PTm 2) (p : PTm 1) (i z x : PTm n)
    (e : Γ ⊢[PRAAx] inst1 p z ≐ x) :
    Γ ⊢[PRAAx] inst2 (liftRow t p) i z ≐ inst2 t i x := by
  rw [lift_at]
  exact inst_congr _ _ e

theorem point_congr (f : PR 2) {x y : PTm n} (e : Γ ⊢[PRAAx] x ≐ y) (h : Γ ⊢[PRAAx] pointCN f x) :
    Γ ⊢[PRAAx] pointCN f y := by
  ipra_eqSubsts (pointCN f (var 0) : Fm PTm 1) with [e] from h

theorem lift_regular (f : PR 2) (t : PTm 2) (p : PTm 1) (N z x : PTm n)
    (e : Γ ⊢[PRAAx] inst1 p z ≐ x) (h : Γ ⊢[PRAAx] regularRows f t N x) :
    Γ ⊢[PRAAx] regularRows f (liftRow t p) N z := by
  unfold regularRows
  ipra_enter [hi] with [e,h] using [subst_inst1]
  exact point_congr f (lift_code _ _ _ _ _ e).eqSymm (regular_at _ _ _ _ _ h hi)

theorem lift_sum (f : PR 2) (t : PTm 2) (p : PTm 1) (N z x : PTm n)
    (e : Γ ⊢[PRAAx] inst1 p z ≐ x) (h : Γ ⊢[PRAAx] regularRows f t N x) :
    Γ ⊢[PRAAx] crossEquivalent (nameF f (liftRow t p)) (nameF f t) (data N z) (data N x) := by
  apply family_sum_cross
  unfold equalRows
  ipra_enter [hi] with [e,h] using [subst_inst1]
  exact cross_data_congr _ _ _ _ _ _ (lift_code _ _ _ _ _ e).eqSymm (.eqRefl _)
    (cross_refl _ _ (regular_at _ _ _ _ _ h hi))

def four (x y d e : PTm n) := pairT (pairT x y) (pairT d e)
ipra_subst four
def a : PTm 1 := fstT (fstT (var 0))
def b : PTm 1 := sndT (fstT (var 0))
def c : PTm 1 := fstT (sndT (var 0))
def d : PTm 1 := sndT (sndT (var 0))

theorem get_a (x y v w : PTm n) : Γ ⊢[PRAAx] inst1 a (four x y v w) ≐ x := by
  simp only [inst1,a,subst_fstT,Syn.subst_var,Matrix.cons_val_zero]
  exact (congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)
theorem get_b (x y v w : PTm n) : Γ ⊢[PRAAx] inst1 b (four x y v w) ≐ y := by
  simp only [inst1,b,subst_sndT,subst_fstT,Syn.subst_var,Matrix.cons_val_zero]
  exact (congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)
theorem get_c (x y v w : PTm n) : Γ ⊢[PRAAx] inst1 c (four x y v w) ≐ v := by
  simp only [inst1,c,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero]
  exact (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)
theorem get_d (x y v w : PTm n) : Γ ⊢[PRAAx] inst1 d (four x y v w) ≐ w := by
  simp only [inst1,d,subst_sndT,Syn.subst_var,Matrix.cons_val_zero]
  exact (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)

#print axioms lift_at
#print axioms inst_congr
#print axioms lift_code
#print axioms point_congr
#print axioms lift_regular
#print axioms lift_sum
#print axioms get_a
#print axioms get_b
#print axioms get_c
#print axioms get_d

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityLift
