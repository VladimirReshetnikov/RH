import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTupleOrbitMotion
import IPRADerivations.Foundations.BoundedInverse

/-! # A list of right periods and a list of conjugations

The two lists consist of distinct tuple ranks. When the function is
the indicator of H, one can take H for the right periods and any
subgroup of the normalizer for the conjugations. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalTranslatedRank

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple
  (total subst_total move move_lt subst_move motion subst_motion motion_lt)
open LeanProofs.IPRA.Foundations.BoundedInverse
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq rationalEq_congr subst_rationalEq)
open RationalDivision (rationalEq_trans)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (colVec colVec_at subst_colVec)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d f z r s u v i j a b x y : PTm n}
  {c H N : PTm 2} {both : Bool}

def orbitChange (both : Bool) (p d f i g : PTm n) :=
  if both then motion p d f i g g else move false p d f i g

theorem subst_orbitChange {m : ℕ} (σ : Fin n → PTm m) (both : Bool) (p d f i g : PTm n) :
    Syn.subst σ (orbitChange both p d f i g) = orbitChange both (Syn.subst σ p)
      (Syn.subst σ d) (Syn.subst σ f) (Syn.subst σ i) (Syn.subst σ g) := by
  cases both <;> simp [orbitChange,subst_motion,subst_move]

/-- Use false for right multiplication and true for conjugation. -/
def orbitFixes (both : Bool) (c H : PTm 2) (p d f z r u : PTm n) :=
  let t := fun a => Syn.shift (Syn.shift a)
  boundedInto H r (total p d f) u ⋏ boundedInjective H r u ⋏
    Fm.all (Fm.all (lt (var 1) (t r) ⟶ lt (var 0) (total (t p) (t d) (t f)) ⟶
      rationalEq (inst2 c (var 0) (t z))
        (inst2 c (orbitChange both (t p) (t d) (t f) (var 0) (inst2 H (var 1) (t u))) (t z))))

ipra_subst orbitFixes [subst_boundedInto,subst_boundedInjective,subst_total,
  Syn.shift_subst,Syn.subst_shift,subst_rationalEq,subst_inst2,subst_orbitChange]

theorem orbitFixes.rank_lt (h : Γ ⊢[PRAAx] orbitFixes both c H p d f z r u)
    (ha : Γ ⊢[PRAAx] lt a r) : Γ ⊢[PRAAx] lt (inst2 H a u) (total p d f) :=
  bounded_into_at H _ _ _ _ h.andE₁ ha

theorem orbitFixes.value (h : Γ ⊢[PRAAx] orbitFixes both c H p d f z r u)
    (ha : Γ ⊢[PRAAx] lt a r) (hi : Γ ⊢[PRAAx] lt i (total p d f)) :
    Γ ⊢[PRAAx] rationalEq (inst2 c i z) (inst2 c (orbitChange both p d f i (inst2 H a u)) z) := by
  have e := h.andE₂.andE₂
  ipra_elims e at [a,i] with [ha,hi] using [subst_total,subst_rationalEq,subst_inst2,subst_orbitChange]

variable (hp : Γ ⊢[PRAAx] le two p)
    (right : Γ ⊢[PRAAx] orbitFixes false c H p d f z r u)
    (normal : Γ ⊢[PRAAx] orbitFixes true c N p d f z s v)
include hp right normal

theorem orbit_shift_entry (hi : Γ ⊢[PRAAx] lt i (total p d f))
    (hx : Γ ⊢[PRAAx] lt x (total p d f)) (hy : Γ ⊢[PRAAx] lt y (total p d f))
    (ha : Γ ⊢[PRAAx] lt a r) (hb : Γ ⊢[PRAAx] lt b s) :
    let m := total p d f
    let mul := move false p d f
    let g := inst2 N b v
    let O := tupleOrbit c p d f z
    Γ ⊢[PRAAx] rationalEq (cell O i (x*m+y)) (cell O i (mul x g*m+mul (mul y (inst2 H a u)) g)) := by
  intro m mul g O
  have hh := orbitFixes.rank_lt right ha
  have hg := orbitFixes.rank_lt normal hb
  have ht := motion_lt hp hi hx hy
  have e := orbit_motion_shift hp hi hx hy hh hg
  refine rationalEq_congr (tupleOrbit_packed c z hp hi hx hy).eqSymm
    ((congrInst2 c e (.eqRefl z)).eqTrans (tupleOrbit_packed c z hp hi
      (move_lt false hp hx hg) (move_lt false hp (move_lt false hp hy hh) hg)).eqSymm) ?_
  exact rationalEq_trans (orbitFixes.value right ha ht)
    (orbitFixes.value normal hb (move_lt false hp ht hh))

theorem orbit_shift_column (hx : Γ ⊢[PRAAx] lt x (total p d f))
    (hy : Γ ⊢[PRAAx] lt y (total p d f)) (ha : Γ ⊢[PRAAx] lt a r) (hb : Γ ⊢[PRAAx] lt b s) :
    let m := total p d f
    let mul := move false p d f
    let g := inst2 N b v
    let O := tupleOrbit c p d f z
    Γ ⊢[PRAAx] matEq (colVec O m (x*m+y)) (colVec O m (mul x g*m+mul (mul y (inst2 H a u)) g)) m one := by
  dsimp only [matEq,matEqRow]
  ipra_enter [hi,hj] with [hp,right,normal,hx,hy,ha,hb] using [subst_orbitFixes,subst_total,
    subst_tupleOrbit,subst_inst2,subst_move,subst_colVec,subst_rationalEq,subst_cell]
  ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_rationalEq,subst_cell]
  exact rationalEq_congr (colVec_at _ _ _ _ hi).eqSymm (colVec_at _ _ _ _ hi).eqSymm
    (orbit_shift_entry hp right normal hi hx hy ha hb)

#print axioms subst_orbitChange
#print axioms orbitFixes.rank_lt
#print axioms orbitFixes.value
#print axioms orbit_shift_entry
#print axioms orbit_shift_column

end LeanProofs.IPRA.Analysis.RationalTranslatedRank
