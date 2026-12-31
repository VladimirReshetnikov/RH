import IPRADerivations.Combinatorics.FactorialMajorization
import IPRADerivations.Core.SumOrder

/-! # Occupancies of selected rows in a binary matrix

A column containing at most h ones contributes at most min(h,r)
to any r rows. The initial r rows of the column filled from the top
attain this upper bound. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.Combinatorics.Occupancy

open_ipra
open LeanProofs.IPRA.Signum (sg sg_zero)
open FactorialMajorization (factorials excess tail_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : PTm 3} {h f : PTm 2}
variable {N M x y r i j k : PTm n}

def above (m k : PTm n) := sg (monus m k)
ipra_subst above [sg]

def initial (h : PTm 2) : PTm 3 := above (inst2 h (var 1) (var 2)) (var 0)

def active (f : PTm 2) : PTm 2 := above (inst2 f (var 0) (sndT (var 1))) (fstT (var 1))

def masked (A : PTm 3) (f : PTm 2) : PTm 3 :=
  inst3 A (var 0) (var 1) (fstT (var 2)) * inst2 (active f) (var 0) (sndT (var 2))

def binaryColumn (A : PTm 3) (N x j : PTm n) := Fm.all
  (lt (var 0) (Syn.shift N) ⟶ le (inst3 A (var 0) (Syn.shift j) (Syn.shift x)) one)

def admissible (A : PTm 3) (h : PTm 2) (N M x y : PTm n) := Fm.all
  (lt (var 0) (Syn.shift M) ⟶
    binaryColumn A (Syn.shift N) (Syn.shift x) (var 0) ⋏
    le (inst2 (pB A) (var 0) (pairT (Syn.shift N) (Syn.shift x)))
      (inst2 h (var 0) (Syn.shift y)))

ipra_subst binaryColumn
ipra_subst admissible

theorem column (valid : Γ ⊢[PRAAx] admissible A h N M x y) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] binaryColumn A N x j ⋏ le (inst2 (pB A) j (pairT N x)) (inst2 h j y) := by
  ipra_elim valid at j with [hj] using [admissible]

theorem binary_at (binary : Γ ⊢[PRAAx] binaryColumn A N x j) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] le (inst3 A i j x) one := by
  ipra_elim binary at i with [hi] using [binaryColumn]

theorem initial_at (h : PTm 2) (i j y : PTm n) :
    Γ ⊢[PRAAx] inst3 (initial h) i j y ≐ above (inst2 h j y) i := by
  simp only [initial,inst3,subst_above,subst_inst2,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  exact .eqRefl _

theorem active_at (f : PTm 2) (i k x : PTm n) :
    Γ ⊢[PRAAx] inst2 (active f) i (pairT k x) ≐ above (inst2 f i x) k := by
  ipra_eval [active,subst_above]
  change Γ ⊢[PRAAx] above (inst2 f i (sndT (pairT k x))) k ≐ _
  ipra_rw [snd_pair k x]

theorem masked_at (A : PTm 3) (f : PTm 2) (i j x z : PTm n) :
    Γ ⊢[PRAAx] inst3 (masked A f) i j (pairT x z) ≐ inst3 A i j x * inst2 (active f) i z := by
  change Γ ⊢[PRAAx] Syn.subst ![i,j,pairT x z] (masked A f) ≐ _
  simp only [masked,PTm.subst_mul,subst_inst2,subst_inst3,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]
  exact congrMul (congrInst3 A (.eqRefl _) (.eqRefl _) (fst_pair x z))
    (congrInst2 (active f) (.eqRefl _) (snd_pair x z))

theorem prefix_le (f : PTm 2) (x : PTm n) (hr : Γ ⊢[PRAAx] le r N) :
    Γ ⊢[PRAAx] le (ap2 (sumF f) r x) (ap2 (sumF f) N x) :=
  le_congr (.eqRefl _) (SumTactics.sum_split_of_le f hr).eqSymm (le_add_right _ _)

theorem initial_prefix (hr : Γ ⊢[PRAAx] le r (inst2 h j y)) :
    Γ ⊢[PRAAx] inst2 (pB (initial h)) j (pairT r y) ≐ r := by
  refine (pB_at _ _ _ _).eqTrans ?_
  ipra_sum_lin on r [hi] with [hr]
  exact (Fubini.col_pt _ _ _ _).eqTrans ((initial_at _ _ _ _).eqTrans
    (Common.sg_of_one_le (Common.one_le_monus_of_lt _ _ (lt_of_lt_of_le hi hr))))

theorem initial_lower {w : PTm n}
    (hh : Γ ⊢[PRAAx] le w (inst2 h j y)) (hr : Γ ⊢[PRAAx] le w r) :
    Γ ⊢[PRAAx] le w (inst2 (pB (initial h)) j (pairT r y)) := by
  refine le_congr (initial_prefix hh) (pB_at _ _ _ _).eqSymm ?_
  exact le_congr (pB_at _ _ _ _).eqSymm (.eqRefl _) (prefix_le _ _ hr)

theorem masked_column (f : PTm 2) (k z : PTm n)
    (valid : Γ ⊢[PRAAx] admissible A h N M x y) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] le (inst2 (pB (masked A f)) j (pairT N (pairT x (pairT k z))))
      (inst2 (pB (initial h)) j (pairT (ap2 (sumF (active f)) N (pairT k z)) y)) := by
  have col := column valid hj
  apply initial_lower
  · refine le_trans ?_ col.andE₂
    ipra_rw [pB_at,pB_at]
    ipra_sum_lin on N [_hi]
    ipra_rw [Fubini.col_pt,Fubini.col_pt,masked_at,active_at]
    exact le_congr (.eqRefl _) (Common.mul_one_right _) (mul_le_mul_left _ (Common.sg_le_one _))
  · ipra_rw [pB_at]
    have cap := col.andE₁
    ipra_sum_lin on N [hi] with [cap]
    ipra_rw [Fubini.col_pt,masked_at]
    exact le_congr (.eqRefl _) (one_mul _) (mul_le_mul_right _ (binary_at cap hi))

theorem masked_row (A : PTm 3) (f : PTm 2) (i M x z : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB (masked A f)) i (pairT M (pairT x z)) ≐
      inst2 (active f) i z * inst2 (oB A) i (pairT M x) := by
  ipra_rw [oB_at,oB_at]
  ipra_sum_lin on M [_hj]
  ipra_rw [Fubini.row_pt,Fubini.row_pt,masked_at]
  exact mul_comm _ _

#print axioms subst_above
#print axioms subst_binaryColumn
#print axioms subst_admissible
#print axioms column
#print axioms binary_at
#print axioms initial_at
#print axioms active_at
#print axioms masked_at
#print axioms prefix_le
#print axioms initial_prefix
#print axioms initial_lower
#print axioms masked_column
#print axioms masked_row

theorem active_le (f : PTm 2) (N k x : PTm n) :
    Γ ⊢[PRAAx] le (ap2 (sumF (active f)) N (pairT k x)) N := by
  ipra_sum_lin on N [_hi]
  ipra_rw [active_at]
  exact Common.sg_le_one _

theorem weighted_excess (m k : PTm n) :
    Γ ⊢[PRAAx] monus m k + above m k * k ≐ above m k * m := by
  ipra_cases (lt_or_le k m) as [hi,lo]
  · have h := Common.sg_of_one_le (Common.one_le_monus_of_lt _ _ hi)
    unfold above
    ipra_rw [h,one_mul,one_mul,add_comm,← eq_add_of_le (le_of_lt hi)]
  · have e : le m k :: Γ ⊢[PRAAx] monus m k ≐ zero := lo
    unfold above
    ipra_rw [e,sg_zero]
    ipra_ring

theorem selected_sum (A : PTm 3) (N M x k : PTm n) :
    let z := pairT M x
    let w := pairT k z
    Γ ⊢[PRAAx] excess (oB A) N z k + ap2 (sumF (active (oB A))) N w * k ≐
      ap2 (sumF (oB (masked A (oB A)))) N (pairT M (pairT x w)) := by
  dsimp only [excess]
  ipra_sum_lin on N [_hi]
  ipra_rw [tail_at,masked_row,active_at]
  exact weighted_excess _ _

theorem prefix_excess (f : PTm 2) (x k : PTm n) (hr : Γ ⊢[PRAAx] le r N) :
    Γ ⊢[PRAAx] le (ap2 (sumF f) r x) (excess f N x k + r*k) := by
  unfold excess
  refine le_trans ?_ (add_le_add₂ (prefix_le _ _ hr) (le_refl _))
  ipra_sum_lin on r [_hi]
  ipra_rw [tail_at,add_comm]
  exact Common.le_add_monus _ _

/-- Every threshold gives a comparison of the two occupancy profiles. -/
theorem excess_le (k : PTm n) (valid : Γ ⊢[PRAAx] admissible A h N M x y) :
    Γ ⊢[PRAAx] le (excess (oB A) N (pairT M x) k)
      (excess (oB (initial h)) N (pairT M y) k) := by
  let f := oB A
  let z := pairT M x
  let w := pairT k z
  let r := ap2 (sumF (active f)) N w
  apply le_of_add_le_add_right (c := r*k)
  refine le_trans ?_ (prefix_excess _ _ _ (active_le f N k z))
  refine le_congr ((selected_sum A N M x k).eqTrans (fubini _ N M _)).eqSymm
    (fubini _ r M _).eqSymm ?_
  dsimp only [r,w,z,f]
  apply sum_le_params
  ipra_enter [hj] with [valid]
  exact masked_column _ _ _ valid hj

theorem occupancy_le (valid : Γ ⊢[PRAAx] admissible A h N M x y) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] le (inst2 (oB A) i (pairT M x)) M := by
  ipra_rw [oB_at]
  ipra_sum_lin on M [hj] with [valid,hi]
  ipra_rw [Fubini.row_pt]
  exact binary_at (column valid hj).andE₁ hi

theorem initial_le (h : PTm 2) (M y i : PTm n) :
    Γ ⊢[PRAAx] le (inst2 (oB (initial h)) i (pairT M y)) M := by
  ipra_rw [oB_at]
  ipra_sum_lin on M [_hj]
  ipra_rw [Fubini.row_pt, initial_at]
  exact Common.sg_le_one _

/-- The top-filled matrix maximizes the product of row factorials
among binary matrices with the prescribed column capacities. -/
theorem factorial_le (valid : Γ ⊢[PRAAx] admissible A h N M x y) :
    Γ ⊢[PRAAx] le (ap2 (prodF (factorials (oB A))) N (pairT M x))
      (ap2 (prodF (factorials (oB (initial h)))) N (pairT M y)) := by
  apply FactorialMajorization.compare _ _ _ _ _ _ M
  · ipra_enter [hi] with [valid]
    exact occupancy_le valid hi
  · ipra_enter [_hi]
    exact initial_le _ _ _ _
  · ipra_enter [_hi] with [valid]
    exact excess_le _ valid

#print axioms active_le
#print axioms weighted_excess
#print axioms selected_sum
#print axioms prefix_excess
#print axioms excess_le
#print axioms occupancy_le
#print axioms initial_le
#print axioms factorial_le

end LeanProofs.IPRA.Combinatorics.Occupancy
