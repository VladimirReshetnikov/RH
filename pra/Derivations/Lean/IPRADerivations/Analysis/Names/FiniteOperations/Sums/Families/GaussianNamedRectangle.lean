import IPRADerivations.Analysis.Names.FiniteOperations.Sums.Families.GaussianNamedFiniteSumFamily
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFubini
import IPRADerivations.Core.LogicTactics

/-! # Exact samples of rectangular sums of Gaussian names

The inner term reads index i with data (j,x). The two summation
orders charge the same precision increments in opposite order. The
result at each precision is the same rational code, even for raw
input samples or when either dimension is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianNamedRectangle

open_ipra

open GaussianFastValueCut (exponent subst_exponent)
open GaussianNamedFiniteSumFamily (nameF body data finite observation term_at sample_at)
open GaussianNameEquivalence (crossEquivalent transport_by_sample_eq)
open GaussianRationalFiniteSum (sum sum_index_congr)
open GaussianRationalFubini (columnFirst columnBody columnSumBody column_entry column_sum_at
  rowFirst rowBody rowSumBody row_entry row_sum_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def flip (t : PTm 2) : PTm 2 :=
  inst2 t (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

def outer : PTm 2 := data (fstT (var 1)) (pairT (var 0) (sndT (var 1)))
def rectangleF (f : PR 2) (t : PTm 2) := nameF (nameF f t) outer
def clock (N K j : PTm n) := exponent N (exponent K j)
ipra_subst clock [subst_exponent]

theorem outer_at (j N p : PTm n) :
    Γ ⊢[PRAAx] inst2 outer j (pairT N p) ≐ data N (pairT j p) := by
  simp only [outer,inst2,GaussianNamedFiniteSumFamily.subst_data,subst_fstT,subst_sndT,
    subst_pairT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrPairT (fst_pair _ _) (congrPairT (.eqRefl _) (snd_pair _ _))

def matrix (f : PR 2) (t : PTm 2) : PTm 3 :=
  ap2 f (fstT (var 2)) (inst2 t (var 0) (pairT (var 1) (sndT (var 2))))

theorem matrix_at (f : PR 2) (t : PTm 2) (i u j x : PTm n) : Γ ⊢[PRAAx]
    inst3 (matrix f t) i u (pairT j x) ≐ ap2 f j (inst2 t i (pairT u x)) := by
  simp only [inst3,matrix,subst_ap2,subst_inst2,subst_fstT,subst_pairT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  exact congrAp2 _ (fst_pair _ _) (congrInst2 t (.eqRefl _) (congrPairT (.eqRefl _) (snd_pair _ _)))

theorem flip_at (t : PTm 2) (i u x : PTm n) :
    Γ ⊢[PRAAx] inst2 (flip t) u (pairT i x) ≐ inst2 t i (pairT u x) := by
  change Γ ⊢[PRAAx] Syn.subst ![u,pairT i x] (flip t) ≐ _
  simp only [flip,subst_inst2,subst_fstT,subst_pairT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrInst2 t (fst_pair _ _) (congrPairT (.eqRefl _) (snd_pair _ _))

theorem after (N K j : PTm n) : Γ ⊢[PRAAx] le j (clock N K j) :=
  le_trans (le_add_right _ _) (le_add_right _ _)

theorem column (f : PR 2) (t : PTm 2) (N u j x : PTm n) :
    Γ ⊢[PRAAx] sum (columnBody (matrix f t)) N (pairT u (pairT j x)) ≐
      finite f t j N (pairT u x) := by
  unfold finite
  apply GaussianRationalFiniteSum.sum_congr_bounded
  unfold GaussianRationalFiniteSum.termsEqual
  ipra_enter [_ht]
  ipra_scope i sh Δ
  have e := (column_entry (Γ := Δ) (matrix f t) i (sh u) (pairT (sh j) (sh x))).eqTrans
    (matrix_at _ _ _ _ _ _)
  simp only [GaussianRationalFubini.column_body_at] at e
  exact e.eqTrans (term_at f t i (sh j) (pairT (sh u) (sh x))).eqSymm

theorem read (f : PR 2) (t : PTm 2) (N u j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (columnSumBody (matrix f t)) u (pairT N (pairT (exponent N j) x)) ≐
      inst2 (body (nameF f t) outer) u (pairT j (pairT N x)) := by
  refine (column_sum_at _ _ _ _).eqTrans ((column f t N u (exponent N j) x).eqTrans ?_)
  refine (sample_at f t j N (pairT u x)).eqSymm.eqTrans ?_
  exact (congrAp2 (nameF f t) (.eqRefl _) (outer_at u N x).eqSymm).eqTrans
    (term_at (nameF f t) outer _ _ _).eqSymm

theorem nested (f : PR 2) (t : PTm 2) (N K j x : PTm n) :
    Γ ⊢[PRAAx] columnFirst (matrix f t) N K (pairT (clock N K j) x) ≐
      ap2 (rectangleF f t) j (data K (pairT N x)) := by
  refine Prf.eqTrans ?_ (sample_at (nameF f t) outer j K (pairT N x)).eqSymm
  unfold columnFirst observation finite clock
  apply GaussianRationalFiniteSum.sum_congr_bounded
  unfold GaussianRationalFiniteSum.termsEqual
  ipra_enter [_hu] using [subst_exponent]
  ipra_scope u sh Δ
  have e := read (Γ := Δ) f t (sh N) u (exponent (sh K) (sh j)) (sh x)
  simp only [GaussianRationalFubini.column_sum_body_at] at e
  exact e

private theorem row (f : PR 2) (t : PTm 2) (K i j x : PTm n) :
    Γ ⊢[PRAAx] sum (rowBody (matrix f t)) K (pairT i (pairT j x)) ≐
      finite f (flip t) j K (pairT i x) := by
  unfold finite
  apply GaussianRationalFiniteSum.sum_congr_bounded
  unfold GaussianRationalFiniteSum.termsEqual
  ipra_enter [_hu]
  ipra_scope u sh Δ
  have e := (row_entry (Γ := Δ) (matrix f t) (sh i) u (pairT (sh j) (sh x))).eqTrans
    (matrix_at _ _ _ _ _ _)
  simp only [GaussianRationalFubini.row_body_at] at e
  exact e.eqTrans ((congrAp2 f (.eqRefl _) (flip_at t _ _ _).eqSymm).eqTrans
    (term_at f (flip t) u (sh j) (pairT (sh i) (sh x))).eqSymm)

private theorem read_backwards (f : PR 2) (t : PTm 2) (K i j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowSumBody (matrix f t)) i (pairT K (pairT (exponent K j) x)) ≐
      inst2 (body (nameF f (flip t)) outer) i (pairT j (pairT K x)) := by
  refine (row_sum_at _ _ _ _).eqTrans ((row f t K i (exponent K j) x).eqTrans ?_)
  refine (sample_at f (flip t) j K (pairT i x)).eqSymm.eqTrans ?_
  exact (congrAp2 (nameF f (flip t)) (.eqRefl _) (outer_at i K x).eqSymm).eqTrans
    (term_at (nameF f (flip t)) outer _ _ _).eqSymm

private theorem backwards (f : PR 2) (t : PTm 2) (N K j x : PTm n) :
    Γ ⊢[PRAAx] rowFirst (matrix f t) N K (pairT (clock K N j) x) ≐
      ap2 (rectangleF f (flip t)) j (data N (pairT K x)) := by
  refine Prf.eqTrans ?_ (sample_at (nameF f (flip t)) outer j N (pairT K x)).eqSymm
  unfold rowFirst observation finite clock
  apply GaussianRationalFiniteSum.sum_congr_bounded
  unfold GaussianRationalFiniteSum.termsEqual
  ipra_enter [_hi] using [subst_exponent]
  ipra_scope i sh Δ
  have e := read_backwards (Γ := Δ) f t (sh K) i (exponent (sh N) (sh j)) (sh x)
  simp only [GaussianRationalFubini.row_sum_body_at] at e
  exact e

theorem transpose (f : PR 2) (t : PTm 2) (N K j x : PTm n) :
    Γ ⊢[PRAAx] ap2 (rectangleF f t) j (data K (pairT N x)) ≐
      ap2 (rectangleF f (flip t)) j (data N (pairT K x)) := by
  have same : Γ ⊢[PRAAx] clock N K j ≐ clock K N j := by
    unfold clock exponent
    ipra_ring
  refine (nested f t N K j x).eqSymm.eqTrans ?_
  refine (GaussianRationalFubini.fubini (matrix f t) N K _).eqSymm.eqTrans ?_
  exact (sum_index_congr _ (.eqRefl N)
    (congrPairT (.eqRefl K) (congrPairT same (.eqRefl x)))).eqTrans (backwards f t N K j x)

/-- Reindex the right side of a comparison without rebuilding either regularity proof. -/
theorem transpose_right (g f : PR 2) (t : PTm 2) (z N K x : PTm n)
    (h : Γ ⊢[PRAAx] crossEquivalent g (rectangleF f t) z (data K (pairT N x))) :
    Γ ⊢[PRAAx] crossEquivalent g (rectangleF f (flip t)) z (data N (pairT K x)) := by
  refine transport_by_sample_eq h (.eqRefl _) ?_
  simpa only [Syn.shift,GaussianNamedFiniteSumFamily.subst_data,subst_pairT] using
    (transpose (Γ := (Γ.map Fm.shift).map Fm.shift) f t (Syn.shift (Syn.shift N))
      (Syn.shift (Syn.shift K)) (var 0) (Syn.shift (Syn.shift x))).eqSymm

#print axioms outer_at
#print axioms matrix_at
#print axioms flip_at
#print axioms after
#print axioms column
#print axioms read
#print axioms nested
#print axioms transpose
#print axioms transpose_right

end LeanProofs.IPRA.Analysis.GaussianNamedRectangle
