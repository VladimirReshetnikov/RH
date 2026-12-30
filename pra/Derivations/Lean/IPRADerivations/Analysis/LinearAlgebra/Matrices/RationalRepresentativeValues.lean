import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRepresentativeBound

/-! # Evaluation of the same list used in the norm bound

The local value U is written in the original coordinates of
each term. Its transport agrees with the corresponding part
of V. No transport or stabilizer order appears in the local
factorization checked against L. -/

set_option autoImplicit false
set_option maxHeartbeats 2850000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalClassSchedule

open_ipra

open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalClassMetric (blocks subst_blocks)
open RationalMatrixAlgebra
open RationalRowProducts (count slices schedule factors scheduled_factors termProducts
  termActions subst_termActions scheduled_split splitTables action_at subst_actRows)
open RationalTensorColumn (inject subst_inject read subst_read)

variable {n : ℕ} {Γ : List (Fm PTm n)} {o T B J I U F Q S : PTm 2}
  {s m c b z y t G V k d L r N M u : PTm n}

def values (T B J I U F : PTm 2) (t s m c b y G V k d L : PTm n) :=
  matEq (matMul (read s m (inst2 J t y)) V m (s*m) k)
    (matMul (inst2 T t y) (inst2 U t y) m m k) m k ⋏
  matEq (matMul (inject c b (inst2 I t y))
    (matMul (matMul (transpose (inst2 B t y) m b) G b m m) (inst2 U t y) b m k) (c*b) b k)
    (matMul (inst2 F t y) L (c*b) d k) (c*b) k

ipra_subst values [subst_matEq,subst_matMul,subst_inject,subst_read,subst_inst2,
  subst_transpose,PTm.subst_mul]

def valueList (T B J I U F : PTm 2) (N s m c b y G V k d L : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    values T B J I U F (var 0) (Syn.shift s) (Syn.shift m) (Syn.shift c)
      (Syn.shift b) (Syn.shift y) (Syn.shift G) (Syn.shift V) (Syn.shift k)
      (Syn.shift d) (Syn.shift L))

ipra_subst valueList [Syn.shift_subst,Syn.subst_shift,subst_values]

theorem values_of_component {D : PTm n}
    (eq : Γ ⊢[PRAAx] matEq (matMul (read s m (inst2 J t y)) V m (s*m) k)
      (matMul (inst2 T t y) (inst2 U t y) m m k) m k)
    (localMap : Γ ⊢[PRAAx] matEq
      (matMul (matMul (transpose (inst2 B t y) m b) G b m m) (inst2 U t y) b m k)
      (matMul D L b d k) b k)
    (image : Γ ⊢[PRAAx] matEq (inst2 F t y) (matMul (inject c b (inst2 I t y)) D (c*b) b d)
      (c*b) d) :
    Γ ⊢[PRAAx] values T B J I U F t s m c b y G V k d L :=
  .andI eq (ipra_chain matEq_trans with matEq_symm [matMul_congr_right _ _ _ _ localMap,
    ← matMul_assoc _ _ _ _ _ _ _, ← matMul_congr_left _ _ _ _ image])

theorem entry_factor (ok : Γ ⊢[PRAAx] valid o T J I t s m c z y G)
    (v : Γ ⊢[PRAAx] values T B J I U F t s m c b y G V k d L) :
    Γ ⊢[PRAAx] matEq
      (matMul (inst2 (matrices o T B J I) t (data s m c b z y))
        (matMul (blocks o G s m z) V (s*m) (s*m) k) (c*b) (s*m) k)
      (matMul (inst2 (atTerm F) t (data s m c b z y)) L (c*b) d k) (c*b) k :=
  ipra_chain matEq_trans [entry_evaluation I B c b ok.andE₁ ok.andE₂.andE₂.andE₁
    ok.andE₂.andE₂.andE₂ v.andE₁, v.andE₂,
    matMul_congr_left _ _ _ _ (matEq_of_eq (atTerm_at F t s m c b z y).eqSymm)]

theorem representative_factors (width : Γ ⊢[PRAAx] le (s*m) M) (hd : Γ ⊢[PRAAx] le d M)
    (ok : Γ ⊢[PRAAx] validList o T J I N s m c z y G)
    (v : Γ ⊢[PRAAx] valueList T B J I U F N s m c b y G V k d L) :
    Γ ⊢[PRAAx] factors count (slices (matrices o T B J I)) (slices (atTerm F))
      (c*b) (s*m) (schedule N M (data s m c b z y))
      (matMul (blocks o G s m z) V (s*m) (s*m) k) k d L := by
  apply scheduled_factors width hd
  unfold termProducts
  ipra_enter [ht] using
    [subst_matEq,subst_matMul,subst_blocks,subst_data,subst_inst2,PTm.subst_mul]
  exact entry_factor (ok.allOpen.wk.impE ht) (v.allOpen.wk.impE ht)

theorem representative_split (s m z : PTm n) (hr : Γ ⊢[PRAAx] le r M) (hd : Γ ⊢[PRAAx] le d M)
    (a : Γ ⊢[PRAAx] termActions Q S F N (c*b) r d y u) :
    Γ ⊢[PRAAx] splitTables count (slices (atTerm Q)) S (slices (atTerm F))
      (c*b) r d (schedule N M (data s m c b z y)) u := by
  apply scheduled_split hr hd
  unfold termActions
  ipra_enter [ht] with [a] using [subst_matEq,subst_actRows,subst_inst2,subst_data,
    subst_termActions,PTm.subst_mul]
  ipra_scope t sh Δ shifting [s,m,c,b,z,y]
  ipra_rw [atTerm_at F t s' m' c' b' z' y',atTerm_at Q t s' m' c' b' z' y']
    using [subst_matEq,subst_actRows]
  exact action_at a ht

#print axioms values_of_component
#print axioms entry_factor
#print axioms representative_factors
#print axioms representative_split

end LeanProofs.IPRA.Analysis.RationalClassSchedule
