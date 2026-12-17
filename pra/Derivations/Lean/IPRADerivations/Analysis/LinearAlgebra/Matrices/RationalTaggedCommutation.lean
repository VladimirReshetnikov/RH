import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSparseAction

/-! # Commutation of matrices acting by tagged blocks

On a given block column, a product follows the two tags in succession
and multiplies the corresponding local maps. Agreement of both the
destination and the local product in either order therefore gives
commutation. The tags may identify several source summands.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBlockProjection

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (range subst_range range_at)
open RationalBlockRank (selector subst_selector onSelectors matEq_of_selectors)
open RationalCyclicAction (commutes)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B a b U V m N j : PTm n}

/-- Block column j lands in summand a[j] by the map U[j]. -/
def taggedAction (A a U m N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    let j := var 0
    let i := entry (Syn.shift a) j
    let h := Syn.shift m
    let r := Syn.shift N
    lt i r ⋏ matEq (matMul (Syn.shift A) (selector r h j) (r*h) (r*h) h)
      (matMul (selector r h i) (entry (Syn.shift U) j) (r*h) h h) (r*h) h)

ipra_subst taggedAction [Syn.shift_subst,Syn.subst_shift,subst_entry,subst_matEq,subst_matMul,
  subst_selector]

theorem taggedAction_at (ha : Γ ⊢[PRAAx] taggedAction A a U m N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] lt (entry a j) N ⋏
      matEq (matMul A (selector N m j) (N*m) (N*m) m)
        (matMul (selector N m (entry a j)) (entry U j) (N*m) m m) (N*m) m := by
  ipra_elim ha at j with [hj] using [taggedAction,subst_entry,subst_matEq,subst_matMul,subst_selector]

theorem tagged_of_isometries {F : PTm n} (h : Γ ⊢[PRAAx] blockIsometries F A a U m N) :
    Γ ⊢[PRAAx] taggedAction A a U m N := by
  unfold taggedAction
  ipra_enter [hj] with [h] using [subst_blockIsometries,subst_entry,subst_matEq,subst_matMul,subst_selector]
  have e := blockIsometries_at h hj
  exact .andI e.andE₁ e.andE₂.andE₁

theorem tagged_of_sparse (U m : PTm n) (ha : Γ ⊢[PRAAx] range a N) :
    Γ ⊢[PRAAx] taggedAction (sparseAction a U m N) a U m N := by
  unfold taggedAction
  ipra_enter [hj] with [ha] using [subst_range,subst_sparseAction,subst_entry,subst_matEq,
    subst_matMul,subst_selector]
  have hi := range_at _ _ _ ha hj
  exact .andI hi (column_of_sparse hi hj (sparse_block _ _ _ hi hj (.eqRefl _)) (sparse_off _ _ _ hj))

/-- Each pair of paths from j has the same endpoint and the same composite. -/
def taggedSquare (a U b V m N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    let j := var 0
    let i := entry (Syn.shift a) j
    let k := entry (Syn.shift b) j
    let h := Syn.shift m
    entry (Syn.shift a) k ≐ entry (Syn.shift b) i ⋏
      matEq (matMul (entry (Syn.shift U) k) (entry (Syn.shift V) j) h h h)
        (matMul (entry (Syn.shift V) i) (entry (Syn.shift U) j) h h h) h h)

ipra_subst taggedSquare [Syn.shift_subst,Syn.subst_shift,subst_entry,subst_matEq,subst_matMul]

theorem taggedSquare_at (h : Γ ⊢[PRAAx] taggedSquare a U b V m N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry a (entry b j) ≐ entry b (entry a j) ⋏
      matEq (matMul (entry U (entry b j)) (entry V j) m m m)
        (matMul (entry V (entry a j)) (entry U j) m m m) m m := by
  ipra_elim h at j with [hj] using [taggedSquare,subst_entry,subst_matEq,subst_matMul]

theorem tagged_product_at (ha : Γ ⊢[PRAAx] taggedAction A a U m N)
    (hb : Γ ⊢[PRAAx] taggedAction B b V m N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matEq (matMul (matMul A B (N*m) (N*m) (N*m)) (selector N m j) (N*m) (N*m) m)
      (matMul (selector N m (entry a (entry b j)))
        (matMul (entry U (entry b j)) (entry V j) m m m) (N*m) m m) (N*m) m := by
  have first := taggedAction_at hb hj
  have second := taggedAction_at ha first.andE₁
  refine matEq_trans (matMul_assoc _ _ _ _ _ _ _) (matEq_trans (matMul_congr_right _ _ _ _ first.andE₂) ?_)
  exact matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
    (matEq_trans (matMul_congr_left _ _ _ _ second.andE₂) (matMul_assoc _ _ _ _ _ _ _))

theorem tagged_commutes (ha : Γ ⊢[PRAAx] taggedAction A a U m N)
    (hb : Γ ⊢[PRAAx] taggedAction B b V m N) (h : Γ ⊢[PRAAx] taggedSquare a U b V m N) :
    Γ ⊢[PRAAx] commutes A B (N*m) := by
  apply matEq_of_selectors
  unfold onSelectors
  ipra_enter [hj] with [ha,hb,h] using [subst_taggedAction,subst_taggedSquare,subst_matEq,
    subst_matMul,subst_selector]
  have e := taggedSquare_at h hj
  refine matEq_trans (tagged_product_at ha hb hj) (matEq_trans ?_ (matEq_symm (tagged_product_at hb ha hj)))
  ipra_rw [e.andE₁] using [subst_matEq,subst_matMul,subst_selector]
  exact matMul_congr_right _ _ _ _ e.andE₂

theorem sparse_commutes (ha : Γ ⊢[PRAAx] range a N) (hb : Γ ⊢[PRAAx] range b N)
    (h : Γ ⊢[PRAAx] taggedSquare a U b V m N) :
    Γ ⊢[PRAAx] commutes (sparseAction a U m N) (sparseAction b V m N) (N*m) :=
  tagged_commutes (tagged_of_sparse _ _ ha) (tagged_of_sparse _ _ hb) h

#print axioms tagged_commutes
#print axioms sparse_commutes

end LeanProofs.IPRA.Analysis.RationalBlockProjection
