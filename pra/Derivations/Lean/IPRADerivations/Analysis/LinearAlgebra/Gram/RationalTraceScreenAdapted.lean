import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenDiscarded
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixRedistribution

/-! # Vanishing of rows adapted to discarded motions

The original list supplies the geometry. A nonzero row must point to
one discarded contribution and obey its sign law. Empty rows can be
used for padding, and different rows can use the same motion. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 44000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra
open RationalBlockTriangular (zeroMat)
open RationalCoupled (traceSimilarity subst_traceSimilarity)
open RationalGreedySubspaceSelection (matSum)
open RationalMatrixAlgebra (matEq matEq_of_double_neg)
open RationalMatrixFamilies (nullRows)
open TraceDiagram (orderAt subst_orderAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {X F A R rep : PTm 2} {U : PTm 3}
variable {M B m g t f y L N E a C i P D q b r K J z : PTm n}

def supports (X F A : PTm 2) (i j B m g t f y N E a C V : PTm n) :=
  let u := source N m g t f E C y
  let w := pairT i u
  neg (matEq V (zeroMat m m) m m) ⟶
    lt j B ⋏ neg (matEq (inst2 (discarded X F) j w) (zeroMat m m) m m) ⋏
    selected (inst2 X j w) (inst2 A i u) g t f N E a C V m

def adaptedRows (X F A rep : PTm 2) (U : PTm 3) (i B m g t f y N E a C K J z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    let j := inst2 rep (var 0) (Syn.shift z)
    let V := matSum (GaussianRationalFubini.rowBody U) (Syn.shift J)
      (pairT (var 0) (Syn.shift z)) (Syn.shift m)
    supports X F A (Syn.shift i) j (Syn.shift B) (Syn.shift m) (Syn.shift g) (Syn.shift t)
      (Syn.shift f) (Syn.shift y) (Syn.shift N) (Syn.shift E) (Syn.shift a) (Syn.shift C) V)

theorem zero_of_support {j V : PTm n} (ord : Γ ⊢[PRAAx] orderAt E a C f D q b r)
    (sim : Γ ⊢[PRAAx] traceSimilarity E a C P N (two*f))
    (hn : Γ ⊢[PRAAx] le one N)
    (data : Γ ⊢[PRAAx] terms X F A R M B m g t f y L N E a C)
    (hi : Γ ⊢[PRAAx] lt i M)
    (row : Γ ⊢[PRAAx] supports X F A i j B m g t f y N E a C V) :
    Γ ⊢[PRAAx] matEq V (zeroMat m m) m m := by
  apply matEq_of_double_neg
  ipra_enter [nz] with [ord,sim,hn,data,hi,row]
  have facts := row.impE nz
  have sourceRow := discarded_item data hi facts.andE₁ facts.andE₂.andE₁
  exact sourceRow.andE₁.impE (position_of_sign ord sim hn sourceRow.andE₂ nz facts.andE₂.andE₂)

theorem null_of_adapted (ord : Γ ⊢[PRAAx] orderAt E a C f D q b r)
    (sim : Γ ⊢[PRAAx] traceSimilarity E a C P N (two*f))
    (hn : Γ ⊢[PRAAx] le one N)
    (data : Γ ⊢[PRAAx] terms X F A R M B m g t f y L N E a C)
    (hi : Γ ⊢[PRAAx] lt i M)
    (rows : Γ ⊢[PRAAx] adaptedRows X F A rep U i B m g t f y N E a C K J z) :
    Γ ⊢[PRAAx] nullRows U K J m z := by
  have checks := rows.allOpen
  unfold nullRows
  ipra_enter [hk] with [ord,sim,hn,data,hi] using [subst_orderAt,subst_traceSimilarity,
    subst_terms,RationalGreedySubspaceSelection.subst_matSum,RationalBlockTriangular.subst_zeroMat,
    RationalMatrixAlgebra.subst_matEq]
  exact zero_of_support ord sim hn data hi (checks.wk.impE hk)

#print axioms zero_of_support
#print axioms null_of_adapted

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
