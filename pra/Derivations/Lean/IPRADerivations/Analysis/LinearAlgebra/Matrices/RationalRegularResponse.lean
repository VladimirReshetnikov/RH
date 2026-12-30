import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSpanOperators
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitEmbedding

/-! # Rectangular responses of a regular kernel

A return map can use a different relative-position kernel or the
transpose of the original table. In both cases the resulting square
operator commutes with the action, also after compression to the
selected span. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra

open GaussianRationalRowIndependence (transpose subst_transpose)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total subst_total args subst_args permutation)
open RationalIdentityMetric (sym pivots)
open RationalIndependentColumns (selected_factorization)
open RationalInvariantSubspace (restrict preserves_restriction selected_image)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p : PTm n}

theorem kernel_maps (H : PTm 2) (m k d f z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    let N := total q p d f
    let u := args q p d f
    let W := kernel H m k N u z
    let A := action (permutation true)
    Γ ⊢[PRAAx] intertwines A A W N (m*N) (k*N) (data k N u) (data m N u) ⋏
      intertwines A A (transpose W (m*N) (k*N)) N (k*N) (m*N) (data m N u) (data k N u) := by
  dsimp only [intertwines]
  apply Prf.andI
  all_goals
    ipra_enter [hg] with [hq,hp] using [subst_matEq,subst_matMul,subst_inst2,subst_kernel,
      subst_data,subst_total,subst_args,subst_transpose]
    ipra_rw* [eval_action] using [subst_matEq,subst_matMul,subst_transpose]
    have a := inverse_copies (Syn.shift m) hq hp hg
    have b := inverse_copies (Syn.shift k) hq hp hg
    have e := kernel_invariant H (Syn.shift m) (Syn.shift k) (Syn.shift z) hq hp hg
  · exact matEq_symm (RationalPermutationMatrix.intertwines a b e)
  exact matEq_symm (RationalPermutationMatrix.intertwines_transpose a b e)

theorem preserves_return {A : PTm 2} {W R N m k y z : PTm n}
    (f : Γ ⊢[PRAAx] intertwines A A W N m k y z)
    (g : Γ ⊢[PRAAx] intertwines A A R N k m z y) :
    Γ ⊢[PRAAx] preserves A (matMul W R m k m) N m z := by
  dsimp only [preserves]
  ipra_enter [hi] with [f,g] using [subst_matEq,subst_matMul,subst_inst2,subst_intertwines]
  ipra_scope i sh Δ shifting [W,R,m,k,y,z]
  let B := inst2 A i z'
  let C := inst2 A i y'
  have left := intertwines_at f hi
  have right := intertwines_at g hi
  exact ipra_chain matEq_trans [matMul_assoc W' R' B m' k' m' m',
    matMul_congr_right W' m' k' m' right,matEq_symm (matMul_assoc W' C R' m' k' k' m'),
    matMul_congr_left R' m' k' m' left,matMul_assoc B W' R' m' m' k' m']

variable (a : Span n) (R : PTm n)

def Span.response :=
  intertwines Span.columnActions Span.columnActions R a.N a.cols a.rows a.columnActionCode
    (data a.k a.N a.args)

def Span.compression :=
  restrict a.basis a.reader (matMul a.table R a.rows a.cols a.rows) a.rows a.target

theorem Span.transpose_response (hq : Γ ⊢[PRAAx] le two a.q) (hp : Γ ⊢[PRAAx] le two a.p) :
    Γ ⊢[PRAAx] a.response (transpose a.table a.rows a.cols) :=
  (kernel_maps a.K a.m a.k a.d a.f a.z hq hp).andE₂

theorem Span.compression_preserves (hq : Γ ⊢[PRAAx] le two a.q) (hp : Γ ⊢[PRAAx] le two a.p)
    (h : Γ ⊢[PRAAx] a.response R) :
    Γ ⊢[PRAAx] preserves Span.actions (a.compression R) a.N a.target a.actionCode := by
  have img := selected_image _ a.table a.rows a.cols (sym (Γ := Γ) a.rows) (pivots a.rows)
  have ret := (selected_factorization _ a.table a.rows a.cols
    (sym (Γ := Γ) a.rows) (pivots a.rows)).andE₂.andE₂
  exact preserves_restriction img.andE₂.andE₂.andE₁ img.andE₂.andE₂.andE₂ ret
    (preserves_span a.K a.m a.k a.d a.f a.z hq hp)
    (preserves_return (kernel_maps a.K a.m a.k a.d a.f a.z hq hp).andE₁ h)

#print axioms kernel_maps
#print axioms preserves_return
#print axioms Span.transpose_response
#print axioms Span.compression_preserves

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
