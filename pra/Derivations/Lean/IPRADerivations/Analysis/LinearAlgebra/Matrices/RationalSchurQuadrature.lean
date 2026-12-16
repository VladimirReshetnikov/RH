import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSchurNodes
import IPRADerivations.Combinatorics.WeightedTests.SpreadSchurAlign

/-! # Project a signed quadrature with a different change of variables on each side

For every coefficient, transport only the positive support of each
energy. The two maps need not be inverses, nor do they have to be
defined on the support of the opposite energy. -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 9400

namespace LeanProofs.IPRA.Analysis.SchurSum.Samples

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers (scaled)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur (align pullback)
open RationalIndependentColumns (isometries)
open RationalMatrixAlgebra (matEq matMul)
open RationalMatrixAverages (weighted)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {D R P C N y x L K u v H m G Q Z : PTm n} {F A B T S : PTm 2}

def transport (a : Samples) (A B T S : PTm 2) (i y L K u v : PTm n) :=
  let w := inst2 a.length i y
  let p := pairT i y
  pullback a.pair.first (scaled A) T w L p (pairT (inst2 a.left i y) (pairT i u)) p ⋏
  pullback a.pair.second (scaled B) S w K p (pairT (inst2 a.right i y) (pairT i v)) p

def rows (a : Samples) (A B T S : PTm 2) (N y L K u v D R P C : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    a.admissible (var 0) (Syn.shift y) (Syn.shift D) (Syn.shift R) (Syn.shift P) (Syn.shift C) ⋏
    a.transport A B T S (var 0) (Syn.shift y) (Syn.shift L) (Syn.shift K) (Syn.shift u) (Syn.shift v))

theorem represents (a : Samples) (hd : Γ ⊢[PRAAx] le one D) (hp : Γ ⊢[PRAAx] le one P)
    (iso : Γ ⊢[PRAAx] isometries F H N m x)
    (data : Γ ⊢[PRAAx] a.rows A B T S N y L K u v D R P C)
    (eq : Γ ⊢[PRAAx] matEq (matMul (matMul G (weighted a.code F N y x m) m m m) Q m m m) Z m m) :
    Γ ⊢[PRAAx] (a.quadrature F A B N y x L K u v D R).represents H m G Q Z := by
  refine of_prices _ hd iso ?_ eq
  unfold SchurSum.prices
  dsimp only [quadrature]
  ipra_enter [hi] with [hp] using [subst_pairT]
  have h := data.allOpen.wk.impE hi
  exact a.row_price hp h.andE₁ (align h.andE₂.andE₁) (align h.andE₂.andE₂)

#print axioms represents

end LeanProofs.IPRA.Analysis.SchurSum.Samples
