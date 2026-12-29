import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSumAnnihilation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTargetAverage

/-! # A single matrix testing every translate of a row family

Form the Gram matrix of the rows of all the products R Uᵢ. If the
actions commute with W and R kills W, this Gram matrix kills W.
The argument works with any finite list of endomorphisms. -/

set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalBlockTriangular (zeroMat subst_zeroMat matMul_zero_pair_left matMul_zero_pair_right)
open RationalGreedySubspaceSelection (killsEach matSum subst_matSum matSum_kills)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {U : PTm 2} {R W N m y g : PTm n}

def translatedGram (U : PTm 2) (R m y g : PTm n) :=
  let X := matMul R (inst2 U g y) m m m
  matMul (transpose X m m) X m m m

ipra_subst translatedGram [subst_matMul,subst_transpose,subst_inst2]

def orbitGramBody (U : PTm 2) : PTm 2 :=
  let x := var 1
  translatedGram U (fstT x) (fstT (sndT x)) (sndT (sndT x)) (var 0)

theorem orbitGramBody_at (U : PTm 2) (R m y g : PTm n) :
    Γ ⊢[PRAAx] inst2 (orbitGramBody U) g (pairT R (pairT m y)) ≐ translatedGram U R m y g := by
  ipra_eval [orbitGramBody,subst_translatedGram]

def orbitGram (U : PTm 2) (R N m y : PTm n) :=
  matSum (orbitGramBody U) N (pairT R (pairT m y)) m

ipra_subst orbitGram [subst_matSum,subst_pairT]

theorem translatedGram_kills (h : Γ ⊢[PRAAx] preserves U W N m y)
    (e : Γ ⊢[PRAAx] matEq (matMul R W m m m) (zeroMat m m) m m)
    (hg : Γ ⊢[PRAAx] lt g N) :
    Γ ⊢[PRAAx] matEq (matMul (translatedGram U R m y g) W m m m) (zeroMat m m) m m := by
  have k := matEq_trans (matMul_replace_right R m (matEq_symm (preserves_at h hg)))
    (matMul_zero_pair_left _ _ e)
  exact matMul_zero_pair_right (transpose (matMul R (inst2 U g y) m m m) m m) m k

theorem orbitGram_kills (h : Γ ⊢[PRAAx] preserves U W N m y)
    (e : Γ ⊢[PRAAx] matEq (matMul R W m m m) (zeroMat m m) m m) :
    Γ ⊢[PRAAx] matEq (matMul (orbitGram U R N m y) W m m m) (zeroMat m m) m m := by
  unfold orbitGram
  apply matSum_kills
  unfold killsEach
  ipra_enter [hg] with [h,e] using
    [subst_preserves,subst_matEq,subst_matMul,subst_zeroMat,subst_inst2,subst_pairT]
  ipra_rw [orbitGramBody_at] using [subst_matEq,subst_matMul]
  exact translatedGram_kills h e hg

#print axioms translatedGram_kills
#print axioms orbitGram_kills

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
