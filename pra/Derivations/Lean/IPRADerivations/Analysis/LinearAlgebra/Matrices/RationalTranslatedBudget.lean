import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClearingProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGreedyClearing

/-! # Local clearing costs for translates

If each translated image is obtained from the original image by left
multiplication by an integral matrix, one clearing bound works for
the entire family. An intertwining equation on the ambient space
provides this factorization for every choice of columns. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLocalClearing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalMatrixAlgebra
open RationalLocalOptimalCarry (clearCost_congr_matEq)
open RationalGreedySubspaceSelection (greedy199Param subst_greedy199Param translateBlockBody
  inst2_translateBlockBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The map `R` intertwines each translate with an integral action on the target. -/
def integralTranslates (U D : PTm 2) (p R L m N y z : PTm n) :=
  let V := inst2 U (var 0) (Syn.shift y)
  let A := inst2 D (var 0) (Syn.shift z)
  let r := Syn.shift R
  let l := Syn.shift L
  let d := Syn.shift m
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    matEq (matMul r V l d d) (matMul A r l l d) l d ⋏ integralRect (Syn.shift p) A l l)

/-- The same action law restricted to the columns of `X`. -/
def integralTranslatedColumns (U D : PTm 2) (p R X L m k N y z : PTm n) :=
  let V := inst2 U (var 0) (Syn.shift y)
  let A := inst2 D (var 0) (Syn.shift z)
  let r := Syn.shift R
  let x := Syn.shift X
  let l := Syn.shift L
  let d := Syn.shift m
  let b := Syn.shift k
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    matEq (matMul r (matMul V x d d b) l d b) (matMul A (matMul r x l d b) l l b) l b ⋏
      integralRect (Syn.shift p) A l l)

ipra_subst integralTranslates [Syn.shift_subst,Syn.subst_shift,subst_matEq,subst_matMul,
  subst_integralRect,subst_inst2]
ipra_subst integralTranslatedColumns [Syn.shift_subst,Syn.subst_shift,subst_matEq,subst_matMul,
  subst_integralRect,subst_inst2]

variable {U D : PTm 2} {p R G X L m k N y z β : PTm n}

theorem integralTranslates_on_columns (X k : PTm n)
    (h : Γ ⊢[PRAAx] integralTranslates U D p R L m N y z) :
    Γ ⊢[PRAAx] integralTranslatedColumns U D p R X L m k N y z := by
  ipra_enter [hg]
  ipra_scope g sh Δ shifting [R,X,L,m,k,y,z]
  have action := h.allOpen.wk.impE hg
  refine .andI ?_ action.andE₂
  exact matEq_trans (matEq_symm (matMul_assoc R' (inst2 U g y') X' L' m' m' k'))
    (matEq_trans (matMul_congr_left X' L' m' k' action.andE₁)
      (matMul_assoc (inst2 D g z') R' X' L' L' m' k'))

theorem localBudget_translated_columns (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integralTranslatedColumns U D p R X L m k N y z)
    (cost : Γ ⊢[PRAAx] le (clearCost p (matMul R X L m k) L k) β) :
    Γ ⊢[PRAAx] localBudget (translateBlockBody U) p R L N m k
      (greedy199Param G zero X m k y) β := by
  unfold localBudget
  ipra_enter [hg] with [hp,cost] using [subst_prime,subst_clearCost,subst_matMul,
    subst_greedy199Param,subst_inst2]
  have action := h.allOpen.wk.impE hg
  ipra_rw [inst2_translateBlockBody] using [subst_clearCost,subst_matMul]
  exact le_congr (clearCost_congr_matEq _ _ _ _ _ hp action.andE₁).eqSymm (.eqRefl _)
    (le_trans (cost_integral_left _ _ _ _ _ _ hp action.andE₂) cost)

theorem localBudget_intertwine (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integralTranslates U D p R L m N y z)
    (cost : Γ ⊢[PRAAx] le (clearCost p (matMul R X L m k) L k) β) :
    Γ ⊢[PRAAx] localBudget (translateBlockBody U) p R L N m k
      (greedy199Param G zero X m k y) β :=
  localBudget_translated_columns hp (integralTranslates_on_columns X k h) cost

#print axioms localBudget_translated_columns
#print axioms localBudget_intertwine

end LeanProofs.IPRA.Analysis.RationalLocalClearing
