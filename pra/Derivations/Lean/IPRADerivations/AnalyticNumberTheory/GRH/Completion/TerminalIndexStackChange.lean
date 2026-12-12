import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexRectangular

/-! The coordinate tests are made on the original two stacks, before
any determinant or quotient is computed. The left coordinate matrix
acts on the adjoint, so its entries already include conjugation. -/

set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMatrixFiniteSums (scalar_dot_congr)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianScalarRectangularDeterminant (rectangular_product_lookup)
open TerminalCrossGram (gram subst_gram)
open TerminalCrossStack (adjoint stack subst_adjoint subst_stack)
open TerminalIndexedMatrix (sameRow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def leftChange (P L d h k A a : PTm n) : Fm PTm n := .all
  (rect (rightMap (tableAt (Syn.shift A) (Syn.shift k) (Syn.shift a) (var 0))
    (adjoint (Syn.shift P) (Syn.shift d) (Syn.shift h) (Syn.shift k) (var 0))
    (Syn.shift k) (Syn.shift k) (Syn.shift h))
    (adjoint (Syn.shift L) (Syn.shift d) (Syn.shift h) (Syn.shift k) (var 0)) (Syn.shift k) (Syn.shift h))

def rightChange (Q R d h k B b : PTm n) : Fm PTm n := .all
  (rect (rightMap (stack false (Syn.shift Q) (Syn.shift d) (Syn.shift h) (Syn.shift k) (var 0))
    (tableAt (Syn.shift B) (Syn.shift k) (Syn.shift b) (var 0)) (Syn.shift h) (Syn.shift k) (Syn.shift k))
    (stack false (Syn.shift R) (Syn.shift d) (Syn.shift h) (Syn.shift k) (var 0)) (Syn.shift h) (Syn.shift k))

ipra_subst leftChange [Syn.subst_shift,Syn.shift_subst,subst_rect,subst_rightMap,subst_tableAt,subst_adjoint]
ipra_subst rightChange [Syn.subst_shift,Syn.shift_subst,subst_rect,subst_rightMap,subst_tableAt,subst_stack]

theorem stack_pairing (P Q d h k z : PTm n) :
    Γ ⊢[PRAAx] rect (tableAt (gram P Q d h k) k (d+d) z)
      (rightMap (adjoint P d h k z) (stack false Q d h k z) k h k) k k := by
  unfold rect sameRow
  ipra_enter [hi,hj] using [subst_tableAt,subst_gram,subst_rightMap,subst_adjoint,subst_stack]
  ipra_scope [i,j] sh Δ shifting [P,Q,d,h,k,z]
  have a := TerminalCrossGram.entry P' Q' d' h' k' i j z' hi hj
  have b := right_map_cell (adjoint P' d' h' k' z') (stack false Q' d' h' k' z') k' h' k' i j hi hj
  exact a.eqTrans ((rectangular_product_lookup _ _ _ _ _ _ hi hj).eqTrans
    ((scalar_dot_congr (.eqRefl _) (.eqRefl _) (one_mul h') (.eqRefl _) (.eqRefl _)).eqTrans b.eqSymm))

theorem left_tables (P Q L d h k A a : PTm n)
    (chg : Γ ⊢[PRAAx] leftChange P L d h k A a) :
    Γ ⊢[PRAAx] tables k A a (gram P Q d h k) (d+d) (gram L Q d h k) (d+d) := by
  unfold tables
  apply Prf.allI
  simp only [Syn.shift,subst_gram,PTm.subst_add]
  ipra_scope z sh Δ shifting [P,Q,L,d,h,k]
  have old := stack_pairing (Γ := Δ) P' Q' d' h' k' z
  have new := stack_pairing (Γ := Δ) L' Q' d' h' k' z
  exact left_factor _ _ _ _ _ _ _ _ chg.allOpen old new

theorem right_tables (P Q R d h k B b : PTm n)
    (chg : Γ ⊢[PRAAx] rightChange Q R d h k B b) :
    Γ ⊢[PRAAx] tables k (gram P Q d h k) (d+d) B b (gram P R d h k) (d+d) := by
  unfold tables
  apply Prf.allI
  simp only [Syn.shift,subst_gram,PTm.subst_add]
  ipra_scope z sh Δ shifting [P,Q,R,d,h,k]
  have old := stack_pairing (Γ := Δ) P' Q' d' h' k' z
  have new := stack_pairing (Γ := Δ) P' R' d' h' k' z
  exact right_factor _ _ _ _ _ _ _ _ chg.allOpen old new

#print axioms stack_pairing
#print axioms left_tables
#print axioms right_tables

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
