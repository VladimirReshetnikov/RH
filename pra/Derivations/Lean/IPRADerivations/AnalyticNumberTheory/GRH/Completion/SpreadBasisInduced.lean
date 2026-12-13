import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisGreedy
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadInducedLayout

/-! The compressed program used for the action estimates already
computes the projection of every greedy stack. Use its reader
for the ambient datum and keep the same label in both programs. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table_lookup)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianTranslatedNonconstant (recode_congr subst_recode)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open SpreadInducedAction (layout subst_layout compressed)
open SpreadTranslatedTable (translate subst_translate)
open SpreadTranslateTuple (labels subst_labels)
open SpreadTranslateStack (stack width subst_stack subst_width)
open TerminalWeylCoefficientSplit (coefficientAgreement equalRow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def ambient (σ : PTm 1) (T : PTm 3) : PTm 3 :=
  inst3 T (var 0) (var 1) (pairT (fstT (var 2)) (inst1 σ (sndT (var 2))))

variable (σ ρ : PTm 1) (T : PTm 3) (Q v R d x y : PTm n)

theorem ambient_at (g t j : PTm n) (h : Γ ⊢[PRAAx] inst1 σ x ≐ y) :
    Γ ⊢[PRAAx] inst3 (ambient σ T) t j (pairT g x) ≐ inst3 T t j (pairT g y) := by
  ipra_eval [inst3,ambient,subst_inst1,subst_inst3]
  have e : Γ ⊢[PRAAx] inst1 σ (sndT (pairT g x)) ≐ y := by
    ipra_rw [snd_pair g x] using [subst_inst1]
    exact h
  exact congrInst3 T (.eqRefl _) (.eqRefl _) (Common.congrPairT (fst_pair _ _) e)

variable (c s : PTm n)

theorem stack_dot (i j : PTm n) (h : Γ ⊢[PRAAx] inst1 σ x ≐ y)
    (small : Γ ⊢[PRAAx] le s d) (hj : Γ ⊢[PRAAx] lt j (width c s)) :
    let g := entry (labels c) (quo j s)
    Γ ⊢[PRAAx] scalarDot Q (translate T R d g y) R i (rem j s) ≐
      scalarDot Q (stack (ambient σ T) c R s x) R i j := by
  dsimp only
  unfold scalarDot
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ht] with [h,small,hj] using [subst_scalarData,subst_inst1,subst_width,subst_translate,
    subst_stack,subst_entry,subst_labels]
  ipra_scope t sh Δ shifting [c,R,d,j,s,x,y]
  have hs := OrderTactics.one_le_of_mul_right (le_trans (Common.one_le_succ _) hj)
  have hj' := lt_of_lt_of_le (div_mod_at (x := j') (Common.pos_of_one_le hs)).andE₂ small
  have a := (SpreadTranslateStack.read (ambient σ T) c' R' s' x' t j' ht hj).eqTrans
    ((ambient_at σ T _ _ _ _ _ h).eqTrans (table_lookup T R' d' _ t _ ht hj').eqSymm)
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) a.eqSymm).eqTrans
    (scalar_body_at _ _ _ _ _).eqSymm)

theorem compressed_entry (i j : PTm n) (e : Γ ⊢[PRAAx] layout σ ρ Q v R d x y)
    (small : Γ ⊢[PRAAx] le s d) (hi : Γ ⊢[PRAAx] lt i v) (hj : Γ ⊢[PRAAx] lt j (width c s)) :
    Γ ⊢[PRAAx] cell (stack (compressed σ ρ T) c v s x) i j ≐
      cell (rightMap Q (stack (ambient σ T) c R s x) v R (width c s)) i j :=
  (SpreadTranslateStack.read _ _ _ _ _ _ _ hi hj).eqTrans
    ((SpreadInducedAction.read σ ρ T Q v R d x y _ i _ e).eqTrans
      ((stack_dot σ T Q R d x y c s i j e.andE₁ small hj).eqTrans
        (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm))

theorem stack_projection (e : Γ ⊢[PRAAx] layout σ ρ Q v R d x y)
    (small : Γ ⊢[PRAAx] le s d) :
    let m := width c s
    Γ ⊢[PRAAx] coefficientAgreement (stack (compressed σ ρ T) c v s x)
      (rightMap Q (stack (ambient σ T) c R s x) v R m) v m := by
  dsimp only
  unfold coefficientAgreement equalRow
  ipra_enter [hi,hj] with [e,small] using [subst_layout,subst_stack,subst_width,
    subst_rightMap,subst_recode,subst_cell]
  exact recode_congr (compressed_entry _ _ _ _ _ _ _ _ _ _ _ _ _ e small hi hj)

#print axioms ambient_at
#print axioms stack_dot
#print axioms compressed_entry
#print axioms stack_projection

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
