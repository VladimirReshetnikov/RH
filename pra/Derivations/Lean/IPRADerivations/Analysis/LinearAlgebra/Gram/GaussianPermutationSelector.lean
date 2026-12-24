import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianRowSelector
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalPermutationSum

/-! The adjoint of a permutation matrix selects along its inverse.
This gives the isometry law and the column rule for right multiplication.
Products of selectors act on indices by successive application. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFiberVandermonde (delta)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalConjugation (point_congr)
open SpreadRestriction (select subst_select inclusion subst_inclusion image orthonormal)
open SpreadTranslatedUnitary (isometry)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at)
open SpreadMatrixTrace (same chain post pre flip)
open SpreadInducedAction (identity_of_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem reverse_delta (r s : PTm 2) (i j z : PTm n)
    (hi : Γ ⊢[PRAAx] inst2 s (inst2 r i z) z ≐ i)
    (hj : Γ ⊢[PRAAx] inst2 r (inst2 s j z) z ≐ j) :
    Γ ⊢[PRAAx] delta i (inst2 s j z) ≐ delta (inst2 r i z) j := by
  refine .orE (eq_or_ne i (inst2 s j z)) ?_ ?_
  · exact (delta_equal _ _ Prf.hyp0).eqTrans
      (delta_equal _ _ ((congrInst2 r Prf.hyp0 (.eqRefl _)).eqTrans hj.wk)).eqSymm
  · refine (delta_unequal _ _ Prf.hyp0).eqTrans (delta_unequal _ _ (.impI ?_)).eqSymm
    exact Prf.hyp1.impE (hi.wk.wk.eqSymm.eqTrans (congrInst2 s Prf.hyp0 (.eqRefl _)))

theorem transpose (r s : PTm 2) (N z : PTm n)
    (h : Γ ⊢[PRAAx] inclusion r s N N z) (k : Γ ⊢[PRAAx] inclusion s r N N z) :
    Γ ⊢[PRAAx] same (adjoint (select s N N z) N N) (select r N N z) N N := by
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi,hj] with [h,k] using [subst_select,subst_inclusion,subst_adjoint]
  have e := reverse_delta r s _ _ _ (image _ _ _ _ _ _ h hi).andE₂ (image _ _ _ _ _ _ k hj).andE₂
  refine (adjoint_at _ _ _ _ _ hj hi).eqTrans
    ((point_congr (SpreadRestriction.entry s _ _ _ _ _ hj hi)).eqTrans ?_)
  exact (GaussianRealPoints.delta_star _ _).eqTrans
    (e.eqTrans (SpreadRestriction.entry r _ _ _ _ _ hi hj).eqSymm)

theorem isometry_of_inverse (r s : PTm 2) (N z : PTm n)
    (h : Γ ⊢[PRAAx] inclusion r s N N z) (k : Γ ⊢[PRAAx] inclusion s r N N z) :
    Γ ⊢[PRAAx] isometry (select r N N z) N :=
  identity_of_same (chain (post (select r N N z) N (transpose s r _ _ k h))
    (pre (select s N N z) N (flip (transpose r s _ _ h k)))) (orthonormal _ _ _ _ _ k)

#print axioms transpose
#print axioms isometry_of_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalPermutationSum (contract subst_contract range_at inverse_at)
open GaussianRationalFiberVandermonde (delta delta_canonical subst_delta)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianTranslatedNonconstant (recode recode_eq recode_congr)
open SpreadRestriction (select subst_select select_at inclusion)
open SpreadTranslatedUnitary (isometry)
open SpreadMatrixTrace (same read pre)
open SpreadOrthogonalProjector (adjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inverse_delta (f g : PTm 2) (B z i j : PTm n)
    (h : Γ ⊢[PRAAx] contract f g B z) (hi : Γ ⊢[PRAAx] lt i B) (hj : Γ ⊢[PRAAx] lt j B) :
    Γ ⊢[PRAAx] delta i (inst2 f j z) ≐ delta (inst2 g i z) j :=
  SpreadPacketAction.reverse_delta g f i j z
    (inverse_at g f B z i h.andE₂.andE₂.andE₂ hi)
    (inverse_at f g B z j h.andE₂.andE₂.andE₁ hj)

private theorem inclusions {f g : PTm 2} {B z : PTm n} (h : Γ ⊢[PRAAx] contract f g B z) :
    Γ ⊢[PRAAx] inclusion f g B B z ⋏ inclusion g f B B z := by
  unfold inclusion
  refine .andI ?_ ?_
  · ipra_enter [hi] with [h] using [subst_contract]
    exact .andI (range_at _ _ _ _ h.andE₁ hi) (inverse_at _ _ _ _ _ h.andE₂.andE₂.andE₁ hi)
  · ipra_enter [hi] with [h] using [subst_contract]
    exact .andI (range_at _ _ _ _ h.andE₂.andE₁ hi) (inverse_at _ _ _ _ _ h.andE₂.andE₂.andE₂ hi)

theorem selector_adjoint (f g : PTm 2) (B z : PTm n) (h : Γ ⊢[PRAAx] contract f g B z) :
    Γ ⊢[PRAAx] same (adjoint (select f B B z) B B) (select g B B z) B B := by
  have a := inclusions h
  exact SpreadPacketAction.transpose g f B z a.andE₂ a.andE₁

theorem selector_isometry (f g : PTm 2) (B z : PTm n) (h : Γ ⊢[PRAAx] contract f g B z) :
    Γ ⊢[PRAAx] isometry (select f B B z) B := by
  have a := inclusions h
  exact SpreadPacketAction.isometry_of_inverse f g B z a.andE₁ a.andE₂

def operators (f : PTm 2) : PTm 2 :=
  let B := fstT (var 1)
  select f B B (pairT (var 0) (sndT (var 1)))

def successive (f : PTm 2) (B u v w : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift B) ⟶ inst2 f (var 0) (Syn.shift w) ≐
    inst2 f (inst2 f (var 0) (Syn.shift u)) (Syn.shift v))

ipra_subst successive [Syn.subst_shift,Syn.shift_subst]

theorem operator_at (f : PTm 2) (g B u : PTm n) :
    Γ ⊢[PRAAx] inst2 (operators f) g (pairT B u) ≐ select f B B (pairT g u) := by
  change Γ ⊢[PRAAx] Syn.subst ![g,pairT B u] (operators f) ≐ _
  simp only [operators,subst_select,subst_fstT,subst_sndT,subst_pairT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (select f (var 0) (var 0) (pairT (var 1) (var 2)) : PTm 3)
    with [fst_pair B u,Prf.eqRefl (Γ := Γ) g,snd_pair B u]

theorem successive_at {f : PTm 2} {B u v w i : PTm n}
    (h : Γ ⊢[PRAAx] successive f B u v w) (hi : Γ ⊢[PRAAx] lt i B) :
    Γ ⊢[PRAAx] inst2 f i w ≐ inst2 f (inst2 f i u) v := by
  ipra_elim h at i with [hi] using [successive]

theorem selector_product (f inv : PTm 2) (B u v w : PTm n)
    (h : Γ ⊢[PRAAx] contract f inv B u) (hs : Γ ⊢[PRAAx] successive f B u v w) :
    Γ ⊢[PRAAx] same (select f B B w)
      (rightMap (select f B B u) (select f B B v) B B B) B B := by
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi,hj] with [h,hs] using [subst_select,subst_contract,subst_successive,subst_rightMap]
  have hk := range_at _ _ _ _ h.andE₁ hi
  have eq := successive_at hs hi
  have a := (select_at f _ _ _ _ _ _ _ hi hj hk).eqTrans
    ((recode_congr (SpreadRestriction.entry f _ _ (Syn.shift (Syn.shift v)) _ _ hk hj)).eqTrans
      (recode_eq _ (delta_canonical _ _)))
  refine (SpreadRestriction.entry f _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_ a.eqSymm)
  ipra_rw [eq] using [subst_delta]

theorem permuted_column (f g : PTm 2) (M u A i j : PTm n)
    (h : Γ ⊢[PRAAx] contract f g M u) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] cell (rightMap A (select f M M u) M M M) i j ≐ recode (cell A i (inst2 g j u)) := by
  have a := inclusions h
  have e := SpreadPacketAction.transpose f g M u a.andE₁ a.andE₂
  exact (read (pre A M e) hi hj).eqSymm.eqTrans
    (SpreadPacketAction.right_at g M M u A i j hi hj (range_at g M u j h.andE₂.andE₁ hj))

#print axioms inverse_delta
#print axioms selector_adjoint
#print axioms selector_isometry
#print axioms subst_successive
#print axioms operator_at
#print axioms successive_at
#print axioms selector_product
#print axioms permuted_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
