import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassPairing
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFejerWeightedErrors
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-! Replace a character by the average over its conjugates inside
a pairing with a class function. The two orders of summation use
the same matrix of products. -/

set_option autoImplicit false
set_option maxHeartbeats 360000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassPairing

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalConjugation (point subst_point)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalFubini (rowFirst columnFirst column subst_column fubini)
open GaussianRationalPermutationSum (contract subst_contract)
open GaussianRationalRiemannRefinement (constantBody constant_sum weight subst_weight)
open TwistThetaFejerWeightedErrors (scaled_constant)
open SpreadGramError (inner mixed_at subst_inner)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def central (X p q : PTm 2) (N G x y : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift G) ⟶
    contract p q (Syn.shift N) (pairT (var 0) (pairT (Syn.shift x) (Syn.shift y))) ⋏
    fixed X p (Syn.shift N) (var 0) (Syn.shift x) (Syn.shift y))

ipra_subst central [Syn.subst_shift,Syn.shift_subst]

def average (Y p : PTm 2) : PTm 2 :=
  let G := fstT (var 1)
  qmul (weight one one G) (column (orbit Y p) (var 0) G (sndT (var 1)))

theorem average_at (Y p : PTm 2) (i G u : PTm n) :
    Γ ⊢[PRAAx] inst2 (average Y p) i (pairT G u) ≐
      qmul (weight one one G) (column (orbit Y p) i G u) := by
  ipra_eval [inst2,average,subst_qmul,subst_weight,subst_column]

theorem rows (X Y p q : PTm 2) (N G x y : PTm n)
    (h : Γ ⊢[PRAAx] central X p q N G x y) :
    Γ ⊢[PRAAx] rowFirst (term X Y p) G N (pairT x y) ≐ sum constantBody G (inner X Y N x y) := by
  ipra_qsum_congr [hg] using [subst_inner]
  have e := h.allOpen.wk.impE hg
  exact invariant X Y p q _ _ _ _ e.andE₁ e.andE₂

theorem col (X Y p : PTm 2) (G i x y : PTm n) :
    Γ ⊢[PRAAx] column (term X Y p) i G (pairT x y) ≐
      qmul (point (inst2 X i x)) (column (orbit Y p) i G (pairT x y)) := by
  ipra_qsum_congr [hg] using [subst_point]
  exact term_at X Y p _ _ _ _

private theorem exchange (a b c : PTm n) :
    Γ ⊢[PRAAx] qmul a (qmul b c) ≐ qmul b (qmul a c) := by ipra_gauss_eq

theorem columns (X Y p : PTm 2) (N G x y : PTm n) :
    Γ ⊢[PRAAx] inner X (average Y p) N x (pairT G (pairT x y)) ≐
      qmul (weight one one G) (columnFirst (term X Y p) G N (pairT x y)) := by
  unfold SpreadGramError.inner
  ipra_qsum_congr [hi] using [subst_weight]
  refine (mixed_at _ _ _ _ _).eqTrans ?_
  exact (qmul_congr (.eqRefl _) (average_at _ _ _ _ _)).eqTrans
    ((exchange _ _ _).eqTrans (qmul_congr (.eqRefl _) (col X Y p _ _ _ _).eqSymm))

theorem average_pair (X Y p q : PTm 2) (N G x y : PTm n)
    (hG : Γ ⊢[PRAAx] le one G) (h : Γ ⊢[PRAAx] central X p q N G x y) :
    Γ ⊢[PRAAx] inner X (average Y p) N x (pairT G (pairT x y)) ≐ inner X Y N x y := by
  have e := (GaussianRationalFubini.fubini _ _ _ _).eqSymm.eqTrans (rows X Y p q N G x y h)
  exact (columns X Y p N G x y).eqTrans ((qmul_congr (.eqRefl _)
    (e.eqTrans (constant_sum _ _))).eqTrans (scaled_constant _ _ hG (sum_canonical _ _ _)))

#print axioms average_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassPairing
