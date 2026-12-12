import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossStack
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantConjugation
import IPRADerivations.Core.SpecializeTactic

/-! Both ordinary and conjugated samples preserve the unit-weight
Gram entries up to the same conjugation. A comparison on the whole
table suffices for every leading principal block. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGramConjugation

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalConjugation (point point_congr point_one point_mul point_embed)
open GaussianRationalConjugationFiniteOperations (pointBody point_body_at point_sum)
open GaussianRationalFiniteSum renaming sum → gsum
open GaussianRationalHorner (qmul)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at)
open GaussianRationalNaturalScale (naturalPoint natural_point_one)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalGaussianEmbedding (embed)
open TerminalCrossStack (adjust subst_adjust)
open TerminalRowWeightedGram (weightedGram weightedAdjoint weighted_adjoint_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "unitWeight" => (one : PTm 2)

def row (left : Bool) (A B k t : PTm n) := Fm.all (lt (var 0) (Syn.shift k) ⟶
  cell (Syn.shift A) (Syn.shift t) (var 0) ≐ adjust left (cell (Syn.shift B) (Syn.shift t) (var 0)))

def agrees (left : Bool) (A B b k : PTm n) := Fm.all (lt (var 0) (Syn.shift b) ⟶
  row left (Syn.shift A) (Syn.shift B) (Syn.shift k) (var 0))

ipra_subst row [Syn.subst_shift,Syn.shift_subst,subst_adjust]
ipra_subst agrees [Syn.subst_shift,Syn.shift_subst]

theorem read (left : Bool) (A B b k t i : PTm n) (e : Γ ⊢[PRAAx] agrees left A B b k)
    (ht : Γ ⊢[PRAAx] lt t b) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] cell A t i ≐ adjust left (cell B t i) := by
  ipra_specialize e at t as h with [ht] using [agrees]
  ipra_elim h at i with [hi] using [row,subst_adjust]

theorem real (left : Bool) (a : PTm n) : Γ ⊢[PRAAx] adjust left (embed a) ≐ embed a := by
  cases left
  · exact .eqRefl _
  · exact point_embed _

theorem mul (left : Bool) {x y a b : PTm n} (h : Γ ⊢[PRAAx] x ≐ adjust left a)
    (k : Γ ⊢[PRAAx] y ≐ adjust left b) : Γ ⊢[PRAAx] qmul x y ≐ adjust left (qmul a b) := by
  cases left
  · exact qmul_congr h k
  · exact (qmul_congr h k).eqTrans (point_mul a b).eqSymm

theorem congr (left : Bool) {x y : PTm n} (e : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] adjust left x ≐ adjust left y := by
  cases left
  · exact e
  · exact point_congr e

theorem conjugate (left : Bool) {x y : PTm n} (e : Γ ⊢[PRAAx] x ≐ adjust left y) :
    Γ ⊢[PRAAx] point x ≐ adjust left (point y) := by
  cases left <;> exact point_congr e

theorem adjoint (left : Bool) (A B b k m i t : PTm n)
    (e : Γ ⊢[PRAAx] agrees left A B b k) (hm : Γ ⊢[PRAAx] le m k)
    (hi : Γ ⊢[PRAAx] lt i m) (ht : Γ ⊢[PRAAx] lt t b) :
    Γ ⊢[PRAAx] cell (weightedAdjoint unitWeight A b m zero) i t ≐
      adjust left (cell (weightedAdjoint unitWeight B b m zero) i t) := by
  have eq := read left A B b k t i e ht (le_trans hi hm)
  have self : Γ ⊢[PRAAx] naturalPoint (inst2 unitWeight t zero) ≐
      adjust left (naturalPoint (inst2 unitWeight t zero)) := by
    simp only [inst2,PTm.subst_succ,PTm.subst_zero]
    cases left
    · exact .eqRefl _
    · exact natural_point_one.eqTrans (point_one.eqSymm.eqTrans (point_congr natural_point_one.eqSymm))
  have x := weighted_adjoint_at unitWeight A b m zero hi ht
  have y := weighted_adjoint_at unitWeight B b m zero hi ht
  exact x.eqTrans ((mul left self (conjugate left eq)).eqTrans (congr left y.eqSymm))

def body (left : Bool) := if left then pointBody scalarBody else scalarBody

theorem body_at (left : Bool) (t y : PTm n) :
    inst2 (body left) t y = adjust left (inst2 scalarBody t y) := by
  cases left
  · rfl
  · exact point_body_at _ _ _

theorem at_sum (left : Bool) (b y : PTm n) :
    Γ ⊢[PRAAx] gsum (body left) b y ≐ adjust left (gsum scalarBody b y) := by
  cases left
  · exact .eqRefl _
  · exact (point_sum _ _ _).eqSymm

theorem entry (left : Bool) (A B b k m i j : PTm n)
    (e : Γ ⊢[PRAAx] agrees left A B b k) (hm : Γ ⊢[PRAAx] le m k)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (weightedGram unitWeight A b m zero) i j ≐
      adjust left (cell (weightedGram unitWeight B b m zero) i j) := by
  let X := weightedAdjoint unitWeight A b m zero
  let Y := weightedAdjoint unitWeight B b m zero
  have eq := right_map_cell Y B m b m i j hi hj
  refine (right_map_cell X A m b m i j hi hj).eqTrans
    ((GaussianRationalFiniteSum.sum_congr_bounded scalarBody (body left) b (scalarData X A i j) (scalarData Y B i j) ?_).eqTrans
      ((at_sum left b _).eqTrans (congr left eq.eqSymm)))
  · dsimp only [X,Y]
    ipra_enter [ht] with [e,hm,hi,hj] using [subst_agrees]
    ipra_scope t sh Δ shifting [A,B,b,k,m,i,j]
    have h := adjoint left A' B' b' k' m' i' t e hm hi ht
    have g := read left A' B' b' k' t j' e ht (le_trans hj hm)
    rw [body_at]
    exact (scalar_body_at _ _ _ _ _).eqTrans ((mul left h g).eqTrans
      (congr left (scalar_body_at _ _ _ _ _).eqSymm))

#print axioms entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGramConjugation
