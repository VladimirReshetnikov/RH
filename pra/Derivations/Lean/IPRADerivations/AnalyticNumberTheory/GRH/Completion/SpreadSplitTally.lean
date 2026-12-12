import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitIndicator
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitCounting

/-! Count accepted group elements for one dual pair, then
sum the counts over all dual pairs. Both counts are ordinary
natural-number folds over the same ordered indices as the
Gaussian sum. -/

set_option autoImplicit false
set_option maxHeartbeats 245000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedReflection (allB all_elim all_cases all_fail)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open SpreadClassMass (unitPhase subst_unitPhase unit_hit)
open GaussianRationalHorner (qmul qzero subst_qzero)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalFubini (row rowFirst rowBody row_entry)
open GaussianRationalRiemannRefinement (constantBody constant_sum)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianRationalNaturalScale (natural_point_zero natScale_as_product)
open SpreadClassMass (count lift lift_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def testBody (A L X : PTm 2) : PTm 2 :=
  let k := sndT (var 1)
  accepted A L X (fstT k) (fstT (var 1)) (var 0) (sndT k)

def tally (A L X : PTm 2) : PTm 2 :=
  let k := fstT (sndT (var 1))
  let G := survivors (fstT (fstT k)) (sndT (fstT k)) (sndT k)
  ap2 (sumF (testBody A L X)) G (pairT (var 0) (var 1))

def completeAt (A L X : PTm 2) (V G d w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift G) ⟶
    cancels A L X (Syn.shift V) (Syn.shift d) (var 0) (Syn.shift w))

def complete (A L X : PTm 2) (V G D w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift D) ⟶
    completeAt A L X (Syn.shift V) (Syn.shift G) (var 0) (Syn.shift w))

ipra_subst completeAt [Syn.subst_shift,Syn.shift_subst]
ipra_subst complete [Syn.subst_shift,Syn.shift_subst]

theorem test_at (A L X : PTm 2) (V d g w : PTm n) :
    Γ ⊢[PRAAx] inst2 (testBody A L X) g (pairT d (pairT V w)) ≐ accepted A L X V d g w := by
  ipra_eval [testBody,subst_accepted]

theorem tally_at (A L X : PTm 2) (p N s V d z : PTm n) :
    let t := pairT V (data p N s z)
    Γ ⊢[PRAAx] inst2 (tally A L X) d t ≐ ap2 (sumF (testBody A L X)) (survivors p N s) (pairT d t) := by
  intro t
  unfold t data parameters
  ipra_eval [tally,subst_survivors]

theorem tally_value (A L X : PTm 2) (p N s V d z : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] completeAt A L X V (survivors p N s) d (data p N s z)) :
    let t := pairT V (data p N s z)
    Γ ⊢[PRAAx] row (line A L X) d (survivors p N s) t ≐
      qmul (naturalPoint V) (naturalPoint (inst2 (tally A L X) d t)) := by
  intro t
  refine Prf.eqTrans ?_ (bit_congr V (tally_at A L X p N s V d z).eqSymm)
  refine Prf.eqTrans ?_ (qmul_congr (.eqRefl _) (count (testBody A L X) (survivors p N s) (pairT d t)))
  unfold t
  ipra_qsum_congr [hg] with [hp] using [subst_data,subst_naturalPoint]
  rw [lift_at]
  have rows := h.allOpen
  simp only [Syn.shift,subst_survivors,subst_data] at rows
  exact (line_value _ _ _ _ _ _ _ _ _ _ hp (rows.wk.impE hg)).eqTrans
    (bit_congr _ (test_at _ _ _ _ _ _ _).eqSymm)

theorem counted (A L X : PTm 2) (p N s V H z : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] complete A L X V (survivors p N s) (pred p * H) (data p N s z)) :
    let B := ap2 (sumF (tally A L X)) (pred p * H) (pairT V (data p N s z))
    Γ ⊢[PRAAx] total A L X p N s V H z ≐ qmul (naturalPoint V) (naturalPoint B) := by
  intro B
  unfold total
  refine Prf.eqTrans ?_ (qmul_congr (.eqRefl _) (count (tally A L X) (pred p * H) (pairT V (data p N s z))))
  ipra_qsum_congr [hd] with [hp] using [subst_data,subst_survivors,subst_naturalPoint]
  rw [lift_at]
  have cols := h.allOpen
  simp only [Syn.shift,PTm.subst_mul,PTm.subst_pred,subst_survivors,subst_data] at cols
  exact tally_value _ _ _ _ _ _ _ _ _ hp (cols.wk.impE hd)

#print axioms tally_value
#print axioms counted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
