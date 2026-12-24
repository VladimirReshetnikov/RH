import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMaskedProduct
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiSelectedFactors
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiRowSeparation

/-! # Products of split-place selectors over Jacobi supports

One matrix records the selected places below each cutoff. The product
starts at the identity and remains an integral multiplication operator. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open ModularArithmetic.Jacobi (placeSelector subst_placeSelector selector_pair)
open LeanProofs.IPRA.Analysis
open RationalMaskedProduct
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalMatrixAlgebra (identityMat matMul)
open RationalStarAlgebraTraceForm (isRatAlg inRegAlg subst_isRatAlg subst_inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q h M j v T m E e i : PTm n}

def selectorData (q h M j v T m : PTm n) := pairT (factorData q h M j v) (pairT T m)
ipra_subst selectorData [subst_pairT,subst_factorData]

def supportBody : PTm 2 :=
  let z := fstT (var 1)
  let r := sndT (sndT (sndT z))
  primeMask (fstT z) (fstT (sndT z)) (fstT (sndT (sndT z))) (fstT r) (sndT r) (var 0)

def selectorBody : PTm 2 :=
  let z := fstT (var 1)
  let r := sndT (var 1)
  placeSelector (fstT z) (fstT (sndT z)) (fstT r) (sndT r) (var 0)

def selectors (q h M j v T m i : PTm n) :=
  product supportBody selectorBody i (selectorData q h M j v T m) m

ipra_subst selectors [subst_product,subst_selectorData]

theorem support_at (q h M j v T m i : PTm n) :
    Γ ⊢[PRAAx] inst2 supportBody i (selectorData q h M j v T m) ≐ primeMask q h M j v i := by
  ipra_eval! [supportBody,selectorData,factorData,subst_primeMask]

theorem selector_at (q h M j v T m i : PTm n) :
    Γ ⊢[PRAAx] inst2 selectorBody i (selectorData q h M j v T m) ≐ placeSelector q h T m i := by
  ipra_eval! [selectorBody,selectorData,factorData,subst_placeSelector]

theorem selectors_zero (q h M j v T m : PTm n) :
    Γ ⊢[PRAAx] selectors q h M j v T m zero ≐ identityMat m :=
  product_zero _ _ _ _

theorem selectors_skip (T m : PTm n) (off : Γ ⊢[PRAAx] primeMask q h M j v i ≐ zero) :
    Γ ⊢[PRAAx] selectors q h M j v T m (succ i) ≐ selectors q h M j v T m i :=
  product_skip _ _ m ((support_at _ _ _ _ _ T m _).eqTrans off)

theorem selectors_take (T m : PTm n) (on : Γ ⊢[PRAAx] primeMask q h M j v i ≐ one) :
    Γ ⊢[PRAAx] selectors q h M j v T m (succ i) ≐
      matMul (placeSelector q h T m i) (selectors q h M j v T m i) m m m := by
  refine (product_take _ selectorBody m ((support_at _ _ _ _ _ T m _).eqTrans on)).eqTrans ?_
  ipra_rw [selector_at] using [RationalMatrixAlgebra.subst_matMul]

theorem selectors_closed (q h M j v i : PTm n)
    (alg : Γ ⊢[PRAAx] isRatAlg E e m) (reg : Γ ⊢[PRAAx] inRegAlg E e m T)
    (ht : Γ ⊢[PRAAx] integerRect T m m) :
    let U := selectors q h M j v T m i
    Γ ⊢[PRAAx] integerRect U m m ⋏ inRegAlg E e m U := by
  refine product_closed supportBody selectorBody alg ?_
  ipra_enter [_hi] with [alg,reg,ht] using [subst_isRatAlg,subst_inRegAlg,subst_integerRect,
    subst_admissible,subst_selectorData]
  unfold admissible
  ipra_rw [support_at,selector_at] using [subst_integerRect,subst_inRegAlg]
  have both := (selector_pair (Syn.shift q) (Syn.shift h) (var 0) alg reg ht).andE₂.andE₂
  refine .orE (mask_bit _ _ _ _ _ _) (.orI₁ .hyp0) (.orI₂ (.andI .hyp0 ?_))
  exact .andI both.andE₁.wk both.andE₂.andE₁.wk

#print axioms subst_selectorData
#print axioms subst_selectors
#print axioms support_at
#print axioms selector_at
#print axioms selectors_zero
#print axioms selectors_skip
#print axioms selectors_take
#print axioms selectors_closed

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
