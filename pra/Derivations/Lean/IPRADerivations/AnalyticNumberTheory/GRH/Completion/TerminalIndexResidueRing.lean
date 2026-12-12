import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexResidueSum

/-! Three congruence rules for the actual polynomial instructions in
a signed Leibniz expansion, including arbitrary common signs. -/

set_option autoImplicit false
set_option maxHeartbeats 290000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexResidues

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalCoefficientScaling (scaled evaluation_linearity scaled_length)
open GaussianRationalHorner (canonical)
open GaussianRationalMonicReduction (singleton singleton_length singleton_evaluation)
open GaussianRationalPolynomialBuffers (added subst_added)
open GaussianRationalPolynomialProduct (product product_length product_evaluation)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianTranslatedNonconstant (recode_eq)
open TerminalIndexSplit (multiplies)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem plus {F m A B a U V : PTm n}
    (hm : Γ ⊢[PRAAx] le one m)
    (ha : Γ ⊢[PRAAx] length A ≐ succ a) (hb : Γ ⊢[PRAAx] length B ≐ succ a)
    (hu : Γ ⊢[PRAAx] length U ≐ succ a) (hv : Γ ⊢[PRAAx] length V ≐ succ a)
    (x : Γ ⊢[PRAAx] reduce F m A a ≐ reduce F m U a)
    (y : Γ ⊢[PRAAx] reduce F m B a ≐ reduce F m V a) :
    Γ ⊢[PRAAx] reduce F m (added A B (succ a)) a ≐ reduce F m (added U V (succ a)) a := by
  refine (addition _ _ _ _ _ hm ha hb).eqTrans ?_
  ipra_rw [x,y] using [subst_added]
  exact (addition _ _ _ _ _ hm hu hv).eqSymm

theorem multiply {F m A B a b U V : PTm n}
    (hm : Γ ⊢[PRAAx] le one m)
    (ha : Γ ⊢[PRAAx] length A ≐ succ a) (hb : Γ ⊢[PRAAx] length B ≐ succ b)
    (hu : Γ ⊢[PRAAx] length U ≐ succ a) (hv : Γ ⊢[PRAAx] length V ≐ succ b)
    (x : Γ ⊢[PRAAx] reduce F m A a ≐ reduce F m U a)
    (y : Γ ⊢[PRAAx] reduce F m B b ≐ reduce F m V b) :
    Γ ⊢[PRAAx] reduce F m (product A B a b) (a+b) ≐ reduce F m (product U V a b) (a+b) := by
  refine times hm ha hb (product_length _ _ _ _) hu hv (product_length _ _ _ _) ?_ ?_ x y
  · unfold multiplies
    ipra_enter with [ha,hb] using [subst_length]
    exact (product_evaluation _ _ _ _ _ ha hb).eqSymm
  · unfold multiplies
    ipra_enter with [hu,hv] using [subst_length]
    exact (product_evaluation _ _ _ _ _ hu hv).eqSymm

private theorem scalar (A s : PTm n) (hs : Γ ⊢[PRAAx] canonical s) :
    Γ ⊢[PRAAx] multiplies (singleton s) A (scaled A s) := by
  unfold multiplies
  ipra_enter with [hs]
  exact (qmul_congr ((singleton_evaluation _ _).eqTrans (recode_eq _ hs)) (.eqRefl _)).eqTrans
    (evaluation_linearity _ _ _).eqSymm

theorem scale {F m A U a s : PTm n}
    (hm : Γ ⊢[PRAAx] le one m) (hs : Γ ⊢[PRAAx] canonical s)
    (ha : Γ ⊢[PRAAx] length A ≐ succ a) (hu : Γ ⊢[PRAAx] length U ≐ succ a)
    (x : Γ ⊢[PRAAx] reduce F m A a ≐ reduce F m U a) :
    Γ ⊢[PRAAx] reduce F m (scaled A s) a ≐ reduce F m (scaled U s) a :=
  times (a := zero) (u := zero) hm (singleton_length s) ha ((scaled_length _ _).eqTrans ha)
    (singleton_length s) hu ((scaled_length _ _).eqTrans hu) (scalar A s hs) (scalar U s hs) (.eqRefl _) x

#print axioms plus
#print axioms multiply
#print axioms scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexResidues
