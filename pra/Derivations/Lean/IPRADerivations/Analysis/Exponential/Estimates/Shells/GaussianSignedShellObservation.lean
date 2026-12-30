import IPRADerivations.Analysis.Exponential.Estimates.Shells.GaussianSignedShellTerms
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianVariableBlocks
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Analysis.Names.Arithmetic.GaussianFixedTranslation

/-! # The signed shell sum at the reciprocal observation

Flatten the shells read by that observation. The entire finite prefix
agrees with the selected table. Translating the result by one adds the
origin without changing any of the clocks. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianSignedShell

open_ipra

open LeanProofs.IPRA.Foundations.VariableBlocks (start subst_start)
open GaussianBinaryAverage (denominator)
open GaussianNameReciprocal (anchor)
open GaussianRationalFiniteSum (sum)
open GaussianRationalSyntheticDivision (qone qadd_congr)
open GaussianShellDecay (weightedF)
open GaussianShellTable (entry shellF address address_at seriesF)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem block_eq (B : PTm 3) (len A a b : PTm 2) (r x : PTm n)
    (hr : Γ ⊢[PRAAx] lt r (count x)) :
    Γ ⊢[PRAAx] sum (terms A (weight B len A a b) a b) (inst2 len r x) (args len r x) ≐
      sum (offB (target B len A a b)) (inst2 len r x)
        (pairT (start len r x) (targetData B len A a b x)) := by
  ipra_qsum_congr [hj] with [hr] using [subst_count,subst_inst2,subst_args,subst_pairT,
    subst_start,subst_targetData]
  exact term_eq B len A a b _ _ _ hr hj

def outer (len A w a b : PTm 2) :=
  GaussianNamedFiniteSumFamily.body (shellF A w a b) (address len)

theorem outer_at (len A w a b : PTm 2) (r x : PTm n) :
    Γ ⊢[PRAAx] inst2 (outer len A w a b) r (pairT (precision x) x) ≐
      sum (terms A w a b) (inst2 len r x) (args len r x) := by
  have e := GaussianNamedFiniteSumFamily.term_at (Γ := Γ) (shellF A w a b)
    (address len) r (precision x) x
  rw [address_at] at e
  exact e.eqTrans (GaussianNamedFiniteSumFamily.sample_at weightedF (entry A w a b) _ _ _)

def series (B : PTm 3) (len A a b : PTm 2) :=
  seriesF len A (weight B len A a b) a b

def inputData (x : PTm n) := GaussianShellSeries.data (fstT x) x
ipra_subst inputData

theorem observation_eq (B : PTm 3) (len A a b : PTm 2) (x : PTm n) :
    Γ ⊢[PRAAx] ap2 (series B len A a b) (anchor one) (inputData x) ≐
      sum (target B len A a b) (size len x) (targetData B len A a b x) := by
  let w := weight B len A a b
  refine (GaussianShellSeries.sample_at (shellF A w a b) (address len) (fstT x)
    (anchor one) x).eqTrans ?_
  refine GaussianVariableBlocks.flatten len (outer len A w a b) (target B len A a b)
    (count x) x (pairT (precision x) x) _ ?_
  ipra_enter [hr] using [subst_count,subst_precision,subst_pairT,subst_targetData]
  exact (outer_at len A w a b (var 0) (Syn.shift x)).eqTrans (block_eq B len A a b _ _ hr)

def nameF (B : PTm 3) (len A a b : PTm 2) :=
  GaussianFixedTranslation.nameF (series B len A a b)
def data (x : PTm n) := GaussianFixedTranslation.data (inputData x) qone
ipra_subst data

theorem exact_anchor (B : PTm 3) (len A a b : PTm 2) (x : PTm n) :
    Γ ⊢[PRAAx] ap2 (nameF B len A a b) (anchor one) (data x) ≐
      denominator B (flat len A a b) (size len x) x :=
  (GaussianFixedTranslation.sample_at _ _ _ _).eqTrans
    (qadd_congr (observation_eq B len A a b x) (.eqRefl _))

#print axioms block_eq
#print axioms outer_at
#print axioms observation_eq
#print axioms exact_anchor

end LeanProofs.IPRA.Analysis.GaussianSignedShell
