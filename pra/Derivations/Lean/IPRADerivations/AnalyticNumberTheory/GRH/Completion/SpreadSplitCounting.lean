import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitAction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassPrice

/-! Count the admissible basis changes for each term in the
dual average. A common support size multiplies the sum of the
individual counts. The averaging denominator is the number
of terms, including repetitions. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension support subst_dimension subst_support)
open SpreadKrylov (perPlace subst_perPlace)
open LeanProofs.IPRA.Analysis
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalHorner (qmul)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalMetric (qsub)
open GaussianPositiveRealArithmetic (positive)
open GaussianRationalRiemannRefinement (weight)
open SpreadClassPairing (meanEnergy)
open SpreadClassMass (price correlations)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure Counts where
  U : PTm 3
  X : PTm 3
  R : PTm 3
  Y : PTm 3
  A : PTm 2
  b : PTm 2
  h : PTm 2
  d : PTm 2
  V : PTm 2
  S : PTm 2
  ρ : PTm 2
  v : PTm 2
  localSize : PTm 2
  size : PTm 2

namespace Counts

variable (c : Counts)

def basisTest (p r k s i z : PTm n) :=
  perPlace c.U c.X c.R c.Y c.A c.b c.h c.d c.V c.S c.ρ c.v c.localSize p r k (pairT i z) s ⋏
    le (inst2 c.size i z) (ap2 (prodF c.localSize) s (pairT i z))

def tests (p r k s D z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift D) ⟶
    c.basisTest (Syn.shift p) (Syn.shift r) (Syn.shift k) (Syn.shift s) (var 0) (Syn.shift z))

ipra_subst basisTest
ipra_subst tests [Syn.subst_shift,Syn.shift_subst]

theorem aggregate (p r k s D z : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hs : Γ ⊢[PRAAx] le (two*s) (pred p)) (h : Γ ⊢[PRAAx] c.tests p r k s D z) :
    Γ ⊢[PRAAx] le (support p r k s * ap2 (sumF c.size) D z)
      (D * (survivors p (dimension r k) s * two)) := by
  ipra_sum_lin on D [hi] with [hp,hs] using [subst_support,subst_survivors,subst_dimension]
  have a := h.allOpen.wk.impE hi
  exact SpreadSingular.level _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hs a.andE₁ a.andE₂

end Counts

theorem correlation_formula (Y : PTm 2) (p N s y : PTm n) (f : Γ ⊢[PRAAx] field p N) :
    let G := survivors p N s
    let x := parameters p N s
    Γ ⊢[PRAAx] meanEnergy Y conjugate G G x y ≐ qmul (weight one one G) (correlations Y conjugate G G x y) :=
  SpreadClassMass.correlation _ _ _ _ _ _ _ _ _ (nonempty _ _ _ f) (conjugation_action _ _ _ _ f)

theorem mass (c : Counts) (Y : PTm 2) (p r k s D z y : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (prime : Γ ⊢[PRAAx] Primes.prime p)
    (hs : Γ ⊢[PRAAx] le (two*s) (pred p)) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] c.tests p r k s D z) :
    let G := survivors p (dimension r k) s
    let x := parameters p (dimension r k) s
    (Γ ⊢[PRAAx] price (support p r k s * ap2 (sumF c.size) D z) D (correlations Y conjugate G G x y)) →
    (Γ ⊢[PRAAx] positive (qsub (naturalPoint two) (meanEnergy Y conjugate G G x y))) := by
  intro G x estimate
  have hn : Γ ⊢[PRAAx] le one (dimension r k) := by unfold dimension; ipra_le!
  have f : Γ ⊢[PRAAx] field p (dimension r k) := .andI hp (.andI hn prime)
  exact SpreadClassMass.mass_bound _ _ _ _ _ _ _ _ _ (nonempty _ _ _ f) (conjugation_action _ _ _ _ f)
    (SpreadClassMass.pay _ _ _ _ hd (sum_canonical _ _ _) estimate (c.aggregate _ _ _ _ _ _ hp hs h))

#print axioms Counts.aggregate
#print axioms correlation_formula
#print axioms mass

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
