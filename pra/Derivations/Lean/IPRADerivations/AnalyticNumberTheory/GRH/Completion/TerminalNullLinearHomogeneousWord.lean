import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearDegreeKronecker

/-! Retain exactly the scalar exponential words of one prescribed total degree. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalMonicReconstruction (spike subst_spike spike_hit spike_miss)
open TerminalFillingKronecker (totalDegree)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def digitTotal (b N e : PTm n) := totalDegree (degreeCounts b e N) N
ipra_subst digitTotal [totalDegree,subst_degreeCounts]

def homogeneousTerm (f : PTm 2) (x b N k e : PTm n) :=
  spike k (exponentialWord f x b N e) (digitTotal b N e)
ipra_subst homogeneousTerm [subst_spike,subst_exponentialWord,subst_digitTotal]

def homogeneousData (x b N k : PTm n) := pairT (pairT x b) (pairT N k)
ipra_subst homogeneousData

def homogeneousBody (f : PTm 2) : PTm 2 :=
  let u := fstT (var 1)
  let v := sndT (var 1)
  homogeneousTerm f (fstT u) (sndT u) (fstT v) (sndT v) (var 0)

def homogeneous (f : PTm 2) (x b N k : PTm n) :=
  GaussianRationalFiniteSum.sum (homogeneousBody f) (pw b N) (homogeneousData x b N k)
ipra_subst homogeneous [subst_homogeneousData,GaussianRationalFiniteSum.subst_sum,pw,subst_ap2]

theorem homogeneous_at (f : PTm 2) (x b N k e : PTm n) :
    Γ ⊢[PRAAx] inst2 (homogeneousBody f) e (homogeneousData x b N k) ≐
      homogeneousTerm f x b N k e := by
  ipra_eval [homogeneousBody,homogeneousData,subst_homogeneousTerm]

theorem homogeneous_hit (f : PTm 2) (x b N k e : PTm n)
    (h : Γ ⊢[PRAAx] digitTotal b N e ≐ k) :
    Γ ⊢[PRAAx] inst2 (homogeneousBody f) e (homogeneousData x b N k) ≐
      exponentialWord f x b N e :=
  (homogeneous_at _ _ _ _ _ _).eqTrans (spike_hit _ _ _ h)

theorem homogeneous_miss (f : PTm 2) (x b N k e : PTm n)
    (h : Γ ⊢[PRAAx] neg (digitTotal b N e ≐ k)) :
    Γ ⊢[PRAAx] inst2 (homogeneousBody f) e (homogeneousData x b N k) ≐ qzero :=
  (homogeneous_at _ _ _ _ _ _).eqTrans (spike_miss _ _ _ h)

#print axioms homogeneous_at
#print axioms homogeneous_hit
#print axioms homogeneous_miss

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
