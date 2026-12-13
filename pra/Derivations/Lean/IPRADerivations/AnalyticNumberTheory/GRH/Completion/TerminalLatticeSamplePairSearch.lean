import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairPool

/-! Choose a conjugate address by bounded search. A zero of the
search cost is the cleared squared distance inequality used in
the projection. The search runs over the original scalar list. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalConjugation (point subst_point)
open GaussianRationalMetric (qsub qnormSq squaredTolerance bounded distanceBounded
  subst_qsub subst_qnormSq subst_squaredTolerance)
open RationalArgmin (left subst_left)
open TerminalGeneratorProjection (subst_target approx)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def evaluation (W m i j : PTm n) := TerminalGeneratorProjection.target (get W j) m i

def pairCost (W m i E R j k : PTm n) :=
  let q := qnormSq (qsub (point (evaluation W m i k)) (evaluation W m i j))
  let b := squaredTolerance E R
  monus (left q b) (left b q)

def searchData (W m i E R : PTm n) := pairT (pairT W m) (pairT i (pairT E R))

def searchBody : PTm 7 := pairCost (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 0)

def companion (W m i E R j : PTm n) :=
  Search.Finite.mu searchBody (succ (fstT W)) ![W,m,i,E,R,j]

ipra_subst evaluation [subst_target,subst_get]
ipra_subst pairCost [subst_qnormSq,subst_qsub,subst_evaluation,subst_point,subst_squaredTolerance,subst_left]
ipra_subst searchData
theorem subst_companion {l : ℕ} (σ : Fin n → PTm l) (W m i E R j : PTm n) :
    Syn.subst σ (companion W m i E R j) = companion (Syn.subst σ W) (Syn.subst σ m)
      (Syn.subst σ i) (Syn.subst σ E) (Syn.subst σ R) (Syn.subst σ j) := by
  simp only [companion,Search.Finite.subst_mu,PTm.subst_succ,subst_fstT]
  congr 1
  funext a
  fin_cases a <;> rfl

variable (W m i E R j : PTm n)

theorem search_value (k : PTm n) :
    Search.Finite.applyBody searchBody k ![W,m,i,E,R,j] = pairCost W m i E R j k := by
  simp [Search.Finite.applyBody,searchBody,subst_pairCost]
  rfl

theorem companion_works (B k : PTm n) (hk : Γ ⊢[PRAAx] lt k (succ (fstT W)))
    (h : Γ ⊢[PRAAx] approx (point (evaluation W m i k)) (evaluation W m i j) E B R) :
    Γ ⊢[PRAAx] approx (point (evaluation W m i (companion W m i E R j))) (evaluation W m i j) E B R := by
  have zeroCost : Γ ⊢[PRAAx] pairCost W m i E R j k ≐ zero := h.andE₁
  rw [← search_value] at zeroCost
  have s := (Search.Finite.search_found zeroCost hk).andE₂.andE₁
  rw [search_value] at s
  exact .andI s h.andE₂

#print axioms subst_companion
#print axioms search_value
#print axioms companion_works

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
