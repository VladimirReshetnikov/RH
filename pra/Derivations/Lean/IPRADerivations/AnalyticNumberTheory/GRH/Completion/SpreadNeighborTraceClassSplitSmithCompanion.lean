import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithPartner

/-! The exact rational return map preserves the second trace form.
At the split prime the ordinary Hensel approximation also preserves
this form modulo p, at every requested lift precision. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianIntegerCells (integerCells_rightMap canonicalCells_of_integerCells)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArithmetic (select_one)
open SpreadCodedAdaptedNeighbor (adaptedSplitForm_eq_pull)
open SpreadCodedKroneckerDeterminant (integerCells)
open SpreadCodedMatrixAlgebra
open SpreadCodedPAdicIntegrality
open SpreadCodedHermitianNewton (pull_congr)
open SpreadCodedSplitNeighborDeterminant (coded_isometry_symm)
open SpreadCodedTowerHenselSeed (matIntegral_of_integerCells)
open SpreadCodedTraceFamily (omegaMat_integer)
open SpreadMatrixTrace (same)
open SpreadNeighborSplitChart (halfRank progression)
open SpreadNeighborSplitWeak (width modulus seed change_chart)
open SpreadNeighborTraceForm (pull subst_pull)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k : PTm n}

theorem partner_return (s e : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e)) :
    let N := width s e
    Γ ⊢[PRAAx] same (pull (partner s e p k) (inbound s e p k) N) (basePartner s e) N N :=
  coded_isometry_symm (basePartner s e) (partner s e p k) (outbound s e p k)
    (inbound s e p k) (width s e) (rightMap_canonical _ _ _ _ _)
    (same_refl _ _ _) (inverse_transition s e hp hk).andE₁

theorem partner_seed (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (a : Γ ⊢[PRAAx] rem p (progression (modulus s e)) ≐ one) :
    let N := width s e
    let F := towerBack s e p k
    Γ ⊢[PRAAx] matDivisible p one
      (matSub (pull (partner s e p k) F N) (basePartner s e) N N) N N := by
  have t := integral_frame s e p hk
  ipra_rcases t as ⟨x,y,g,_⟩
  have b : Γ ⊢[PRAAx] integerCells (basePartner s e) (width s e) :=
    integerCells_rightMap (tower_integer s e) (omegaMat_integer _)
  have u := seed hp (canonicalCells_of_integerCells b) (matIntegral_of_integerCells hp b)
    (matIntegral_of_integerCells hp x) (matIntegral_of_integerCells hp y) g
    (partner_support s e hp hk a)
  have v := adaptedSplitForm_eq_pull (Γ := Γ) (basePartner s e) (towerChart s e p k) p k (width s e)
  exact matDivisible_of_same (matSub_congr (pull_congr v (same_refl _ _ _)) (same_refl _ _ _))
    u.andE₂

theorem partner_first_digit (s e r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (a : Γ ⊢[PRAAx] rem p (progression (modulus s e)) ≐ one) :
    let N := width s e
    let F := localMap s e p k p r
    Γ ⊢[PRAAx] matDivisible p one
      (matSub (pull (partner s e p k) F N) (basePartner s e) N N) N N := by
  have h := integral_lift s e r hp hk a
  ipra_rcases h as ⟨_,v,_,_,_,t,d⟩
  dsimp only [localMap]
  have z : Γ ⊢[PRAAx] p ≐ p := .eqRefl p
  ipra_rw [select_one _ _ _ (eqb_of_eq z)] using [subst_matDivisible,subst_matSub,subst_pull]
  exact SpreadNeighborSplitWeak.join hp (change_chart hp (matIntegral_of_integerCells hp (partner_integer s e hp hk a))
    t (matIntegral_of_integerCells hp v) d) (partner_seed s e hp hk a)

#print axioms partner_return
#print axioms partner_seed
#print axioms partner_first_digit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
