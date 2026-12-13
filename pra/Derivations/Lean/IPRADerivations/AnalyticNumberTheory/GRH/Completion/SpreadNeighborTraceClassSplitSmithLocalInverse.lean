import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithPreimage

/-! The progression puts p above the full scalar denominator of the
ordinary inverse. Thus its normalized inverse is p-integral. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadCodedMatrixAlgebra
open SpreadMatrixTrace (same chain flip pre post assoc)
variable {n : ℕ} {Γ : List (Fm PTm n)} {N X Y Z A B E F G H c : PTm n}
open SpreadNeighborSplitChart (halfRank progression tower_room above_disc)
open SpreadNeighborSplitWeak (width modulus seed change_chart)
open SpreadNeighborTraceForm (pull)
open SpreadCodedTraceFamily (omegaMat)
open SpreadCodedTowerHenselSeed (matIntegral_of_integerCells)
open SpreadCodedCyclotomicGramInverse (towerLattice)
open SpreadCodedHermitianNewton (pull_congr)
open SpreadCodedPAdicIntegrality
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
variable {p k : PTm n}

open SpreadNeighborSplitChart (progression_large)
open SpreadCodedTowerHenselSeed (towerLatticeInv qmul_naturalPoint_ofGaussian_oneCode)
open SpreadCodedShellBounds (tower_lattice_inverse_pair_exact)
open GaussianRationalHorner (ofGaussian)
open ComplexLogarithmRemainder (oneCode)
open GaussianRationalPowerAlgebra (qmul_commutative)
open LeanProofs.IPRA.AnalyticNumberTheory.Euler (rem_small)

private theorem four_more {x : PTm n} (hx : Γ ⊢[PRAAx] le one x) :
    Γ ⊢[PRAAx] lt x (two*two*x) := by ipra_le! with [hx]

theorem prime_above_scale {q : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] le one q) (a : Γ ⊢[PRAAx] rem p (progression q) ≐ one) :
    Γ ⊢[PRAAx] lt (num 9239*q) p := by
  have h : Γ ⊢[PRAAx] le two (progression q) := by ipra_le! with [progression_large hq]
  ipra_cases (lt_or_le p (progression q)) as [small,large] with [hp,hq,h,a]
  · have z := (rem_small h small).eqSymm.eqTrans a
    exact .botE _ (lt_irrefl one _ (le_congr (.eqRefl _) z hp.andE₁))
  exact lt_of_lt_of_le (four_more (Common.one_le_mul (num 9239) q (by ipra_le!) hq)) large

theorem local_inverse (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] rem p (progression (modulus s e)) ≐ one) :
    let N := width s e
    let D := matScale (ofGaussian oneCode (num 9239 * modulus s e)) (towerLatticeInv s e) N N
    Γ ⊢[PRAAx] matIntegral p D N N ⋏
      same (rightMap D (towerLattice s e) N N N) (matId N) N N := by
  have h := tower_lattice_inverse_pair_exact (Γ := Γ) s e
  ipra_rcases h as ⟨hd,_,b,_,_,v⟩
  have r := rem_small hp.andE₁ (prime_above_scale hp (tower_room s e hp a).andE₁ a)
  have d : Γ ⊢[PRAAx] neg (dvd p (num 9239 * modulus s e)) :=
    .impI (lt_irrefl zero _ (le_congr (.eqRefl _) (r.wk.eqSymm.eqTrans Prf.hyp0) hd.wk))
  let z := ofGaussian oneCode (num 9239 * modulus s e)
  have t := qmul_naturalPoint_ofGaussian_oneCode hd
  exact .andI (matDivisible_congr_exp (zero_add zero)
    (matDivisible_matScale hp (reciprocal_integral hd hp d) (matIntegral_of_integerCells hp b)))
    (chain (rightMap_scale_left z _ _ _ _ _) (chain (matScale_congr (.eqRefl z) v)
      (chain (matScale_mul _ _ _ _ _) (chain (matScale_congr
        ((qmul_commutative _ _).eqTrans t) (same_refl _ _ _)) (matScale_one _ _ _ (matId_canonical _))))))

#print axioms prime_above_scale
#print axioms local_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
