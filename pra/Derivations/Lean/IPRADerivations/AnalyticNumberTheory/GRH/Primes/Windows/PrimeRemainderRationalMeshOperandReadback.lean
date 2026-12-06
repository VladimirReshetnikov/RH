import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalScaledMeshPrime
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderLocalMeshOperands

/-! The paid literal prime operand uses exactly the mesh coordinates
and root clock of the original finite centered transform. -/

set_option autoImplicit false
set_option maxHeartbeats 570000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalMeshOperandReadback

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open PrimeRemainderDirectTwistedFubini (parameters weightedBody)
open PrimeRemainderLocalMeshOperands (meshBase meshIncrement)
open PrimeRemainderVariableFiniteEuler (observedMean weightBody weightData)
open PrimeRemainderVariableFiniteEulerName (realRootClock subst_realRootClock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Identify the literal prime operand at 1/a³+j/Q with the exact
prime term of the chosen finite centered transform. -/
theorem prime_operand_at_mesh (q d a Q j X floor p : PTm n) :
    let A := pw a (num 3)
    let b := A*Q
    let m := Q+A*j
    let c := p+num 552
    let K := realRootClock X floor p b m
    let B := meshBase a Q
    let M := meshIncrement a one Q j
    let J := realRootClock X floor p B M
    Γ ⊢[PRAAx] qmul (radiusPoint b m) (qmul (radiusPoint b (b+m)) (observedMean q d c p K b m X)) ≐
      qmul (radiusPoint B M) (qmul (radiusPoint B (B+M)) (observedMean q d c p J B M X)) := by
  intro A b m c K B M J
  have bEq : Γ ⊢[PRAAx] b ≐ B := .eqRefl b
  have mEq : Γ ⊢[PRAAx] m ≐ M := by
    dsimp only [m,M,A,meshIncrement]
    ipra_ring
  have sumEq : Γ ⊢[PRAAx] b+m ≐ B+M := congrAdd bEq mEq
  have clockEq : Γ ⊢[PRAAx] K ≐ J := by
    ipra_congr (realRootClock (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl X,.eqRefl floor,.eqRefl p,bEq,mEq] using [subst_realRootClock]
  have input : Γ ⊢[PRAAx] parameters q d c (weightData p K (b+m) b) ≐
      parameters q d c (weightData p J (B+M) B) :=
    congrPairT (.eqRefl (pairT q d)) (congrPairT (.eqRefl c)
      (congrPairT (congrPairT (.eqRefl p) clockEq) (congrPairT sumEq bEq)))
  have observed : Γ ⊢[PRAAx] observedMean q d c p K b m X ≐ observedMean q d c p J B M X :=
    qmul_congr (.eqRefl _) (sum_index_congr (weightedBody weightBody) (.eqRefl X) input)
  exact qmul_congr (radius_congr bEq mEq) (qmul_congr (radius_congr bEq sumEq) observed)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalMeshOperandReadback
