import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsLogMesh
import IPRADerivations.Core.SumTactics

/-! Transfer the prime-power weight through independent harmonic
meshes. A uniform error for each possible prime base suffices here. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsLambdaMesh

open_ipra exports
open LeanProofs.IPRA.Analysis
open HarmonicChebyshev (wt)
open Products (fact)
open Valuation (isP val)
open WeightedMangoldt (Lam lamB ppI inst2_lam congrPpI)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem gate (i j : PTm n) : Γ ⊢[PRAAx] le (isP i*ppI i j) one := by
  have prime : Γ ⊢[PRAAx] le (isP i) one := by
    ipra_rcases Valuation.isP_01 i as no | yes
    · exact Common.le_of_eq_zero no
    · exact le_congr yes.eqSymm (.eqRefl _) (le_refl _)
  have power : Γ ⊢[PRAAx] le (ppI i j) one :=
    le_congr (.eqRefl _) (one_mul _) (Common.mul_le_mul (Common.sg_le_one (val i j))
      (Common.eqb_le_one (pw i (val i j)) j))
  exact le_congr (.eqRefl _) (one_mul _) (Common.mul_le_mul prime power)

private theorem read (i j M F : PTm n) :
    Γ ⊢[PRAAx] inst2 (lamB wt) i (pairT j (pairT M F)) ≐
      (isP i*ppI i j)*inst2 wt i (pairT M F) := by
  rw [inst2_lam]
  exact congrMul (congrMul (.eqRefl _) (congrPpI (.eqRefl _) (fst_pair _ _)))
    (congrInst2 wt (.eqRefl _) (snd_pair _ _))

theorem row (i j k M N L R A : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (succ j)) (hj : Γ ⊢[PRAAx] le j k)
    (hM : Γ ⊢[PRAAx] le one M) (hN : Γ ⊢[PRAAx] le one N)
    (hL : Γ ⊢[PRAAx] le (M*k) L) (hR : Γ ⊢[PRAAx] le (N*k) R) (hA : Γ ⊢[PRAAx] le A N) :
    let F := fact L
    let G := fact R
    Γ ⊢[PRAAx] le (A*(G*inst2 (lamB wt) i (pairT j (pairT M F))))
      (A*(F*inst2 (lamB wt) i (pairT j (pairT N G)))+F*G) := by
  intro F G
  have less := le_trans (Order.le_of_lt_succ hi) hj
  have value := NearRowsLogMesh.weight i k M N L R A less hM hN hL hR hA
  ipra_rw [read i j M F, read i j N G]
  ipra_le! with [mul_le_mul_left (isP i*ppI i j) value,mul_le_mul_right (F*G) (gate (Γ := Γ) i j)]
    using [F,G]

theorem lam (j k M N L R A : PTm n)
    (hj : Γ ⊢[PRAAx] le j k) (hM : Γ ⊢[PRAAx] le one M) (hN : Γ ⊢[PRAAx] le one N)
    (hL : Γ ⊢[PRAAx] le (M*k) L) (hR : Γ ⊢[PRAAx] le (N*k) R) (hA : Γ ⊢[PRAAx] le A N) :
    let F := fact L
    let G := fact R
    Γ ⊢[PRAAx] le (A*(G*Lam wt j (pairT M F))) (A*(F*Lam wt j (pairT N G))+succ j*(F*G)) := by
  dsimp only [Lam]
  ipra_sum_lin on (succ j) [hi] with [hj,hM,hN,hL,hR,hA]
  ipra_scope i sh Δ shifting [j,k,M,N,L,R,A]
  exact row i j' k' M' N' L' R' A' hi hj hM hN hL hR hA

#print axioms row
#print axioms lam

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsLambdaMesh
