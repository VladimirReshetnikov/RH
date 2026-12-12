import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderHarmonicBound
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.MeshChange
import IPRADerivations.Analysis.Gamma.EulerProducts.GammaEulerMesh
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.AlgebraTactics

/-! Compare the harmonic logarithms at two independently chosen meshes.
The common refinement is used only in the proof. Each stored factorial
denominator need cover only the nodes on its own mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsLogMesh

open_ipra
open LeanProofs.IPRA.Analysis
open Harmonic (S hB)
open HarmonicChebyshev (S_mono wt wt_at)
open MeshChange (mesh_pair S_denom)
open PrimeRemainderHarmonicBound (logNum)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem split (j M F : PTm n) (hj : Γ ⊢[PRAAx] le one j) :
    Γ ⊢[PRAAx] S (M*j) F ≐ S M F+logNum M F j :=
  eq_add_of_le (S_mono F (le_congr (Common.mul_one_right M) (.eqRefl _) (mul_le_mul_left M hj)))

theorem rebase (j M L X : PTm n) (hj : Γ ⊢[PRAAx] le one j)
    (hL : Γ ⊢[PRAAx] le (M*j) L) (hx : Γ ⊢[PRAAx] le L X) :
    Γ ⊢[PRAAx] fact L*logNum M (fact X) j ≐ fact X*logNum M (fact L) j := by
  have lo := le_trans (le_congr (Common.mul_one_right M) (.eqRefl _) (mul_le_mul_left M hj)) hL
  have hi := S_denom hL hx
  ipra_rw [split j M (fact X) hj,split j M (fact L) hj] at hi
  ipra_lc natEq hi - natEq (S_denom lo hx)

private theorem shared (j M N X A : PTm n)
    (hj : Γ ⊢[PRAAx] le one j) (hM : Γ ⊢[PRAAx] le one M) (hN : Γ ⊢[PRAAx] le one N)
    (hX : Γ ⊢[PRAAx] le (N*(M*j)) X) (hA : Γ ⊢[PRAAx] le A N) :
    Γ ⊢[PRAAx] le (A*logNum M (fact X) j) (A*logNum N (fact X) j+fact X) := by
  have first := (mesh_pair hM hj hN hX).andE₁
  have last := (mesh_pair hN hj hM (le_congr (by ipra_ring) (.eqRefl _) hX)).andE₂
  have matchTop := congrAp2 (sumF hB) (show Γ ⊢[PRAAx] N*(M*j) ≐ M*(N*j) by ipra_ring)
    (.eqRefl (fact X))
  have matchBase := congrAp2 (sumF hB) (mul_comm (Γ := Γ) N M) (.eqRefl (fact X))
  have bound : Γ ⊢[PRAAx] le (logNum M (fact X) j) (logNum N (fact X) j+quo (fact X) N) := by
    ipra_le! with [first,last,matchTop,matchBase,split j M (fact X) hj,split j N (fact X) hj]
  have gap := le_trans (mul_le_mul_right (quo (fact X) N) hA)
    (Division.mul_quo_le (Common.pos_of_one_le hN))
  ipra_le! with [mul_le_mul_left A bound,gap]

/-- The error in this direction costs one step on the second mesh.
There is no divisibility or order condition on the two meshes. -/
theorem compare (j k M N L R A : PTm n)
    (hj : Γ ⊢[PRAAx] le j k) (hM : Γ ⊢[PRAAx] le one M) (hN : Γ ⊢[PRAAx] le one N)
    (hL : Γ ⊢[PRAAx] le (M*k) L) (hR : Γ ⊢[PRAAx] le (N*k) R) (hA : Γ ⊢[PRAAx] le A N) :
    let F := fact L
    let G := fact R
    Γ ⊢[PRAAx] le (A*(G*logNum M F j)) (A*(F*logNum N G j)+F*G) := by
  intro F G
  ipra_rcases lt_or_le zero j as pos | small with *
  · let X := L+R+N*(M*j)
    have hX := shared j M N X A pos hM hN (le_add_left _ _) hA
    have left := rebase j M L X pos (le_trans (mul_le_mul_left M hj) hL)
      (le_trans (le_add_right _ _) (le_add_right _ _))
    have right := rebase j N R X pos (le_trans (mul_le_mul_left N hj) hR)
      (le_trans (le_add_left _ _) (le_add_right _ _))
    apply Common.mul_cancel_le (GammaEulerMesh.factorial_positive X)
    ipra_le! with [mul_le_mul_left (F*G) hX,congrMul (.eqRefl (A*G)) left,
      congrMul (.eqRefl (A*F)) right] using [F,G]
  · have low : _ ⊢[PRAAx] logNum M F j ≐ zero :=
      S_mono F (show _ ⊢[PRAAx] le (M*j) M by ipra_le! with [mul_le_mul_left M small])
    ipra_rw [low]
    ipra_le!

theorem weight (j k M N L R A : PTm n)
    (hj : Γ ⊢[PRAAx] le j k) (hM : Γ ⊢[PRAAx] le one M) (hN : Γ ⊢[PRAAx] le one N)
    (hL : Γ ⊢[PRAAx] le (M*k) L) (hR : Γ ⊢[PRAAx] le (N*k) R) (hA : Γ ⊢[PRAAx] le A N) :
    let F := fact L
    let G := fact R
    Γ ⊢[PRAAx] le (A*(G*inst2 wt j (pairT M F))) (A*(F*inst2 wt j (pairT N G))+F*G) := by
  intro F G
  ipra_rw [wt_at j M F,wt_at j N G]
  exact compare j k M N L R A hj hM hN hL hR hA

theorem component (k M N L R φ : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hN : Γ ⊢[PRAAx] le one N)
    (hL : Γ ⊢[PRAAx] le (M*k) L) (hR : Γ ⊢[PRAAx] le (N*k) R)
    (fine : Γ ⊢[PRAAx] le (num 3*k) N) (hφ : Γ ⊢[PRAAx] le one φ) :
    let F := fact L
    let G := fact R
    Γ ⊢[PRAAx] le (num 3*k*(G*logNum M F k)) (num 3*k*(F*logNum N G k)+F*G*φ) := by
  intro F G
  exact le_trans (compare k k M N L R _ (le_refl _) hM hN hL hR fine)
    (add_le_add₂ (le_refl _) (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ hφ)))

#print axioms compare
#print axioms weight
#print axioms component

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsLogMesh
