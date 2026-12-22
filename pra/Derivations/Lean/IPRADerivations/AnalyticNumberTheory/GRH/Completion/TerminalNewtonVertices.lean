import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNewtonMatch

/-! Recover the exact ordinate at the far endpoint of an occupied
segment. The lower estimate from the first strict drop and the upper
estimate from the sorted block sum coincide, forcing equality at both
places. The argument does not compare a valuation at a zero entry. -/

set_option autoImplicit false
set_option maxHeartbeats 665000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonVertices

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_quotient)
open Products (fact)
open RationalPrimeValuation (nonzero value)
open TerminalNewtonEnvelope (estimates tight ordinate tail point leading)
open TerminalNewtonPath (walk ordered)
open TerminalNewtonPrefix (block)
open TerminalNewtonRun (flat)
open TerminalNewtonSecant (amount occupied)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scale (P p L j k : PTm n)
    (hw : Γ ⊢[PRAAx] le one (monus k j)) (hk : Γ ⊢[PRAAx] le k L) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (monus k j)*amount P p L j k)
      (ordinate P p L j-ordinate P p L k) := by
  have d := factorial_quotient _ _ hw (le_trans (Common.monus_le_self _ _) hk)
  ipra_lc [amount, ordinate]
    (ZT.toZ Γ (value p (entry P j)) - ZT.toZ Γ (value p (entry P k))) * natEq d

theorem pin (V : ZB) (P p L m y j k : PTm n)
    (env : Γ ⊢[PRAAx] estimates V P p L m y)
    (hw : Γ ⊢[PRAAx] le one (monus k j))
    (hk : Γ ⊢[PRAAx] le k m) (hL : Γ ⊢[PRAAx] le m L)
    (left : Γ ⊢[PRAAx] tight V P p L m y j)
    (nz : Γ ⊢[PRAAx] nonzero (entry P k))
    (bound : Γ ⊢[PRAAx] zle (V.val j y) (amount P p L j k)) :
    Γ ⊢[PRAAx] tight V P p L m y k ⋏ ZT.eq (amount P p L j k) (V.val j y) ⋏ flat V y j k := by
  have gap := block V m y j k env.andE₁ (le_of_lt (occupied hw (le_refl _))) hk
  have known := (point _ _ _ _ _ _ _ env hk).andE₁.impE nz
  have result := RationalSecantBounds.endpoint_eq _ _ _ (V.sum j y) (V.sum k y) (V.sum m y) _ _ hw
    (scale P p L j k hw (le_trans hk hL)) left.andE₂ known gap bound
  exact .andI (.andI nz result.andE₁) result.andE₂

theorem next (V : ZB) (P p L m y i : PTm n)
    (env : Γ ⊢[PRAAx] estimates V P p L m y)
    (hi : Γ ⊢[PRAAx] lt i m) (hL : Γ ⊢[PRAAx] le m L)
    (hw : Γ ⊢[PRAAx] le one (monus (walk P p m (succ i)) (walk P p m i)))
    (left : Γ ⊢[PRAAx] tight V P p L m y (walk P p m i)) :
    Γ ⊢[PRAAx] tight V P p L m y (walk P p m (succ i)) ⋏
      ZT.eq (amount P p L (walk P p m i) (walk P p m (succ i))) (V.val (walk P p m i) y) ⋏
      flat V y (walk P p m i) (walk P p m (succ i)) := by
  have top := leading V P p L m y env
  have right := (TerminalNewtonPath.invariant P p m (succ i) hi
    env.andE₂.andE₁.andE₁ top.andE₁).andE₂
  have paid := TerminalNewtonMatch.floor V P p L m y i env hw right.andE₁ hL left
  exact pin _ _ _ _ _ _ _ _ env hw right.andE₁ hL left right.andE₂ paid

#print axioms next

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonVertices
