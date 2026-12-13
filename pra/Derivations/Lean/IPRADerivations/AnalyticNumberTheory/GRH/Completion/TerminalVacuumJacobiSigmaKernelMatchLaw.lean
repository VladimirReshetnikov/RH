import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaKernelMatch

/-! Closed cases of the determinant identity. In either variable
the two lattice orbits through the interpolation nodes are covered.
The diagonal case is stable under an arbitrary period translation. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelMatchLaw

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (decode)
open TerminalVacuumJacobiLatticeLaw (displace)
open TerminalVacuumJacobiSigmaHalfTwisted (halfPoint)
open TerminalVacuumJacobiSigmaKernelMatch (agrees origin half_node diagonal translate swap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "o" => ZT.ofNat zero

def statement (B d H : PTm n) (a b u v : ZT n) :=
  let N := two*B
  let x := displace N o u
  let y := displace N o v
  let w := displace N (halfPoint B) u
  (le one B ⋏ le (num 5) d) ⟶
    agrees B d H x y a b ⋏ agrees B d H a b x y ⋏
    agrees B d H w y a b ⋏ agrees B d H a b w y ⋏
    agrees B d H (displace N a u) (displace N b v) a b

theorem match_law (B d H : PTm n) (a b u v : ZT n) : Γ ⊢[PRAAx] statement B d H a b u v := by
  refine .impI ?_
  have h : (le one B ⋏ le (num 5) d) :: Γ ⊢[PRAAx] le one B ⋏ le (num 5) d := Prf.hyp0
  have left := translate B d H o o a b u v h.andE₁ h.andE₂ (origin _ _ _ _ _ h.andE₁ h.andE₂)
  have right := translate B d H (halfPoint B) o a b u v h.andE₁ h.andE₂ (half_node _ _ _ _ _ h.andE₁ h.andE₂)
  exact .andI left (.andI (swap _ _ _ _ _ _ _ h.andE₁ h.andE₂ left)
    (.andI right (.andI (swap _ _ _ _ _ _ _ h.andE₁ h.andE₂ right)
      (translate _ _ _ _ _ _ _ _ _ h.andE₁ h.andE₂ (diagonal _ _ _ _ _ h.andE₁ h.andE₂)))))

theorem match_law_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    (statement (var 0) (var 1) (var 2) (decode (var 3)) (decode (var 4)) (decode (var 5)) (decode (var 6))) :=
  closeUniv 7 (match_law _ _ _ _ _ _ _)

#print axioms match_law
#print axioms match_law_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelMatchLaw
