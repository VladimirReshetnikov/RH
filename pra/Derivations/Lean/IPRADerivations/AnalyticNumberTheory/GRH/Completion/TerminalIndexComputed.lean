import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexGammaProgram

/-! Recover the corrected forward identity using only selected
basis changes and the two scalar comparisons for the twist.
The changed stacks and the enlarged basis matrices are computed. -/

set_option autoImplicit false
set_option maxHeartbeats 280000
set_option maxRecDepth 8200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open TerminalCorrectedGram (Data)
open TerminalIndexSplit (paired identity identity_of_blocks)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def leftProgram (P A X k d h l : PTm n) := left P (basis A k d X l) d h l
def rightProgram (Q B Y k d h l : PTm n) := right Q (basis B k d Y l) d h l

ipra_subst leftProgram [subst_left,subst_basis]
ipra_subst rightProgram [subst_right,subst_basis]

theorem computed (a : Data n) (k d P Q A B X Y : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hk : Γ ⊢[PRAAx] le k a.columnCount)
    (hw : Γ ⊢[PRAAx] a.entryDegree ≐ d+d)
    (v : Γ ⊢[PRAAx] paired a.F (twisted a P Q d).D a.D a.Z a.degree)
    (g : Γ ⊢[PRAAx] gamma a.modulus a.degree a.G X Y d) :
    Γ ⊢[PRAAx] identity a k (leftProgram P A X k d a.rowCount a.columnCount)
      (rightProgram Q B Y k d a.rowCount a.columnCount) A d B d := by
  let C := basis A k d X a.columnCount
  let D := basis B k d Y a.columnCount
  have x := basis_factor a.modulus a.degree A k d X a.columnCount hm hk
  have y := basis_factor a.modulus a.degree B k d Y a.columnCount hm hk
  have f := forward_program a P Q C D d hm hw
  have e := gamma_pair a X Y d hm g
  exact identity_of_blocks a k _ _ A d B d _ _ _ _ _ hm v e x y f

#print axioms computed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
