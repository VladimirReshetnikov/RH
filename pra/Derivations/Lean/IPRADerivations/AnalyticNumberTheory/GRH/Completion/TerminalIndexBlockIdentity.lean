import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexDiagonal

/-! Combine the actual block tests for two different changes of
basis. The charged determinants use their leading selected minors.
The remaining volume test compares the original and twisted Grams. -/

set_option autoImplicit false
set_option maxHeartbeats 310000
set_option maxRecDepth 8200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open TerminalCorrectedGram (Data)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem identity_of_borders (a : Data n) (k P Q L R A d B e U V X Y Z s t w : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hk : Γ ⊢[PRAAx] le k a.columnCount)
    (vol : Γ ⊢[PRAAx] paired a.F (changed a P Q).D a.D a.Z a.degree)
    (hx : Γ ⊢[PRAAx] length X ≐ succ s) (hy : Γ ⊢[PRAAx] length Y ≐ succ t)
    (hz : Γ ⊢[PRAAx] length Z ≐ succ w)
    (hu : Γ ⊢[PRAAx] represents a.F a.degree U X s)
    (hv : Γ ⊢[PRAAx] represents a.F a.degree V Y t)
    (hg : Γ ⊢[PRAAx] represents a.F a.degree a.G Z w)
    (gamma : Γ ⊢[PRAAx] multiplies X Y Z)
    (left : Γ ⊢[PRAAx] borders A k d X (a.auxiliary k))
    (right : Γ ⊢[PRAAx] borders B k e Y (a.auxiliary k))
    (l : Γ ⊢[PRAAx] leftChange P L a.entryDegree a.rowCount a.columnCount A d)
    (r : Γ ⊢[PRAAx] rightChange Q R a.entryDegree a.rowCount a.columnCount B e) :
    Γ ⊢[PRAAx] identity a k L R A d B e := by
  have g := paired_of_product a.F a.degree U V a.G X Y Z s t w hm hx hy hz hu hv hg gamma
  have x := enlarged a.modulus a.degree A k d U X s a.columnCount hm hk hx hu left
  have y := enlarged a.modulus a.degree B k e V Y t a.columnCount hm hk hy hv right
  exact identity_of_stacks a k P Q L R A d B e A d B e U V hm vol g x y l r

#print axioms identity_of_borders

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
