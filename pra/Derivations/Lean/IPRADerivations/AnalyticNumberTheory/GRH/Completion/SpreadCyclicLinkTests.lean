import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkDimensions
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitLinks

/-! # Use the same dimension comparison for the scalar and error terms

Here B is the order of the reduced Bessel group. The label
programs are required only at a terminal assignment. The identity
contribution B times s is used in both cases. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedOrbit

open_ipra
open LeanProofs.IPRA.Analysis.RationalProjectedEnergy (OrbitTests)
open SpreadFixerScore (empty)
open SpreadLinkLabels (labels capacity identity_cost)
open SpreadLinkRatio (dimensions room)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem check_from_links {T : OrbitTests n} {U inv save load : PTm 2}
    {G H A N m s v b y u C Q x B M q f ρ D J X Y W : PTm n}
    (hb : Γ ⊢[PRAAx] le (num 9) b) (hk : Γ ⊢[PRAAx] le (num 5) T.level)
    (hf : Γ ⊢[PRAAx] le one f) (ht : Γ ⊢[PRAAx] le (num 40) (T.level*f))
    (hr : Γ ⊢[PRAAx] le (inst2 T.rank (T.selected U G H A N m s b y) T.fixerArg) f)
    (lo : Γ ⊢[PRAAx] le (pw b (num 19)) M) (hi : Γ ⊢[PRAAx] le M (pw b (num 23)))
    (dims : Γ ⊢[PRAAx] dimensions N s v B b M q T.level f ρ D J X Y W)
    (start : Γ ⊢[PRAAx] empty T.fixer N T.fixerArg)
    (cases : Γ ⊢[PRAAx] T.links U inv G H A N m s v b y u C Q (B*s) (T.level*f)
      (labels save load T.fixer T.scalar (pw M f*B) N
        (pairT (T.selected U G H A N m s b y) T.fixerArg) T.testArg x)) :
    Γ ⊢[PRAAx] T.check U inv G H A N m s v b y u := by
  have h2 : Γ ⊢[PRAAx] le two b := by ipra_le! with [hb]
  have pos := le_trans Common.one_le_two h2
  have space := room _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pos lo dims
  have cap := capacity T.rank N s v b T.level f M B _ _ hb hk hf hr hi space
  have size := identity_cost (le_trans (pw_one_le pos _) lo) cap
  refine OrbitTests.of_links h2 ht size start (.impI ?_) cases
  exact le_trans (mul_le_mul_left _ (SpreadLinkLabels.count save load _ _ _ _ _ _ x .hyp0)) cap.wk

#print axioms check_from_links

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedOrbit
