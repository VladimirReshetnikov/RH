import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkDimensions
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitPieces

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
open LeanProofs.IPRA.Analysis.RationalSymmetricFactorization (symmetric positivePivots)
open SpreadFixerScore (empty multiplier)
open SpreadLinkLabels (labels capacity identity_cost)
open SpreadLinkRatio (dimensions room)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scalar_allowance {T : OrbitTests n} (save load : PTm 2) (x : PTm n)
    {N s v b B M q f ρ D J X Y W i : PTm n}
    (hb : Γ ⊢[PRAAx] le (num 9) b) (hk : Γ ⊢[PRAAx] le (num 5) T.level)
    (hf : Γ ⊢[PRAAx] le one f)
    (hr : Γ ⊢[PRAAx] le (inst2 T.rank i T.fixerArg) f)
    (lo : Γ ⊢[PRAAx] le (pw b (num 19)) M) (hi : Γ ⊢[PRAAx] le M (pw b (num 23)))
    (dims : Γ ⊢[PRAAx] dimensions N s v B b M q T.level f ρ D J X Y W) :
    Γ ⊢[PRAAx] le (multiplier T.rank b T.level T.fixerArg i v*(B*s)) (N*(s*s)) ⋏
      (labels save load T.fixer T.scalar (pw M f*B) N (pairT i T.fixerArg) T.testArg x ⟶
        T.scalarCount N s v b i) := by
  have pos : Γ ⊢[PRAAx] le one b := by ipra_le! with [hb]
  have space := room _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pos lo dims
  have cap := capacity T.rank N s v b T.level f M B _ _ hb hk hf hr hi space
  have size := identity_cost (le_trans (pw_one_le pos _) lo) cap
  refine .andI size (.impI ?_)
  exact le_trans (mul_le_mul_left _ (SpreadLinkLabels.count save load _ _ _ _ _ _ x .hyp0)) cap.wk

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
  have a := scalar_allowance save load x hb hk hf hr lo hi dims
  exact OrbitTests.of_links h2 ht a.andE₁ start a.andE₂ cases

theorem check_from_sums {T : OrbitTests n} {U inv F save load : PTm 2}
    {G H A N m s v b y u K w x B M q f ρ D J X Y W : PTm n}
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hb : Γ ⊢[PRAAx] le (num 9) b) (hk : Γ ⊢[PRAAx] le (num 5) T.level)
    (hf : Γ ⊢[PRAAx] le one f) (ht : Γ ⊢[PRAAx] le (num 40) (T.level*f))
    (hr : Γ ⊢[PRAAx] le (inst2 T.rank (T.selected U G H A N m s b y) T.fixerArg) f)
    (lo : Γ ⊢[PRAAx] le (pw b (num 19)) M) (hi : Γ ⊢[PRAAx] le M (pw b (num 23)))
    (dims : Γ ⊢[PRAAx] dimensions N s v B b M q T.level f ρ D J X Y W)
    (start : Γ ⊢[PRAAx] empty T.fixer N T.fixerArg)
    (cases : Γ ⊢[PRAAx] T.sums U inv F G H A N m s v b y u K w (B*s) (T.level*f)
      (labels save load T.fixer T.scalar (pw M f*B) N
        (pairT (T.selected U G H A N m s b y) T.fixerArg) T.testArg x)) :
    Γ ⊢[PRAAx] (T.withPieces F s K w).check U inv G H A N m s v b y u := by
  have h2 : Γ ⊢[PRAAx] le two b := by ipra_le! with [hb]
  have a := scalar_allowance save load x hb hk hf hr lo hi dims
  exact OrbitTests.of_sums hs hp h2 ht a.andE₁ start a.andE₂ cases

#print axioms check_from_links
#print axioms check_from_sums

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedOrbit
