import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitDecay
import IPRADerivations.Combinatorics.WeightedTests.SpreadLinkRange
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCyclicLinkTests

/-! # Supply both orbit cases from one choice of level parameters

The first residue prime sets the field size for the minor tests
and pays for the terminal diagonal. Both cases use the Bessel
order and comparison derived from the same dimension data. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedOrbit

open_ipra
open LeanProofs.IPRA.Analysis.RationalProjectedEnergy (OrbitTests)
open LeanProofs.IPRA.Analysis.RationalSymmetricFactorization (symmetric positivePivots)
open SpreadFixerScore (empty)
open SpreadLinkLabels (labels)
open SpreadLinkRatio (combined estimates level)
open SpreadLinkFilling (range bessel sizes guards scale forty)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def atPrime (T : OrbitTests n) (q ρ : PTm n) : OrbitTests n :=
  { T with fieldSize := q, minorCount := succ ρ, dimension := T.level+(two*ρ+one) }

theorem check_from_dimensions {T : OrbitTests n} {U inv F save load : PTm 2}
    {G H A N m s v b y u K w x q r L f ρ D J X Y W : PTm n}
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (h : Γ ⊢[PRAAx] range b q r L T.level f ρ)
    (dims : Γ ⊢[PRAAx] SpreadLinkRatio.dimensions N s v (bessel q r T.level f ρ D)
      b (q*r) L T.level f ρ D J X Y W)
    (hr : Γ ⊢[PRAAx] le (inst2 T.rank (T.selected U G H A N m s b y) T.fixerArg) f)
    (start : Γ ⊢[PRAAx] empty T.fixer N T.fixerArg)
    (cases : Γ ⊢[PRAAx] (atPrime T q ρ).decay U inv F G H A N m s v b y u K w
      (bessel q r T.level f ρ D*s) q f
      (labels save load T.fixer T.scalar (pw (q*r) f*bessel q r T.level f ρ D) N
        (pairT (T.selected U G H A N m s b y) T.fixerArg) T.testArg x)) :
    Γ ⊢[PRAAx] ((atPrime T q ρ).withPieces F s K w).check U inv G H A N m s v b y u := by
  have g := guards _ _ _ _ _ _ _ h
  ipra_rcases g as ⟨hb,hk,lo,hi,ha⟩
  have hf := h.andE₂.andE₂.andE₂.andE₁
  have hq := h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁.andE₁
  refine check_from_sums (save := save) (load := load) (x := x) hs hp hb hk hf (forty h) hr lo hi dims start ?_
  have pos : Γ ⊢[PRAAx] le one T.level := by ipra_le! with [hk]
  exact OrbitTests.sums_of_decay (by ipra_le! with [hb]) pos hf hr hq ha cases

theorem check_from_filling {T : OrbitTests n} {U inv F save load : PTm 2}
    {G H A N m s v b y u K w x q r L f ρ D J X Y W a d P Q j R : PTm n}
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (h : Γ ⊢[PRAAx] range b q r L T.level f ρ)
    (card : Γ ⊢[PRAAx] sizes N s v T.level L f D J X Y W)
    (mass : Γ ⊢[PRAAx] estimates b T.level f ρ X Y a d P Q j R)
    (low : Γ ⊢[PRAAx] level b (q*r) L f ρ (combined a P ρ f) (combined d Q ρ f))
    (hr : Γ ⊢[PRAAx] le (inst2 T.rank (T.selected U G H A N m s b y) T.fixerArg) f)
    (start : Γ ⊢[PRAAx] empty T.fixer N T.fixerArg)
    (cases : Γ ⊢[PRAAx] (atPrime T q ρ).decay U inv F G H A N m s v b y u K w
      (bessel q r T.level f ρ D*s) q f
      (labels save load T.fixer T.scalar (pw (q*r) f*bessel q r T.level f ρ D) N
        (pairT (T.selected U G H A N m s b y) T.fixerArg) T.testArg x)) :
    Γ ⊢[PRAAx] ((atPrime T q ρ).withPieces F s K w).check U inv G H A N m s v b y u := by
  have dims := scale _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h card mass low
  exact check_from_dimensions hs hp h dims hr start cases

#print axioms check_from_dimensions
#print axioms check_from_filling

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedOrbit
