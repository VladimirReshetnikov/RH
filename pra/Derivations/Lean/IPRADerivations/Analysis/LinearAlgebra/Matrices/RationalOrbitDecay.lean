import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitPieces
import IPRADerivations.Combinatorics.WeightedTests.SpreadLinkPowers

/-! # Terminal estimate with the original level-prime factor -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests

open_ipra
open RationalNaturalKernel (minors)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerGram (cosets)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMinorBudget (admissible)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMinorUnion (covers)
open RationalMatrixFamilies (diagonalBody pieceData)
open RationalFiniteSum (denominator)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerAbsorption (remainder)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerScore (multiplier)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkRatio (terminal_diagonal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def decayCases (T : OrbitTests n) (U X : PTm 2) (G H A N m s v b y K x I q f : PTm n)
    (terminal : Fm PTm n) (test : PTm n → Fm PTm n) :=
  let i := T.selected U G H A N m s b y
  let P := multiplier T.rank b T.level T.fixerArg i v
  let z := pairT i T.fixerArg
  let Q := denominator (diagonalBody X) N (pieceData H s K x)
  let C := diagonal X T.fixer (remainder T.scalar) H N s K x z T.testArg
  (terminal ⋏ le (pw (pw q f) T.level*(v*C)) (pw (pw b (two*f)) T.level*(Q*(N*(s*s)))) ⋏
    residualTests U X T.fixer (remainder T.scalar) G H A N m s K y
      x z T.testArg b I (T.level*f)) ⋎
  (pieceTests U X T.fixer (remainder T.closed) G H A N m s K y
    x z T.testArg P b (pw b (num 4)) (pw b (num 4)+one) I (T.level*f) ⋏
    test i)

def decayWith (T : OrbitTests n) (U inv X : PTm 2) (G H A N m s v b y u K x I q f : PTm n)
    (terminal : Fm PTm n) (test : PTm n → Fm PTm n) :=
  T.decayCases U X G H A N m s v b y K x I q f terminal fun i =>
    le one T.cosetCount ⋏ cosets inv T.fixer T.coset N T.cosetCount u (pairT i T.fixerArg) ⋏ test i

def decay (T : OrbitTests n) (U inv X : PTm 2) (G H A N m s v b y u K x I q f : PTm n)
    (terminal : Fm PTm n) :=
  T.decayWith U inv X G H A N m s v b y u K x I q f terminal fun i =>
    covers T.bad T.closed N T.minorCount T.testArg ⋏
    minors inv T.fixer T.rank T.vectorChild T.dualChild T.pairing T.vector T.dual
      T.kernel T.bad T.lastIndex N T.fieldSize T.minorCount T.dimension u T.fixerArg i T.testArg

theorem sums_of_decay {T : OrbitTests n} {U inv X : PTm 2} {G H A N m s v b y u K x I q f : PTm n}
    {terminal : Fm PTm n}
    (hb : Γ ⊢[PRAAx] le (num 8) b) (hk : Γ ⊢[PRAAx] le one T.level)
    (hf : Γ ⊢[PRAAx] le one f)
    (hr : Γ ⊢[PRAAx] le (inst2 T.rank (T.selected U G H A N m s b y) T.fixerArg) f)
    (hq : Γ ⊢[PRAAx] le (pw b (num 10)) q)
    (ha : Γ ⊢[PRAAx] admissible b T.fieldSize T.level T.minorCount T.dimension)
    (cases : Γ ⊢[PRAAx] T.decay U inv X G H A N m s v b y u K x I q f terminal) :
    Γ ⊢[PRAAx] T.sums U inv X G H A N m s v b y u K x I (T.level*f) terminal := by
  refine cases.orE (.orI₁ (.andI Prf.hyp0.andE₁ (.andI ?_ Prf.hyp0.andE₂.andE₂))) (.orI₂ ?_)
  · exact terminal_diagonal hb.wk hk.wk hf.wk hr.wk hq.wk Prf.hyp0.andE₂.andE₁
  · exact .andI Prf.hyp0.andE₁ (.andI Prf.hyp0.andE₂.andE₁ (.andI Prf.hyp0.andE₂.andE₂.andE₁
      (.andI ha.wk Prf.hyp0.andE₂.andE₂.andE₂)))

#print axioms sums_of_decay

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests
