import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEqualizerPrograms
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairRates

/-! # Pair tables with separate rank and label programs

Both kinds of pair use the same indexing and gauge fields. In the
mixed table the corank chooses the moment and the level power. In
the same-class table the moment and gain are common to all rows. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Rates
open RationalIndependentColumns (EqualizerPrograms)

structure PairPrograms where
  d : PTm 2
  T : PTm 2
  rank : PTm 2
  tag : PTm 2
  config : PTm 1
  out : PTm 2
  piece : PTm 2
  left : PTm 2
  right : PTm 2
  firstGauge : PTm 2
  secondGauge : PTm 2

namespace PairPrograms

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {N x b m M W I A v e C : PTm n}

def mixed (p : PairPrograms) : PairData :=
  ⟨mixedProgram p.d p.T p.rank p.config, p.tag, p.out, p.piece, p.left, p.right,
    p.firstGauge, p.secondGauge⟩

def diagonal (p : PairPrograms) : PairData :=
  ⟨sameProgram p.d p.T p.config, p.tag, p.out, p.piece, p.left, p.right,
    p.firstGauge, p.secondGauge⟩

def mixedDataAt (p : PairPrograms) (N x b m M W I A v : PTm n) :=
  inst1 p.config x ≐ mixedData b m M (W*I) (W*A) v ⋏ mixedInputs p.d p.T p.rank p.tag N x

def diagonalDataAt (p : PairPrograms) (N x e v C : PTm n) :=
  inst1 p.config x ≐ sameData e v C ⋏ sameInputs p.d p.T p.tag N x

ipra_subst mixedDataAt [subst_mixedData,subst_mixedInputs]
ipra_subst diagonalDataAt [subst_sameData,subst_sameInputs]

/-- The restricted equalizer construction supplies all four rate fields. -/
def ofEqualizers (q : EqualizerPrograms) (config : PTm 1)
    (out piece left right firstGauge secondGauge : PTm 2) : PairPrograms :=
  ⟨q.d, q.T, q.rank, q.tag, config, out, piece, left, right, firstGauge, secondGauge⟩

variable {config : PTm 1} {out piece left right firstGauge secondGauge : PTm 2}

theorem mixed_of_equalizers (q : EqualizerPrograms)
    (cfg : Γ ⊢[PRAAx] inst1 config x ≐ mixedData b m M (W*I) (W*A) v)
    (rows : Γ ⊢[PRAAx] q.rows N x) (full : Γ ⊢[PRAAx] q.full N x) :
    Γ ⊢[PRAAx] (ofEqualizers q config out piece left right firstGauge secondGauge).mixedDataAt
      N x b m M W I A v :=
  .andI cfg (q.mixed_inputs rows full)

theorem diagonal_of_equalizers (q : EqualizerPrograms)
    (cfg : Γ ⊢[PRAAx] inst1 config x ≐ sameData e v C)
    (rows : Γ ⊢[PRAAx] q.rows N x) (same : Γ ⊢[PRAAx] q.same N x) :
    Γ ⊢[PRAAx] (ofEqualizers q config out piece left right firstGauge secondGauge).diagonalDataAt
      N x e v C :=
  .andI cfg (q.same_inputs rows same)

theorem mixed_rows (p : PairPrograms) (hb : Γ ⊢[PRAAx] le one b)
    (bound : Γ ⊢[PRAAx] le one v ⋏ le (pw (pw b (num 5)) m*A) (pw M m*(v*I)))
    (h : Γ ⊢[PRAAx] p.mixedDataAt N x b m M W I A v) :
    Γ ⊢[PRAAx] p.mixed.rates.mixedRows p.mixed.label N x b m M (W*I) :=
  mixedRows_scaled h.andE₁ hb bound h.andE₂

theorem diagonal_rows (p : PairPrograms) (hv : Γ ⊢[PRAAx] le one v)
    (h : Γ ⊢[PRAAx] p.diagonalDataAt N x e v C) :
    Γ ⊢[PRAAx] p.diagonal.rates.sameRows p.diagonal.label N x e v C :=
  sameRows_program _ _ _ _ _ _ _ _ _ h.andE₁ hv h.andE₂

#print axioms mixed_of_equalizers
#print axioms diagonal_of_equalizers
#print axioms mixed_rows
#print axioms diagonal_rows

end PairPrograms
end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
