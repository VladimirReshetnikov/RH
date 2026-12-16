import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEqualizerPrograms
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairRates

/-! # Pair tables with rates determined by equalizers

Both kinds of pair use the same indexing and gauge fields. In the
mixed table the corank chooses the moment and the level power. In
the same-class table the moment and gain are common to all rows. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Rates
open RationalIndependentColumns (EqualizerPrograms)

structure PairPrograms extends EqualizerPrograms where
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
  inst1 p.config x ≐ mixedData b m M (W*I) (W*A) v ⋏ p.rows N x ⋏ p.full N x

def diagonalDataAt (p : PairPrograms) (N x e v C : PTm n) :=
  inst1 p.config x ≐ sameData e v C ⋏ p.rows N x ⋏ p.same N x

ipra_subst mixedDataAt [subst_mixedData,EqualizerPrograms.subst_rows,EqualizerPrograms.subst_full]
ipra_subst diagonalDataAt [subst_sameData,EqualizerPrograms.subst_rows,EqualizerPrograms.subst_same]

theorem mixed_rows (p : PairPrograms) (hb : Γ ⊢[PRAAx] le one b)
    (bound : Γ ⊢[PRAAx] le one v ⋏ le (pw (pw b (num 5)) m*A) (pw M m*(v*I)))
    (h : Γ ⊢[PRAAx] p.mixedDataAt N x b m M W I A v) :
    Γ ⊢[PRAAx] p.mixed.rates.mixedRows p.mixed.label N x b m M (W*I) :=
  mixedRows_scaled h.andE₁ hb bound (p.mixed_inputs h.andE₂.andE₁ h.andE₂.andE₂)

theorem diagonal_rows (p : PairPrograms) (hv : Γ ⊢[PRAAx] le one v)
    (h : Γ ⊢[PRAAx] p.diagonalDataAt N x e v C) :
    Γ ⊢[PRAAx] p.diagonal.rates.sameRows p.diagonal.label N x e v C :=
  sameRows_program _ _ _ _ _ _ _ _ _ h.andE₁ hv (p.same_inputs h.andE₂.andE₁ h.andE₂.andE₂)

#print axioms mixed_rows
#print axioms diagonal_rows

end PairPrograms
end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
