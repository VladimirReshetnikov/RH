import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnVanishingProjector
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTranslatedGram

/-! # One rational test for all two-sided radical sums

Use all translates of each proper radical, and sum their Gram
matrices. The resulting test depends only on the modulus and the
dimension. Every packet with vanishing radical sums lies in its kernel. -/

set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Analysis
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalGreedySubspaceSelection (matSum subst_matSum killsEach matSum_kills)
open RationalMatrixAlgebra (matEq subst_matEq matMul subst_matMul)
open RationalProjectedEnergy (orbitGram subst_orbitGram orbitGram_kills)
open RationalTranslatedRank (tupleAction tupleTable subst_tupleTable tuple_preserves)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d b y : PTm n} {c : PTm 2}

def widthGram (p d b : PTm n) :=
  let m := Tuple.total p d one
  orbitGram tupleAction (radicalMatrixSum p d b) m m (pairT m (Tuple.args p d one))

ipra_subst widthGram [subst_orbitGram,subst_radicalMatrixSum,subst_pairT,Tuple.subst_args,Tuple.subst_total]

def radicalWidthBody : PTm 2 :=
  widthGram (fstT (var 1)) (sndT (var 1)) (succ (var 0))

theorem radicalWidthBody_at (p d i : PTm n) :
    Γ ⊢[PRAAx] inst2 radicalWidthBody i (pairT p d) ≐ widthGram p d (succ i) := by
  ipra_eval [radicalWidthBody,subst_widthGram]

def radicalGram (p d : PTm n) :=
  matSum radicalWidthBody (pred d) (pairT p d) (Tuple.total p d one)

ipra_subst radicalGram [subst_matSum,subst_pairT,Tuple.subst_total]

theorem widthGram_kills (hf : Γ ⊢[PRAAx] field p d)
    (h : Γ ⊢[PRAAx] vanishingRadicals c p d y)
    (hl : Γ ⊢[PRAAx] le one b) (hb : Γ ⊢[PRAAx] lt b d) :
    let m := Tuple.total p d one
    Γ ⊢[PRAAx] matEq (matMul (widthGram p d b) (tupleTable c p d one y) m m m) (zeroMat m m) m m :=
  orbitGram_kills (tuple_preserves c d one y hf.andE₁) (vanishing_annihilates hf h hl hb)

theorem radicalGram_kills (hf : Γ ⊢[PRAAx] field p d)
    (h : Γ ⊢[PRAAx] vanishingRadicals c p d y) :
    let m := Tuple.total p d one
    Γ ⊢[PRAAx] matEq (matMul (radicalGram p d) (tupleTable c p d one y) m m m) (zeroMat m m) m m := by
  dsimp only [radicalGram]
  apply matSum_kills
  unfold killsEach
  ipra_enter [hi] with [hf,h] using [subst_field,subst_vanishingRadicals,subst_matEq,subst_matMul,
    subst_zeroMat,subst_inst2,subst_pairT,Tuple.subst_total,subst_tupleTable]
  ipra_rw [radicalWidthBody_at] using [subst_matEq,subst_matMul]
  have hb := lt_congr (.eqRefl _) (Common.pos_of_one_le hf.andE₂.andE₁).eqSymm (Common.succ_le_succ hi)
  exact widthGram_kills hf h (Common.one_le_succ _) hb

#print axioms widthGram_kills
#print axioms radicalGram_kills

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
