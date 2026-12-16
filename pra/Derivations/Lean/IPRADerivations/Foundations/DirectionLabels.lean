import IPRADerivations.Foundations.RowLabelBounds
import IPRADerivations.Foundations.KroneckerWeights
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.WeightedMangoldt

/-! Reserve a block for each place, keeping the existing pair of
a row and a column ordinal inside each block. All formulas below are
uniform in the numbers of places, rows and columns. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.KroneckerEncoding (kroneckerWeight)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_fst pair_snd)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (pw_lt_exp)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingKronecker (labelRange subst_labelRange)
open SourceCoefficientReductionPivotLayout (rowLabelsBelow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def directionStride (m N : PTm n) := succ (pairT m N)

def directionLabel (m N s a k : PTm n) := s * directionStride m N + pairT a k

ipra_subst directionStride
ipra_subst directionLabel [subst_directionStride]

theorem direction_pair_lt (m N a k : PTm n)
    (ha : Γ ⊢[PRAAx] lt a m) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] lt (pairT a k) (directionStride m N) :=
  Order.lt_succ_of_le (pairT_mono (le_of_lt ha) (le_of_lt hk))

theorem direction_rows_below (m N V h : PTm n)
    (rows : Γ ⊢[PRAAx] labelRange V h m) (height : Γ ⊢[PRAAx] le h N) :
    Γ ⊢[PRAAx] rowLabelsBelow V h (directionStride m N) := by
  unfold rowLabelsBelow SourceCoefficientReductionPivotLayout.rowLabelsBelowAt
  ipra_enter [ha,hk] with [rows,height] using [subst_directionStride,subst_labelRange]
  apply direction_pair_lt
  · ipra_elim rows at (var 1) with [ha] using [labelRange,subst_entry]
  · exact lt_of_lt_of_le hk height

theorem direction_label_lt (m N Q s a k : PTm n)
    (hs : Γ ⊢[PRAAx] lt s Q) (ha : Γ ⊢[PRAAx] lt a m) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] lt (directionLabel m N s a k) (Q * directionStride m N) :=
  Order.mul_add_lt_mul hs (direction_pair_lt m N a k ha hk)

theorem direction_label_injective (m N s t a c k l : PTm n)
    (ha : Γ ⊢[PRAAx] lt a m) (hk : Γ ⊢[PRAAx] lt k N)
    (hc : Γ ⊢[PRAAx] lt c m) (hl : Γ ⊢[PRAAx] lt l N)
    (same : Γ ⊢[PRAAx] directionLabel m N s a k ≐ directionLabel m N t c l) :
    Γ ⊢[PRAAx] (s ≐ t) ⋏ (a ≐ c) ⋏ (k ≐ l) := by
  have pos := Common.pos_of_one_le (Common.one_le_succ (Γ := Γ) (pairT m N))
  have x := direction_pair_lt m N a k ha hk
  have y := direction_pair_lt m N c l hc hl
  have sites := (pair_fst (i := s) pos x).eqSymm.eqTrans
    ((congrAp2 quoF same (.eqRefl _)).eqTrans (pair_fst pos y))
  have cells := (pair_snd (i := s) pos x).eqSymm.eqTrans
    ((congrAp2 remF same (.eqRefl _)).eqTrans (pair_snd pos y))
  exact .andI sites (.andI ((fst_pair a k).eqSymm.eqTrans cells.fstE)
    ((snd_pair a k).eqSymm.eqTrans cells.sndE))

theorem kronecker_weight_lt (p J b i L : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hb : Γ ⊢[PRAAx] le two b) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] lt (kroneckerWeight p J b i) (pw p J * pw b L) :=
  Order.mul_lt_mul_left (pw_one_le hp J) (pw_lt_exp hb hi)

#print axioms direction_pair_lt
#print axioms direction_rows_below
#print axioms direction_label_lt
#print axioms direction_label_injective
#print axioms kronecker_weight_lt

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
