import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartNormalized

/-! All initial elimination weights have well-formed real parts.
For a nonempty sequence even an out-of-range address reads its
last entry, by the truncated subtraction in the stack decoder. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSolver

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalArithmetic (guard_congr)
open RationalNormalForm (wellFormed subst_wellFormed)
open GaussianRationalHorner (qmul_canonical)
open GaussianRationalRowSpanRewind (backward rewind rewind_zero rewind_succ subst_rewind)
open GaussianRationalRowSpanPivotTransfer (transfer transfer_lookup)
open GaussianRationalFullReducedSpan (weights weights_lookup)
open RationalPolynomialGaussianEmbedding (coefficients coefficients_length coefficient_lookup)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one sel_zero)
open GaussianRationalPivotSearch (flag_cases)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def good (u i : PTm n) := wellFormed (fstT (entry u i))
ipra_subst good

theorem embedded_at (v m j : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] good (coefficients v m) j := by
  ipra_rcases lt_or_le j m as hj | hj with [hm]
  · exact guard_congr (congrFst (coefficient_lookup _ _ _ hj))
      (RationalGaussianEmbedding.embed_canonical _).andE₂.andE₁
  have hi := Common.pred_lt (Common.pos_of_one_le hm)
  let u := coefficients v m
  have len : le m j :: Γ ⊢[PRAAx] fstT u ≐ m := coefficients_length _ _
  have t : le m j :: Γ ⊢[PRAAx] monus (fstT u) (succ j) ≐ zero :=
    le_congr len.eqSymm (.eqRefl _) (le_trans hj (le_succ_self j))
  have s : le m j :: Γ ⊢[PRAAx] monus (fstT u) (succ (pred m)) ≐ zero :=
    (congrMonus len (Common.pos_of_one_le hm).eqSymm).eqTrans (monus_self _)
  have e : le m j :: Γ ⊢[PRAAx] entry u j ≐ entry u (pred m) :=
    congrFst (congrAp2 _ (t.eqTrans s.eqSymm) (.eqRefl _))
  exact guard_congr (congrFst (e.eqTrans (coefficient_lookup _ _ _ hi)))
    (RationalGaussianEmbedding.embed_canonical _).andE₂.andE₁

theorem seed (A v m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] good (weights A m m (coefficients v m)) i :=
  guard_congr (congrFst (weights_lookup _ _ _ _ _ hi))
    (embedded_at _ _ _ (le_trans (Common.one_le_succ i) hi))

#print axioms embedded_at
#print axioms seed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSolver
