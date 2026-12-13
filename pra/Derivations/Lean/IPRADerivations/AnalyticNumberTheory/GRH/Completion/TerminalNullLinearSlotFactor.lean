import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearSlotLength

/-! Each powered row uses the digit of the prescribed exponent. The
actual direction matrix satisfies the required source bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 1320000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (qadd qzero evaluate subst_evaluate)
open GaussianRationalPolynomialBuffers (zeros added zeros_length added_length zeros_evaluation
  added_evaluation subst_zeros subst_added)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalSyntheticDivision (qone subst_qone qone_canonical)
open GaussianRationalMonicReduction (subst_singleton singleton_length singleton_evaluation evaluate_congr)
open TerminalFillingKronecker (totalDegree)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open GaussianRationalPolynomialProduct (product subst_product product_length product_evaluation)
open GaussianRationalPolynomialPowers (power_length power_evaluation)
open private degree_counts_at from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingTraceLabelCounts

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowInRange (M m i U : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    lt (fstT (cell (Syn.shift M) (Syn.shift i) (var 0))) (Syn.shift U))
ipra_subst rowInRange [Syn.shift_subst,Syn.subst_shift,subst_cell]

def linearInRange (M m N U : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rowInRange (Syn.shift M) (Syn.shift m) (var 0) (Syn.shift U))
ipra_subst linearInRange [Syn.shift_subst,Syn.subst_shift,subst_rowInRange]

theorem linear_in_range (Y G C m Q N : PTm n) :
    Γ ⊢[PRAAx] linearInRange (linearMatrix Y G C m Q N) m (slotCount Q N) (volume Q N m) := by
  unfold linearInRange rowInRange
  ipra_enter [hi,ha] using [subst_slotCount,subst_volume,subst_linearMatrix,subst_cell]
  exact linear_source_lt _ _ _ _ _ _ _ _ hi ha

theorem linear_power_value (M m N b e U i z : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hi : Γ ⊢[PRAAx] lt i N) (h : Γ ⊢[PRAAx] rowInRange M m i U) :
    let w := linearApply M (powerVector b z U) m N
    Γ ⊢[PRAAx] evaluate (linearPower M m b (pw b U) (degreeCounts b e N) i) z ≐
      inst2 MonomialValue.digitBody i (pairT w (pairT b e)) := by
  intro w
  refine (power_evaluation _ _ _ _ (linear_polynomial_length _ _ _ _ _)).eqTrans
    (Prf.eqTrans ?_ (MonomialValue.digit_at w b e i).eqSymm)
  exact congrAp2 GaussianRationalReciprocal.powerF (degree_counts_at b e N i hi)
    ((linear_buffer_value M m i b U z hb h).eqTrans (linear_apply_at _ _ _ _ _ hi).eqSymm)

#print axioms linear_in_range
#print axioms linear_power_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
