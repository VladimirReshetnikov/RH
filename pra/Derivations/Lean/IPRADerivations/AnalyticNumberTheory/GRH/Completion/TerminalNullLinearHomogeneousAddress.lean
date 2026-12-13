import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearHomogeneousUnique

/-! Every in-range index is exactly the re-encoding of its digits.
For a retained row the divided coefficients are canonical, and every live
entry lies within the source radix horizon. -/

set_option autoImplicit false
set_option maxHeartbeats 1420000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.FiniteSetExponential (curry_ev entry_dB cB_at evT)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open TerminalFillingKronecker (substitutedExponent)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open private exponent_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open private degree_counts_at from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingTraceLabelCounts
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient)
open GaussianRationalHorner (canonical canonical_congr qmul_canonical qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem digit_reconstruction (d N i : PTm n) (hi : Γ ⊢[PRAAx] lt i (pw (succ d) N)) :
    Γ ⊢[PRAAx] substitutedExponent (degreeCounts (succ d) i N) (succ d) N ≐ i := by
  refine Prf.eqTrans ?_ (curry_ev (congrSucc (pred_succ d).eqSymm) hi)
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] using [subst_pairT,subst_degreeCounts]
  ipra_scope j sh Δ
  refine (exponent_body_at _ _ _).eqTrans (Prf.eqTrans ?_ (cB_at evT _ _ _).eqSymm)
  exact congrMul ((degree_counts_at _ _ _ _ hj).eqTrans
    (entry_dB (congrSucc (pred_succ (sh d)).eqSymm) _ _).eqSymm) (.eqRefl _)

theorem digit_word (d N i : PTm n) (hi : Γ ⊢[PRAAx] lt i (pw (succ d) N))
    (hd : Γ ⊢[PRAAx] digitTotal (succ d) N i ≐ d) :
    Γ ⊢[PRAAx] degreeWord d N i d := .andI (digit_reconstruction _ _ _ hi) hd

def dividedRow (M m N U d i : PTm n) :=
  dividedPrefix M m (succ d) (pw (succ d) U) (degreeCounts (succ d) i N) N
ipra_subst dividedRow [subst_dividedPrefix,subst_degreeCounts]

def dividedEntry (M m N U d i j : PTm n) :=
  exponentCoefficient (dividedRow M m N U d i) (d*pw (succ d) U) j
ipra_subst dividedEntry [subst_exponentCoefficient,subst_dividedRow]

theorem divided_row_length (M m N U d i : PTm n)
    (hd : Γ ⊢[PRAAx] digitTotal (succ d) N i ≐ d) :
    Γ ⊢[PRAAx] length (dividedRow M m N U d i) ≐ succ (d*pw (succ d) U) :=
  (divided_prefix_length _ _ _ _ _ _).eqTrans (congrSucc (congrMul hd (.eqRefl _)))

theorem divided_entry_canonical (M m N U d i j : PTm n)
    (hd : Γ ⊢[PRAAx] digitTotal (succ d) N i ≐ d) :
    Γ ⊢[PRAAx] canonical (dividedEntry M m N U d i j) :=
  canonical_congr (divided_coefficient _ _ _ _ _ _ _ _ hd) (qmul_canonical _ _)

theorem divided_entry_live (M m N U d i j : PTm n)
    (h : Γ ⊢[PRAAx] linearInRange M m N U) (hd : Γ ⊢[PRAAx] digitTotal (succ d) N i ≐ d)
    (live : Γ ⊢[PRAAx] neg (dividedEntry M m N U d i j ≐ qzero)) :
    Γ ⊢[PRAAx] lt j (pw (succ d) U) := by
  refine degree_word_bound _ _ _ _ ?_ (le_refl d)
  refine degree_support_at _ _ _ _ _ _ (linear_row_support M m N d U i d h hd (le_refl _)) ?_
  exact .impI (live.wk.impE ((divided_coefficient _ _ _ _ _ _ _ _ hd.wk).eqTrans
    ((qmul_congr (.eqRefl _) Prf.hyp0).eqTrans (qmul_zero_right _))))

#print axioms digit_reconstruction
#print axioms digit_word
#print axioms divided_row_length
#print axioms divided_entry_canonical
#print axioms divided_entry_live

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
