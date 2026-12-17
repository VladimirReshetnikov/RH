import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingDiagramRows

/-!
# Bounds for the column heights of a filling

A strictly increasing list of valid row indices fits in its ambient
dimension. The total height counts boxes, including when a column is empty.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionInvariant

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalFillingMinorAction (selection_in_at)
open TerminalFillingProductAction (fillingValid dimension height retainedFillingCount
  retained_filling_column compact_rows_in_range)
open TerminalRowIncreasing (increasingRows increasing_at increasing_word_bit_reflection)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A strictly increasing word is bounded below by its position. -/
theorem increasing_entry_ge (P N m : PTm n) (h : Γ ⊢[PRAAx] increasingRows P N)
    (hm : Γ ⊢[PRAAx] lt m N) : Γ ⊢[PRAAx] le m (entry P m) := by
  ipra_qfind_upto m with (le (var 0) (entry (Syn.shift P) (var 0)))
  · exact zero_le _
  · ipra_step [ih, hlt] with [h, hm]
    exact lt_of_le_of_lt ih (increasing_at _ _ h (Order.lt_succ_of_le (le_refl _)) (lt_of_le_of_lt hlt hm))

/-- A valid diagram with a column taller than its dimension has no increasing filling. -/
theorem no_fillings_of_tall_column (D d k : PTm n) (hv : Γ ⊢[PRAAx] fillingValid D d)
    (hk : Γ ⊢[PRAAx] lt k d)
    (tall : Γ ⊢[PRAAx] lt (dimension (entry D k)) (height (entry D k))) :
    Γ ⊢[PRAAx] retainedFillingCount D d ≐ zero :=
  .orE (zero_or_succ (retainedFillingCount D d)) Prf.hyp0
    (let col := retained_filling_column D d zero k
       (lt_congr (.eqRefl _) Prf.hyp0.eqSymm (Order.lt_succ_of_le (zero_le _))) hk.wk
     lt_irrefl _ _ (lt_of_le_of_lt
       (increasing_entry_ge _ _ _ ((increasing_word_bit_reflection _ _ _).andE₁.impE col.andE₂) tall.wk)
       (selection_in_at (compact_rows_in_range D d zero k hv.wk hk.wk) tall.wk)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionInvariant

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingProductAction (height subst_height)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def heights (D d q : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift d) ⟶ le (height (entry (Syn.shift D) (var 0))) (Syn.shift q))

ipra_subst heights [Syn.shift_subst,Syn.subst_shift,subst_height,subst_entry]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingProductAction (height subst_height dimension subst_dimension
  fillingValid subst_fillingValid retainedFillingCount subst_retainedFillingCount)
open SourceCoefficientReductionInvariant (no_fillings_of_tall_column)
open SpreadColumnBasis.Short (heights)
open private heightBody from
  IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingDiagramRows

variable {n : ℕ} {Γ : List (Fm PTm n)}

def heightSum (D d : PTm n) := ap2 (sumF heightBody) d D
ipra_subst heightSum

theorem height_sum_zero (D : PTm n) : Γ ⊢[PRAAx] heightSum D zero ≐ zero := sum_zero _ _

theorem height_sum_succ (D k : PTm n) :
    Γ ⊢[PRAAx] heightSum D (succ k) ≐ heightSum D k + height (entry D k) := by
  simpa [heightSum,heightBody,inst2] using sum_succ' (Γ := Γ) heightBody k D

def dimensions (D d M : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift d) ⟶ le (dimension (entry (Syn.shift D) (var 0))) (Syn.shift M))

ipra_subst dimensions [Syn.shift_subst,Syn.subst_shift,subst_dimension,subst_entry]

theorem dimension_le {D d M k : PTm n} (hm : Γ ⊢[PRAAx] dimensions D d M)
    (hk : Γ ⊢[PRAAx] lt k d) : Γ ⊢[PRAAx] le (dimension (entry D k)) M := by
  ipra_elim hm at k with [hk] using [dimensions]

theorem height_le {D d M k : PTm n} (hm : Γ ⊢[PRAAx] heights D d M)
    (hk : Γ ⊢[PRAAx] lt k d) : Γ ⊢[PRAAx] le (height (entry D k)) M := by
  ipra_elim hm at k with [hk] using [heights]

theorem heights_of_dimensions {D d M i : PTm n} (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hm : Γ ⊢[PRAAx] dimensions D d M) (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] heights D d M := by
  unfold heights
  ipra_enter [hk] with [hd,hm,hi] using [subst_fillingValid,subst_dimensions,subst_retainedFillingCount]
  refine le_trans ?_ (dimension_le hm hk)
  refine .orE (lt_or_le _ _) ?_ Prf.hyp0
  exact lt_zero_absurd _ (lt_congr (.eqRefl _)
    (no_fillings_of_tall_column _ _ _ hd.wk hk.wk Prf.hyp0) hi.wk)

#print axioms heights_of_dimensions

end LeanProofs.IPRA.Analysis.GaussianFillingAction
