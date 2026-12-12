import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexBasisRows

/-! Reduce the auxiliary polynomial by the original monic remainder
program. The determinant of the enlarged basis then splits without
any auxiliary matrix or coefficient witness. -/

set_option autoImplicit false
set_option maxHeartbeats 290000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length subst_entry)
open RationalGaussianEmbedding (scalarOne)
open RationalMonicScalarRemainderSpecialization (scalar_remainder subst_scalarRows)
open RationalPolynomialGaussianEmbedding (coefficients subst_coefficients coefficients_length coefficient_lookup)
open RationalPolynomialMonicHornerReductionGaussianEmbedding (remainder subst_remainder)
open TerminalCrossScalar (rows shaped same_remainders subst_rows)
open TerminalIndexSplit (paired subst_paired represents enlarged)
open TerminalLocalRemainder (iterate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def residue (F m X d : PTm n) := remainder (rows F m) (rows X (succ d)) m zero zero d

ipra_subst residue [subst_remainder,subst_rows]

theorem representative (F m X d : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] represents (rows F m) m (residue F m X d) (coefficients X (succ d)) d := by
  have h : Γ ⊢[PRAAx] GaussianPolynomialMonicHornerReduction.input (rows F m) (rows X (succ d)) m zero zero d :=
    .andI hm (.andI (sequence_length _ _ _) (.andI (shaped F m) (.andI (sequence_length _ _ _) (shaped _ _))))
  refine (scalar_remainder _ _ _ _ h).eqTrans (same_remainders _ _ _ _ (succ d) ?_)
  ipra_enter [hi] using [subst_scalarRows,subst_rows,subst_coefficients,subst_entry]
  exact (TerminalCrossScalar.read _ _ _ hi).eqTrans (coefficient_lookup _ _ _ hi).eqSymm

theorem basis_factor (F m A k d X l : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hk : Γ ⊢[PRAAx] le k l) :
    Γ ⊢[PRAAx] paired (rows F m) (TerminalCrossScalar.scalar F m (basis A k d X l) l d)
      (TerminalCrossScalar.scalar F m A k d)
      (iterate (rows F m) (residue F m X d) m scalarOne (monus l k)) m := by
  have h := enlarged F m (basis A k d X l) k d (residue F m X d) (coefficients X (succ d)) d l
    hm hk (coefficients_length _ _) (representative F m X d hm) (auxiliary_rows A k d X l hk)
  ipra_rw [selected_code F m A k d X l hk] at h using [subst_paired]
  exact h

#print axioms representative
#print axioms basis_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
