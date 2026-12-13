import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendColumn

/-! Drop a zero scalar class altogether. Otherwise its unique
output record uses the sum of all matching signed scalars. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalFiniteSum (subst_sum)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalArithmetic (select subst_select select_zero select_one)
open TerminalJetExponential (add_zero_right multiply_zero_left multiply_zero_right)
open RationalAlgebra (add_congr add_commutative)
open RationalFiniteSum (sum_well_formed)
open GaussianRationalFubini (row_body_at row_entry column_body_at column_entry)
open RationalFiniteFubini (rowFirst row_sum_at columnFirst column_sum_at)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def collectedRecord (A T k : PTm n) :=
  let c := collectedScalar A T k
  select (eqb c scalarZero) (reweight k c) emptyPack
ipra_subst collectedRecord

def collectedTable (A T : PTm n) :=
  sequence (collectedRecord (fstT (var 1)) (sndT (var 1)) (var 0)) (keyCount A T) (pairT A T)
ipra_subst collectedTable

theorem collected_at (A T k : PTm n) (hk : Γ ⊢[PRAAx] lt k (keyCount A T)) :
    Γ ⊢[PRAAx] entry (collectedTable A T) k ≐ collectedRecord A T k := by
  refine (sequence_decode _ hk).eqTrans ?_
  ipra_eval [subst_collectedRecord]

theorem collected_zero (A T k : PTm n) (hz : Γ ⊢[PRAAx] collectedScalar A T k ≐ scalarZero) :
    Γ ⊢[PRAAx] collectedRecord A T k ≐ emptyPack :=
  select_one _ _ _ (eqb_of_eq hz)

theorem collected_nonzero (A T k : PTm n) (hz : Γ ⊢[PRAAx] neg (collectedScalar A T k ≐ scalarZero)) :
    Γ ⊢[PRAAx] collectedRecord A T k ≐ reweight k (collectedScalar A T k) :=
  select_zero _ _ _ (eqb_of_ne hz)

theorem collected_term (p R D A T k : PTm n) (hk : Γ ⊢[PRAAx] lt k (keyCount A T)) :
    Γ ⊢[PRAAx] powerTerm p R D (entry (collectedTable A T) k) ≐
      RationalFiniteFubini.column keyMatrix k T (powerData p R D A) := by
  refine Prf.eqTrans ?_ (key_column _ _ _ _ _ _).eqSymm
  ipra_rw [collected_at A T k hk] using [subst_powerTerm]
  ipra_cases (eq_or_ne (collectedScalar A T k) scalarZero) as [z,nz]
  · ipra_rw [collected_zero A T k z,z] using [subst_powerTerm,subst_multiply]
    exact (empty_pack_term _ _ _).eqTrans (multiply_zero_left _).eqSymm
  ipra_rw [collected_nonzero A T k nz] using [subst_powerTerm]
  exact reweight_term _ _ _ _ _

#print axioms collected_at
#print axioms collected_zero
#print axioms collected_nonzero
#print axioms collected_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
