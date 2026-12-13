import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceAgreement

/-! The normalization of the source polynomial preserves integrality
and the exact embedded rows. Equal embedded cells identify the
literal matrices used by the rank program. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table_row row subst_row)
open GaussianPolynomialMonicRemainderSpecialization (sequences_equal_of_entries)
open RationalGaussianEmbedding (embed embed_congr embed_recode subst_embed)
open RationalRowSpanGaussianEmbedding (matrix matrixBody matrix_lookup subst_matrix)
open TerminalLatticeCyclic (normalized normalized_at subst_normalized)
open TerminalCrossScalar (rows subst_rows)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def embeddedLine (A B d i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶
    embed (cell (Syn.shift A) (Syn.shift i) (var 0)) ≐
    embed (cell (Syn.shift B) (Syn.shift i) (var 0)))
ipra_subst embeddedLine [Syn.shift_subst,Syn.subst_shift]

def embeddedEqual (A B m d : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ embeddedLine (Syn.shift A) (Syn.shift B) (Syn.shift d) (var 0))
ipra_subst embeddedEqual [Syn.shift_subst,Syn.subst_shift]

theorem equal_matrix (A B m d : PTm n) (e : Γ ⊢[PRAAx] embeddedEqual A B m d) :
    Γ ⊢[PRAAx] matrix A m d ≐ matrix B m d := by
  apply sequences_equal_of_entries
  ipra_enter [hi] with [e] using [subst_entry,subst_matrix,GaussianRationalFiberVandermonde.subst_table]
  ipra_scope i sh Δ shifting [A,B,m,d]
  refine (table_row matrixBody m' d' A' i hi).eqTrans (Prf.eqTrans ?_
    (table_row matrixBody m' d' B' i hi).eqSymm)
  apply sequences_equal_of_entries
  ipra_enter [hj] with [e,hi] using [subst_entry,subst_row]
  ipra_scope j sh₂ Δ₂ shifting [A',B',m',d',i]
  ipra_specialize e at i' as u with [hi] using [embeddedEqual,subst_embed,subst_cell]
  ipra_specialize u at j as h with [hj] using [embeddedLine,subst_embed,subst_cell]
  have t := (matrix_lookup _ _ _ _ _ hi hj).eqTrans (h.eqTrans (matrix_lookup _ _ _ _ _ hi hj).eqSymm)
  exact (entry_congr (table_row matrixBody _ _ _ _ hi).eqSymm (.eqRefl j)).eqTrans
    (t.eqTrans (entry_congr (table_row matrixBody _ _ _ _ hi) (.eqRefl j)))

theorem normalized_integers (F m : PTm n) (h : Γ ⊢[PRAAx] integers F m) :
    Γ ⊢[PRAAx] integers (normalized F m) m := by
  unfold integers
  ipra_enter [hi] with [h] using [subst_normalized]
  ipra_scope i sh Δ shifting [F,m]
  ipra_specialize h at i as e with [hi] using [integers]
  refine (congrSucc (congrSnd (normalized_at F' m' i hi))).eqTrans ?_
  unfold RationalArithmetic.recode
  ipra_rw [e]
  exact RationalIntegerNormalization.normalize_unit_denominator _

theorem normalized_rows (F m : PTm n) :
    Γ ⊢[PRAAx] matrix (rows (normalized F m) m) m one ≐ matrix (rows F m) m one := by
  apply equal_matrix
  unfold embeddedEqual embeddedLine
  ipra_enter [hi,hj] using [subst_rows,subst_normalized]
  ipra_scope [i,j] sh Δ shifting [F,m]
  ipra_rw [le_antisymm (Common.le_of_lt_succ hj) (zero_le j)]
  exact (embed_congr (singleton _ _ _ hi)).eqTrans ((embed_congr (normalized_at F' m' i hi)).eqTrans
    ((embed_recode _).eqTrans (embed_congr (singleton _ _ _ hi)).eqSymm))

#print axioms equal_matrix
#print axioms normalized_integers
#print axioms normalized_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource
