import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCutoffXi

/-! Once the sum of the edge and power indices reaches the digit
cutoff, appending that term leaves the original coefficient table
unchanged. This is equality of the polynomial codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode)
open RationalArithmetic (multiply subst_multiply)
open RationalPolynomialPowers (power subst_power)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open TerminalJetExponential (starts subst_starts padded_zero multiply_zero_right)
open TerminalJetChain (sum_of_zero)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open RationalFiniteSum (sum_well_formed)
open TerminalJetExponential (add_zero_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem xi_term_above (p N A J B E m i k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] couplingInputs p N A E m)
    (hi : Γ ⊢[PRAAx] lt i m) (hk : Γ ⊢[PRAAx] lt k (succ N))
    (high : Γ ⊢[PRAAx] le (slotDigits p N) (entry E i + entry J i)) :
    Γ ⊢[PRAAx] xiTerm p N A J B i k ≐ scalarZero := by
  ipra_cases (eq_or_ne (xiTerm p N A J B i k) scalarZero) as [z,nz] with [hp,ha,hi,hk,high]
  · exact z
  exact le_lt_absurd _ high (xi_term_support _ _ _ _ _ _ _ _ _ _ hp ha hi (Common.le_of_lt_succ hk) nz)

theorem xi_append (p N A J B E m i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] couplingInputs p N A E m)
    (hi : Γ ⊢[PRAAx] lt i m)
    (high : Γ ⊢[PRAAx] le (slotDigits p N) (entry E i + entry J i)) :
    Γ ⊢[PRAAx] xiTable p N A J B (succ i) ≐ xiTable p N A J B i := by
  refine packed_vectors_eq_of_entries (succ N) _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hk] with [hp,ha,hi,high] using [Fermat.subst_prime,subst_couplingInputs,
    subst_slotDigits,subst_xiTable,subst_entry]
  ipra_scope k sh Δ shifting [p,N,A,J,B,i]
  have z := (xi_body_at p' N' A' J' B' i' k).eqTrans (xi_term_above _ _ _ _ _ _ _ _ _ hp ha hi hk high)
  refine (xi_at _ _ _ _ _ _ _ hk).eqTrans (Prf.eqTrans ?_ (xi_at _ _ _ _ _ _ _ hk).eqSymm)
  exact (RationalFiniteSum.sum_succ _ _ _).eqTrans ((RationalAlgebra.add_congr (.eqRefl _) z).eqTrans
    (add_zero_right _ (sum_well_formed _ _ _)))

def aboveCutoff (p N E J m t : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift t) ⟶
    le (slotDigits (Syn.shift p) (Syn.shift N))
      (entry (Syn.shift E) (Syn.shift m + var 0) + entry (Syn.shift J) (Syn.shift m + var 0)))
ipra_subst aboveCutoff [Syn.subst_shift,Syn.shift_subst]

theorem xi_truncate (p N A J B E m t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] couplingInputs p N A E (m+t))
    (high : Γ ⊢[PRAAx] aboveCutoff p N E J m t) :
    Γ ⊢[PRAAx] xiTable p N A J B (m+t) ≐ xiTable p N A J B m := by
  ipra_induct_upto t using [subst_xiTable]
  · ipra_rw [add_zero] using [subst_xiTable]
  · ipra_step [ih,hi] with [hp,ha] using [Fermat.subst_prime,subst_couplingInputs,subst_xiTable]
    ipra_scope i sh Δ shifting [m]
    ipra_rw [add_succ m' i] using [subst_xiTable]
    have bound := high.allOpen.wk.wk.impE hi
    refine (xi_append _ _ _ _ _ _ _ _ hp ha ?_ bound).eqTrans ih
    exact le_congr (add_succ _ _) (.eqRefl _) (add_le_add_left _ hi)

#print axioms xi_truncate
#print axioms xi_term_above
#print axioms xi_append

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
