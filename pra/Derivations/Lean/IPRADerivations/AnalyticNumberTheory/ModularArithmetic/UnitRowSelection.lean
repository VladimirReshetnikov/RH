import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowDifference
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitRank

/-! # Selecting rows by reduced residues

Every prefix of the list of units gives valid row indices. The rank
of each label recovers its position, so the equality bit is preserved. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues

open_ipra
open Totient (phi)
open LeanProofs.IPRA.Analysis.RationalRowLookup (valid)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M m i j : PTm n}

theorem labels_valid (size : Γ ⊢[PRAAx] le m (phi M)) :
    Γ ⊢[PRAAx] valid (labels M) m M := by
  unfold valid
  ipra_enter [hi] with [size] using [subst_labels,subst_entry,phi,subst_ap2]
  exact below _ _ (lt_of_lt_of_le hi size)

theorem label_unit (hi : Γ ⊢[PRAAx] lt i (phi M)) :
    Γ ⊢[PRAAx] gcd (label M i) M ≐ one :=
  Gcd.coprime_symm (unit_label M i (lt_of_le_of_lt (zero_le _) (below M i hi)) hi)

theorem label_injective (hi : Γ ⊢[PRAAx] lt i (phi M)) (hj : Γ ⊢[PRAAx] lt j (phi M))
    (eq : Γ ⊢[PRAAx] label M i ≐ label M j) :
    Γ ⊢[PRAAx] i ≐ j := by
  have pos : Γ ⊢[PRAAx] le one M := lt_of_le_of_lt (zero_le _) (below M i hi)
  have x := rank_label M i pos hi
  ipra_rw [eq] at x using [subst_unitRank]
  exact x.eqSymm.eqTrans (rank_label M j pos hj)

theorem label_delta (hi : Γ ⊢[PRAAx] lt i (phi M)) (hj : Γ ⊢[PRAAx] lt j (phi M)) :
    Γ ⊢[PRAAx] eqb (label M i) (label M j) ≐ eqb i j := by
  ipra_cases (eq_or_ne i j) as [eq,ne] with [hi,hj]
  · exact (eqb_of_eq (entry_congr (.eqRefl (labels M)) eq)).eqTrans (eqb_of_eq eq).eqSymm
  · exact (eqb_of_ne (.impI (ne.wk.impE (label_injective hi.wk hj.wk .hyp0)))).eqTrans
      (eqb_of_ne ne).eqSymm

#print axioms labels_valid
#print axioms label_unit
#print axioms label_injective
#print axioms label_delta

end LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues
