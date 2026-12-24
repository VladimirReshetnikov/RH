import IPRADerivations.Algebra.FiniteAlgebra.CyclicAssociativity
import IPRADerivations.Algebra.FiniteAlgebra.CyclicBinomialProduct
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.RationalProjector

/-! # Cyclic action of the rational Ramanujan projector

Projecting twice gives the same packed vector. The image of the basis
vector at zero is the projector, and projection commutes with cyclic shifts. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr packed_vectors_eq_of_entries)
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open CyclicBinomial (coord)
open LeanProofs.IPRA.Analysis.RationalNormalForm
  (wellFormed subst_wellFormed normalize_fixed_point normalize_well_formed)
open private vectorBody from IPRADerivations.Algebra.FiniteAlgebra.RationalProducts
open private rationalProjectorBody from
  IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.RationalProjector

variable {n : ℕ} {Γ : List (Fm PTm n)} {N c : PTm n}

theorem rationalProjector_fixed (N X : PTm n) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor N) N (rationalProjector N)
      (rationalProduct (cyclicTensor N) N (rationalProjector N) X) ≐
        rationalProduct (cyclicTensor N) N (rationalProjector N) X := by
  refine (cyclic_product_assoc N (rationalProjector N) (rationalProjector N) X).eqSymm.eqTrans ?_
  ipra_congr_app rationalProduct [.eqRefl (cyclicTensor N),.eqRefl N,
    rationalProjector_idempotent (Γ := Γ) N,.eqRefl X] using [subst_rationalProduct]

theorem rationalProjector_fixed_at (X : PTm n) (hc : Γ ⊢[PRAAx] lt c N) :
    Γ ⊢[PRAAx] coord N (rationalProjector N)
      (rationalProduct (cyclicTensor N) N (rationalProjector N) X) c ≐
        entry (rationalProduct (cyclicTensor N) N (rationalProjector N) X) c :=
  (rational_product_at (cyclicTensor N) N (rationalProjector N) _ c hc).eqSymm.eqTrans
    (entry_congr (rationalProjector_fixed N X) (.eqRefl c))

theorem rationalProjector_basis_zero_at (hc : Γ ⊢[PRAAx] lt c N) :
    Γ ⊢[PRAAx] entry (rationalProduct (cyclicTensor N) N (rationalProjector N)
      (rationalBasis N zero)) c ≐ entry (rationalProjector N) c := by
  have hn := le_trans (Common.one_le_succ c) hc
  have idx := (congrAp2 remF (zero_add c) (.eqRefl N)).eqTrans
    (Division.div_mod_of_lt (Common.pos_of_one_le hn) hc).andE₂
  have wf : Γ ⊢[PRAAx] wellFormed (entry (rationalProjector N) c) := by
    ipra_rw [rationalProjector_at N c hc] using [subst_wellFormed]
    exact normalize_well_formed _ _ hn
  exact ipra_chain [
    entry_congr (cyclic_product_comm N (rationalProjector N) (rationalBasis N zero)) idx.eqSymm,
    cyclic_basis_rotation N zero (rationalProjector N) c hn hc,
    normalize_fixed_point _ wf]

theorem rationalProjector_basis_zero (N : PTm n) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor N) N (rationalProjector N) (rationalBasis N zero) ≐
      rationalProjector N := by
  refine packed_vectors_eq_of_entries N _ _ ⟨vectorBody, _, rfl⟩ ⟨rationalProjectorBody, _, rfl⟩ ?_
  ipra_enter [hc] using [subst_rationalProduct,subst_cyclicTensor,subst_rationalProjector,
    subst_rationalBasis]
  exact rationalProjector_basis_zero_at hc

theorem rationalProjector_phase (N k X : PTm n) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor N) N (rationalProjector N) (phaseVector N k X) ≐
      phaseVector N k (rationalProduct (cyclicTensor N) N (rationalProjector N) X) :=
  cyclic_product_left_comm N (rationalProjector N) (rationalBasis N k) X

#print axioms rationalProjector_fixed
#print axioms rationalProjector_fixed_at
#print axioms rationalProjector_basis_zero_at
#print axioms rationalProjector_basis_zero
#print axioms rationalProjector_phase

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
