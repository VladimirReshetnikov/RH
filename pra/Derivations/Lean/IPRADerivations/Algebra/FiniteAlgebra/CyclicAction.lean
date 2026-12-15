import IPRADerivations.Algebra.FiniteAlgebra.CyclicRotation

/-! # Simultaneous translation of a phase and an output coordinate -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def phaseVector (m k Z : PTm n) := rationalProduct (cyclicTensor m) m (rationalBasis m k) Z
ipra_subst phaseVector [subst_rationalProduct,subst_cyclicTensor,subst_rationalBasis]

theorem rotation_add (m l k j : PTm n) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] rem (rem (l+k) m + j) m ≐ rem (l + rem (k+j) m) m := by
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ k) hk)
  exact (rem_add_congr pos (Division.rem_idempotent pos) (.eqRefl (rem j m))).eqTrans
    ((congrAp2 remF (add_assoc l k j) (.eqRefl m)).eqTrans
      (rem_add_congr pos (.eqRefl _) (Division.rem_idempotent pos).eqSymm))

theorem phase_translate (m l k Z i : PTm n) (hk : Γ ⊢[PRAAx] lt k m)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (phaseVector m (rem (l+k) m) Z) (rem (l+i) m) ≐
      entry (phaseVector m k Z) i := by
  let j := rem (monus m k + i) m
  have hj := rotation_index m (monus m k) i hi
  have idx := rotation_preimage m k i hk hi
  have e := (rotation_add m l k j hk).eqTrans
    (congrAp2 remF (congrAdd (.eqRefl l) idx) (.eqRefl m))
  exact (entry_congr (.eqRefl _) e.eqSymm).eqTrans
    ((cyclic_basis_rotation m _ Z j (rotation_index m l k hk) hj).eqTrans
      ((cyclic_basis_rotation m k Z j hk hj).eqSymm.eqTrans (entry_congr (.eqRefl _) idx)))

theorem phase_translate_zero (m l k Z : PTm n) (hl : Γ ⊢[PRAAx] lt l m)
    (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] entry (phaseVector m (rem (l+k) m) Z) l ≐ entry (phaseVector m k Z) zero := by
  have h := le_trans (Common.one_le_succ l) hl
  have e := (congrAp2 remF (add_zero l) (.eqRefl m)).eqTrans
    (Division.div_mod_of_lt (Common.pos_of_one_le h) hl).andE₂
  exact (entry_congr (.eqRefl _) e.eqSymm).eqTrans (phase_translate _ _ _ _ _ hk h)

#print axioms phase_translate
#print axioms phase_translate_zero

end LeanProofs.IPRA.Algebra.FiniteAlgebra
