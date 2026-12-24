import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeAddress
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeSpan

/-! # What the address of a nonsingular matrix decodes to

Every address arising from R recovers the lattice of adj(R).
Its exact index is |det R|^(d−1), which gives a sharper bound
than the one for arbitrary addresses. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalLevelResidue

open_ipra
open RationalCosetCode (sameLattice subst_sameLattice)
open RationalIntegralAdjugate (adj weight subst_weight)
open RationalIntegralBlocks (integerRect subst_integerRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {R d C : PTm n}

theorem encoded_span (ir : Γ ⊢[PRAAx] integerRect R d d)
    (nz : Γ ⊢[PRAAx] le one (weight R d)) :
    Γ ⊢[PRAAx] sameLattice (encoded R d) (adj R d) d (toAdj R d) (fromAdj R d) := by
  have a := toAdj_spec ir nz
  have b := fromAdj_spec ir nz
  exact .andI a.andE₁ (.andI b.andE₁ (.andI a.andE₂ b.andE₂))

theorem decoded_lattice (ir : Γ ⊢[PRAAx] integerRect R d d)
    (nz : Γ ⊢[PRAAx] le one (weight R d)) (hd : Γ ⊢[PRAAx] le one d)
    (cap : Γ ⊢[PRAAx] le (weight R d) C) :
    let A := candidate C d (address C d R)
    Γ ⊢[PRAAx] integerRect A d d ⋏ le one (weight A d) ⋏
      (weight A d ≐ pw (weight R d) (pred d)) ⋏
      sameLattice A (adj R d) d (toAdj R d) (fromAdj R d) := by
  dsimp only
  ipra_rw [candidate_address nz cap] using [subst_integerRect,subst_weight,subst_sameLattice]
  have h := decode_spec d (key R d) nz
  exact .andI h.andE₁ (.andI h.andE₂ (.andI (encoded_weight ir nz hd) (encoded_span ir nz)))

#print axioms encoded_span
#print axioms decoded_lattice

end LeanProofs.IPRA.Analysis.RationalLevelResidue
