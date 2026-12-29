import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFixedMaps
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedMatchedLinks
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFixedTransfer

/-! # Transfers from an equivariant change of fixed spaces

The two maps are inverse on the respective fixed spaces.
The forward map respects the test operator and matches the
actions of units with the same index. All the required sums
and their normalization are then determined. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 29700

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B A : PTm 2}
  {p a m h b V d y E D L x U i r j : PTm n}

def fixedEquivalence (A : PTm 2) (p a m h z b V d y E D : PTm n) :=
  mapsFixed targetTag sourceTag A p a m h z b V d y E D ⋏
  mapsFixed sourceTag targetTag A p a m h z b V d y D E ⋏
  linksFixed A p a m h z b V d y E V V ⋏
  linksUnits A p a m h z b V d y E

ipra_subst fixedEquivalence [subst_mapsFixed,subst_linksFixed,subst_linksUnits]

theorem chartHit.transfer_of_equivalence (hp : Γ ⊢[PRAAx] prime p)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x) (hi : Γ ⊢[PRAAx] lt i L)
    (hit : Γ ⊢[PRAAx] chartHit F G B p a m L x U i r j)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw p (signatureDepth a m h)) m d y)
    (comm : Γ ⊢[PRAAx] commutingTest A (pw p (signatureDepth a m h)) m d y V)
    (eq : Γ ⊢[PRAAx] fixedEquivalence A p a m h (fstT r) b V d y E D) :
    Γ ⊢[PRAAx] PackedRectangle.hasTransfer A p a m h (fstT r) j b V d y := by
  ipra_obtain ⟨f,g,test,units⟩ := eq
  have c := (pieceBit_iff _ _ _ _ _ _ _ _ _ _).iffMp hit.andE₂.andE₂.andE₂.andE₁
  exact chartHit.hasTransfer hp tab hi hit act comm (pieceClass.mapsFixedImages hp c act f g)
    (linksFixed.onTarget hp c act test) (chartHit.linksCell hp tab hi hit act units)

theorem chartTransfers_of_equivalence (hp : Γ ⊢[PRAAx] prime p)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x) (hi : Γ ⊢[PRAAx] lt i L)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw p (signatureDepth a m h)) m d y)
    (comm : Γ ⊢[PRAAx] commutingTest A (pw p (signatureDepth a m h)) m d y V)
    (eq : Γ ⊢[PRAAx] fixedEquivalence A p a m h (fstT r) b V d y E D) :
    Γ ⊢[PRAAx] chartTransfers F G B A p a m h L x i r b V d y := by
  unfold chartTransfers
  ipra_enter [_hj,hit] with [hp,tab,hi,act,comm,eq] using [Fermat.subst_prime,subst_splitIntegrals,
    subst_multiplicativeAction,subst_commutingTest,subst_signatureDepth,subst_ap2,subst_fixedEquivalence,
    subst_fstT,subst_size,subst_pieceModulus,subst_chartHit,subst_pieceResidue,subst_hasTransfer]
  exact chartHit.transfer_of_equivalence hp tab hi hit act comm eq

#print axioms chartHit.transfer_of_equivalence
#print axioms chartTransfers_of_equivalence

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
