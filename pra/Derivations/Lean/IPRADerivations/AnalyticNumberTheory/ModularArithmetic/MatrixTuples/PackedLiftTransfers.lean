import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFixedBijection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFixedEquivalence
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLiftEquivariance

/-! # All chart transfers from one bijection on fixed columns

Only the forward map E is specified. It must be injective on the
target fixed space and hit every source-fixed matrix. Equivariance
is tested on exact local lifts. Surjectivity is used just once,
on the source projection. -/

set_option autoImplicit false
set_option maxHeartbeats 2170000
set_option maxRecDepth 31000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis.RationalMatrixFamilies (hasFixedPreimage subst_hasFixedPreimage
  selectedFixed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B A : PTm 2}
  {p a m h b V d y E L x U i r j z s v W T : PTm n}

def targetPreimage (A : PTm 2) (p a m h z b V d y E X : PTm n) :=
  let q := pw p (signatureDepth a m h)
  let u := keyArgs p a m h z zero zero zero (actionArgs b V d y)
  hasFixedPreimage targetTag A (keyCount p a m h) d u y (inst2 targetTag (unit q m) u) E X

def ontoSource (A : PTm 2) (p a m h z b V d y E : PTm n) :=
  Fm.all (fixedAtIdentity sourceTag A (Syn.shift p) (Syn.shift a) (Syn.shift m) (Syn.shift h)
    (Syn.shift z) (Syn.shift b) (Syn.shift V) (Syn.shift d) (Syn.shift y) (var 0) ⟶
    targetPreimage A (Syn.shift p) (Syn.shift a) (Syn.shift m) (Syn.shift h)
      (Syn.shift z) (Syn.shift b) (Syn.shift V) (Syn.shift d) (Syn.shift y) (Syn.shift E) (var 0))

def liftBijection (A : PTm 2) (p a m h z b V d y E : PTm n) :=
  injectiveOnTarget A p a m h z b V d y E ⋏ ontoSource A p a m h z b V d y E ⋏
  linksFixed A p a m h z b V d y E V V ⋏ linksLifts A p a m h z b V d y E

ipra_subst targetPreimage [subst_hasFixedPreimage,subst_keyCount,subst_inst2,subst_unit,
  subst_keyArgs,subst_actionArgs,subst_signatureDepth,subst_ap2]
ipra_subst ontoSource [Syn.shift_subst,Syn.subst_shift,subst_fixedAtIdentity,subst_targetPreimage]
ipra_subst liftBijection [subst_injectiveOnTarget,subst_ontoSource,subst_linksFixed,subst_linksLifts]

theorem ontoSource.projection (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m s v z W T j)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw p (signatureDepth a m h)) m d y)
    (onto : Γ ⊢[PRAAx] ontoSource A p a m h z b V d y E) :
    Γ ⊢[PRAAx] Fm.ex (liftsProjection A (Syn.shift p) (Syn.shift a) (Syn.shift m) (Syn.shift h)
      (Syn.shift z) (Syn.shift b) (Syn.shift V) (Syn.shift d) (Syn.shift y) (Syn.shift E) (var 0)) := by
  let J := identityProjection sourceTag A p a m h z b V d y
  have f : Γ ⊢[PRAAx] fixedAtIdentity sourceTag A p a m h z b V d y J :=
    selectedFixed.scale _ (pieceClass.sourceFixed b V hp c act)
  ipra_specialize onto at J as w with [f] using [ontoSource,subst_fixedAtIdentity,subst_targetPreimage]
  unfold targetPreimage hasFixedPreimage at w
  simp only [Syn.shift,J,subst_keyCount,subst_inst2,subst_unit,subst_keyArgs,subst_actionArgs,
    subst_signatureDepth,pw,subst_ap2,PTm.subst_zero,subst_identityProjection] at w
  exact w

theorem chartHit.transfer_of_lifts (hp : Γ ⊢[PRAAx] prime p)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x) (hi : Γ ⊢[PRAAx] lt i L)
    (hit : Γ ⊢[PRAAx] chartHit F G B p a m L x U i r j)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw p (signatureDepth a m h)) m d y)
    (comm : Γ ⊢[PRAAx] commutingTest A (pw p (signatureDepth a m h)) m d y V)
    (bij : Γ ⊢[PRAAx] liftBijection A p a m h (fstT r) b V d y E) :
    Γ ⊢[PRAAx] PackedRectangle.hasTransfer A p a m h (fstT r) j b V d y := by
  ipra_obtain ⟨inj,onto,test,l⟩ := bij
  have c := (pieceBit_iff _ _ _ _ _ _ _ _ _ _).iffMp hit.andE₂.andE₂.andE₂.andE₁
  have units := linksLifts.units hp c l
  have w := ontoSource.projection hp c act onto
  ipra_obtain u := w with [hp,tab,hi,hit,act,comm,c,units,inj,test] using [Fermat.subst_prime,
    subst_splitIntegrals,subst_chartHit,subst_multiplicativeAction,subst_commutingTest,subst_signatureDepth,
    subst_ap2,subst_pieceClass,subst_linksUnits,subst_injectiveOnTarget,subst_linksFixed,subst_fstT,
    subst_hasTransfer,subst_liftsProjection]
  exact chartHit.transfer_of_equivalence hp tab hi hit act comm
    (ipra_and [liftsProjection.forward hp c units inj u,liftsProjection.backward hp u,test,units])

theorem chartTransfers_of_lifts (hp : Γ ⊢[PRAAx] prime p)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x) (hi : Γ ⊢[PRAAx] lt i L)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw p (signatureDepth a m h)) m d y)
    (comm : Γ ⊢[PRAAx] commutingTest A (pw p (signatureDepth a m h)) m d y V)
    (bij : Γ ⊢[PRAAx] liftBijection A p a m h (fstT r) b V d y E) :
    Γ ⊢[PRAAx] chartTransfers F G B A p a m h L x i r b V d y := by
  unfold chartTransfers
  ipra_enter [_hj,hit] with [hp,tab,hi,act,comm,bij] using [Fermat.subst_prime,subst_splitIntegrals,
    subst_multiplicativeAction,subst_commutingTest,subst_signatureDepth,subst_ap2,subst_liftBijection,
    subst_fstT,subst_size,subst_pieceModulus,subst_chartHit,subst_pieceResidue,subst_hasTransfer]
  exact chartHit.transfer_of_lifts hp tab hi hit act comm bij

#print axioms ontoSource.projection
#print axioms chartHit.transfer_of_lifts
#print axioms chartTransfers_of_lifts

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
