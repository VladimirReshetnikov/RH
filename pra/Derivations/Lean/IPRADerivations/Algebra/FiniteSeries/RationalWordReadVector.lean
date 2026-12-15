import IPRADerivations.Algebra.FiniteSeries.RationalCoordinatePrefactor

/-! # Simultaneous rational word reads

Construct the vector of all scalar coefficient reads from an arbitrary
prefactor matrix. The right factor, word and divisor are shared. -/

set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 8200

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Analysis.RationalNaturalFractions (unitWeight subst_unitWeight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def readParams (d L B r e t c : PTm n) :=
  pairT (pairT (pairT d L) (pairT B r)) (pairT (pairT e t) c)
ipra_subst readParams

private def readRow : PTm 2 :=
  let u := sndT (var 1)
  let a := fstT (fstT u)
  let b := sndT (fstT u)
  let w := fstT (sndT u)
  let A := entry (fstT (var 1)) (var 0)
  unitWeight (wordPowerRead (fstT a) (sndT a) (rationalWordTable (fstT a) (sndT a) A)
    (fstT b) (sndT b) (fstT w) (sndT w)) (sndT (sndT u))

def wordReadVector (m A u : PTm n) := sequence readRow m (pairT A u)
ipra_subst wordReadVector [subst_sequence]

theorem word_read_vector_at (m A d L B r e t c l : PTm n) (hl : Γ ⊢[PRAAx] lt l m) :
    Γ ⊢[PRAAx] entry (wordReadVector m A (readParams d L B r e t c)) l ≐
      unitWeight (wordPowerRead d L (rationalWordTable d L (entry A l)) B r e t) c := by
  refine (sequence_decode readRow hl).eqTrans ?_
  have h := snd_pair (Γ := Γ) A (pairT (pairT (pairT d L) (pairT B r)) (pairT (pairT e t) c))
  ipra_congr (unitWeight (wordPowerRead (var 0) (var 1)
      (rationalWordTable (var 0) (var 1) (entry (var 2) (var 3)))
      (var 4) (var 5) (var 6) (var 7)) (var 8) : PTm 9)
    with [h.fstE.fstE.fstE,h.fstE.fstE.sndE,fst_pair A _,.eqRefl l,
      h.fstE.sndE.fstE,h.fstE.sndE.sndE,h.sndE.fstE.fstE,h.sndE.fstE.sndE,h.sndE.sndE]
    using [inst2,readRow,readParams,subst_unitWeight,subst_wordPowerRead,subst_rationalWordTable,subst_entry]

theorem word_read_vector (s A d L B r e t c : PTm n) :
    Γ ⊢[PRAAx] coordinateWordReads s d L A B r e t c
      (wordReadVector (succ s) A (readParams d L B r e t c)) := by
  unfold coordinateWordReads
  ipra_enter [hl] using [subst_unitWeight,subst_wordPowerRead,subst_rationalWordTable,subst_entry,
    subst_wordReadVector,subst_readParams]
  exact word_read_vector_at _ _ _ _ _ _ _ _ _ _ hl

#print axioms word_read_vector

end LeanProofs.IPRA.Algebra.FiniteSeries
