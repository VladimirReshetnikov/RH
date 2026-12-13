import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRun

/-! The state invariant combines exact determinant, exact total weight and the vanishing of each form below its own price. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector)
open HeckeColengthMonicWordLift (prescribedMonicWord subst_prescribedMonicWord lift_monic_word_lt)
open TerminalJetResidueProducts (zeroCoordinates subst_zeroCoordinates)
open Primes (prime)
open HeckeColengthPackedMinor (unitWord)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalRowMultiplicity (subst_digitRows)
open HeckeColengthResidueMatrixIdentity (residueIdentity subst_residueIdentity)
open HeckeColengthResidueIdentityDeterminant (monic_residue_identity_det_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def valid (P C A h m B k g W : PTm n) :=
  unimodular P C g h ⋏ ((weight W h ≐ weight B k) ⋏ respects P C g A h m W B k)
ipra_subst valid [subst_unimodular,subst_weight,subst_respects]

def check (p D S A h m B k x : PTm n) :=
  valid (packet p D S) (tensor p D) A h m B k (fstT x) (sndT x)
ipra_subst check [subst_valid,subst_packet,subst_tensor]

theorem check_pair (p D S A h m B k g W : PTm n)
    (good : Γ ⊢[PRAAx] valid (packet p D S) (tensor p D) A h m B k g W) :
    Γ ⊢[PRAAx] check p D S A h m B k (pairT g W) := by
  unfold check
  ipra_rw [fst_pair,snd_pair] using [subst_valid]
  exact good

theorem check_start (p D S A h m B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] check p D S A h m B zero (start p D S h) := by
  apply check_pair
  refine .andI (unit_start p D S h hp hD) (.andI ((blank_weight h).eqTrans (sum_zero weightBody B).eqSymm) ?_)
  unfold respects row
  ipra_enter [hi,hj] using [subst_test,subst_residueIdentity,subst_blank,subst_packet,subst_tensor]
  exact le_lt_absurd _ (zero_le _) hj

theorem check_update (p D S A h m B k x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hD : Γ ⊢[PRAAx] le one D) (hh : Γ ⊢[PRAAx] le one h) (hk : Γ ⊢[PRAAx] lt k m)
    (old : Γ ⊢[PRAAx] check p D S A h m B k x) :
    Γ ⊢[PRAAx] check p D S A h m B (succ k) (update p D S A h m B k x) := by
  let g := fstT x
  let W := sndT x
  let r := selected p D S g A h m k W
  have hr := selected_lt p D S g A h m k W hh
  apply check_pair
  refine .andI (unit_clear p D S g A h m k r hp hD hr old.andE₁)
    (.andI ?_ (extend p D S g A h m W B k hp hD hh hk old.andE₂.andE₂))
  exact (weight_charge W h r (entry B k) hr).eqTrans
    ((congrAdd old.andE₂.andE₁ (.eqRefl _)).eqTrans (weight_succ B k).eqSymm)

#print axioms check_pair
#print axioms check_start
#print axioms check_update

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
