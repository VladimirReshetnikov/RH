import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadical
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryPacket
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryLabels
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSignedSample

/-! # The marked Green packet sums to zero on each proper radical

Only X − 1 contributes on these matrices. Its values are the block
weights with identity diagonal blocks. The companion cancellation
therefore applies before either the Ramanujan factor or the common
rational normalization. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (size subst_size)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal (degreeCode lowerCode)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Algebra.FiniteFields (linear_one primarySupport subst_primarySupport subst_primaryValue)
open LeanProofs.IPRA.Analysis
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero)
open RationalSignedPairing (moved)
open PackedRectangle (unit subst_unit unit_lt)
open Ramanujan (samples)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N b X z : PTm n} {D W : PTm 2}

def radicalWeights (p N b : PTm n) :=
  blockData p N b (standard p one (monus p one) N) (unit p (monus N b))
    (primaryData p N one (monus p one))
ipra_subst radicalWeights [subst_blockData,subst_standard,subst_unit,subst_primaryData]

theorem radical_weights_zero (hf : Γ ⊢[PRAAx] field p N)
    (hl : Γ ⊢[PRAAx] le one b) (hb : Γ ⊢[PRAAx] lt b N) :
    Γ ⊢[PRAAx] ZT.eq ((blockWeight primary).sum (pw (pw p b) (monus N b)) (radicalWeights p N b))
      (ZT.ofNat zero) := by
  have hp := linear_one (radical_prime hf)
  have ht := unit_lt (Γ := Γ) (monus (one*N) (one*b)) (le_trans Common.one_le_two hf.andE₁)
  have e := companion_sum hp hl
    (primary_companionCase zero hp (linear_nonzero hf.andE₁) hf.andE₂.andE₁ hb ht)
  ipra_rw [one_mul N,one_mul b] at e using [ZT.subst_eq,subst_blockSum,subst_unit,subst_inputs]
  exact e

theorem primary_radical (hf : Γ ⊢[PRAAx] field p N) (hb : Γ ⊢[PRAAx] le b N)
    (hx : Γ ⊢[PRAAx] lt X (pw (pw p b) (monus N b))) :
    Γ ⊢[PRAAx] ZT.eq (primary.val (radicalRank p N b X) (primaryData p N one (monus p one)))
      ((blockWeight primary).val X (radicalWeights p N b)) := by
  have h := primary_at (Γ := Γ) p N one zero (monus p one) (radicalRank p N b X)
  ipra_rw [(radical_rank X hf hb).andE₂] at h using [ZT.subst_eq,subst_primaryValue]
  have e := primary_block_value zero (unit p (monus N b)) X
    (linear_one (radical_prime hf)) (linear_nonzero hf.andE₁) hf.andE₂.andE₁ hb
  ipra_rw [one_mul N,one_mul b] at e using [ZT.subst_eq,ZB.subst_val,subst_blockCode,
    subst_rawData,subst_inputs,subst_primaryValue]
  ipra_rw [(radical_block X hf hb).eqSymm] at h using [ZT.subst_eq,subst_primaryValue]
  apply ZT.derive
  unfold radicalWeights primaryData
  rw [blockWeight_at _ _ _ _ hx]
  exact (ZT.toZ_eq h).trans (ZT.toZ_eq e).symm

theorem transform_radical (hf : Γ ⊢[PRAAx] field p N) (hb : Γ ⊢[PRAAx] le b N)
    (h : Γ ⊢[PRAAx] labels D W p N z) (hx : Γ ⊢[PRAAx] lt X (pw (pw p b) (monus N b))) :
    Γ ⊢[PRAAx] ZT.eq ((transform D W).val (inst2 radicalAt X (radicalData p N b)) (arguments p N z))
      (samples.val zero (size p N) * (blockWeight primary).val X (radicalWeights p N b)) := by
  have hs : Γ ⊢[PRAAx] primarySupport p N N one (monus p one)
      (packedWord p N (radicalRank p N b X)) ≐ one := by
    ipra_rw [(radical_rank X hf hb).andE₂] using [subst_primarySupport]
    exact radical_support X hf hb
  have e := transform_supported hf.andE₂.andE₁ (period_pos hf) h.andE₁ h.andE₂.andE₂.andE₂
    h.andE₂.andE₂.andE₁ h.andE₂.andE₁ hs
  ipra_rw [radical_at] using [ZT.subst_eq,ZB.subst_val]
  apply ZT.derive
  unfold transform
  rw [ZT.toZ_eq e,ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_eq (primary_radical hf hb hx)]

theorem packet_radical_zero (hf : Γ ⊢[PRAAx] field p N)
    (hl : Γ ⊢[PRAAx] le one b) (hb : Γ ⊢[PRAAx] lt b N)
    (h : Γ ⊢[PRAAx] labels D W p N z) :
    Γ ⊢[PRAAx] sum (moved radicalAt (packet D W)) (pw (pw p b) (monus N b))
      (pairT (radicalData p N b) (packetData p N z)) ≐ scalarZero := by
  refine RationalSignedScale.sample_sum_zero (a := samples.val zero (size p N)) _ hf.andE₂.andE₁
    ?_ (radical_weights_zero hf hl hb)
  ipra_enter [hx] with [hf,hb,h] using [subst_field,subst_labels,ZT.subst_eq,ZT.subst_mul,
    ZB.subst_val,subst_size,subst_radicalData,subst_radicalWeights,subst_arguments,subst_inst2]
  exact transform_radical hf (le_of_lt hb) h hx

theorem canonical_radical_zero (hf : Γ ⊢[PRAAx] field p N)
    (hl : Γ ⊢[PRAAx] le one b) (hb : Γ ⊢[PRAAx] lt b N) :
    Γ ⊢[PRAAx] sum (moved radicalAt (packet degreeCode lowerCode)) (pw (pw p b) (monus N b))
      (pairT (radicalData p N b) (packetData p N (canonicalData p N))) ≐ scalarZero :=
  packet_radical_zero hf hl hb (canonical_labels hf.andE₂.andE₂ hf.andE₂.andE₁)

#print axioms radical_weights_zero
#print axioms primary_radical
#print axioms transform_radical
#print axioms packet_radical_zero
#print axioms canonical_radical_zero

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
