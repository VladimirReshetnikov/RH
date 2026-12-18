import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryPrefix
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryPacket
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSignedSample

/-! # Cancellation of the full packet along a fixed companion prefix

Sum over the upper-right rectangle while keeping both diagonal blocks
fixed. The top block is a nonempty sum of copies of an irreducible
invertible companion. There is no primary support test on the bottom
block and no rank condition on the packet. -/

set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid subst_valid)
open LeanProofs.IPRA.Algebra.FiniteFields (subst_primaryValue)
open LeanProofs.IPRA.Analysis
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero)
open RationalSignedPairing (moved)
open Ramanujan (samples)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H r b T X g y z : PTm n} {t D W : PTm 2}

def prefixWeights (p d H r b T : PTm n) :=
  blockData p (d*r) (d*b) (standard p d H r) T (primaryData p (d*r) d H)

ipra_subst prefixWeights [subst_blockData,subst_standard,subst_primaryData]

theorem prefix_packet_value (h : Γ ⊢[PRAAx] valid p d H)
    (hn : Γ ⊢[PRAAx] neg (d ≐ one ⋏ H ≐ zero))
    (hl : Γ ⊢[PRAAx] le one b) (hb : Γ ⊢[PRAAx] le b r)
    (v : Γ ⊢[PRAAx] components D W p (d*r) z)
    (hx : Γ ⊢[PRAAx] lt X (pw (pw p (d*b)) (monus (d*r) (d*b))))
    (a : Γ ⊢[PRAAx] packedWord p (d*r) g ≐ blockCode p (d*r) (d*b) (standard p d H r) T X) :
    Γ ⊢[PRAAx] ZT.eq ((transform D W).val g (arguments p (d*r) z))
      (fiberSum D W samples p (d*r) z d H * (blockWeight primary).val X (prefixWeights p d H r b T)) := by
  have u := primary_at (Γ := Γ) p (d*r) d zero H g
  ipra_rw [a] at u using [ZT.subst_eq,subst_primaryValue]
  have e := primary_block_value zero T X h hn (le_trans hl hb) hb
  apply ZT.derive
  unfold transform
  rw [ZT.toZ_eq (transform_prefix samples h hl hb a v),ZT.toZ_mul,ZT.toZ_mul]
  unfold prefixWeights primaryData
  rw [blockWeight_at _ _ _ _ hx,ZT.toZ_eq u,ZT.toZ_eq e]

theorem prefix_packet_zero (h : Γ ⊢[PRAAx] valid p d H)
    (hn : Γ ⊢[PRAAx] neg (d ≐ one ⋏ H ≐ zero))
    (hl : Γ ⊢[PRAAx] le one b) (hb : Γ ⊢[PRAAx] lt b r)
    (ht : Γ ⊢[PRAAx] lt T (pw (pw p (monus (d*r) (d*b))) (monus (d*r) (d*b))))
    (v : Γ ⊢[PRAAx] components D W p (d*r) z)
    (read : Γ ⊢[PRAAx] Fm.all (let sh := fun x : PTm n => Syn.shift x
      let N := sh d*sh r
      let i := sh d*sh b
      lt (var 0) (pw (pw (sh p) i) (monus N i)) ⟶
      packedWord (sh p) N (inst2 t (var 0) (sh y)) ≐
        blockCode (sh p) N i (standard (sh p) (sh d) (sh H) (sh r)) (sh T) (var 0))) :
    Γ ⊢[PRAAx] sum (moved t (packet D W)) (pw (pw p (d*b)) (monus (d*r) (d*b)))
      (pairT y (packetData p (d*r) z)) ≐ scalarZero := by
  have hr := le_trans hl (le_of_lt hb)
  have e := companion_sum h hl (primary_companionCase zero h hn hr hb ht)
  refine RationalSignedScale.sample_sum_zero (a := fiberSum D W samples p (d*r) z d H) _
    (Common.one_le_mul _ _ h.andE₂.andE₁ hr) ?_ e
  ipra_enter [hx] with [h,hn,hl,hb,v] using [subst_valid,subst_components,ZT.subst_eq,ZT.subst_mul,
    ZB.subst_val,subst_fiberSum,subst_blockData,subst_arguments,subst_inst2,subst_inputs,subst_standard]
  exact prefix_packet_value h hn hl (le_of_lt hb) v hx (read.allOpen.wk.impE hx)

#print axioms prefix_packet_value
#print axioms prefix_packet_zero

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
