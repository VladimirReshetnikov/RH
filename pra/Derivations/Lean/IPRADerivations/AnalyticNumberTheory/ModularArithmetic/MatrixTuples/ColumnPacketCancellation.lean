import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryPacket
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSignedSample
import IPRADerivations.Foundations.SignedSampledColumns

/-! # A sample annihilating every primary row annihilates the marked packet -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.Analysis
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero)
open RationalSignedPairing (moved)
open LeanProofs.IPRA.Foundations.SignedSampledColumns
open Ramanujan (samples)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N L y z i : PTm n} {D W s : PTm 2}

theorem sampled_row_of_primary_zero (c : ZB)
    (eq : Γ ⊢[PRAAx] ZT.eq ((sample s primary).sum L
      (pairT y (primaryData p N (inst2 D i (data p N z)) (inst2 W i (data p N z))))) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] ZT.eq ((sampled s (table D W c)).rowBody.sum L
      (pairT i (pairT y (data p N z)))) (ZT.ofNat zero) := by
  apply ZT.derive
  refine (ZB.toZ_sum_scale _ (sample s primary) (c.val i (GRH.WordField.size p N))
    _ _ (pairT y (primaryData p N (inst2 D i (data p N z)) (inst2 W i (data p N z)))) ?_).trans ?_
  · ipra_enter [_hx] using [subst_data,subst_primaryData,subst_inst2,
      GRH.WordField.subst_size,ZT.subst_eq,ZT.subst_mul,ZB.subst_val]
    apply ZT.derive
    rw [ZT.toZ_eq (sampled_row _ _ _ _ _ _),ZT.toZ_eq (table_at _ _ _ _ _ _ _ _),ZT.toZ_mul,
      ZT.toZ_eq (Foundations.SignedSampledColumns.sample_at _ _ _ _ _)]
    exact ZT.toZ_mul _ _
  rw [ZT.toZ_eq eq]
  simp

theorem sampled_packet_zero (hn : Γ ⊢[PRAAx] le one N)
    (e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (GRH.WordField.size (Syn.shift p) (Syn.shift N)) ⟶
      ZT.eq ((sample s primary).sum (Syn.shift L)
        (pairT (Syn.shift y) (primaryData (Syn.shift p) (Syn.shift N)
          (inst2 D (var 0) (data (Syn.shift p) (Syn.shift N) (Syn.shift z)))
          (inst2 W (var 0) (data (Syn.shift p) (Syn.shift N) (Syn.shift z)))))) (ZT.ofNat zero))) :
    Γ ⊢[PRAAx] sum (moved s (packet D W)) L (pairT y (packetData p N z)) ≐ scalarZero := by
  refine RationalSignedScale.sample_sum_zero (a := ZT.ofNat one)
    (g := (sampled s (table D W samples)).cols)
    (y := pairT (GRH.WordField.size p N) (pairT y (data p N z))) _ hn ?_ (cancel_columns ?_)
  · ipra_enter [_hx] using [subst_arguments,GRH.WordField.subst_size,subst_data,
      subst_inst2,ZT.subst_eq,ZB.subst_val,ZT.subst_mul,ZT.subst_ofNat]
    apply ZT.derive
    unfold transform arguments
    rw [ZT.toZ_mul,ZT.toZ_eq (sampled_cols _ _ _ _ _ _)]
    simp
  ipra_enter [hi] using [GRH.WordField.subst_size,subst_data,ZT.subst_eq,ZB.subst_sum,ZT.subst_ofNat]
  exact sampled_row_of_primary_zero samples (e.allOpen.wk.impE hi)

#print axioms sampled_row_of_primary_zero
#print axioms sampled_packet_zero

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
