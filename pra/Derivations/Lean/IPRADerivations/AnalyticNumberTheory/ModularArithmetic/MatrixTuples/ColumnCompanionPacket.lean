import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSignedSample
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnCompanionSample
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryPacket

/-! # Cancellation of the marked packet on a full companion family -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.Foundations.SignedSampledColumns (sampled sampled_cols)
open LeanProofs.IPRA.Analysis
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero)
open RationalSignedPairing (moved)
open GRH.WordField (size subst_size)
open GRH.WordField.Minimal (degreeCode lowerCode)
open PackedRectangle (companionSlice subst_companionSlice)
open Ramanujan (samples)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N K J L x y w z : PTm n} {D W s f : PTm 2}

theorem sample_companion_fiber (hl : Γ ⊢[PRAAx] L ≐ pw p (pred N))
    (v : Γ ⊢[PRAAx] companionSlice f p N L x y)
    (e : Γ ⊢[PRAAx] conjugateSample s f p N K J L w x)
    (u : Γ ⊢[PRAAx] components D W p N z) :
    Γ ⊢[PRAAx] ZT.eq ((sampled s (table D W samples)).cols.sum L
      (pairT (size p N) (pairT w (data p N z))))
      (Ramanujan.fiber (coefficientCode D W) (size p N) (data p N z) y) := by
  apply ZT.derive
  unfold Ramanujan.fiber
  rw [← ZB3.toZ_fubini]
  apply ZB.toZ_sum_congr
  ipra_enter [hi] with [hl,v,e,u] using [subst_size,subst_data,subst_companionSlice,
    subst_conjugateSample,subst_components,ZT.subst_eq,ZB.subst_val]
  apply ZT.derive
  rw [ZT.toZ_eq (ZB3.rows_val _ _ _ _)]
  exact ZT.toZ_eq (sample_row_slice hl v e u hi)

/-- The sum vanishes for any sample that a common change of basis
sends bijectively to the companions of a fixed constant coefficient. -/
theorem companion_packet_zero (hp : Γ ⊢[PRAAx] Primes.prime p) (hn : Γ ⊢[PRAAx] le two N)
    (hl : Γ ⊢[PRAAx] L ≐ pw p (pred N)) (v : Γ ⊢[PRAAx] companionSlice f p N L x y)
    (e : Γ ⊢[PRAAx] conjugateSample s f p N K J L w x) :
    Γ ⊢[PRAAx] sum (moved s (packet degreeCode lowerCode)) L
      (pairT w (packetData p N (canonicalData p N))) ≐ scalarZero := by
  have k := le_trans Common.one_le_two hn
  have u := (canonical_labels hp k).andE₁
  refine RationalSignedScale.sample_sum_zero (a := ZT.ofNat one)
    (g := (sampled s (table degreeCode lowerCode samples)).cols)
    (y := pairT (size p N) (pairT w (data p N (canonicalData p N)))) _ k ?_ ?_
  · ipra_enter [_hx] using [subst_arguments,subst_size,subst_data,subst_canonicalData,
      subst_inst2,ZT.subst_eq,ZB.subst_val,ZT.subst_mul,ZT.subst_ofNat]
    apply ZT.derive
    unfold transform arguments
    rw [ZT.toZ_mul,ZT.toZ_eq (sampled_cols _ _ _ _ _ _)]
    simp
  exact ZT.derive ((ZT.toZ_eq (sample_companion_fiber hl v e u)).trans
    (ZT.toZ_eq (canonical_coefficient_fiber hp hn y)))

#print axioms companion_packet_zero

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
