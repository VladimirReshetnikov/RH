import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerCoeffAll
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstReadout

/-! Read the same power and partner contribution by output label or common source index. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (address subst_address volume subst_volume)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pairChunk (p F S H M d N b m s t r k a : PTm n) :=
  product p F S H (primary p F S H M d N b m s r k a) (partnerForm M d N b m t r a)
ipra_subst pairChunk [subst_product,subst_primary,subst_partnerForm]

def labelGrid : PTm 3 :=
  let u := fstT (fstT (var 2))
  let v := sndT (fstT (var 2))
  let w := fstT (sndT (var 2))
  let y := sndT (sndT (var 2))
  let P := pairChunk (fstT (fstT u)) (sndT (fstT u)) (fstT (sndT u)) (sndT (sndT u))
    (fstT (fstT v)) (sndT (fstT v)) (fstT (sndT v)) (sndT (sndT v))
    (fstT (fstT w)) (sndT (fstT w)) (fstT (sndT w)) (sndT (sndT w)) (fstT y) (var 1)
  pw (fstT (sndT y)) (var 0) * partialSum P (sndT (sndT y)) (count P) (var 0)

theorem label_grid_at (p F S H M d N b m s t r k z l j a : PTm n) :
    let P := pairChunk p F S H M d N b m s t r k a
    Γ ⊢[PRAAx] inst3 labelGrid j a (productData p F S H M d N b m s t r k z l) ≐
      pw z j * partialSum P l (count P) j := by
  intro P
  ipra_eval [labelGrid,productData,subst_pairChunk,subst_partialSum,subst_count]

theorem label_by_index (p F S H M d N b m s t r k z l j : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB labelGrid) j (pairT m (productData p F S H M d N b m s t r k z l)) ≐
      pw z j * productTotal p F S H M d N b m s t r k j l := by
  refine (oB_at labelGrid _ _ _).eqTrans ?_
  unfold productTotal
  refine sum_scale_bounded _ _ _ _ _ _ ?_
  ipra_enter [_ha] using [subst_productData]
  exact (VectorGrid.read_row _ _ _ _).eqTrans
    ((label_grid_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans
      (congrMul (.eqRefl _) (product_total_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqSymm))

theorem label_by_source (p F S H M d N b m s t r k z l a W : PTm n) :
    let P := pairChunk p F S H M d N b m s t r k a
    Γ ⊢[PRAAx] inst2 (pB labelGrid) a (pairT W (productData p F S H M d N b m s t r k z l)) ≐
      grouped P l z (count P) W := by
  dsimp only
  refine (pB_at labelGrid _ _ _).eqTrans ?_
  unfold grouped
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hj] using [subst_productData,subst_pairChunk,subst_count]
  refine (VectorGrid.read_column _ _ _ _).eqTrans
    ((label_grid_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ?_)
  exact (mul_comm _ _).eqTrans (combined_at _ _ _ _ _).eqSymm

#print axioms label_grid_at
#print axioms label_by_index
#print axioms label_by_source

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
