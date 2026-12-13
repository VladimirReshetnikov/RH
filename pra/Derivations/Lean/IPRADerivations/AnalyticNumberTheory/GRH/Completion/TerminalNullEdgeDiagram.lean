import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullEdgeColumns

/-! The price of the actual diagram is bounded by its sum over incident
edges. Equality holds whenever there are no columns of height zero.
At height h, entry (entry F h) j supplies the pairing matrix of column j. -/

set_option autoImplicit false
set_option maxHeartbeats 1540000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.SumTactics (sum_const_of)
open Primes (prime)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def frameData (p D S F J M K Ms Ks T E N L : PTm n) :=
  pairT (edgeData p J M K Ms Ks T E N) (pairT (pairT D S) (pairT F L))

ipra_subst frameData [subst_edgeData]

def frameBody : PTm 2 :=
  let h := var 0
  let z := fstT (var 1)
  let d := fstT (sndT (var 1))
  let w := sndT (sndT (var 1))
  let a := fstT (fstT z)
  let b := sndT (fstT z)
  let c := fstT (sndT z)
  let t := fstT (sndT (sndT z))
  let N := sndT (sndT (sndT z))
  let L := sndT w
  let B := edgePrices (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c)
    (fstT t) (sndT t) h N L
  columnSum (fstT a) (fstT d) (sndT d) (entry (fstT w) h) h L B (entry (sndT b) h)

def frameTotal (p D S F J M K Ms Ks T E N L : PTm n) :=
  ap2 (sumF frameBody) N (frameData p D S F J M K Ms Ks T E N L)

ipra_subst frameTotal [subst_frameData]

theorem frame_total_at (p D S F J M K Ms Ks T E N L h : PTm n) :
    Γ ⊢[PRAAx] inst2 frameBody h (frameData p D S F J M K Ms Ks T E N L) ≐
      columnSum p D S (entry F h) h L (edgePrices p J M K Ms Ks T E h N L) (entry K h) := by
  ipra_eval [frameBody,frameData,edgeData,subst_edgePrices,subst_columnSum]

private theorem live_columns (p D S F K h L B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (live : Γ ⊢[PRAAx] entry K zero ≐ zero) :
    Γ ⊢[PRAAx] columnSum p D S F h L B (entry K h) ≐ blockWeight h B L * entry K h := by
  ipra_cases (zero_or_succ h) as [empty,full] with [hp,hD,live]
  · have missing := (entry_congr (.eqRefl K) empty).eqTrans live
    unfold columnSum
    ipra_rw [missing,sum_zero,mul_zero]
  exact column_sum _ _ _ _ _ _ _ _ hp hD (Order.zero_lt_of_eq_succ full)

theorem frame_total_le (p D S F J M K Ms Ks T E N L : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le (frameTotal p D S F J M K Ms Ks T E N L)
      (incidentBill p J M K Ms Ks T E N L) := by
  refine le_congr (.eqRefl _) (edge_exchange p J M K Ms Ks T E N L) ?_
  apply sum_le_params
  ipra_enter [_hi] with [hp,hD] using [Fermat.subst_prime,subst_frameData,subst_edgeData]
  ipra_rw [frame_total_at,height_bill_at]
  exact column_sum_le _ _ _ _ _ _ _ _ hp hD

theorem frame_total_eq (p D S F J M K Ms Ks T E N L : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (live : Γ ⊢[PRAAx] entry K zero ≐ zero) :
    Γ ⊢[PRAAx] frameTotal p D S F J M K Ms Ks T E N L ≐ incidentBill p J M K Ms Ks T E N L := by
  refine .eqTrans ?_ (edge_exchange p J M K Ms Ks T E N L)
  apply sum_congr_bounded
  ipra_enter [_hi] with [hp,hD,live] using [Fermat.subst_prime,subst_frameData,subst_edgeData]
  ipra_rw [frame_total_at,height_bill_at]
  exact live_columns _ _ _ _ _ _ _ _ hp hD live

#print axioms frame_total_at
#print axioms frame_total_le
#print axioms frame_total_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
